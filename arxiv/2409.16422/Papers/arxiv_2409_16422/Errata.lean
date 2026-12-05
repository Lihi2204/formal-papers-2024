module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Shoji, Kenta Suzuki, Leo Kozachkov,
   "Is All Learning (Natural) Gradient Descent?", arXiv:2409.16422 (v1),
   https://arxiv.org/abs/2409.16422. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2409_16422.ContinuousTime
public import Papers.arxiv_2409_16422.DiscreteTime

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2409_16422.Spectrum
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module collects compiling Lean 4 counterexamples on genuine Euclidean, matrix, smooth-loss,
and probability-space carriers, together with the corresponding sharp repaired theorems, for the
five mathematical statement discrepancies identified in Shoji, Suzuki, and Kozachkov
(*Is All Learning (Natural) Gradient Descent?*, `arXiv:2409.16422v1`):

1. **Orthogonal-complement characterization of the one-parameter metric family** (Section 2.1,
   Eq. (7), line 214): line 214 describes `oneParamMetric y g α` as *exactly* the positive-definite
   matrices `M` acting as the scalar `α` on `{g, y}⊥`. When `D ≥ 3` and `y, g` are linearly
   independent, `M g = y` constrains `M` on `ℝ g` rather than on the 2-dimensional plane
   `span{g, y}`, leaving a 1-dimensional freedom on `span{g, y} ∩ g⊥`
   (`erratum_oneParam_orthogonal_complement_nonunique`). The exact characterization is that
   `M - (yᵀ g)⁻¹ y yᵀ` acts as `α` on `g⊥` (`eq_oneParamMetric_iff`).
2. **Parallel equality attainment in extremal eigenvalue bounds** (Section 2.1, lines 227–232;
   Appendix A, Proposition 2 and unnumbered Proposition, lines 548–581): when `y` and `g` are
   positively parallel (`y = c g` with `c > 0`, so `ψ = 0` and `cos ψ = 1`), `g` and `y` can be
   eigenvectors of `M` and equality is attained (`erratum_parallel_minEigenvalue_eq`,
   `erratum_parallel_maxEigenvalue_eq`), whereas strict inequalities hold universally if and only
   if `y` and `g` are not parallel (`forall_posDef_minEigenvalue_lt_iff_not_parallel` and
   `forall_posDef_maxEigenvalue_gt_iff_not_parallel` in `Spectrum.lean`).
3. **Non-convex discrete-time Weyl step-size threshold** (Section 2.2, lines 325–331): when
   `λ_min(H) = -h < 0`, the bound `η < (1 / h) (‖ȳ‖ / ‖g‖) cos(ψ̄)` replaces `λ_min(M̄)` by its
   upper bound `(‖ȳ‖ / ‖g‖) cos(ψ̄)` and fails to ensure `M̄ + η H ≻ 0` when `ȳ` and `g` are
   non-parallel (`erratum_weyl_step_size_not_posDef`, `erratum_weyl_step_size_quadratic_loss`);
   the sharp Weyl threshold is `η < λ_min(M̄) / h` (`erratum_weyl_step_size_repaired`,
   `posDef_add_smul_of_lt_minEigenvalue_div`).
4. **Stochastic metric denominator, orthogonality case, and Eq. (11) sign** (Section 2.2,
   lines 346–361): (a) average loss decrease `E[L(θ_{t+1}) - L(θ_t)] < 0` implies `E[gᵀ ȳ] > 0`,
   not `E[g]ᵀ E[ȳ] > 0` (`erratum_stochastic_expectation_inner_nonpos`); (b) `⟪E[H g], E[g]⟫ = 0`
   does not imply `M̄ E[g] = -∇L(θ_t)` when `E[H g] ≠ 0` (`erratum_stochastic_orth_insufficient`);
   and (c) Eq. (11) omits the minus sign and should read `E[g] = -M⁻¹ ∇L(θ_t)`
   (`erratum_stochastic_sign_counterexample`, `stochastic_naturalGradient_repaired`).
5. **Small-`η` positive definiteness of the Eq. (10) stochastic metric** (Section 2.2,
   lines 357–363): when `⟪H(η) g, g⟫ = O(η)` is negative while `(H(η) g)⊥ = Θ(1)`, the rank-one
   correction `(η / ⟪H g, g⟫) (H g)(H g)ᵀ` does not vanish as `η → 0⁺` and can destroy positive
   definiteness of `M` for every `η ∈ (0, 1 / 2)` (`half_fderiv_gradient_cubic_eq`,
   `erratum_stochastic_rankOne_not_posDef`), repaired under `0 < ⟪H g, g⟫`
   (`posDef_stochasticMetric_of_inner_pos`, `stochastic_witness_bool`) or
   `η ‖H g‖² < |⟪H g, g⟫| λ_min(M̄)` (`posDef_stochasticMetric_of_norm_sq_lt`).

## Main declarations

- **Erratum 1 (orthogonal-complement characterization)**:
  `erratum_oneParam_orthogonal_complement_nonunique`, `eq_oneParamMetric_iff`.
- **Erratum 2 (parallel extremal eigenvalue attainment)**:
  `erratum_parallel_minEigenvalue_eq`, `erratum_parallel_maxEigenvalue_eq`.
- **Erratum 3 (non-convex Weyl step-size threshold)**:
  `erratum_weyl_step_size_not_posDef`, `erratum_weyl_step_size_quadratic_loss`,
  `erratum_weyl_step_size_repaired`, `posDef_add_smul_of_lt_minEigenvalue_div`.
- **Erratum 4 (stochastic denominator, orthogonality, and sign)**:
  `erratum_stochastic_expectation_inner_nonpos`, `erratum_stochastic_sign_counterexample`,
  `stochastic_naturalGradient_repaired`, `erratum_stochastic_orth_insufficient`.
- **Erratum 5 (small-`η` stochastic rank-one correction and non-Dirac witness)**:
  `half_fderiv_gradient_cubic_eq`, `erratum_stochastic_rankOne_not_posDef`,
  `posDef_stochasticMetric_of_inner_pos`, `posDef_stochasticMetric_of_norm_sq_lt`,
  `stochastic_witness_bool`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.16422v1`), Section 2.1
(lines 209–234), Section 2.2 (lines 325–364), and Appendix A (lines 548–581).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2409_16422

section SourceErrata

private lemma inner_toEuclideanLin_eq_dotProduct_err {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma inner_pos_of_posDef_err {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q.PosDef)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) :
    0 < ⟪θ, Q.toEuclideanLin θ⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_err]
  exact hQ.dotProduct_mulVec_pos (fun h0 ↦ hθ (WithLp.ofLp_injective 2 h0))

private lemma not_posDef_of_inner_nonpos {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    {v : EuclideanSpace ℝ (Fin D)} (hv : v ≠ 0) (hle : ⟪v, M.toEuclideanLin v⟫_ℝ ≤ 0) :
    ¬ M.PosDef :=
  fun hM ↦ not_lt_of_ge hle (inner_pos_of_posDef_err hM hv)

private lemma inner_single_zero_fin_two :
    0 < ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ := by simp

private lemma natCast_div_natCast_fin_one (a b : ℕ) (hb : (b : ℝ) ≠ 0) :
    (a : Matrix (Fin 1) (Fin 1) ℝ) / (b : Matrix (Fin 1) (Fin 1) ℝ) =
      ((a : ℝ) / (b : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hcast : ∀ n : ℕ, (n : Matrix (Fin 1) (Fin 1) ℝ) = (n : ℝ) • 1 := fun n ↦
    ((Nat.cast_smul_eq_nsmul ℝ n (1 : Matrix (Fin 1) (Fin 1) ℝ)).trans
      ((nsmul_eq_mul n 1).trans (mul_one _))).symm
  have hinv : (b : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = ((b : ℝ)⁻¹) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hcast b, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hb, one_smul]
  rw [div_eq_mul_inv, hinv, Matrix.mul_smul, Matrix.mul_one, hcast a, smul_smul, ← div_eq_inv_mul]

private lemma weyl_fin_two_vec_facts :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    ‖g‖ ^ 2 = 1 ∧ ‖yBar‖ ^ 2 = 2 ∧ ⟪yBar, g⟫_ℝ = 1 :=
  ⟨by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two],
   by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num,
   by simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]⟩

/-! ### 1. Orthogonal-Complement Characterization of the One-Parameter Family -/

/-- **Erratum 1 (counterexample)**: in `D = 3`, with `g = (1, 0, 0)ᵀ`, `y = (1, 1, 0)ᵀ`, and
`α = 2`, the symmetric positive-definite matrix `M = diag([[1, 1], [1, 2]], 2)` maps `g` to `y`
and acts as scalar multiplication by `2` on `{g, y}⊥ = span{e₃}`, yet `M ≠ oneParamMetric y g 2`
(refuting line 214 of `arXiv:2409.16422v1`). -/
theorem erratum_oneParam_orthogonal_complement_nonunique :
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 1, 0] : Fin 3 → ℝ)
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 2, 0; 0, 0, 2]
    0 < ⟪y, g⟫_ℝ ∧ M.PosDef ∧ M.toEuclideanLin g = y ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ⟪g, v⟫_ℝ = 0 → ⟪y, v⟫_ℝ = 0 →
        M.toEuclideanLin v = (2 : ℝ) • v) ∧
      M ≠ oneParamMetric y g 2 := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 1, 0] : Fin 3 → ℝ)
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 2, 0; 0, 0, 2]
  have hyg : 0 < ⟪y, g⟫_ℝ := by
    simp [y, g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]),
      fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ M *ᵥ x = (x 0 + x 1) ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      simp [M]
      ring
    rw [hquad]
    by_contra! hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have h01 : x 0 + x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h0 : x 0 = 0 := by linarith
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hMg : M.toEuclideanLin g = y :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [M, g, y, Matrix.toLpLin_apply])
  have horth : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪g, v⟫_ℝ = 0 → ⟪y, v⟫_ℝ = 0 →
      M.toEuclideanLin v = (2 : ℝ) • v := by
    intro v hgv hyv
    have hv0 : v 0 = 0 := by
      simpa [g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three] using hgv
    have hv1 : v 1 = 0 := by
      have hsum : v 0 + v 1 = 0 := by
        simpa [y, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three] using hyv
      linarith
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [M, hv0, hv1, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have hne : M ≠ oneParamMetric y g 2 := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    have hyg_val : ⟪y, g⟫_ℝ = 1 := by
      simp [y, g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
    have hg_norm : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [g, Fin.sum_univ_three]
    rw [oneParamMetric_def, hyg_val, hg_norm] at h11
    simp [M, y, g, rankOneMatrix_apply] at h11
  exact ⟨hyg, hM_pos, hMg, horth, hne⟩

/-- **Erratum 1 (sharp characterization)**: a matrix `M` satisfying `M g = y` with `⟪y, g⟫ > 0`
equals `oneParamMetric y g α` if and only if `M - (⟪y, g⟫)⁻¹ y yᵀ` acts as scalar multiplication
by `α` on `g⊥`. -/
theorem eq_oneParamMetric_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) (hMg : M.toEuclideanLin g = y)
    (α : ℝ) :
    M = oneParamMetric y g α ↔
      ∀ v : EuclideanSpace ℝ (Fin D), ⟪g, v⟫_ℝ = 0 →
        (M - (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y).toEuclideanLin v = α • v := by
  have hg_ne : g ≠ 0 := by rintro rfl; simp at hyg
  have hg_norm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg_ne)
  constructor
  · rintro rfl v hgv
    have hsub : oneParamMetric y g α - (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y =
        α • ((1 : Matrix (Fin D) (Fin D) ℝ) - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g) := by
      rw [oneParamMetric_def, add_sub_cancel_left]
    rw [hsub, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, show (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin v = v from
        WithLp.ofLp_injective 2 (by simp),
      toEuclideanLin_rankOneMatrix, hgv, zero_smul, smul_zero, sub_zero]
  · intro horth
    set N := oneParamMetric y g α
    have hNg : N.toEuclideanLin g = y := toEuclideanLin_oneParamMetric_self hyg α
    have hagree_orth : ∀ v : EuclideanSpace ℝ (Fin D), ⟪g, v⟫_ℝ = 0 →
        M.toEuclideanLin v = N.toEuclideanLin v := by
      intro v hgv
      have hv := horth v hgv
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_rankOneMatrix] at hv
      have hMv : M.toEuclideanLin v = α • v + (⟪y, g⟫_ℝ)⁻¹ • (⟪y, v⟫_ℝ • y) :=
        sub_eq_iff_eq_add.mp hv
      have hNv : N.toEuclideanLin v = (⟪y, g⟫_ℝ)⁻¹ • (⟪y, v⟫_ℝ • y) + α • v := by
        dsimp only [N]
        rw [oneParamMetric_def, map_add, map_smul, map_smul, map_sub, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, show (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin v = v from
            WithLp.ofLp_injective 2 (by simp),
          toEuclideanLin_rankOneMatrix, toEuclideanLin_rankOneMatrix, hgv, zero_smul,
          smul_zero, sub_zero]
      rw [hMv, hNv, add_comm]
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    set c := ⟪g, x⟫_ℝ / ‖g‖ ^ 2
    set v := x - c • g
    have hgv : ⟪g, v⟫_ℝ = 0 := by
      dsimp only [v, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hg_norm, sub_self]
    have hx_eq : x = v + c • g := by simp [v]
    rw [hx_eq, map_add, map_smul, map_add, map_smul, hagree_orth v hgv, hMg, hNg]

/-! ### 2. Parallel Equality Attainment in Extremal Eigenvalue Bounds -/

/-- **Erratum 2 (a)**: when `y` and `g` are positively parallel, `M₁ = gammaMetric y g 2` is
positive definite, maps `g` to `y`, and attains equality `λ_min(M₁) = (‖y‖ / ‖g‖) cos ψ`
(refuting the strict inequality `λ_min(M) < (‖y‖ / ‖g‖) cos ψ` in Appendix A, Proposition 2,
lines 548–564). -/
theorem erratum_parallel_minEigenvalue_eq :
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let M₁ := gammaMetric y g 2
    0 < ⟪y, g⟫_ℝ ∧ M₁.PosDef ∧ M₁.toEuclideanLin g = y ∧
      (isHermitian_gammaMetric y g 2).minEigenvalue =
        (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) ∧
      ¬ ((isHermitian_gammaMetric y g 2).minEigenvalue <
        (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g)) := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hgg : 0 < ⟪g, g⟫_ℝ := inner_single_zero_fin_two
  have hmin : (isHermitian_gammaMetric g g 2).minEigenvalue =
      (‖g‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle g g) := by
    rw [minEigenvalue_gammaMetric (by decide : 2 ≤ 2) hgg two_pos,
      (cos_angle_eq_one_iff_parallel hgg).mpr ⟨1, (one_smul ℝ g).symm⟩,
      show Real.sqrt ((1 + (2 : ℝ)) ^ 2 - 4 * 2 * 1 ^ 2) = 1 by norm_num]
    ring
  exact ⟨hgg, posDef_gammaMetric hgg two_pos, toEuclideanLin_gammaMetric_self hgg 2,
    hmin, by rw [hmin]; exact lt_irrefl _⟩

/-- **Erratum 2 (b)**: when `y` and `g` are positively parallel, `M₂ = gammaMetric y g (1 / 2)` is
positive definite, maps `g` to `y`, and attains equality `λ_max(M₂) = ‖y‖ / (‖g‖ cos ψ)`
(refuting the strict inequality `λ_max(M) > ‖y‖ / (‖g‖ cos ψ)` in Appendix A, unnumbered
Proposition, lines 565–581). -/
theorem erratum_parallel_maxEigenvalue_eq :
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let M₂ := gammaMetric y g (1 / 2)
    0 < ⟪y, g⟫_ℝ ∧ M₂.PosDef ∧ M₂.toEuclideanLin g = y ∧
      (isHermitian_gammaMetric y g (1 / 2)).maxEigenvalue =
        ‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) ∧
      ¬ (‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) <
        (isHermitian_gammaMetric y g (1 / 2)).maxEigenvalue) := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hgg : 0 < ⟪g, g⟫_ℝ := inner_single_zero_fin_two
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hmax : (isHermitian_gammaMetric g g (1 / 2)).maxEigenvalue =
      ‖g‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle g g)) := by
    rw [maxEigenvalue_gammaMetric (by decide : 2 ≤ 2) hgg hhalf,
      (cos_angle_eq_one_iff_parallel hgg).mpr ⟨1, (one_smul ℝ g).symm⟩]
    have hsqrt : Real.sqrt ((1 + (1 / 2 : ℝ)) ^ 2 - 4 * (1 / 2) * 1 ^ 2) = 1 / 2 := by
      rw [show (1 + (1 / 2 : ℝ)) ^ 2 - 4 * (1 / 2) * 1 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; ring
  exact ⟨hgg, posDef_gammaMetric hgg hhalf, toEuclideanLin_gammaMetric_self hgg (1 / 2),
    hmax, by rw [hmax]; exact lt_irrefl _⟩

/-! ### 3. Non-Convex Discrete-Time Weyl Step-Size Threshold -/

/-- **Erratum 3 (counterexample)**: in `D = 2`, with `g = (1, 0)ᵀ`, `ȳ = (1, 1)ᵀ`, `H = -I`
(`λ_min(H) = -1`, so `h = 1`), `η = 3 / 4`, and `M̄ = gammaMetric ȳ g 1`, the paper's step-size
inequality `0 < η < (1 / h) (‖ȳ‖ / ‖g‖) cos(ψ̄)` holds (`3 / 4 < 1`), yet `M̄ + η H` fails to be
positive definite (its quadratic form at `(-2, 1)ᵀ` is `-3 / 4 < 0`). -/
theorem erratum_weyl_step_size_not_posDef :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    let H : Matrix (Fin 2) (Fin 2) ℝ := -1
    let η : ℝ := 3 / 4
    let MBar := gammaMetric yBar g 1
    0 < ⟪yBar, g⟫_ℝ ∧ MBar.PosDef ∧ MBar.toEuclideanLin g = yBar ∧
      (Matrix.isHermitian_iff_isSymm.mpr
        (by rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_one] :
          (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm)).minEigenvalue = -1 ∧
      0 < η ∧
      η < (1 / (1 : ℝ)) * (‖yBar‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle yBar g) ∧
      ¬ (MBar + η • H).PosDef := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  set yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  set H : Matrix (Fin 2) (Fin 2) ℝ := -1
  set η : ℝ := 3 / 4
  set MBar := gammaMetric yBar g 1
  obtain ⟨hg_norm, hyBar_norm, hyg_val⟩ := weyl_fin_two_vec_facts
  have hyg : 0 < ⟪yBar, g⟫_ℝ := by rw [hyg_val]; exact zero_lt_one
  have h1_herm : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  have hH_eig :
      (Matrix.isHermitian_iff_isSymm.mpr
        (by rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_one] :
          (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm)).minEigenvalue = -1 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr (rfl : H = -1) _ h1_herm.neg,
      Matrix.IsHermitian.minEigenvalue_neg h1_herm, Matrix.IsHermitian.maxEigenvalue_one]
  have hbound_eq :
      (1 / (1 : ℝ)) * (‖yBar‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle yBar g) = 1 := by
    have hy_ne : ‖yBar‖ ≠ 0 := fun h0 ↦ by rw [h0] at hyBar_norm; norm_num at hyBar_norm
    have hg_ne : ‖g‖ ≠ 0 := fun h0 ↦ by rw [h0] at hg_norm; norm_num at hg_norm
    rw [InnerProductGeometry.cos_angle, hyg_val]
    calc (1 / (1 : ℝ)) * (‖yBar‖ / ‖g‖) * (1 / (‖yBar‖ * ‖g‖)) = 1 / ‖g‖ ^ 2 := by field_simp
      _ = 1 := by rw [hg_norm]; norm_num
  have hMBar_eq : MBar = !![(1 : ℝ), 1; 1, 3] := by
    dsimp only [MBar]; rw [gammaMetric_eq, hyg_val, hyBar_norm, hg_norm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [yBar, g, rankOneMatrix_apply]; norm_num
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-2, 1] : Fin 2 → ℝ)
  have hquad : ⟪v, (MBar + η • H).toEuclideanLin v⟫_ℝ ≤ 0 := by
    rw [show MBar + η • H = !![(1 / 4 : ℝ), 1; 1, 9 / 4] by
      rw [hMBar_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [H, η] <;> norm_num]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hyg, posDef_gammaMetric hyg zero_lt_one, toEuclideanLin_gammaMetric_self hyg 1,
    hH_eig, by norm_num [η], by rw [hbound_eq]; norm_num [η],
    not_posDef_of_inner_nonpos (v := v)
      (fun h0 ↦ by have h01 := congrFun (congrArg WithLp.ofLp h0) 1; simp [v] at h01) hquad⟩

/-- **Erratum 3 (smooth quadratic loss realization)**: for the smooth quadratic loss
`L(x) = -(1 / 4) x₀ - x₁ - x₀² - x₁²` at `θ_t = 0` with `g = (1, 0)ᵀ` and `η = 3 / 4`, effective
learning `L(θ_t + η g) < L(θ_t)` holds, `(1 / 2) ∇²L(x) = -I₂` everywhere, and
`ȳ = -∇L(0) - η H g = (1, 1)ᵀ`, realizing `erratum_weyl_step_size_not_posDef` from a genuine
`C²` loss function. -/
theorem erratum_weyl_step_size_quadratic_loss :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 4 : ℝ) * x 0 - x 1 - x 0 ^ 2 - x 1 ^ 2
    let θ_t : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let η : ℝ := 3 / 4
    let H : Matrix (Fin 2) (Fin 2) ℝ := -1
    let yBar : EuclideanSpace ℝ (Fin 2) := -gradient L θ_t - η • H.toEuclideanLin g
    L (θ_t + η • g) < L θ_t ∧
      (∀ z v : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) • fderiv ℝ (gradient L) z v = H.toEuclideanLin v) ∧
      yBar = WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) ∧
      ¬ (gammaMetric yBar g 1 + η • H).PosDef := by
  dsimp only
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 4 : ℝ) * x 0 - x 1 - x 0 ^ 2 - x 1 ^ 2
  let θ_t : EuclideanSpace ℝ (Fin 2) := 0
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let η : ℝ := 3 / 4
  let H : Matrix (Fin 2) (Fin 2) ℝ := -1
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient L x = WithLp.toLp 2 (![-(1 / 4 : ℝ) - 2 * x 0, -1 - 2 * x 1] : Fin 2 → ℝ) := by
    intro x
    have hf : HasFDerivAt L
        ((-(1 / 4 : ℝ)) • p₀ - p₁ - ((2 : ℕ) • x 0 ^ 1) • p₀ - ((2 : ℕ) • x 1 ^ 1) • p₁) x :=
      ((((p₀.hasFDerivAt (x := x)).const_mul (-(1 / 4 : ℝ))).sub
        (p₁.hasFDerivAt (x := x))).sub ((p₀.hasFDerivAt (x := x)).pow 2)).sub
          ((p₁.hasFDerivAt (x := x)).pow 2)
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)).gradient
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, p₀, p₁, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hhess : ∀ z v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) • fderiv ℝ (gradient L) z v = H.toEuclideanLin v := by
    intro z v
    let d₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (-2 : ℝ) • p₀
    let d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (-2 : ℝ) • p₁
    let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦ if i = 0 then d₀ else d₁
    have hpi : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (![-(1 / 4 : ℝ) - 2 * x 0, -1 - 2 * x 1] : Fin 2 → ℝ))
        (ContinuousLinearMap.pi φ') z := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · dsimp only [φ', d₀]
        convert (hasFDerivAt_const (-(1 / 4 : ℝ)) z).sub ((p₀.hasFDerivAt (x := z)).const_mul 2)
          using 1
        · ext x; simp [p₀, sub_eq_add_neg]
        · simp [zero_sub, neg_smul]
      · dsimp only [φ', d₁]
        convert (hasFDerivAt_const (-1 : ℝ) z).sub ((p₁.hasFDerivAt (x := z)).const_mul 2) using 1
        · ext x; simp [p₁, sub_eq_add_neg]
        · simp [zero_sub, neg_smul]
    let e_lp : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap
    have hgf : HasFDerivAt (gradient L) (e_lp.comp (ContinuousLinearMap.pi φ')) z := by
      rw [show gradient L = e_lp ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦
          (![-(1 / 4 : ℝ) - 2 * x 0, -1 - 2 * x 1] : Fin 2 → ℝ) from funext fun x ↦ hgrad x]
      exact e_lp.hasFDerivAt.comp z hpi
    rw [hgf.fderiv]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e_lp, φ', d₀, d₁, p₀, p₁, H]
  have hyBar_eq : -gradient L θ_t - η • H.toEuclideanLin g =
      WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) := by
    rw [hgrad θ_t]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [θ_t, g, η, H]; norm_num
    · simp [θ_t, g, η, H]
  have hdec : L (θ_t + η • g) < L θ_t := by
    simp [L, θ_t, g, η]; norm_num
  exact ⟨hdec, hhess, hyBar_eq,
    by rw [hyBar_eq]; exact erratum_weyl_step_size_not_posDef.2.2.2.2.2.2⟩

/-- **Erratum 3 (concrete repair)**: increasing `γ` from `1` to `4` in `gammaMetric ȳ g γ`
raises `λ_min(M̄)` above `3 / 4`, restoring `(gammaMetric ȳ g 4 + (3 / 4) • (-1)).PosDef`. -/
theorem erratum_weyl_step_size_repaired :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    let H : Matrix (Fin 2) (Fin 2) ℝ := -1
    let η : ℝ := 3 / 4
    (gammaMetric yBar g 4 + η • H).PosDef := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  set yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  obtain ⟨hg_norm, hy_norm, hyg_val⟩ := weyl_fin_two_vec_facts
  rw [show gammaMetric yBar g 4 + (3 / 4 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(1 / 4 : ℝ), 1; 1, 33 / 4] by
    rw [gammaMetric_eq, hyg_val, hy_norm, hg_norm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [yBar, g, rankOneMatrix_apply] <;> norm_num]
  exact (Matrix.isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp :
        (!![(1 / 4 : ℝ), 1; 1, 33 / 4] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm))
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [Matrix.trace_fin_two]; norm_num, by simp [Matrix.det_fin_two]; norm_num⟩

/-- **Erratum 3 (general repaired Weyl step-size condition)**: if `M̄.PosDef`, `H.IsHermitian`
with `λ_min(H) = -h` (`h > 0`), and `0 < η < λ_min(M̄) / h`, then `(M̄ + η • H).PosDef`. -/
theorem posDef_add_smul_of_lt_minEigenvalue_div {D : ℕ} (hD : 1 ≤ D)
    {MBar H : Matrix (Fin D) (Fin D) ℝ} (hMBar : MBar.PosDef) (hH : H.IsHermitian)
    {h η : ℝ} (hh : 0 < h)
    (hH_min :
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ H hH = -h)
    (hη_pos : 0 < η)
    (hη_lt : η <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        MBar hMBar.isHermitian / h) :
    (MBar + η • H).PosDef := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hηH_herm : (η • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hH.eq]
  have hsum_herm : (MBar + η • H).IsHermitian := hMBar.isHermitian.add hηH_herm
  rw [@Matrix.IsHermitian.posDef_iff_minEigenvalue_pos ℝ (Fin D) _ _ _ hne _ hsum_herm]
  obtain ⟨i₀, hi₀⟩ :=
    (@Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue ℝ (Fin D) _ _ _ hne
      (η • H) hηH_herm).1
  let v := hηH_herm.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hηH_herm.eigenvectorBasis.norm_eq_one i₀
  have hηH_eig :
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (η • H) hηH_herm =
        η * ⟪v, H.toEuclideanLin v⟫_ℝ := by
    have hmul : (η • H).toEuclideanLin v = hηH_herm.eigenvalues i₀ • v :=
      WithLp.ofLp_injective 2
        (by dsimp only [v]; rw [Matrix.toLpLin_apply]; exact hηH_herm.mulVec_eigenvectorBasis i₀)
    have hv_inner : ⟪v, (η • H).toEuclideanLin v⟫_ℝ = hηH_herm.eigenvalues i₀ := by
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hlin : (η • H).toEuclideanLin v = η • H.toEuclideanLin v :=
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])
    rw [← hi₀, ← hv_inner, hlin, inner_smul_right]
  have hray := @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ hne H hH v
  rw [RCLike.re_to_real, hv_norm, one_pow, mul_one, hH_min] at hray
  have hηH_ge : η * (-h) ≤
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (η • H) hηH_herm := by
    rw [hηH_eig]; exact mul_le_mul_of_nonneg_left hray hη_pos.le
  have hlt_mul : η * h <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne MBar hMBar.isHermitian :=
    (lt_div_iff₀ hh).mp hη_lt
  have hweyl := @Matrix.IsHermitian.le_minEigenvalue_add ℝ (Fin D) _ _ _ hne MBar (η • H)
    hMBar.isHermitian hηH_herm
  have hcongr := @Matrix.IsHermitian.minEigenvalue_congr ℝ (Fin D) _ _ _ hne
    (MBar + η • H) (MBar + η • H) rfl (hMBar.isHermitian.add hηH_herm) hsum_herm
  linarith

/-! ### 4. Stochastic Metric Denominator, Orthogonality, and Eq. (11) Sign -/

/-- **Erratum 4 (a) (sample-expectation product sign)**: for `L(x) = x₀³` in `D = 1` at `θ_t = 0`,
`η = 1`, and a two-outcome distribution on `Fin 5` (`g = -2` with probability `1 / 5` and `g = 1`
with probability `4 / 5`), the continuous discrete gradient `gradBar x y = (x₀² + x₀ y₀ + y₀²) e₀`
satisfies `IsDiscreteGradient L gradBar` and strict average loss decrease
`E[L(θ_t + η g) - L(θ_t)] = -4 / 5 < 0`, yet `⟪E[g], E[ȳ]⟫ = (2 / 5)(-8 / 5) = -16 / 25 < 0`,
so the 1D metric `M̄ = (E[g]ᵀ E[ȳ])⁻¹ E[ȳ] E[ȳ]ᵀ` (line 349) is negative definite rather than
positive definite. -/
theorem erratum_stochastic_expectation_inner_nonpos :
    let μ : MeasureTheory.Measure (Fin 5) := (5 : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 3
    let gradBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) :=
      fun x y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)
    let θ_t : EuclideanSpace ℝ (Fin 1) := 0
    let g : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ EuclideanSpace.single 0 (if ω = 0 then (-2 : ℝ) else 1)
    let yBar : Fin 5 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ -gradBar θ_t (θ_t + (1 : ℝ) • g ω)
    let expG : EuclideanSpace ℝ (Fin 1) := ∫ ω, g ω ∂μ
    let expYBar : EuclideanSpace ℝ (Fin 1) := ∫ ω, yBar ω ∂μ
    let MBar : Matrix (Fin 1) (Fin 1) ℝ := (⟪expG, expYBar⟫_ℝ)⁻¹ • rankOneMatrix expYBar expYBar
    @MeasureTheory.IsProbabilityMeasure (Fin 5) ⊤ μ ∧
      IsDiscreteGradient L gradBar ∧
      ∫ ω, (L (θ_t + (1 : ℝ) • g ω) - L θ_t) ∂μ = -4 / 5 ∧
      ⟪expG, expYBar⟫_ℝ = -16 / 25 ∧
      ¬ MBar.PosDef := by
  dsimp only
  let μ : MeasureTheory.Measure (Fin 5) := (5 : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 3
  let gradBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) :=
    fun x y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)
  let θ_t : EuclideanSpace ℝ (Fin 1) := 0
  let g : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ EuclideanSpace.single 0 (if ω = 0 then (-2 : ℝ) else 1)
  let yBar : Fin 5 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ -gradBar θ_t (θ_t + (1 : ℝ) • g ω)
  have hμ_univ : μ Set.univ = (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞) := by
    rw [← Finset.coe_univ]; simp [μ]
  have hμ : @MeasureTheory.IsProbabilityMeasure (Fin 5) ⊤ μ :=
    ⟨hμ_univ.trans (ENNReal.inv_mul_cancel (by norm_num) (by norm_num))⟩
  have hdisc : IsDiscreteGradient L gradBar := by
    refine ⟨?_, ?_, ?_⟩
    · have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
      have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ ((hp0.pow 2).add (hp0.mul hp1)).add (hp1.pow 2))
    · intro x p
      simp only [gradBar, L, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, PiLp.add_apply]
      ring
    · intro x
      let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
      have hf : HasFDerivAt L (((3 : ℕ) • x 0 ^ 2) • p₀) x :=
        (p₀.hasFDerivAt (x := x)).pow 3
      have hgrad : gradient L x =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * x 0 ^ 2) := by
        refine (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)).gradient
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_one, p₀, PiLp.proj_apply]
        ring
      rw [hgrad]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [gradBar]; ring
  have htoReal : ((5 : ℝ≥0∞)⁻¹).toReal = 1 / 5 := by
    rw [ENNReal.toReal_inv]; norm_num
  have hloss : ∫ ω, (L (θ_t + (1 : ℝ) • g ω) - L θ_t) ∂μ = -4 / 5 := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, htoReal, smul_eq_mul,
      Fin.sum_univ_five]
    simp [L, θ_t, g]
    norm_num
  have hexpG : ∫ ω, g ω ∂μ = EuclideanSpace.single 0 (2 / 5) := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, htoReal,
      Fin.sum_univ_five]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [g]; norm_num
  have hexpYBar : ∫ ω, yBar ω ∂μ = EuclideanSpace.single 0 (-8 / 5) := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, htoReal,
      Fin.sum_univ_five]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [yBar, gradBar, θ_t, g]; norm_num
  have hinner : ⟪∫ ω, g ω ∂μ, ∫ ω, yBar ω ∂μ⟫_ℝ = -16 / 25 := by
    rw [hexpG, hexpYBar]; simp [PiLp.inner_apply, RCLike.inner_apply]; norm_num
  set expG := ∫ ω, g ω ∂μ
  set expYBar := ∫ ω, yBar ω ∂μ
  set MBar := (⟪expG, expYBar⟫_ℝ)⁻¹ • rankOneMatrix expYBar expYBar
  have hexpG_ne : expG ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    rw [hexpG] at h00; simp at h00
  have hquad : ⟪expG, MBar.toEuclideanLin expG⟫_ℝ ≤ 0 := by
    have hinner_ne : ⟪expG, expYBar⟫_ℝ ≠ 0 := by rw [hinner]; norm_num
    have hlin : MBar.toEuclideanLin expG = expYBar := by
      dsimp only [MBar]
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneMatrix,
        real_inner_comm expG expYBar, smul_smul, inv_mul_cancel₀ hinner_ne, one_smul]
    rw [hlin, hinner]; norm_num
  exact ⟨hμ, hdisc, hloss, hinner, not_posDef_of_inner_nonpos hexpG_ne hquad⟩

/-- **Erratum 4 (b) (sign counterexample)**: in `D = 1`, for `L(x) = (1 / 2) x₀²` at `θ_t = 1`
with descent step `g = -1` and `η = 1 / 2`, the metric `M` from Eq. (10) is positive definite and
satisfies `g = -M⁻¹ ∇L(θ_t)`, refuting Eq. (11) `g = M⁻¹ ∇L(θ_t)` (which omits the minus sign). -/
theorem erratum_stochastic_sign_counterexample :
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
    let θ_t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    let η : ℝ := 1 / 2
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1 / 2
    let yBar : EuclideanSpace ℝ (Fin 1) := -gradient L θ_t - η • H.toEuclideanLin g
    let MBar := gammaMetric yBar g 1
    let M := MBar + (η / ⟪H.toEuclideanLin g, g⟫_ℝ) •
      rankOneMatrix (H.toEuclideanLin g) (H.toEuclideanLin g)
    L (θ_t + η • g) < L θ_t ∧
      L (θ_t + η • g) = L θ_t + η * ⟪gradient L θ_t, g⟫_ℝ + η ^ 2 * ⟪g, H.toEuclideanLin g⟫_ℝ ∧
      0 < ⟪yBar, g⟫_ℝ ∧ MBar.PosDef ∧ M.PosDef ∧
      g = -(M⁻¹.toEuclideanLin (gradient L θ_t)) ∧
      M⁻¹.toEuclideanLin (gradient L θ_t) ≠ g := by
  dsimp only
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
  let θ_t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  let η : ℝ := 1 / 2
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1 / 2
  have hgrad : gradient L θ_t = EuclideanSpace.single 0 1 := by
    have hid : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 0) = L :=
      funext fun x ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [L]
    exact (by rw [← hid]; simpa [θ_t] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 θ_t :
      HasGradientAt L (EuclideanSpace.single 0 1) θ_t).gradient
  have hHg : H.toEuclideanLin g = EuclideanSpace.single 0 (-1 / 2) := by
    have hH : H = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simpa [H] using natCast_div_natCast_fin_one 1 2 (by norm_num)
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [hH, g]; norm_num
  have hHgg : ⟪H.toEuclideanLin g, g⟫_ℝ = 1 / 2 := by
    rw [hHg]; simp [g, PiLp.inner_apply, RCLike.inner_apply]; norm_num
  let yBar : EuclideanSpace ℝ (Fin 1) := -gradient L θ_t - η • H.toEuclideanLin g
  have hyBar_eq : yBar = EuclideanSpace.single 0 (-3 / 4) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [yBar, hgrad, hHg, η]; norm_num
  have hyBar_g : 0 < ⟪yBar, g⟫_ℝ := by
    rw [hyBar_eq]; simp [g, PiLp.inner_apply, RCLike.inner_apply]; norm_num
  let MBar := gammaMetric yBar g 1
  let M := MBar + (η / ⟪H.toEuclideanLin g, g⟫_ℝ) •
    rankOneMatrix (H.toEuclideanLin g) (H.toEuclideanLin g)
  have h34 : (3 / 4 : Matrix (Fin 1) (Fin 1) ℝ) = (3 / 4 : ℝ) • 1 := by
    simpa using natCast_div_natCast_fin_one 3 4 (by norm_num)
  have hMBar_eq : MBar = (3 / 4 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hy_norm : ‖yBar‖ ^ 2 = 9 / 16 := by
      rw [hyBar_eq, EuclideanSpace.norm_sq_eq]; simp; norm_num
    have hg_norm : ‖g‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [g]
    have hyg_val : ⟪yBar, g⟫_ℝ = 3 / 4 := by
      rw [hyBar_eq]; simp [g, PiLp.inner_apply, RCLike.inner_apply]; norm_num
    dsimp only [MBar]; rw [h34, gammaMetric_eq, hyg_val, hy_norm, hg_norm]
    ext i j; fin_cases i; fin_cases j; simp [hyBar_eq, g, rankOneMatrix_apply]; norm_num
  have hM_eq : M = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [M]; rw [hMBar_eq, h34, hHgg, hHg]
    ext i j; fin_cases i; fin_cases j; simp [η, rankOneMatrix_apply]; norm_num
  have hL_dec : L (θ_t + η • g) < L θ_t := by simp [L, θ_t, g, η]; norm_num
  have hL_taylor : L (θ_t + η • g) =
      L θ_t + η * ⟪gradient L θ_t, g⟫_ℝ + η ^ 2 * ⟪g, H.toEuclideanLin g⟫_ℝ := by
    rw [hgrad, hHg]; simp [L, θ_t, g, η, PiLp.inner_apply, RCLike.inner_apply]; norm_num
  have hM_pos : M.PosDef := by rw [hM_eq]; exact Matrix.PosDef.one
  have hinv_grad : M⁻¹.toEuclideanLin (gradient L θ_t) = EuclideanSpace.single 0 1 := by
    rw [hM_eq, inv_one, hgrad]; exact WithLp.ofLp_injective 2 (by simp)
  refine ⟨hL_dec, hL_taylor, hyBar_g, posDef_gammaMetric hyBar_g zero_lt_one, hM_pos, ?_, ?_⟩
  · rw [hinv_grad]; apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp
  · rw [hinv_grad]; intro h0; have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp at h00; norm_num at h00

/-- **Erratum 4 (b) (repaired natural gradient identity)**: whenever `M̄ g = -∇L - η (H g)`,
`⟪H g, g⟫ ≠ 0`, and `M = M̄ + (η / ⟪H g, g⟫) (H g)(H g)ᵀ` is positive definite, `g = -M⁻¹ ∇L`
holds with the minus sign. -/
theorem stochastic_naturalGradient_repaired {D : ℕ}
    {MBar : Matrix (Fin D) (Fin D) ℝ} {gradL g Hg : EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hMBar_g : MBar.toEuclideanLin g = -gradL - η • Hg)
    (hHg : ⟪Hg, g⟫_ℝ ≠ 0)
    (hM : (MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg).PosDef) :
    g = -((MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg)⁻¹.toEuclideanLin gradL) := by
  set M := MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg
  have hMg : M.toEuclideanLin g = -gradL := by
    dsimp only [M]; rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hMBar_g,
      toEuclideanLin_rankOneMatrix, smul_smul, div_mul_cancel₀ _ hHg]; abel
  have hinv : M⁻¹.toEuclideanLin (M.toEuclideanLin g) = g := by
    apply WithLp.ofLp_injective 2; change M⁻¹ *ᵥ (M *ᵥ g.ofLp) = g.ofLp
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]
  rw [hMg, map_neg] at hinv; exact hinv.symm

/-- **Erratum 4 (c) (orthogonality insufficiency)**: in `D = 2`, for `L(x) = -x₀ + x₀ x₁` at
`θ_t = 0`, `g = (1, 0)ᵀ`, `η = 1`, and `H = [[0, 1/2], [1/2, 0]]`, we have `L(θ_t + g) < L(θ_t)`,
`⟪H g, g⟫ = 0`, and `M̄ = gammaMetric (-∇L(0) - H g) g 1` is positive definite, yet `M̄ g ≠ -∇L(0)`
and `g ≠ -M̄⁻¹ ∇L(0)` (refuting the claim on line 355 that `M̄` already works whenever
`⟪H g, g⟫ = 0`). -/
theorem erratum_stochastic_orth_insufficient :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 + x 0 * x 1
    let θ_t : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
    let Hg := H.toEuclideanLin g
    let yBar := -gradient L θ_t - (1 : ℝ) • Hg
    let MBar := gammaMetric yBar g 1
    L (θ_t + (1 : ℝ) • g) < L θ_t ∧
      L (θ_t + (1 : ℝ) • g) - L θ_t = ⟪gradient L θ_t, g⟫_ℝ + ⟪g, Hg⟫_ℝ ∧
      ⟪Hg, g⟫_ℝ = 0 ∧ 0 < ⟪yBar, g⟫_ℝ ∧ MBar.PosDef ∧
      MBar.toEuclideanLin g = yBar ∧
      MBar.toEuclideanLin g ≠ -gradient L θ_t ∧
      g ≠ -(MBar⁻¹.toEuclideanLin (gradient L θ_t)) := by
  dsimp only
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 + x 0 * x 1
  let θ_t : EuclideanSpace ℝ (Fin 2) := 0
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
  have hgrad : gradient L θ_t = WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ) := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hf : HasFDerivAt L (-p₀ + (θ_t 0 • p₁ + θ_t 1 • p₀)) θ_t :=
      (p₀.hasFDerivAt (x := θ_t)).neg.add
        ((p₀.hasFDerivAt (x := θ_t)).mul (p₁.hasFDerivAt (x := θ_t)))
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)).gradient
    ext v; simp [θ_t, p₀, p₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_two]
  have hHg : H.toEuclideanLin g = WithLp.toLp 2 (![0, 1 / 2] : Fin 2 → ℝ) :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [H, g, Matrix.toLpLin_apply])
  have hHgg : ⟪H.toEuclideanLin g, g⟫_ℝ = 0 := by
    rw [hHg]; simp [g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  let yBar := -gradient L θ_t - (1 : ℝ) • H.toEuclideanLin g
  have hyBar_eq : yBar = WithLp.toLp 2 (![1, -1 / 2] : Fin 2 → ℝ) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [yBar, hgrad, hHg]
    · simp [yBar, hgrad, hHg]; norm_num
  have hyBar_g : 0 < ⟪yBar, g⟫_ℝ := by
    rw [hyBar_eq]; simp [g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  let MBar := gammaMetric yBar g 1
  have hMBar_pos : MBar.PosDef := posDef_gammaMetric hyBar_g zero_lt_one
  have hMBar_g : MBar.toEuclideanLin g = yBar := toEuclideanLin_gammaMetric_self hyBar_g 1
  have hMBar_ne : MBar.toEuclideanLin g ≠ -gradient L θ_t := by
    rw [hMBar_g, hyBar_eq, hgrad]; intro h0
    have h01 := congrFun (congrArg WithLp.ofLp h0) 1; simp at h01
  have hg_ne_ng : g ≠ -(MBar⁻¹.toEuclideanLin (gradient L θ_t)) := by
    intro h0; apply hMBar_ne; have h1 := congrArg MBar.toEuclideanLin h0
    have hself : MBar.toEuclideanLin (MBar⁻¹.toEuclideanLin (gradient L θ_t)) = gradient L θ_t :=
      WithLp.ofLp_injective 2 (by
        change MBar *ᵥ (MBar⁻¹ *ᵥ (gradient L θ_t).ofLp) = (gradient L θ_t).ofLp
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv MBar ((Matrix.isUnit_iff_isUnit_det MBar).mp hMBar_pos.isUnit),
          Matrix.one_mulVec])
    rwa [map_neg, hself] at h1
  exact ⟨by simp,
    by rw [hgrad, real_inner_comm (H.toEuclideanLin g) g, hHgg]
       simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two],
    hHgg, hyBar_g, hMBar_pos, hMBar_g, hMBar_ne, hg_ne_ng⟩

/-! ### 5. Small-`η` Positive Definiteness of the Stochastic Metric -/

private noncomputable def cubicErratumLoss (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x 0 + 2 * x 0 * x 1 - (1 / 3 : ℝ) * x 0 ^ 3

private lemma hasGradientAt_cubicErratumLoss (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt cubicErratumLoss
      (WithLp.toLp 2 (![-1 + 2 * x 1 - x 0 ^ 2, 2 * x 0] : Fin 2 → ℝ)) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 * y 1)
      ((2 : ℝ) • (x 0 • p₁ + x 1 • p₀)) x := by
    convert ((p₀.hasFDerivAt (x := x)).mul (p₁.hasFDerivAt (x := x))).const_mul (2 : ℝ) using 1
    · funext y; dsimp [p₀, p₁]; ring
    · dsimp [p₀, p₁]
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * y 0 ^ 3)
      ((1 / 3 : ℝ) • (((3 : ℕ) • x 0 ^ 2) • p₀)) x :=
    ((p₀.hasFDerivAt (x := x)).pow 3).const_mul (1 / 3 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((p₀.hasFDerivAt (x := x)).neg.add hmul).sub hpow).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, p₀, p₁, PiLp.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma gradient_cubicErratumLoss_eq :
    gradient cubicErratumLoss =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (![-1 + 2 * x 1 - x 0 ^ 2, 2 * x 0] : Fin 2 → ℝ) :=
  funext fun x ↦ (hasGradientAt_cubicErratumLoss x).gradient

/-- Exact second-derivative verification for the cubic counterexample:
`(1 / 2) ∇²L((1 / 3) η g) = !![-(1 / 3) η, 1; 1, 0]`. -/
theorem half_fderiv_gradient_cubic_eq (η : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 + 2 * x 0 * x 1 - (1 / 3 : ℝ) * x 0 ^ 3
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let H_η : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 3 : ℝ) * η, 1; 1, 0]
    (1 / 2 : ℝ) • fderiv ℝ (gradient L) ((1 / 3 : ℝ) • (η • g)) v = H_η.toEuclideanLin v := by
  dsimp only
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • (η • g)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let d₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 : ℝ) • p₁ - ((2 : ℕ) • x₀ 0 ^ 1) • p₀
  let d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 : ℝ) • p₀
  let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦ if i = 0 then d₀ else d₁
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (![-1 + 2 * x 1 - x 0 ^ 2, 2 * x 0] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi φ') x₀ := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · dsimp only [φ', d₀]
      convert ((hasFDerivAt_const (-1 : ℝ) x₀).add
        ((p₁.hasFDerivAt (x := x₀)).const_mul 2)).sub ((p₀.hasFDerivAt (x := x₀)).pow 2) using 1
      · ext x; simp [p₀, p₁]
      · rw [zero_add]; simp [p₀]
    · dsimp only [φ', d₁]; exact (p₀.hasFDerivAt (x := x₀)).const_mul 2
  let e_lp : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap
  have hgrad_fderiv :
      HasFDerivAt (gradient cubicErratumLoss) (e_lp.comp (ContinuousLinearMap.pi φ')) x₀ := by
    rw [show gradient cubicErratumLoss = e_lp ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦
        (![-1 + 2 * x 1 - x 0 ^ 2, 2 * x 0] : Fin 2 → ℝ) by rw [gradient_cubicErratumLoss_eq]; rfl]
    exact e_lp.hasFDerivAt.comp x₀ hpi
  change (1 / 2 : ℝ) • fderiv ℝ (gradient cubicErratumLoss) x₀ v = _
  rw [hgrad_fderiv.fderiv]
  have hx₀0 : x₀ 0 = (1 / 3 : ℝ) * η := by simp [x₀, g]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · simp [e_lp, φ', d₀, p₀, p₁, hx₀0, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring
  · simp [e_lp, φ', d₁, p₀, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- **Erratum 5 (non-vanishing rank-one correction)**: for the smooth cubic loss
`L(x) = -x₀ + 2 x₀ x₁ - (1 / 3) x₀³` at `θ_t = 0` with `g = (1, 0)ᵀ`, for **every**
`η ∈ (0, 1 / 2)`, effective learning `L(η g) < L(0)` holds, `H_η = (1 / 2) ∇²L((1 / 3) η g)`
gives the exact second-order Taylor expansion with `⟪H_η g, g⟫ = -(1 / 3) η ≠ 0` and
`0 < ⟪ȳ_η, g⟫`, yet the stochastic metric `M_η = M̄_η + (η / ⟪H_η g, g⟫) (H_η g)(H_η g)ᵀ` fails to
be positive definite for every `η ∈ (0, 1 / 2)` (refuting lines 362–363). -/
theorem erratum_stochastic_rankOne_not_posDef :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 + 2 * x 0 * x 1 - (1 / 3 : ℝ) * x 0 ^ 3
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let H_η : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 3 : ℝ) * η, 1; 1, 0]
      let Hg_η := H_η.toEuclideanLin g
      let yBar_η := -gradient L 0 - η • Hg_η
      let MBar_η := gammaMetric yBar_η g 1
      let M_η := MBar_η + (η / ⟪Hg_η, g⟫_ℝ) • rankOneMatrix Hg_η Hg_η
      L ((0 : EuclideanSpace ℝ (Fin 2)) + η • g) < L 0 ∧
        L ((0 : EuclideanSpace ℝ (Fin 2)) + η • g) =
          L 0 + η * ⟪gradient L 0, g⟫_ℝ + η ^ 2 * ⟪g, Hg_η⟫_ℝ ∧
        ⟪Hg_η, g⟫_ℝ = -(1 / 3 : ℝ) * η ∧ ⟪Hg_η, g⟫_ℝ ≠ 0 ∧
        0 < ⟪yBar_η, g⟫_ℝ ∧ MBar_η.PosDef ∧ ¬ M_η.PosDef := by
  dsimp only
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 + 2 * x 0 * x 1 - (1 / 3 : ℝ) * x 0 ^ 3
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  have hgrad0 : gradient L 0 = WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ) := by
    change gradient cubicErratumLoss 0 = _; rw [gradient_cubicErratumLoss_eq]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp)
  intro η ⟨hη_pos, hη_lt⟩
  let H_η : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 3 : ℝ) * η, 1; 1, 0]
  let Hg_η := H_η.toEuclideanLin g
  have hHg_eq : Hg_η = WithLp.toLp 2 (![-(1 / 3 : ℝ) * η, 1] : Fin 2 → ℝ) :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [Hg_η, H_η, g, Matrix.toLpLin_apply])
  have hHgg : ⟪Hg_η, g⟫_ℝ = -(1 / 3 : ℝ) * η := by
    rw [hHg_eq]; simp [g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  let yBar_η := -gradient L 0 - η • Hg_η
  have hyBar_eq : yBar_η = WithLp.toLp 2 (![1 + (1 / 3 : ℝ) * η ^ 2, -η] : Fin 2 → ℝ) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [yBar_η, hgrad0, hHg_eq]; ring
    · simp [yBar_η, hgrad0, hHg_eq]
  have hyBar_g_val : ⟪yBar_η, g⟫_ℝ = 1 + (1 / 3 : ℝ) * η ^ 2 := by
    rw [hyBar_eq]; simp [g, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have hyBar_g : 0 < ⟪yBar_η, g⟫_ℝ := by rw [hyBar_g_val]; have := sq_nonneg η; linarith
  let MBar_η := gammaMetric yBar_η g 1
  let M_η := MBar_η + (η / ⟪Hg_η, g⟫_ℝ) • rankOneMatrix Hg_η Hg_η
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hquad_MBar : ⟪e₁, MBar_η.toEuclideanLin e₁⟫_ℝ < 2 := by
    have he₁_y : ⟪e₁, yBar_η⟫_ℝ = -η := by simp [e₁, hyBar_eq, PiLp.inner_apply]
    have he₁_g : ⟪e₁, g⟫_ℝ = 0 := by simp [e₁, g, PiLp.inner_apply]
    have hg_norm : ‖g‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [g, Fin.sum_univ_two]
    have hy_norm : ‖yBar_η‖ ^ 2 = (1 + (1 / 3 : ℝ) * η ^ 2) ^ 2 + (-η) ^ 2 := by
      rw [hyBar_eq, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
    have hMBar_e₁ : ⟪e₁, MBar_η.toEuclideanLin e₁⟫_ℝ =
        (1 + (8 / 3 : ℝ) * η ^ 2 + (1 / 9 : ℝ) * η ^ 4) / (1 + (1 / 3 : ℝ) * η ^ 2) := by
      dsimp only [MBar_η]
      rw [gammaMetric_eq, map_add, map_smul, map_smul, map_sub, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e₁ = e₁ from
          WithLp.ofLp_injective 2 (by simp),
        toEuclideanLin_rankOneMatrix, toEuclideanLin_rankOneMatrix,
        inner_add_right, inner_smul_right, inner_smul_right,
        show ⟪yBar_η, e₁⟫_ℝ = -η by rw [real_inner_comm, he₁_y], he₁_y,
        inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        show ⟪g, e₁⟫_ℝ = 0 by rw [real_inner_comm, he₁_g], he₁_g,
        hyBar_g_val, hy_norm, hg_norm, show ⟪e₁, e₁⟫_ℝ = 1 by simp [e₁]]
      have hd_ne : 1 + (1 / 3 : ℝ) * η ^ 2 ≠ 0 := by linarith
      field_simp; ring
    rw [hMBar_e₁, div_lt_iff₀ (by linarith)]
    have hη2 : η ^ 2 < 1 / 4 := by nlinarith
    have hη4 : η ^ 4 < 1 / 16 := by nlinarith
    linarith
  have hquad_rankOne :
      ⟪e₁, ((η / ⟪Hg_η, g⟫_ℝ) • rankOneMatrix Hg_η Hg_η).toEuclideanLin e₁⟫_ℝ = -3 := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_toEuclideanLin_rankOneMatrix,
      show η / ⟪Hg_η, g⟫_ℝ = -3 by rw [hHgg]; have hη0 : η ≠ 0 := hη_pos.ne'; field_simp,
      show ⟪e₁, Hg_η⟫_ℝ = 1 by simp [e₁, hHg_eq, PiLp.inner_apply],
      show ⟪Hg_η, e₁⟫_ℝ = 1 by rw [real_inner_comm]; simp [e₁, hHg_eq, PiLp.inner_apply]]
    norm_num
  have hnot_pos : ¬ M_η.PosDef := not_posDef_of_inner_nonpos (v := e₁)
    (fun h0 ↦ by
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, u⟫_ℝ) h0; simp [e₁] at h1)
    (by dsimp only [M_η]
        rw [map_add, LinearMap.add_apply, inner_add_right, hquad_rankOne]; linarith)
  exact ⟨by simp; have hpow3 : 0 < η ^ 3 := pow_pos hη_pos 3; linarith,
    by rw [hgrad0, real_inner_comm Hg_η g, hHgg]
       simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]; ring,
    hHgg, by rw [hHgg]; linarith, hyBar_g, posDef_gammaMetric hyBar_g zero_lt_one, hnot_pos⟩

/-- **Erratum 5 (repaired positive-curvature condition)**: when `0 < ⟪H g, g⟫` and `η > 0`,
the rank-one correction `(η / ⟪H g, g⟫) (H g)(H g)ᵀ` is positive semidefinite, so
`M = M̄ + (η / ⟪H g, g⟫) (H g)(H g)ᵀ` is unconditionally positive definite for every `η > 0`. -/
theorem posDef_stochasticMetric_of_inner_pos {D : ℕ}
    {MBar : Matrix (Fin D) (Fin D) ℝ} {Hg g : EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hMBar : MBar.PosDef) (hη : 0 < η) (hHg : 0 < ⟪Hg, g⟫_ℝ) :
    (MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg).PosDef :=
  hMBar.add_posSemidef ((posSemidef_rankOneMatrix_self Hg).smul (div_nonneg hη.le hHg.le))

/-- **Erratum 5 (repaired general step-size condition)**: whenever `M̄.PosDef`, `⟪H g, g⟫ ≠ 0`,
and `η ‖H g‖² < |⟪H g, g⟫| λ_min(M̄)`, the stochastic metric
`M = M̄ + (η / ⟪H g, g⟫) (H g)(H g)ᵀ` is positive definite. -/
theorem posDef_stochasticMetric_of_norm_sq_lt {D : ℕ} (hD : 1 ≤ D)
    {MBar : Matrix (Fin D) (Fin D) ℝ} {Hg g : EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hMBar : MBar.PosDef) (hη : 0 < η) (hHg : ⟪Hg, g⟫_ℝ ≠ 0)
    (hbound : η * ‖Hg‖ ^ 2 < |⟪Hg, g⟫_ℝ| *
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        MBar hMBar.isHermitian) :
    (MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg).PosDef := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  set M := MBar + (η / ⟪Hg, g⟫_ℝ) • rankOneMatrix Hg Hg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hMBar.isHermitian).eq, (isSymm_rankOneMatrix_self Hg).eq]),
    fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
  rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct_err M v]
  have hray := @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ hne
    MBar hMBar.isHermitian v
  rw [RCLike.re_to_real] at hray
  have hcs : ⟪v, Hg⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖Hg‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v Hg) 2
  have habs_pos : 0 < |⟪Hg, g⟫_ℝ| := abs_pos.mpr hHg
  have hcoeff_ge : -(η / |⟪Hg, g⟫_ℝ|) ≤ η / ⟪Hg, g⟫_ℝ := by
    rw [← neg_div]
    rcases lt_trichotomy ⟪Hg, g⟫_ℝ 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg, neg_div_neg_eq]
    · exact absurd hzero hHg
    · rw [abs_of_pos hpos]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hr1 : -(η / |⟪Hg, g⟫_ℝ|) * (‖v‖ ^ 2 * ‖Hg‖ ^ 2) ≤ (η / ⟪Hg, g⟫_ℝ) * ⟪v, Hg⟫_ℝ ^ 2 :=
    (mul_le_mul_of_nonpos_left hcs (neg_nonpos.mpr (div_nonneg hη.le habs_pos.le))).trans
      (mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _))
  rw [show ⟪v, M.toEuclideanLin v⟫_ℝ =
      ⟪v, MBar.toEuclideanLin v⟫_ℝ + (η / ⟪Hg, g⟫_ℝ) * ⟪v, Hg⟫_ℝ ^ 2 by
    dsimp only [M]; rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, inner_toEuclideanLin_rankOneMatrix,
      real_inner_comm Hg v, sq]]
  have hgap : 0 < @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne MBar hMBar.isHermitian -
      η / |⟪Hg, g⟫_ℝ| * ‖Hg‖ ^ 2 := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ habs_pos]; linarith
  have hprod_pos := mul_pos hgap (sq_pos_of_pos (norm_pos_iff.mpr
    (fun h0 ↦ hx (congrArg WithLp.ofLp h0) : v ≠ 0)))
  linarith

/-- Non-vacuous two-outcome (`Bool`) stochastic witness for
`exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos`: for `L(x) = (1 / 2) x₀²` at `θ_t = 1`
under the uniform distribution on `Bool` with `g(true) = -2`, `g(false) = -1`
(`g(true) ≠ g(false)`), and `H(ω) = (1 / 2) I₁`, there exists `η₀ > 0` such that for all
`η ∈ (0, η₀)`, `MBar(η)` and `M(η)` are positive definite and `E[g] = -M(η)⁻¹ ∇L(θ_t)`. -/
theorem stochastic_witness_bool :
    let μ : MeasureTheory.Measure Bool := (2 : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
    let θ_t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ EuclideanSpace.single 0 (if b then (-2 : ℝ) else (-1 : ℝ))
    let H : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
    let expG : EuclideanSpace ℝ (Fin 1) := ∫ ω, g ω ∂μ
    let expHg : EuclideanSpace ℝ (Fin 1) := ∫ ω, (H ω).toEuclideanLin (g ω) ∂μ
    let yBar : ℝ → EuclideanSpace ℝ (Fin 1) := fun η ↦ -gradient L θ_t - η • expHg
    let MBar : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun η ↦ gammaMetric (yBar η) expG 1
    g true ≠ g false ∧
      ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        0 < ⟪yBar η, expG⟫_ℝ ∧
          (MBar η).PosDef ∧
          (stochasticMetric (MBar η) expHg expG η).PosDef ∧
          expG = -((stochasticMetric (MBar η) expHg expG η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  dsimp only
  let μ : MeasureTheory.Measure Bool := (2 : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
  let θ_t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ EuclideanSpace.single 0 (if b then (-2 : ℝ) else (-1 : ℝ))
  let H : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
  have hcnt : MeasureTheory.Measure.count ({false, true} : Set Bool) = 2 := by
    rw [show ({false, true} : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
      MeasureTheory.measure_union (Set.disjoint_singleton.mpr (by decide))
        (measurableSet_singleton true),
      MeasureTheory.Measure.count_singleton, MeasureTheory.Measure.count_singleton]
    norm_num
  have hμ_univ : μ Set.univ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) := by
    simp [μ, hcnt]
  have hμ : @MeasureTheory.IsProbabilityMeasure Bool ⊤ μ :=
    ⟨hμ_univ.trans (ENNReal.inv_mul_cancel (by norm_num) (by norm_num))⟩
  have hg_ne : g true ≠ g false := fun h0 ↦ by
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0; simp [g] at h00
  have hgrad : gradient L θ_t = EuclideanSpace.single 0 1 := by
    have hid : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 0) = L :=
      funext fun x ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [L]
    exact (by rw [← hid]; simpa [θ_t] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 θ_t :
      HasGradientAt L (EuclideanSpace.single 0 1) θ_t).gradient
  have htoReal : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv]; norm_num
  have hexpG : ∫ ω, g ω ∂μ = EuclideanSpace.single 0 (-3 / 2) := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, htoReal,
      Fintype.sum_bool]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [g]; norm_num
  have hHg_val : ∀ b : Bool, (H b).toEuclideanLin (g b) =
      EuclideanSpace.single 0 ((1 / 2 : ℝ) * (if b then (-2 : ℝ) else (-1 : ℝ))) := fun b ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [H, g]
  have hexpHg : ∫ ω, (H ω).toEuclideanLin (g ω) ∂μ = EuclideanSpace.single 0 (-3 / 4) := by
    simp_rw [hHg_val]
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, htoReal,
      Fintype.sum_bool]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp; norm_num
  have hyg : 0 < ⟪-gradient L θ_t, ∫ ω, g ω ∂μ⟫_ℝ := by
    rw [hgrad, hexpG]; simp [PiLp.inner_apply, RCLike.inner_apply]; norm_num
  have hC : ∀ᵐ ω ∂μ, ‖(H ω).toEuclideanLin (g ω)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun b ↦ by
      rw [← sq_le_one_iff₀ (norm_nonneg _), hHg_val b, EuclideanSpace.norm_sq_eq]
      cases b
      · simp; norm_num
      · simp
  have hHg_pos : 0 < ⟪∫ ω, (H ω).toEuclideanLin (g ω) ∂μ, ∫ ω, g ω ∂μ⟫_ℝ := by
    rw [hexpHg, hexpG]; simp [PiLp.inner_apply, RCLike.inner_apply]; norm_num
  exact ⟨hg_ne,
    @exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos 1 Bool ⟨⊤⟩ μ hμ L θ_t g H
      hyg 1 1 zero_lt_one hC hHg_pos⟩

end SourceErrata

end Papers.arxiv_2409_16422
