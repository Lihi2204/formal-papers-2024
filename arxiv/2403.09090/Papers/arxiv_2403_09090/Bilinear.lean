module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090, https://arxiv.org/abs/2403.09090.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09090.BilinearBlock

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Convergence of DGDA for Bilinear Min-Max Optimization

Formalization of Section 4.1 (`subsec: Bilinear Convergence Analysis`) and Appendix B
(`Appendix: Proof of Bilinear Theorem`) of Zheng, Loizou, You, and Mallada (`arXiv:2403.09090`),
building on `Matrix.minSingularValue`, `LinearMap.singularValues`, and the `2 × 2` block spectral
estimates in `BilinearBlock`.

## Main declarations

- **Linear system & projected saddle point**: `dgdaIter_bilin_sub_saddle`, `bilinLimSaddleX`,
  `isSaddlePoint_bilinLimSaddleX`, `bilinLimSaddleX_unique`, `bilinLimSaddleX_eq_zero_of_square`,
  `isSaddlePoint_bilinObj_square_iff`.
- **Theorem 1 (repaired)**:
  - `dgdaIter_bilin_poly_rate`: universal bound with polynomial factor `(k + 1) ^ 2` for any
    `0 < ρ < 1`, `0 < η ≤ 2 * ρ / ‖A‖`, and rectangular `IsFullRankBilinear A` (`m ≤ n`),
    converging to the canonical projected saddle point `((x_0 + xhat_0)/2)_perp, 0)`.
  - `dgdaIter_bilin_strict_rate`: pure geometric bound `V_k ≤ β * r^k * V_0` whenever either
    `η < 2 * ρ / ‖A‖` or `A.minSingularValue < ‖A‖`.
  - `dgdaIter_bilin_optimal_rate`: pure geometric bound `V_k ≤ β * (1 - 1/(4*κ))^k * V_0` at
    `ρ = 1 / 2` and `η = 1 / ‖A‖` for all `κ ≥ 1`.
  - `dgdaIter_bilin_square_optimal_rate`: specialization for square nonsingular `A` (`m = n`) with
    unique saddle point `(0, 0)`.
- **Remarks 1 & 2 and intended-domain witnesses**: `dgdaBilin_remark1_eigenvalue_bound`,
  `gdaIter_bilin_divergence_exact`, `bilin_twoDim_witness`, `bilin_twoDim_dgda_witness`.

## Source correspondence

- `\label{eq:Linear system bilinear functions}` and
  `\label{eq: linear system bilinear DGDA updates}`:
  `dgdaIter_bilin_sub_saddle`.
- Theorem 1:
  `bilinLimSaddleX`, `isSaddlePoint_bilinLimSaddleX`, `bilinLimSaddleX_unique`,
  `dgdaIter_bilin_poly_rate`, `dgdaIter_bilin_strict_rate`, `dgdaIter_bilin_optimal_rate`,
  `dgdaIter_bilin_square_optimal_rate`.
- Remark 1 (`main.tex:842-844`) and Remark 2 (`main.tex:846-851`):
  `dgdaBilin_remark1_eigenvalue_bound`, `gdaIter_bilin_divergence_exact`.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2403_09090

section BilinearConvergence

variable {m n : ℕ}

/-- **DGDA linear system recurrence for bilinear problems** (`eq:Linear system bilinear functions`):
applying `dgdaIter (bilinGradX A) (bilinGradY A) η ρ` satisfies the linear recurrence around
any saddle point `(xStar, yStar)`. -/
theorem dgdaIter_bilin_sub_saddle (A : Matrix (Fin n) (Fin m) ℝ) (η ρ : ℝ)
    (x₀ xhat₀ xStar : EuclideanSpace ℝ (Fin n)) (y₀ yhat₀ yStar : EuclideanSpace ℝ (Fin m))
    (hsp : IsSaddlePoint (bilinObj A) xStar yStar) (k : ℕ) :
    let s := dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ k
    let s' := dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ (k + 1)
    s'.1 - xStar = (1 - ρ) • (s.1 - xStar) - η • A.toEuclideanLin (s.2.2.1 - yStar) +
      ρ • (s.2.1 - xStar) ∧
    s'.2.1 - xStar = ρ • (s.1 - xStar) + (1 - ρ) • (s.2.1 - xStar) ∧
    s'.2.2.1 - yStar = (1 - ρ) • (s.2.2.1 - yStar) + η • Aᵀ.toEuclideanLin (s.1 - xStar) +
      ρ • (s.2.2.2 - yStar) ∧
    s'.2.2.2 - yStar = ρ • (s.2.2.1 - yStar) + (1 - ρ) • (s.2.2.2 - yStar) := by
  rcases (isSaddlePoint_bilinObj_iff xStar yStar).1 hsp with ⟨hAy, hAx⟩
  dsimp only
  rcases h : dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ k with
    ⟨x, xhat, y, yhat⟩
  simp only [dgdaIter_succ, h, dgdaStep_apply, bilinGradX_apply, bilinGradY_apply,
    map_sub, hAy, hAx, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- Private SVD bundle `(σ, u, v)` for a full-column-rank matrix `A : Matrix (Fin n) (Fin m) ℝ`,
built directly from `TauCeti.Analysis.InnerProductSpace.SingularValues`
(`LinearMap.singularValues`, `LinearMap.rightSingularBasis`, `LinearMap.leftSingularVector`). -/
private noncomputable def bilinSingularSystem {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : IsFullRankBilinear A) :
    { σ : Fin m → ℝ //
      (∀ j, 0 < σ j) ∧
      (∀ j, A.minSingularValue ≤ σ j ∧ σ j ≤ ‖A‖) ∧
      (∃ u : Fin m → EuclideanSpace ℝ (Fin n),
        ∃ v : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
        (∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0) ∧
        (∀ j, A.toEuclideanLin (v j) = σ j • u j) ∧
        (∀ j, Aᵀ.toEuclideanLin (u j) = σ j • v j)) } :=
  Classical.indefiniteDescription _ (by
    let T := A.toEuclideanLin
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
      simp [finrank_euclideanSpace]
    let e : Fin m ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      finCongr hcard.symm
    let σ : Fin m → ℝ := fun j ↦ T.singularValues j.1
    let v : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
      T.rightSingularBasis.reindex e.symm
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ T.leftSingularVector (e j)
    have he_val : ∀ j : Fin m, (e j : ℕ) = j.1 := fun _ ↦ rfl
    have hσ_pos : ∀ j : Fin m, 0 < σ j := fun j ↦ by
      have hmin := bilin_minSingularValue_pos hA
      have hle : A.minSingularValue ≤ σ j := by
        simpa [σ, T] using A.minSingularValue_le_singularValues (by simp)
      exact hmin.trans_le hle
    have hbounds : ∀ j : Fin m, A.minSingularValue ≤ σ j ∧ σ j ≤ ‖A‖ := fun j ↦ by
      refine ⟨by simpa [σ, T] using A.minSingularValue_le_singularValues (by simp), ?_⟩
      rw [Matrix.l2_opNorm_eq_singularValues_zero]
      exact T.singularValues_antitone (Nat.zero_le j.1)
    have hu_orth : ∀ i j : Fin m, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
      dsimp only [u]
      rw [T.inner_leftSingularVector (e i) (e j)]
      by_cases hij : i = j
      · subst hij
        have hnz : T.singularValues (e i) ≠ 0 := (hσ_pos i).ne'
        simp [hnz]
      · have heq : (e i = e j) ↔ i = j := e.injective.eq_iff
        simp [heq, hij]
    have hv_eq : ∀ j : Fin m, v j = T.rightSingularBasis (e j) := fun j ↦ by
      simp [v]
    have hAv : ∀ j : Fin m, A.toEuclideanLin (v j) = σ j • u j := fun j ↦ by
      rw [hv_eq j]
      simpa [T, σ, u, he_val] using T.apply_rightSingularBasis (e j)
    have hAT_adj : Aᵀ.toEuclideanLin = LinearMap.adjoint T := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, T] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    have hATu : ∀ j : Fin m, Aᵀ.toEuclideanLin (u j) = σ j • v j := fun j ↦ by
      rw [hAT_adj, hv_eq j, T.adjoint_leftSingularVector (e j)]
      simp [σ, he_val]
    exact ⟨σ, hσ_pos, hbounds, ⟨u, v, hu_orth, hAv, hATu⟩⟩)

/-- Canonical orthogonal projection saddle point for bilinear DGDA with initial primal states
`(x₀, xhat₀)`: `((x₀ + xhat₀)/2)_perp` in `ker(Aᵀ)`. When `m = n`, `ker(Aᵀ) = {0}` so this
equals `0` identically. -/
noncomputable def bilinLimSaddleX {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A)
    (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let u := (bilinSingularSystem hA).2.2.2.choose
  let w : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x₀ + xhat₀)
  w - ∑ j : Fin m, ⟪u j, w⟫_ℝ • u j

private lemma bilin_ortho_decomp {u : Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    let xPar := ∑ j : Fin m, ⟪u j, x⟫_ℝ • u j
    let xPerp := x - xPar
    (∀ j, ⟪u j, xPerp⟫_ℝ = 0) ∧
    ‖x‖ ^ 2 = ∑ j : Fin m, ⟪u j, x⟫_ℝ ^ 2 + ‖xPerp‖ ^ 2 := by
  intro xPar xPerp
  have horth : ∀ j, ⟪u j, xPerp⟫_ℝ = 0 := fun j ↦ by
    dsimp only [xPerp, xPar]
    rw [inner_sub_right, inner_sum]
    have hsum : (∑ k : Fin m, ⟪u j, ⟪u k, x⟫_ℝ • u k⟫_ℝ) = ⟪u j, x⟫_ℝ := by
      simp_rw [real_inner_smul_right, hu]
      simp
    rw [hsum, sub_self]
  refine ⟨horth, ?_⟩
  have hinner_par_perp : ⟪xPar, xPerp⟫_ℝ = 0 := by
    dsimp only [xPar]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, horth j, mul_zero]
  have hsum_par : ‖xPar‖ ^ 2 = ∑ j : Fin m, ⟪u j, x⟫_ℝ ^ 2 := by
    dsimp only [xPar]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    simp_rw [real_inner_smul_right, hu]
    simp [sq]
  have hadd : x = xPar + xPerp := by dsimp only [xPerp]; abel
  have hnorm_add : ‖x‖ ^ 2 = ‖xPar‖ ^ 2 + 2 * ⟪xPar, xPerp⟫_ℝ + ‖xPerp‖ ^ 2 := by
    conv_lhs => rw [hadd, ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm xPerp xPar,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hnorm_add, hinner_par_perp, hsum_par]
  ring

/-- The canonical projected point `(bilinLimSaddleX hA x₀ xhat₀, 0)` is a saddle point of
`bilinObj A`. -/
theorem isSaddlePoint_bilinLimSaddleX {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : IsFullRankBilinear A) (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) :
    IsSaddlePoint (bilinObj A) (bilinLimSaddleX hA x₀ xhat₀) 0 := by
  rw [isSaddlePoint_bilinObj_iff]
  refine ⟨map_zero _, ?_⟩
  have hsys := (bilinSingularSystem hA).2
  set u := hsys.2.2.choose
  set v := hsys.2.2.choose_spec.choose
  have hspec := hsys.2.2.choose_spec.choose_spec
  have horth := (bilin_ortho_decomp hspec.1 ((1 / 2 : ℝ) • (x₀ + xhat₀))).1
  have hzero : ∀ j : Fin m, ⟪v j, Aᵀ.toEuclideanLin (bilinLimSaddleX hA x₀ xhat₀)⟫_ℝ = 0 := by
    intro j
    rw [real_inner_comm, ← inner_bilinGrad_adj, hspec.2.1 j, real_inner_smul_right]
    have hlim : ⟪u j, bilinLimSaddleX hA x₀ xhat₀⟫_ℝ = 0 := horth j
    rw [real_inner_comm, hlim, mul_zero]
  rw [← v.repr.map_eq_zero_iff]
  ext j
  rw [v.repr_apply_apply, hzero j]
  rfl

/-- Basis-independent characterization of `bilinLimSaddleX`: a vector `xStar` equals
`bilinLimSaddleX hA x₀ xhat₀` if and only if `Aᵀ xStar = 0` and `(1 / 2) • (x₀ + xhat₀) - xStar`
lies in `range(A)`. In particular, `bilinLimSaddleX` is independent of the choice of SVD basis. -/
theorem bilinLimSaddleX_unique {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A)
    (x₀ xhat₀ xStar : EuclideanSpace ℝ (Fin n)) :
    xStar = bilinLimSaddleX hA x₀ xhat₀ ↔
      Aᵀ.toEuclideanLin xStar = 0 ∧
        ∃ y : EuclideanSpace ℝ (Fin m),
          A.toEuclideanLin y = (1 / 2 : ℝ) • (x₀ + xhat₀) - xStar := by
  have hsys := (bilinSingularSystem hA).2
  set σ := (bilinSingularSystem hA).1
  set u := hsys.2.2.choose
  set v := hsys.2.2.choose_spec.choose
  have hspec := hsys.2.2.choose_spec.choose_spec
  set w : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x₀ + xhat₀)
  constructor
  · rintro rfl
    refine ⟨((isSaddlePoint_bilinObj_iff _ 0).1 (isSaddlePoint_bilinLimSaddleX hA x₀ xhat₀)).2,
      ∑ j : Fin m, ((σ j)⁻¹ * ⟪u j, w⟫_ℝ) • v j, ?_⟩
    rw [map_sum]
    have hdiff : w - bilinLimSaddleX hA x₀ xhat₀ = ∑ j : Fin m, ⟪u j, w⟫_ℝ • u j := by
      dsimp only [bilinLimSaddleX, w]; abel
    rw [hdiff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsc : ((σ j)⁻¹ * ⟪u j, w⟫_ℝ) * σ j = ⟪u j, w⟫_ℝ := by
      field_simp [(hsys.1 j).ne']
    rw [map_smul, hspec.2.1 j, smul_smul, hsc]
  · rintro ⟨hATx, y, hAy⟩
    have hlim_AT : Aᵀ.toEuclideanLin (bilinLimSaddleX hA x₀ xhat₀) = 0 :=
      ((isSaddlePoint_bilinObj_iff _ 0).1 (isSaddlePoint_bilinLimSaddleX hA x₀ xhat₀)).2
    set d : EuclideanSpace ℝ (Fin n) := xStar - bilinLimSaddleX hA x₀ xhat₀
    have hd_AT : Aᵀ.toEuclideanLin d = 0 := by
      dsimp only [d]; rw [map_sub, hATx, hlim_AT, sub_self]
    have hd_range : d = (∑ j : Fin m, ⟪u j, w⟫_ℝ • u j) - A.toEuclideanLin y := by
      dsimp only [d, bilinLimSaddleX, w]
      rw [hAy]; abel
    have hdu : ∀ j : Fin m, ⟪d, u j⟫_ℝ = 0 := fun j ↦ by
      have huj : u j = (σ j)⁻¹ • A.toEuclideanLin (v j) := by
        rw [hspec.2.1 j, smul_smul, inv_mul_cancel₀ (hsys.1 j).ne', one_smul]
      rw [huj, real_inner_smul_right, inner_bilinGrad_adj, hd_AT, inner_zero_left, mul_zero]
    have hinner : ⟪d, (∑ j : Fin m, ⟪u j, w⟫_ℝ • u j) - A.toEuclideanLin y⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_sum, inner_bilinGrad_adj, hd_AT, inner_zero_left, sub_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_right, hdu j, mul_zero]
    have hd_sq : ‖d‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hd_range]
      exact hinner
    have hd0 : d = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hd_sq)
    exact sub_eq_zero.1 hd0

/-- When `A : Matrix (Fin n) (Fin n) ℝ` is square and full-rank, `bilinLimSaddleX hA x₀ xhat₀ = 0`
identically. -/
theorem bilinLimSaddleX_eq_zero_of_square {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFullRankBilinear A) (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) :
    bilinLimSaddleX hA x₀ xhat₀ = 0 := by
  have hsp := (isSaddlePoint_bilinObj_iff (bilinLimSaddleX hA x₀ xhat₀) 0).1
    (isSaddlePoint_bilinLimSaddleX hA x₀ xhat₀)
  have hrankT : Aᵀ.rank = Fintype.card (Fin n) := by
    rw [Matrix.rank_transpose]; simpa using hA.full_rank
  have hinj : Function.Injective Aᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Aᵀ).1 hrankT
  apply WithLp.ofLp_injective 2
  apply hinj
  ext i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) hsp.2

/-- When `A : Matrix (Fin n) (Fin n) ℝ` is square and full-rank, `(0, 0)` is the unique saddle
point of `bilinObj A`. -/
theorem isSaddlePoint_bilinObj_square_iff {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFullRankBilinear A) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    IsSaddlePoint (bilinObj A) xStar yStar ↔ xStar = 0 ∧ yStar = 0 := by
  rw [isSaddlePoint_bilinObj_iff]
  constructor
  · rintro ⟨hAy, hAx⟩
    refine ⟨?_, (bilin_toEuclideanLin_eq_zero_iff hA yStar).1 hAy⟩
    have hrankT : Aᵀ.rank = Fintype.card (Fin n) := by
      rw [Matrix.rank_transpose]; simpa using hA.full_rank
    have hinj : Function.Injective Aᵀ.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective Aᵀ).1 hrankT
    apply WithLp.ofLp_injective 2
    apply hinj
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) hAx
  · rintro ⟨rfl, rfl⟩
    simp

/-- Common coordinate-decomposition step for Theorem 1 (both polynomial and strict/optimal
geometric versions). -/
private lemma dgdaIter_bilin_decomp (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsFullRankBilinear A) (η ρ : ℝ)
    (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) (y₀ yhat₀ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    let xStar := bilinLimSaddleX hA x₀ xhat₀
    let σ := (bilinSingularSystem hA).1
    let u := (bilinSingularSystem hA).2.2.2.choose
    let v := (bilinSingularSystem hA).2.2.2.choose_spec.choose
    let s := dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ k
    let v₀ : Fin m → ℝ × ℝ × ℝ × ℝ := fun j ↦
      (⟪u j, x₀ - xStar⟫_ℝ, ⟪u j, xhat₀ - xStar⟫_ℝ, ⟪v j, y₀⟫_ℝ, ⟪v j, yhat₀⟫_ℝ)
    let xPerp0 := (x₀ - xStar) - ∑ j : Fin m, ⟪u j, x₀ - xStar⟫_ℝ • u j
    let xhatPerp0 := (xhat₀ - xStar) - ∑ j : Fin m, ⟪u j, xhat₀ - xStar⟫_ℝ • u j
    dgdaLyapunov s xStar 0 =
      (∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k)) +
        (1 - 2 * ρ) ^ (2 * k) * (‖xPerp0‖ ^ 2 + ‖xhatPerp0‖ ^ 2) := by
  intro xStar σ u v s v₀ xPerp0 xhatPerp0
  have hsys := (bilinSingularSystem hA).2
  have hspec := hsys.2.2.choose_spec.choose_spec
  have hsp : IsSaddlePoint (bilinObj A) xStar 0 := isSaddlePoint_bilinLimSaddleX hA x₀ xhat₀
  -- By induction on `m_idx`, the `(u j, v j)` projections follow `realBlockSeq`,
  -- and the `ker(Aᵀ)` projections satisfy `p_k = (1 - 2ρ)^k p_0`, `q_k = -(1 - 2ρ)^k p_0`.
  have hmode : ∀ m_idx : ℕ,
      let sm := dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ m_idx
      (∀ j : Fin m,
        (⟪u j, sm.1 - xStar⟫_ℝ, ⟪u j, sm.2.1 - xStar⟫_ℝ,
         ⟪v j, sm.2.2.1⟫_ℝ, ⟪v j, sm.2.2.2⟫_ℝ) = realBlockSeq ρ (η * σ j) (v₀ j) m_idx) ∧
      ((sm.1 - xStar) - ∑ j : Fin m, ⟪u j, sm.1 - xStar⟫_ℝ • u j =
        (1 - 2 * ρ) ^ m_idx • xPerp0) ∧
      ((sm.2.1 - xStar) - ∑ j : Fin m, ⟪u j, sm.2.1 - xStar⟫_ℝ • u j =
        (1 - 2 * ρ) ^ m_idx • xhatPerp0) ∧
      (xhatPerp0 = -xPerp0) := by
    have hxhat_eq : xhatPerp0 = -xPerp0 := by
      have hsum_w : x₀ + xhat₀ - (2 : ℝ) • xStar =
          ∑ j : Fin m, ⟪u j, x₀ + xhat₀ - (2 : ℝ) • xStar⟫_ℝ • u j := by
        dsimp only [xStar, bilinLimSaddleX]
        set w : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x₀ + xhat₀)
        have hw2 : x₀ + xhat₀ = (2 : ℝ) • w := by dsimp only [w]; module
        have h2w : (2 : ℝ) • w - (2 : ℝ) • (w - ∑ j, ⟪u j, w⟫_ℝ • u j) =
            ∑ j, (2 * ⟪u j, w⟫_ℝ) • u j := by
          rw [smul_sub, Finset.smul_sum]
          simp_rw [smul_smul]
          abel
        rw [hw2, h2w]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlin : ⟪u j, ∑ i : Fin m, (2 * ⟪u i, w⟫_ℝ) • u i⟫_ℝ = 2 * ⟪u j, w⟫_ℝ := by
          rw [inner_sum]
          have hterm : ∀ i : Fin m, ⟪u j, (2 * ⟪u i, w⟫_ℝ) • u i⟫_ℝ =
              if j = i then 2 * ⟪u i, w⟫_ℝ else 0 := fun i ↦ by
            rw [real_inner_smul_right, hspec.1 j i]
            split_ifs <;> ring
          simp_rw [hterm]
          simp
        rw [hlin]
      have hzero : xPerp0 + xhatPerp0 = 0 := by
        dsimp only [xPerp0, xhatPerp0]
        have heq : (x₀ - xStar - ∑ j, ⟪u j, x₀ - xStar⟫_ℝ • u j) +
            (xhat₀ - xStar - ∑ j, ⟪u j, xhat₀ - xStar⟫_ℝ • u j) =
            (x₀ + xhat₀ - (2 : ℝ) • xStar) -
              ∑ j, ⟪u j, x₀ + xhat₀ - (2 : ℝ) • xStar⟫_ℝ • u j := by
          have hsum_add : (∑ j : Fin m, ⟪u j, x₀ - xStar⟫_ℝ • u j) +
              (∑ j : Fin m, ⟪u j, xhat₀ - xStar⟫_ℝ • u j) =
              ∑ j : Fin m, ⟪u j, x₀ + xhat₀ - (2 : ℝ) • xStar⟫_ℝ • u j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← add_smul, ← inner_add_right,
              show x₀ - xStar + (xhat₀ - xStar) = x₀ + xhat₀ - (2 : ℝ) • xStar by module]
          have hv : (x₀ - xStar) + (xhat₀ - xStar) = x₀ + xhat₀ - (2 : ℝ) • xStar := by module
          rw [← hsum_add, ← hv]; abel
        rw [heq, ← hsum_w, sub_self]
      exact eq_neg_of_add_eq_zero_right hzero
    intro m_idx
    induction m_idx with
    | zero =>
      refine ⟨fun j ↦ ?_, by simp [dgdaIter_zero, xPerp0], by simp [dgdaIter_zero, xhatPerp0],
        hxhat_eq⟩
      simp [dgdaIter_zero, realBlockSeq_zero, v₀]
    | succ m_idx ih =>
      rcases ih with ⟨ih_j, ih_x, ih_xhat, _⟩
      rcases dgdaIter_bilin_sub_saddle A η ρ x₀ xhat₀ xStar y₀ yhat₀ 0 hsp m_idx with
        ⟨h1, h2, h3, h4⟩
      simp only [sub_zero] at h1 h3 h4
      set sm := dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ m_idx
      set dx : EuclideanSpace ℝ (Fin n) := sm.1 - xStar
      set dxhat : EuclideanSpace ℝ (Fin n) := sm.2.1 - xStar
      set dy : EuclideanSpace ℝ (Fin m) := sm.2.2.1
      refine ⟨fun j ↦ ?_, ?_, ?_, hxhat_eq⟩
      · rw [realBlockSeq_succ, ← ih_j j, realBlockStep_apply]
        have hAu : ⟪u j, A.toEuclideanLin dy⟫_ℝ = σ j * ⟪v j, dy⟫_ℝ := by
          rw [inner_bilinGrad_adj, hspec.2.2 j, real_inner_smul_left]
        have hATv : ⟪v j, Aᵀ.toEuclideanLin dx⟫_ℝ = σ j * ⟪u j, dx⟫_ℝ := by
          rw [real_inner_comm, ← inner_bilinGrad_adj, hspec.2.1 j, real_inner_smul_right,
            real_inner_comm]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · rw [h1, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, hAu]; ring
        · rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        · rw [h3, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, hATv]; ring
        · rw [h4, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      · have hAy_par : A.toEuclideanLin dy =
            ∑ j : Fin m, ⟪u j, A.toEuclideanLin dy⟫_ℝ • u j := by
          have hy_exp : dy = ∑ j : Fin m, ⟪v j, dy⟫_ℝ • v j := (v.sum_repr' dy).symm
          calc
            A.toEuclideanLin dy = ∑ j : Fin m, ⟪v j, dy⟫_ℝ • A.toEuclideanLin (v j) := by
              conv_lhs => rw [hy_exp]
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
            _ = ∑ j : Fin m, (σ j * ⟪v j, dy⟫_ℝ) • u j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hAv_j : A.toEuclideanLin (v j) = σ j • u j := hspec.2.1 j
              rw [hAv_j, smul_smul, mul_comm]
            _ = ∑ j : Fin m, ⟪u j, A.toEuclideanLin dy⟫_ℝ • u j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hATu_j : Aᵀ.toEuclideanLin (u j) = σ j • v j := hspec.2.2 j
              rw [inner_bilinGrad_adj, hATu_j, real_inner_smul_left]
        rw [h1]
        have hsimp : ((1 - ρ) • dx - η • A.toEuclideanLin dy + ρ • dxhat) -
            ∑ j : Fin m, ⟪u j, (1 - ρ) • dx - η • A.toEuclideanLin dy + ρ • dxhat⟫_ℝ • u j =
            (1 - ρ) • (dx - ∑ j, ⟪u j, dx⟫_ℝ • u j) +
            ρ • (dxhat - ∑ j, ⟪u j, dxhat⟫_ℝ • u j) := by
          have hsum_eq : ∑ j : Fin m,
              ⟪u j, (1 - ρ) • dx - η • A.toEuclideanLin dy + ρ • dxhat⟫_ℝ • u j =
              (1 - ρ) • (∑ j : Fin m, ⟪u j, dx⟫_ℝ • u j) -
                η • A.toEuclideanLin dy +
                ρ • (∑ j : Fin m, ⟪u j, dxhat⟫_ℝ • u j) := by
            calc
              ∑ j : Fin m, ⟪u j, (1 - ρ) • dx - η • A.toEuclideanLin dy + ρ • dxhat⟫_ℝ • u j
                  = ∑ j : Fin m, ((1 - ρ) • (⟪u j, dx⟫_ℝ • u j) -
                      η • (⟪u j, A.toEuclideanLin dy⟫_ℝ • u j) +
                      ρ • (⟪u j, dxhat⟫_ℝ • u j)) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [inner_add_right, inner_sub_right, real_inner_smul_right,
                      real_inner_smul_right, real_inner_smul_right]
                    module
              _ = (1 - ρ) • (∑ j : Fin m, ⟪u j, dx⟫_ℝ • u j) -
                    η • (∑ j : Fin m, ⟪u j, A.toEuclideanLin dy⟫_ℝ • u j) +
                    ρ • (∑ j : Fin m, ⟪u j, dxhat⟫_ℝ • u j) := by
                    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
                      ← Finset.smul_sum, ← Finset.smul_sum]
              _ = _ := by rw [← hAy_par]
          rw [hsum_eq]; module
        rw [hsimp, ih_x, ih_xhat, hxhat_eq, pow_succ']
        module
      · rw [h2]
        have hsimp : (ρ • dx + (1 - ρ) • dxhat) -
            ∑ j : Fin m, ⟪u j, ρ • dx + (1 - ρ) • dxhat⟫_ℝ • u j =
            ρ • (dx - ∑ j, ⟪u j, dx⟫_ℝ • u j) +
            (1 - ρ) • (dxhat - ∑ j, ⟪u j, dxhat⟫_ℝ • u j) := by
          have hsum_eq : ∑ j : Fin m, ⟪u j, ρ • dx + (1 - ρ) • dxhat⟫_ℝ • u j =
              ρ • (∑ j : Fin m, ⟪u j, dx⟫_ℝ • u j) +
                (1 - ρ) • (∑ j : Fin m, ⟪u j, dxhat⟫_ℝ • u j) := by
            calc
              ∑ j : Fin m, ⟪u j, ρ • dx + (1 - ρ) • dxhat⟫_ℝ • u j
                  = ∑ j : Fin m, (ρ • (⟪u j, dx⟫_ℝ • u j) +
                      (1 - ρ) • (⟪u j, dxhat⟫_ℝ • u j)) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                    module
              _ = ρ • (∑ j : Fin m, ⟪u j, dx⟫_ℝ • u j) +
                    (1 - ρ) • (∑ j : Fin m, ⟪u j, dxhat⟫_ℝ • u j) := by
                    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
          rw [hsum_eq]; module
        rw [hsimp, ih_x, ih_xhat, hxhat_eq, pow_succ']
        module
  rcases hmode k with ⟨hk_j, hk_x, hk_xhat, hxhat_eq⟩
  have hx_norm := (bilin_ortho_decomp hspec.1 (s.1 - xStar)).2
  have hxhat_norm := (bilin_ortho_decomp hspec.1 (s.2.1 - xStar)).2
  have hy_norm : ‖s.2.2.1 - 0‖ ^ 2 = ∑ j : Fin m, ⟪v j, s.2.2.1⟫_ℝ ^ 2 := by
    rw [sub_zero, ← v.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [v.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hyhat_norm : ‖s.2.2.2 - 0‖ ^ 2 = ∑ j : Fin m, ⟪v j, s.2.2.2⟫_ℝ ^ 2 := by
    rw [sub_zero, ← v.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [v.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hperp_sq : ‖(s.1 - xStar) - ∑ j : Fin m, ⟪u j, s.1 - xStar⟫_ℝ • u j‖ ^ 2 +
      ‖(s.2.1 - xStar) - ∑ j : Fin m, ⟪u j, s.2.1 - xStar⟫_ℝ • u j‖ ^ 2 =
      (1 - 2 * ρ) ^ (2 * k) * (‖xPerp0‖ ^ 2 + ‖xhatPerp0‖ ^ 2) := by
    rw [hk_x, hk_xhat, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      ← pow_mul, mul_comm k 2]
    ring
  rw [dgdaLyapunov_apply, hx_norm, hxhat_norm, hy_norm, hyhat_norm]
  have hsum_j : ∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k) =
      (∑ j : Fin m, ⟪u j, s.1 - xStar⟫_ℝ ^ 2) +
        (∑ j : Fin m, ⟪u j, s.2.1 - xStar⟫_ℝ ^ 2) +
        (∑ j : Fin m, ⟪v j, s.2.2.1⟫_ℝ ^ 2) +
        (∑ j : Fin m, ⟪v j, s.2.2.2⟫_ℝ ^ 2) := by
    simp_rw [← hk_j, realBlockEnergy_apply, Finset.sum_add_distrib]
    rfl
  linarith [hsum_j, hperp_sq]

/-- Comparison `(1 - 2ρ)^2 ≤ dgdaBilinRate ρ η sigmaMin` for `0 < ρ < 1` and
`0 ≤ η ≤ 2ρ / σ_min`. -/
private lemma one_sub_two_mul_sq_le_dgdaBilinRate {ρ η sigmaMin : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (1 - 2 * ρ) ^ 2 ≤ dgdaBilinRate ρ η sigmaMin := by
  rw [dgdaBilinRate_def]
  have hrt : 0 ≤ (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2) :=
    mul_nonneg (sub_nonneg.2 hρ1.le) (Real.sqrt_nonneg _)
  nlinarith [mul_pos hρ0 (sub_pos.2 hρ1), hrt]

/-- **Theorem 1 (Bilinear case, universal repaired form with polynomial factor)**:
Under `IsFullRankBilinear A` (`0 < m ≤ n`, `rank A = m`), for `0 < ρ < 1` and
`0 < η ≤ 2ρ / ‖A‖`, the DGDA iterates converge linearly (up to at most a `(k + 1)^2`
Jordan-block factor when `κ = 1` and `η = 2ρ / ‖A‖`) to the canonical projected saddle
point `(bilinLimSaddleX hA x₀ xhat₀, 0)` at rate `r = dgdaBilinRate ρ η A.minSingularValue < 1`. -/
theorem dgdaIter_bilin_poly_rate {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A)
    {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η)
    (hη_le : η ≤ 2 * ρ / ‖A‖) :
    dgdaBilinRate ρ η A.minSingularValue ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ β > 0, ∀ (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) (y₀ yhat₀ : EuclideanSpace ℝ (Fin m))
        (k : ℕ),
        let xStar := bilinLimSaddleX hA x₀ xhat₀
        dgdaLyapunov (dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ k) xStar 0 ≤
          β * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
  have hsmin_pos : 0 < A.minSingularValue := bilin_minSingularValue_pos hA
  have hsmax_pos : 0 < ‖A‖ := bilin_opNorm_pos hA
  have hle_min : η * A.minSingularValue ≤ 2 * ρ := by
    have h1 : η * ‖A‖ ≤ 2 * ρ := (le_div_iff₀ hsmax_pos).1 hη_le
    exact (mul_le_mul_of_nonneg_left A.minSingularValue_le_opNorm hη0.le).trans h1
  have hrate_bounds : dgdaBilinRate ρ η A.minSingularValue ∈ Set.Ico (0 : ℝ) 1 := by
    have hbranch := dgdaBilinRate_eq_branch hle_min
      (by linarith [mul_nonneg hη0.le hsmin_pos.le, hρ0])
    have hnn : 0 ≤ dgdaBilinRate ρ η A.minSingularValue := by
      have hb1 := hbranch.1
      rw [dgdaBilinRate_def, ← mul_pow, ← hb1]
      exact Complex.normSq_nonneg _
    have hlt1 : dgdaBilinRate ρ η A.minSingularValue < 1 := by
      rw [dgdaBilinRate_def]
      have hsq_lt : 4 * ρ ^ 2 - η ^ 2 * A.minSingularValue ^ 2 < (2 * ρ) ^ 2 := by
        nlinarith [mul_pos hη0 hsmin_pos]
      have hsq_nn : 0 ≤ 4 * ρ ^ 2 - η ^ 2 * A.minSingularValue ^ 2 := by
        have h0 : 0 ≤ η * A.minSingularValue := mul_nonneg hη0.le hsmin_pos.le
        nlinarith [hle_min, h0]
      have hrt_lt : Real.sqrt (4 * ρ ^ 2 - η ^ 2 * A.minSingularValue ^ 2) < 2 * ρ := by
        calc
          Real.sqrt (4 * ρ ^ 2 - η ^ 2 * A.minSingularValue ^ 2)
              < Real.sqrt ((2 * ρ) ^ 2) := Real.sqrt_lt_sqrt hsq_nn hsq_lt
          _ = 2 * ρ := Real.sqrt_sq (by linarith)
      nlinarith [sub_pos.2 hρ1, hrt_lt]
    exact ⟨hnn, hlt1⟩
  have hsys := (bilinSingularSystem hA).2
  set σ := (bilinSingularSystem hA).1
  have hσ_pos := hsys.1
  have hσ_bds := hsys.2.1
  have hβ_per : ∀ j : Fin m, ∃ C > 0, ∀ (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ),
      realBlockEnergy (realBlockSeq ρ (η * σ j) v₀ k) ≤
        C * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
          realBlockEnergy v₀ := fun j ↦ by
    have hησ_le : η * σ j ≤ 2 * ρ := by
      have h1 : η * ‖A‖ ≤ 2 * ρ := (le_div_iff₀ hsmax_pos).1 hη_le
      exact (mul_le_mul_of_nonneg_left (hσ_bds j).2 hη0.le).trans h1
    refine ⟨max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ j) ^ 2)), by positivity, fun v₀ k ↦ ?_⟩
    exact realBlockSeq_poly_bound hρ0 hρ1 hη0 (hσ_bds j).1 hησ_le hsmin_pos v₀ k
  choose C hCpos hCbound using hβ_per
  let β : ℝ := 1 + ∑ j : Fin m, C j
  have hβpos : 0 < β := by
    have hsum_nn : 0 ≤ ∑ j : Fin m, C j := Finset.sum_nonneg fun j _ ↦ (hCpos j).le
    linarith
  refine ⟨hrate_bounds, β, hβpos, fun x₀ xhat₀ y₀ yhat₀ k ↦ ?_⟩
  have hdec := dgdaIter_bilin_decomp A hA η ρ x₀ xhat₀ y₀ yhat₀ k
  have hdec0 := dgdaIter_bilin_decomp A hA η ρ x₀ xhat₀ y₀ yhat₀ 0
  simp only [dgdaIter_zero, mul_zero, pow_zero, one_mul, realBlockSeq_zero] at hdec0
  dsimp only at hdec hdec0 ⊢
  set xStar := bilinLimSaddleX hA x₀ xhat₀
  set u := (bilinSingularSystem hA).2.2.2.choose
  set v := (bilinSingularSystem hA).2.2.2.choose_spec.choose
  set v₀ : Fin m → ℝ × ℝ × ℝ × ℝ := fun j ↦
    (⟪u j, x₀ - xStar⟫_ℝ, ⟪u j, xhat₀ - xStar⟫_ℝ, ⟪v j, y₀⟫_ℝ, ⟪v j, yhat₀⟫_ℝ)
  have hv₀_le : ∀ j, realBlockEnergy (v₀ j) ≤ dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 :=
    fun j ↦ by
      rw [hdec0]
      have he_nn : 0 ≤ ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
          ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 := by positivity
      have hsingle : realBlockEnergy (v₀ j) ≤ ∑ i : Fin m, realBlockEnergy (v₀ i) :=
        Finset.single_le_sum (f := fun i ↦ realBlockEnergy (v₀ i))
          (fun i _ ↦ by rw [realBlockEnergy_def]; positivity) (Finset.mem_univ j)
      linarith
  have hsum_bound : ∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k) ≤
      (∑ j : Fin m, C j) * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
        dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    calc
      ∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k)
          ≤ ∑ j : Fin m, C j * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
              realBlockEnergy (v₀ j) := Finset.sum_le_sum fun j _ ↦ hCbound j (v₀ j) k
      _ ≤ ∑ j : Fin m, C j * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hk_nn : 0 ≤ C j * ((k : ℝ) + 1) ^ 2 *
              (dgdaBilinRate ρ η A.minSingularValue) ^ k :=
            mul_nonneg (mul_nonneg (hCpos j).le (sq_nonneg _))
              (pow_nonneg hrate_bounds.1 k)
          exact mul_le_mul_of_nonneg_left (hv₀_le j) hk_nn
      _ = (∑ j : Fin m, C j) * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hperp_pow : (1 - 2 * ρ) ^ (2 * k) ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (one_sub_two_mul_sq_le_dgdaBilinRate hρ0 hρ1) k
  have hperp_le : ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
      ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 ≤
      dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    rw [hdec0]
    have hs_nn : 0 ≤ ∑ j : Fin m, realBlockEnergy (v₀ j) :=
      Finset.sum_nonneg fun j _ ↦ by rw [realBlockEnergy_def]; positivity
    linarith
  have hperp_bound : (1 - 2 * ρ) ^ (2 * k) *
      (‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
       ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2) ≤
      1 * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
        dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow_nn : 0 ≤ (1 - 2 * ρ) ^ (2 * k) := by rw [pow_mul]; positivity
    have hrk_nn : 0 ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k := pow_nonneg hrate_bounds.1 k
    have hperp_nn : 0 ≤ ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
        ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 := by positivity
    calc
      (1 - 2 * ρ) ^ (2 * k) * _
          ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k *
              dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 :=
            mul_le_mul hperp_pow hperp_le hperp_nn hrk_nn
      _ ≤ ((k : ℝ) + 1) ^ 2 * ((dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0) :=
          le_mul_of_one_le_left (mul_nonneg hrk_nn (dgdaLyapunov_nonneg _ _ _)) hk1
      _ = 1 * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by ring
  rw [hdec]
  calc
    (∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k)) +
        (1 - 2 * ρ) ^ (2 * k) * _
        ≤ (∑ j : Fin m, C j) * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 +
          1 * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := add_le_add hsum_bound hperp_bound
    _ = β * ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
          dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
        dsimp only [β]; ring

/-- **Theorem 1 (pure geometric contraction outside the defective Jordan corner)**:
whenever `0 < ρ < 1`, `0 < η ≤ 2ρ / ‖A‖`, and EITHER `η < 2ρ / ‖A‖` OR
`A.minSingularValue < ‖A‖`, DGDA converges purely geometrically (`V_k ≤ β · r^k · V_0`) to the
canonical projected saddle point `(bilinLimSaddleX hA x₀ xhat₀, 0)`. -/
theorem dgdaIter_bilin_strict_rate {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A)
    {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η)
    (hη_le : η ≤ 2 * ρ / ‖A‖)
    (hnondef : η < 2 * ρ / ‖A‖ ∨ A.minSingularValue < ‖A‖) :
    dgdaBilinRate ρ η A.minSingularValue ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ β > 0, ∀ (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) (y₀ yhat₀ : EuclideanSpace ℝ (Fin m))
        (k : ℕ),
        let xStar := bilinLimSaddleX hA x₀ xhat₀
        dgdaLyapunov (dgdaIter (bilinGradX A) (bilinGradY A) η ρ x₀ xhat₀ y₀ yhat₀ k) xStar 0 ≤
          β * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
  have hsmin_pos : 0 < A.minSingularValue := bilin_minSingularValue_pos hA
  have hsmax_pos : 0 < ‖A‖ := bilin_opNorm_pos hA
  have hpoly := dgdaIter_bilin_poly_rate hA hρ0 hρ1 hη0 hη_le
  have hrate_bounds := hpoly.1
  have hsys := (bilinSingularSystem hA).2
  set σ := (bilinSingularSystem hA).1
  have hσ_bds := hsys.2.1
  have hησ_max_le : η * ‖A‖ ≤ 2 * ρ := (le_div_iff₀ hsmax_pos).1 hη_le
  have hβ_per : ∀ j : Fin m, ∃ C > 0, ∀ (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ),
      realBlockEnergy (realBlockSeq ρ (η * σ j) v₀ k) ≤
        C * (dgdaBilinRate ρ η A.minSingularValue) ^ k * realBlockEnergy v₀ := fun j ↦ by
    have hησ_le : η * σ j ≤ 2 * ρ :=
      (mul_le_mul_of_nonneg_left (hσ_bds j).2 hη0.le).trans hησ_max_le
    have hstrict_j : η * σ j < 2 * ρ ∨ A.minSingularValue < σ j := by
      rcases hnondef with hlt_eta | hlt_sig
      · left
        have hlt_max : η * ‖A‖ < 2 * ρ := (lt_div_iff₀ hsmax_pos).1 hlt_eta
        exact (mul_le_mul_of_nonneg_left (hσ_bds j).2 hη0.le).trans_lt hlt_max
      · rcases eq_or_lt_of_le hησ_le with hEq | hlt
        · right
          have hσ_ge_max : ‖A‖ ≤ σ j := by
            have h1 : η * ‖A‖ ≤ η * σ j := hησ_max_le.trans hEq.symm.le
            exact le_of_mul_le_mul_left h1 hη0
          exact hlt_sig.trans_le hσ_ge_max
        · left; exact hlt
    rcases hstrict_j with hlt_j | hsig_lt_j
    · refine ⟨16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ j) ^ 2), ?_, fun v₀ k ↦ ?_⟩
      · exact div_pos (by positivity) (by nlinarith [mul_pos hη0 (hsys.1 j)])
      · exact realBlockSeq_diag_geom_bound hρ0 hρ1 hη0 (hσ_bds j).1 hlt_j hsmin_pos v₀ k
    · have hrt : 0 < (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - η ^ 2 * A.minSingularValue ^ 2) := by
        apply mul_pos (sub_pos.2 hρ1) (Real.sqrt_pos.2 _)
        have h1 : η * A.minSingularValue < η * σ j := mul_lt_mul_of_pos_left hsig_lt_j hη0
        have h2 : η * σ j ≤ 2 * ρ := hησ_le
        nlinarith [mul_pos hη0 hsmin_pos]
      have hr0 : 0 < 1 - 2 * ρ + 2 * ρ ^ 2 := by nlinarith [sq_nonneg (2 * ρ - 1)]
      have hr_lt : 1 - 2 * ρ + 2 * ρ ^ 2 < dgdaBilinRate ρ η A.minSingularValue := by
        rw [dgdaBilinRate_def]; linarith
      have hr_pos : 0 < dgdaBilinRate ρ η A.minSingularValue := hr0.trans hr_lt
      set q : ℝ := (1 - 2 * ρ + 2 * ρ ^ 2) / dgdaBilinRate ρ η A.minSingularValue
      have hq0 : 0 ≤ q := (div_pos hr0 hr_pos).le
      have hq1 : q < 1 := (div_lt_one hr_pos).2 hr_lt
      by_cases hEq : η * σ j = 2 * ρ
      · have hCpos : 0 < 16 * (16 / (1 - q) ^ 2) := by
          have : 0 < 1 - q := sub_pos.2 hq1; positivity
        refine ⟨16 * (16 / (1 - q) ^ 2), hCpos, fun v₀ k ↦ ?_⟩
        rw [realBlockEnergy_eq_pairNormSq]
        have he0 : realBlockEnergy v₀ = pairNormSq
            ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
             (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I) := by
          simpa [realBlockSeq_zero, dgdaBlockSeq_zero] using
            realBlockEnergy_eq_pairNormSq ρ (η * σ j) v₀ 0
        rw [he0]
        set z₀ : ℂ × ℂ := ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
          (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I)
        have hstep0 := dgdaBlockSeq_jordan_bound hρ0 hρ1 z₀ k
        dsimp only at hstep0
        have hstep : pairNormSq (dgdaBlockSeq ρ (η * σ j) z₀ k) ≤
            16 * ((k : ℝ) + 1) ^ 2 * (1 - 2 * ρ + 2 * ρ ^ 2) ^ k * pairNormSq z₀ := by
          rw [hEq]; exact hstep0
        have hq_bound := nat_sq_mul_pow_le hq0 hq1 k
        have hpow_q : (1 - 2 * ρ + 2 * ρ ^ 2) ^ k =
            q ^ k * (dgdaBilinRate ρ η A.minSingularValue) ^ k := by
          dsimp only [q]
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hr_pos.ne')]
        rw [hpow_q] at hstep
        have hz0_nn : 0 ≤ pairNormSq z₀ := by
          rw [pairNormSq_def]
          linarith [Complex.normSq_nonneg z₀.1, Complex.normSq_nonneg z₀.2]
        have hlin :
            16 * ((k : ℝ) + 1) ^ 2 * (q ^ k * (dgdaBilinRate ρ η A.minSingularValue) ^ k) ≤
            16 * (16 / (1 - q) ^ 2) * (dgdaBilinRate ρ η A.minSingularValue) ^ k := by
          calc
            16 * ((k : ℝ) + 1) ^ 2 * (q ^ k * (dgdaBilinRate ρ η A.minSingularValue) ^ k)
                = 16 * (((k : ℝ) + 1) ^ 2 * q ^ k) *
                    (dgdaBilinRate ρ η A.minSingularValue) ^ k := by ring
            _ ≤ 16 * (16 / (1 - q) ^ 2) * (dgdaBilinRate ρ η A.minSingularValue) ^ k := by gcongr
        calc
          _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * (q ^ k * (dgdaBilinRate ρ η A.minSingularValue) ^ k) *
                pairNormSq z₀ := hstep
          _ ≤ _ := by gcongr
      · have hlt_j : η * σ j < 2 * ρ := lt_of_le_of_ne hησ_le hEq
        refine ⟨16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ j) ^ 2), ?_, fun v₀ k ↦ ?_⟩
        · exact div_pos (by positivity) (by nlinarith [mul_pos hη0 (hsys.1 j)])
        · exact realBlockSeq_diag_geom_bound hρ0 hρ1 hη0 (hσ_bds j).1 hlt_j hsmin_pos v₀ k
  choose C hCpos hCbound using hβ_per
  let β : ℝ := 1 + ∑ j : Fin m, C j
  refine ⟨hrate_bounds, β, by
    have : 0 ≤ ∑ j : Fin m, C j := Finset.sum_nonneg fun j _ ↦ (hCpos j).le; linarith,
    fun x₀ xhat₀ y₀ yhat₀ k ↦ ?_⟩
  have hdec := dgdaIter_bilin_decomp A hA η ρ x₀ xhat₀ y₀ yhat₀ k
  have hdec0 := dgdaIter_bilin_decomp A hA η ρ x₀ xhat₀ y₀ yhat₀ 0
  simp only [dgdaIter_zero, mul_zero, pow_zero, one_mul, realBlockSeq_zero] at hdec0
  dsimp only at hdec hdec0 ⊢
  set xStar := bilinLimSaddleX hA x₀ xhat₀
  set u := (bilinSingularSystem hA).2.2.2.choose
  set v := (bilinSingularSystem hA).2.2.2.choose_spec.choose
  set v₀ : Fin m → ℝ × ℝ × ℝ × ℝ := fun j ↦
    (⟪u j, x₀ - xStar⟫_ℝ, ⟪u j, xhat₀ - xStar⟫_ℝ, ⟪v j, y₀⟫_ℝ, ⟪v j, yhat₀⟫_ℝ)
  have hv₀_le : ∀ j, realBlockEnergy (v₀ j) ≤ dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 :=
    fun j ↦ by
      rw [hdec0]
      have he_nn : 0 ≤ ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
          ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 := by positivity
      have hsingle : realBlockEnergy (v₀ j) ≤ ∑ i : Fin m, realBlockEnergy (v₀ i) :=
        Finset.single_le_sum (f := fun i ↦ realBlockEnergy (v₀ i))
          (fun i _ ↦ by rw [realBlockEnergy_def]; positivity) (Finset.mem_univ j)
      linarith
  have hsum_bound : ∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k) ≤
      (∑ j : Fin m, C j) * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
        dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    calc
      ∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k)
          ≤ ∑ j : Fin m, C j * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
              realBlockEnergy (v₀ j) := Finset.sum_le_sum fun j _ ↦ hCbound j (v₀ j) k
      _ ≤ ∑ j : Fin m, C j * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hk_nn : 0 ≤ C j * (dgdaBilinRate ρ η A.minSingularValue) ^ k :=
            mul_nonneg (hCpos j).le (pow_nonneg hrate_bounds.1 k)
          exact mul_le_mul_of_nonneg_left (hv₀_le j) hk_nn
      _ = (∑ j : Fin m, C j) * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hperp_pow : (1 - 2 * ρ) ^ (2 * k) ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (one_sub_two_mul_sq_le_dgdaBilinRate hρ0 hρ1) k
  have hperp_le : ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
      ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 ≤
      dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    rw [hdec0]
    have hs_nn : 0 ≤ ∑ j : Fin m, realBlockEnergy (v₀ j) :=
      Finset.sum_nonneg fun j _ ↦ by rw [realBlockEnergy_def]; positivity
    linarith
  have hperp_bound : (1 - 2 * ρ) ^ (2 * k) *
      (‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
       ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2) ≤
      1 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
        dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
    have hrk_nn : 0 ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k := pow_nonneg hrate_bounds.1 k
    have hperp_nn : 0 ≤ ‖(x₀ - xStar) - ∑ i, ⟪u i, x₀ - xStar⟫_ℝ • u i‖ ^ 2 +
        ‖(xhat₀ - xStar) - ∑ i, ⟪u i, xhat₀ - xStar⟫_ℝ • u i‖ ^ 2 := by positivity
    calc
      (1 - 2 * ρ) ^ (2 * k) * _
          ≤ (dgdaBilinRate ρ η A.minSingularValue) ^ k *
              dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 :=
            mul_le_mul hperp_pow hperp_le hperp_nn hrk_nn
      _ = 1 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by ring
  rw [hdec]
  calc
    (∑ j : Fin m, realBlockEnergy (realBlockSeq ρ (η * σ j) (v₀ j) k)) +
        (1 - 2 * ρ) ^ (2 * k) * _
        ≤ (∑ j : Fin m, C j) * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 +
          1 * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := add_le_add hsum_bound hperp_bound
    _ = β * (dgdaBilinRate ρ η A.minSingularValue) ^ k *
          dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
        dsimp only [β]; ring

/-- **Theorem 1 eq. (11) (Optimal step size `ρ = 1 / 2`, `η = 1 / ‖A‖`)**:
pure geometric contraction `V_k ≤ β · (1 - 1 / (4 κ))^k · V_0` holds unconditionally for ALL
`κ ≥ 1` (including `κ = 1` where `1/2 < 3/4` absorbs the `(k + 1)^2` Jordan factor!). -/
theorem dgdaIter_bilin_optimal_rate {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    let κ := bilinCondNum A.minSingularValue ‖A‖
    let rOpt := dgdaBilinOptRate κ
    rOpt ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ β > 0, ∀ (x₀ xhat₀ : EuclideanSpace ℝ (Fin n)) (y₀ yhat₀ : EuclideanSpace ℝ (Fin m))
        (k : ℕ),
        let xStar := bilinLimSaddleX hA x₀ xhat₀
        dgdaLyapunov
            (dgdaIter (bilinGradX A) (bilinGradY A) (1 / ‖A‖) (1 / 2)
              x₀ xhat₀ y₀ yhat₀ k) xStar 0 ≤
          β * rOpt ^ k * dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar 0 := by
  intro κ rOpt
  have hκ : 1 ≤ κ := one_le_bilinCondNum hA
  have hrOpt_mem : rOpt ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp only [rOpt]; rw [dgdaBilinOptRate_def]
    have hpos : 0 < 1 / (4 * κ) := by positivity
    have hle : 1 / (4 * κ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact ⟨by linarith, by linarith⟩
  have hsmax : 0 < ‖A‖ := bilin_opNorm_pos hA
  have hη0 : 0 < 1 / ‖A‖ := div_pos one_pos hsmax
  have hη_le : 1 / ‖A‖ ≤ 2 * (1 / 2 : ℝ) / ‖A‖ := by norm_num
  rcases eq_or_lt_of_le A.minSingularValue_le_opNorm with hEq | hLt
  · obtain ⟨_, β₀, hβ₀, hpoly⟩ := dgdaIter_bilin_poly_rate hA (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hη0 hη_le
    have hκ1 : κ = 1 := by
      dsimp only [κ]; rw [bilinCondNum_def, hEq, div_self (sq_pos_of_pos hsmax).ne']
    have hrOpt_eq : rOpt = 3 / 4 := by
      dsimp only [rOpt]; rw [dgdaBilinOptRate_def, hκ1]; norm_num
    have hrate_eq : dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue = 1 / 2 := by
      rw [dgdaBilinRate_def, hEq, show (1 / ‖A‖) ^ 2 * ‖A‖ ^ 2 = 1 by
        field_simp [hsmax.ne']]
      norm_num
    set q : ℝ := (1 / 2 : ℝ) / (3 / 4)
    have hq_eq : q = 2 / 3 := by dsimp only [q]; norm_num
    have hq_bd : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ k ≤ 144 * rOpt ^ k := fun k ↦ by
      have hk := nat_sq_mul_pow_le (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) k
      have h144 : 16 / (1 - (2 / 3 : ℝ)) ^ 2 = 144 := by norm_num
      rw [h144] at hk
      rw [hrOpt_eq]
      calc
        ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ k
            = ((k : ℝ) + 1) ^ 2 * ((2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k) := by
              rw [← mul_pow]; norm_num
        _ = ((k : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by ring
        _ ≤ 144 * (3 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hk (by positivity)
    refine ⟨hrOpt_mem, β₀ * 144, by positivity, fun x₀ xhat₀ y₀ yhat₀ k ↦ ?_⟩
    have hp := hpoly x₀ xhat₀ y₀ yhat₀ k
    rw [hrate_eq] at hp
    have hbd := hq_bd k
    have hV0_nn : 0 ≤ dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) (bilinLimSaddleX hA x₀ xhat₀) 0 :=
      dgdaLyapunov_nonneg _ _ _
    calc
      dgdaLyapunov _ _ _
          ≤ β₀ * (((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ k) *
              dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) (bilinLimSaddleX hA x₀ xhat₀) 0 := by
            linarith [hp]
      _ ≤ β₀ * (144 * rOpt ^ k) *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) (bilinLimSaddleX hA x₀ xhat₀) 0 := by
          gcongr
      _ = (β₀ * 144) * rOpt ^ k *
            dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) (bilinLimSaddleX hA x₀ xhat₀) 0 := by ring
  · obtain ⟨hr_mem, β, hβ, hstrict⟩ :=
      dgdaIter_bilin_strict_rate hA (by norm_num) (by norm_num) hη0 hη_le (Or.inr hLt)
    have hr_le : dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue ≤ rOpt :=
      dgdaBilinRate_half_le_opt hA
    refine ⟨hrOpt_mem, β, hβ, fun x₀ xhat₀ y₀ yhat₀ k ↦ ?_⟩
    have hs := hstrict x₀ xhat₀ y₀ yhat₀ k
    have hpow : (dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue) ^ k ≤ rOpt ^ k :=
      pow_le_pow_left₀ hr_mem.1 hr_le k
    have hV0_nn : 0 ≤ dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) (bilinLimSaddleX hA x₀ xhat₀) 0 :=
      dgdaLyapunov_nonneg _ _ _
    calc
      dgdaLyapunov _ _ _ ≤ β * (dgdaBilinRate _ _ _) ^ k * _ := hs
      _ ≤ β * rOpt ^ k * _ := by gcongr

/-- **Square nonsingular specialization of Theorem 1 (optimal rate, eq. 11)**:
when `m = n`, `(0, 0)` is the unique saddle point and DGDA converges geometrically to `(0, 0)`
from every initial state `(x₀, xhat₀, y₀, yhat₀)`. -/
theorem dgdaIter_bilin_square_optimal_rate {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFullRankBilinear A) :
    let κ := bilinCondNum A.minSingularValue ‖A‖
    let rOpt := dgdaBilinOptRate κ
    rOpt ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ β > 0, ∀ (x₀ xhat₀ y₀ yhat₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
        dgdaLyapunov
            (dgdaIter (bilinGradX A) (bilinGradY A) (1 / ‖A‖) (1 / 2)
              x₀ xhat₀ y₀ yhat₀ k) 0 0 ≤
          β * rOpt ^ k * dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) 0 0 := by
  obtain ⟨hr, β, hβ, hgen⟩ := dgdaIter_bilin_optimal_rate hA
  refine ⟨hr, β, hβ, fun x₀ xhat₀ y₀ yhat₀ k ↦ ?_⟩
  have h := hgen x₀ xhat₀ y₀ yhat₀ k
  simpa only [bilinLimSaddleX_eq_zero_of_square hA x₀ xhat₀] using h

end BilinearConvergence

section Remarks

variable {m n : ℕ}

/-- **Remark 1 (Large step-size regime `η = 2 ρ / σ_min`)**: in the second discriminant branch
`t = η σ ≥ 2 ρ` (eq. 17, `main.tex:802, 842-844`), the two complex eigenvalues have squared moduli
`1 - 2ρ + t²/2 ± (t/2)√(t² - 4ρ²) ≤ (1 - ρ)² + t² - 2ρ² = 1 - 2ρ - ρ² + t²`. -/
theorem dgdaBilin_remark1_eigenvalue_bound {ρ t : ℝ} (hρ0 : 0 < ρ) (ht : 2 * ρ ≤ t) :
    let d := Real.sqrt (t ^ 2 - 4 * ρ ^ 2)
    let μPlus : ℂ := ((1 - ρ : ℝ) : ℂ) + ((t + d) / 2 : ℝ) * Complex.I
    let μMinus : ℂ := ((1 - ρ : ℝ) : ℂ) + ((t - d) / 2 : ℝ) * Complex.I
    Complex.normSq μPlus = 1 - 2 * ρ + (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t * d ∧
      Complex.normSq μMinus = 1 - 2 * ρ + (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t * d ∧
      Complex.normSq μPlus ≤ (1 - ρ) ^ 2 + t ^ 2 - 2 * ρ ^ 2 := by
  intro d μPlus μMinus
  have hd0 : 0 ≤ t ^ 2 - 4 * ρ ^ 2 := by nlinarith
  have hd2 : d ^ 2 = t ^ 2 - 4 * ρ ^ 2 := Real.sq_sqrt hd0
  have ht0 : 0 ≤ t := by linarith
  have hd_le : t * d ≤ t ^ 2 - 2 * ρ ^ 2 := by
    have hrhs : 0 ≤ t ^ 2 - 2 * ρ ^ 2 := by nlinarith
    have hsq : (t * d) ^ 2 ≤ (t ^ 2 - 2 * ρ ^ 2) ^ 2 := by
      have : (t * d) ^ 2 = t ^ 2 * d ^ 2 := by ring
      rw [this, hd2]
      nlinarith [sq_nonneg ρ]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg ht0 (Real.sqrt_nonneg _)), Real.sqrt_sq hrhs] at hsqrt
  have h1 : Complex.normSq μPlus = (1 - ρ) ^ 2 + ((t + d) / 2) ^ 2 := by
    simp only [μPlus]
    simpa using Complex.normSq_add_mul_I (1 - ρ) ((t + d) / 2)
  have h2 : Complex.normSq μMinus = (1 - ρ) ^ 2 + ((t - d) / 2) ^ 2 := by
    simp only [μMinus]
    simpa using Complex.normSq_add_mul_I (1 - ρ) ((t - d) / 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; nlinarith [hd2]
  · rw [h2]; nlinarith [hd2]
  · rw [h1]; nlinarith [hd2, hd_le]

/-- **Remark 2 (GDA divergence on bilinear problems, repaired exact rate `1 + η² σ²`)**:
for GDA (`ρ = 0`), every step strictly expands energy along each singular mode `σ_j` by
factor `(1 + η² σ_j²)` (rather than `1 ± (1/2) η² σ_j²` written in line 849 of Appendix B).
In particular, for a full-rank bilinear matrix, starting from a singular vector pair `(x₀, y₀)`
with `‖x₀‖² + ‖y₀‖² > 0` yields `‖z_k‖² = (1 + η² σ²)^k ‖z_0‖² → ∞` whenever `η > 0`. -/
theorem gdaIter_bilin_divergence_exact {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : IsFullRankBilinear A) (η : ℝ) (k : ℕ) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) (σ : ℝ),
      0 < σ ∧ (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧
      let p := gdaIter (bilinGradX A) (bilinGradY A) η x₀ y₀ k
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = (1 + η ^ 2 * σ ^ 2) ^ k * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
  have hsys := (bilinSingularSystem hA).2
  set σ := (bilinSingularSystem hA).1
  set u := hsys.2.2.choose
  set v := hsys.2.2.choose_spec.choose
  have hspec := hsys.2.2.choose_spec.choose_spec
  let j₀ : Fin m := ⟨0, hA.m_pos⟩
  have hnorm_u : ‖u j₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hspec.1 j₀ j₀, ite_eq_left rfl]
  have hu_ne : u j₀ ≠ 0 := by
    intro h; rw [h, norm_zero, zero_pow two_ne_zero] at hnorm_u; norm_num at hnorm_u
  refine ⟨u j₀, 0, σ j₀, hsys.1 j₀, Or.inl hu_ne, ?_⟩
  have hAv_j₀ : A.toEuclideanLin (v j₀) = σ j₀ • u j₀ := hspec.2.1 j₀
  have hATu_j₀ : Aᵀ.toEuclideanLin (u j₀) = σ j₀ • v j₀ := hspec.2.2 j₀
  have hseq : ∀ t : ℕ, ∃ a b : ℝ,
      gdaIter (bilinGradX A) (bilinGradY A) η (u j₀) 0 t = (a • u j₀, b • v j₀) ∧
      a ^ 2 + b ^ 2 = (1 + η ^ 2 * σ j₀ ^ 2) ^ t := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, 0, ?_, by norm_num⟩
      simp [gdaIter_zero]
    | succ t ih =>
      rcases ih with ⟨a, b, hit, hsq⟩
      refine ⟨a - η * σ j₀ * b, b + η * σ j₀ * a, ?_, ?_⟩
      · have hstep : gdaIter (bilinGradX A) (bilinGradY A) η (u j₀) 0 (t + 1) =
            gdaStep (bilinGradX A) (bilinGradY A) η (a • u j₀, b • v j₀) := by
          rw [gdaIter_succ, hit]
        rw [hstep, gdaStep_apply]
        simp only [bilinGradX_apply, bilinGradY_apply, map_smul, hAv_j₀, hATu_j₀, smul_smul]
        refine Prod.ext ?_ ?_ <;> module
      · calc
          (a - η * σ j₀ * b) ^ 2 + (b + η * σ j₀ * a) ^ 2
              = (1 + η ^ 2 * σ j₀ ^ 2) * (a ^ 2 + b ^ 2) := by ring
          _ = (1 + η ^ 2 * σ j₀ ^ 2) * (1 + η ^ 2 * σ j₀ ^ 2) ^ t := by rw [hsq]
          _ = (1 + η ^ 2 * σ j₀ ^ 2) ^ (t + 1) := (pow_succ' _ _).symm
  rcases hseq k with ⟨a, b, hk, hsq⟩
  dsimp only
  have hp1 : ‖(gdaIter (bilinGradX A) (bilinGradY A) η (u j₀) 0 k).1‖ ^ 2 = a ^ 2 := by
    rw [hk]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_u, mul_one]
  have hp2 : ‖(gdaIter (bilinGradX A) (bilinGradY A) η (u j₀) 0 k).2‖ ^ 2 = b ^ 2 := by
    rw [hk]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, v.norm_eq_one j₀, one_pow, mul_one]
  have h0norm : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 0 := by simp
  rw [hp1, hp2, h0norm, hnorm_u, add_zero, mul_one, hsq]

/-- **Intended-domain witness for bilinear DGDA**: the `2 × 2` nonsingular identity matrix
`(1 : Matrix (Fin 2) (Fin 2) ℝ)` satisfies `IsFullRankBilinear` (`m = n = 2 > 0`, `rank = 2`),
jointly satisfying all hypotheses of `dgdaIter_bilin_square_optimal_rate`. -/
theorem bilin_twoDim_witness : IsFullRankBilinear (1 : Matrix (Fin 2) (Fin 2) ℝ) where
  m_pos := by decide
  m_le_n := le_rfl
  full_rank := by simp

/-- **Joint intended-domain witness for Theorem 1 (`dgdaIter_bilin_square_optimal_rate`)**:
on `(1 : Matrix (Fin 2) (Fin 2) ℝ)`, DGDA with optimal parameters `ρ = 1 / 2` and
`η = 1 / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖` converges geometrically to the unique saddle point
`(0, 0)`. -/
theorem bilin_twoDim_dgda_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let rOpt := dgdaBilinOptRate (bilinCondNum A.minSingularValue ‖A‖)
    rOpt ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ β > 0, ∀ (x₀ xhat₀ y₀ yhat₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        dgdaLyapunov
            (dgdaIter (bilinGradX A) (bilinGradY A) (1 / ‖A‖) (1 / 2)
              x₀ xhat₀ y₀ yhat₀ k) 0 0 ≤
          β * rOpt ^ k * dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) 0 0 :=
  dgdaIter_bilin_square_optimal_rate bilin_twoDim_witness

end Remarks

end Papers.arxiv_2403_09090
