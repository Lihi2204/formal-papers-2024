module

/- Source paper attribution (adapted work):
   Adapted from: Fatma Kılınç-Karzan and Shengding Sun, "On the strength of Burer's lifted
   convex relaxation to quadratic programming with ball constraints", arXiv:2407.14992 (v1),
   https://arxiv.org/abs/2407.14992v1 (DOI: 10.1007/s10107-025-02278-1). Copyright (c) 2024
   Fatma Kılınç-Karzan and Shengding Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import Papers.arxiv_2407_14992.Defs

/-!
# Kronecker RLT Lemmas and Moment-Matrix Dominance Engine

This module formalizes the affine Kronecker RLT decomposition, the block-slice sum-of-squares
lower bound on Kronecker products of arrow matrices (and its Appendix A proof), and the
Lorentz-to-moment-matrix positive-semidefiniteness engine underlying the domination of Kronecker
RLT inequalities by Burer's two-ball cone in `arXiv:2407.14992v1`.

## Main declarations

- `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_eq`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_sub_eq`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one`,
  `Papers.arxiv_2407_14992.homogKroneckerRLTTwo_sum_outerSelf_liftVec_one`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_ne_of_sum_ne_one_witness`.
- `Papers.arxiv_2407_14992.kronSliceVec`, `Papers.arxiv_2407_14992.kronSliceScalar`,
  `Papers.arxiv_2407_14992.dotProduct_ballArrow_mulVec_slice_unscaled`,
  `Papers.arxiv_2407_14992.dotProduct_ballArrow_mulVec_slice`,
  `Papers.arxiv_2407_14992.dotProduct_kronecker_ballArrow_eq`,
  `Papers.arxiv_2407_14992.dotProduct_kronecker_ballArrow_ge`.
- `Papers.arxiv_2407_14992.burerAct_burerBallVecSingle_outerSelf_liftVec_one`,
  `Papers.arxiv_2407_14992.burerAct_burerBallVecSingle_sum_outerSelf`,
  `Papers.arxiv_2407_14992.kronMomentMatrix`,
  `Papers.arxiv_2407_14992.posSemidef_kronMomentMatrix_of_lorentz`,
  `Papers.arxiv_2407_14992.posSemidef_kronMomentMatrix_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.sum_norm_add_sq_nonneg_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.sum_norm_scaled_shift_sq_nonneg_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.posSemidef_sum_kronecker_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_burerAct_mem`.

## Source correspondence

Formalizes Section 3.3 (`main2.4.tex:317-461`) and Appendix A (`main2.4.tex:660-707`) of
`main2.4.tex` (`arXiv:2407.14992v1`):
- Lemma 2 (`main2.4.tex:340-345`): `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_eq`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_sub_eq`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one`,
  `Papers.arxiv_2407_14992.homogKroneckerRLTTwo_sum_outerSelf_liftVec_one`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_ne_of_sum_ne_one_witness`.
- Lemma 3 (`main2.4.tex:353-364`) and Appendix A (`main2.4.tex:660-707`):
  `Papers.arxiv_2407_14992.kronSliceVec`, `Papers.arxiv_2407_14992.kronSliceScalar`,
  `Papers.arxiv_2407_14992.dotProduct_ballArrow_mulVec_slice_unscaled`,
  `Papers.arxiv_2407_14992.dotProduct_ballArrow_mulVec_slice`,
  `Papers.arxiv_2407_14992.dotProduct_kronecker_ballArrow_eq`,
  `Papers.arxiv_2407_14992.dotProduct_kronecker_ballArrow_ge`.
- Theorem 5 (`main2.4.tex:348-350`), Eq. (10) (`main2.4.tex:456-459`, algebraic PSD engine):
  `Papers.arxiv_2407_14992.burerAct_burerBallVecSingle_outerSelf_liftVec_one`,
  `Papers.arxiv_2407_14992.burerAct_burerBallVecSingle_sum_outerSelf`,
  `Papers.arxiv_2407_14992.moment_bounds_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.kronMomentMatrix`,
  `Papers.arxiv_2407_14992.posSemidef_kronMomentMatrix_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.sum_norm_add_sq_nonneg_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.sum_norm_scaled_shift_sq_nonneg_of_burerAct_mem`,
  `Papers.arxiv_2407_14992.posSemidef_sum_kronecker_of_burerAct_mem`.

## Formalization Notes

In `arXiv:2407.14992v1`, Lemma 2 (`main2.4.tex:340-345`) states for arbitrary real weights
$\alpha_1, \dots, \alpha_r \in \mathbb{R}$ that
$\mathcal{K}(\sum_{i=1}^r \alpha_i x_i x_i^\top, \sum_{i=1}^r \alpha_i x_i) =
\sum_{i=1}^r \alpha_i (\mathcal{A}_2(x_i) \otimes \mathcal{A}_1(x_i))$ (written with $x$ in place
of $x_i$ on the right-hand side). Because $\mathcal{K}(X, x)$ is inhomogeneous affine in $(X, x)$,
the difference between the two sides equals
$(1 - \sum_{i=1}^r \alpha_i)(\mathcal{A}_2(0) \otimes \mathcal{A}_1(0))$
(`Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_sub_eq`); the unhomogenized equality holds
when $\sum_{i=1}^r \alpha_i = 1$
(`Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one`) and does not hold for
general unnormalized weights
(`Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_ne_of_sum_ne_one_witness`), whereas the
homogenized linear operator satisfies the identity without normalization
(`Papers.arxiv_2407_14992.homogKroneckerRLTTwo_sum_outerSelf_liftVec_one`). In the proof of
Theorem 5 (`main2.4.tex:371-461`), positive ray weights $\alpha_i > 0$ can be normalized to satisfy
$\sum_{i=1}^r \alpha_i = 1$, so the main results are unaffected. Likewise, Lemma 3
(`main2.4.tex:353-364` and `main2.4.tex:660-707`) divides by $r_1$ and $r_2$, so
`dotProduct_ballArrow_mulVec_slice`, `dotProduct_kronecker_ballArrow_eq`, and
`dotProduct_kronecker_ballArrow_ge` require `0 < r₁` and `0 < r₂`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2407_14992

/-! ### 1. Affine Kronecker RLT identity, remainder formula, and unnormalized witness -/

section KroneckerEquivalence
variable {n r : ℕ}

/-- General affine decomposition of `kroneckerRLTTwo` on weighted sums of rank-one pairs: for any
`x : Fin r → EuclideanSpace ℝ (Fin n)` and `α : Fin r → ℝ`, evaluating `kroneckerRLTTwo` at
`(∑ i, α i • outerSelf (x i), ∑ i, α i • x i)` yields the weighted sum of Kronecker products plus
the affine remainder `(1 - ∑ i, α i) • (ballArrow 0 c₂ r₂ ⊗ₖ ballArrow 0 c₁ r₁)`. -/
theorem kroneckerRLTTwo_sum_outerSelf_eq
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (α : Fin r → ℝ) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂
        (∑ i, α i • Matrix.SymmFrobenius.outerSelf (x i)) (∑ i, α i • x i) =
      ∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) +
        (1 - ∑ i, α i) • (ballArrow 0 c₂ r₂ ⊗ₖ ballArrow 0 c₁ r₁) := by
  let Z₀ : Matrix.SymmFrobenius (Fin (n + 2)) :=
    (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) 0 1)) +
      (1 - ∑ i, α i) • Matrix.SymmFrobenius.outerSelf (liftVec 0 0 1)
  have hZ₀ : Z₀.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1 := by
    simp only [Z₀, map_add, map_sum, map_smul, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, liftVec_natAdd_one,
      smul_eq_mul, mul_one]
    ring
  have hX : projX Z₀ = ∑ i, α i • Matrix.SymmFrobenius.outerSelf (x i) := by
    simp [Z₀, map_sum]
  have hx : projx Z₀ = ∑ i, α i • x i := by
    simp [Z₀, map_sum]
  rw [← hX, ← hx, ← homogKroneckerRLTTwo_eq_kroneckerRLTTwo c₁ r₁ c₂ r₂ hZ₀]
  simp [Z₀, map_sum]

/-- Affine remainder formula for `kroneckerRLTTwo` on weighted sums of rank-one pairs: the
difference from the linear combination of Kronecker products equals
`(1 - ∑ i, α i) • (ballArrow 0 c₂ r₂ ⊗ₖ ballArrow 0 c₁ r₁)`. -/
theorem kroneckerRLTTwo_sum_outerSelf_sub_eq
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (α : Fin r → ℝ) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂
        (∑ i, α i • Matrix.SymmFrobenius.outerSelf (x i)) (∑ i, α i • x i) -
      ∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) =
      (1 - ∑ i, α i) • (ballArrow 0 c₂ r₂ ⊗ₖ ballArrow 0 c₁ r₁) := by
  rw [kroneckerRLTTwo_sum_outerSelf_eq, add_sub_cancel_left]

/-- Affine-combination identity for `kroneckerRLTTwo` over `Fin r`: when `∑ i, α i = 1`,
`kroneckerRLTTwo` commutes with `α`-weighted combinations of `(outerSelf (x i), x i)`. -/
theorem kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (α : Fin r → ℝ) (hα : ∑ i, α i = 1) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂
        (∑ i, α i • Matrix.SymmFrobenius.outerSelf (x i)) (∑ i, α i • x i) =
      ∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) :=
  kroneckerRLTTwo_sum_outerSelf_of_sum_eq_one Finset.univ c₁ r₁ c₂ r₂ α x hα

/-- Unrestricted linear identity for `homogKroneckerRLTTwo` on any linear combination of lifted
rank-one matrices `outerSelf (liftVec (x i) (t i) 1)` with arbitrary weights `α : Fin r → ℝ`. -/
theorem homogKroneckerRLTTwo_sum_outerSelf_liftVec_one
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (t α : Fin r → ℝ) :
    homogKroneckerRLTTwo c₁ r₁ c₂ r₂
        (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (t i) 1)) =
      ∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) := by
  simp [map_sum]

end KroneckerEquivalence

/-- Concrete counterexample on `Fin 1` with nonempty two-ball intersection
(`c₁ = 0`, `r₁ = 1`, `c₂ = (1)`, `r₂ = 1`, witnessed by `(1 / 2)`) showing that for unnormalized
weights (`r = 1`, `x = ![(1 / 2)]`, `α = ![2]`), `kroneckerRLTTwo` at the weighted sum does not
equal the weighted sum of Kronecker products of arrow matrices. -/
theorem kroneckerRLTTwo_sum_outerSelf_ne_of_sum_ne_one_witness :
    WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈
        ballConstraintSet ![0, WithLp.toLp 2 ![(1 : ℝ)]] ![1, 1] ∧
      (ballConstraintSet ![0, WithLp.toLp 2 ![(1 : ℝ)]] ![1, 1]).Nonempty ∧
      kroneckerRLTTwo (0 : EuclideanSpace ℝ (Fin 1)) 1 (WithLp.toLp 2 ![1]) 1
          (∑ i : Fin 1, (![(2 : ℝ)] i) •
            Matrix.SymmFrobenius.outerSelf (![WithLp.toLp 2 ![(1 / 2 : ℝ)]] i))
          (∑ i : Fin 1, (![(2 : ℝ)] i) • (![WithLp.toLp 2 ![(1 / 2 : ℝ)]] i)) ≠
        ∑ i : Fin 1, (![(2 : ℝ)] i) •
          (ballArrow (![WithLp.toLp 2 ![(1 / 2 : ℝ)]] i) (WithLp.toLp 2 ![1]) 1 ⊗ₖ
            ballArrow (![WithLp.toLp 2 ![(1 / 2 : ℝ)]] i) 0 1) := by
  let c₁ : EuclideanSpace ℝ (Fin 1) := 0
  let c₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![(1 / 2 : ℝ)]]
  let α : Fin 1 → ℝ := ![(2 : ℝ)]
  have hx₀ : WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈ ballConstraintSet ![c₁, c₂] ![1, 1] := by
    rw [mem_ballConstraintSet_iff]; intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [c₁, WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [c₂, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      norm_num
  refine ⟨hx₀, ⟨WithLp.toLp 2 ![(1 / 2 : ℝ)], hx₀⟩, fun h ↦ ?_⟩
  have hsub : (1 - ∑ i, α i) • (ballArrow 0 c₂ 1 ⊗ₖ ballArrow 0 c₁ 1) = 0 := by
    rw [← kroneckerRLTTwo_sum_outerSelf_sub_eq c₁ 1 c₂ 1 x α, sub_eq_zero]; exact h
  have hentry := congrFun (congrFun hsub (Fin.last 1, Fin.last 1)) (Fin.last 1, Fin.last 1)
  simp only [α, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, ballArrow_last_last, smul_eq_mul, Matrix.zero_apply] at hentry
  norm_num at hentry

/-! ### 2. Slice projections and Kronecker arrow quadratic-form lower bound -/

section CompareKron
variable {n : ℕ}

/-- Spatial `j`-th slice `v^j ∈ EuclideanSpace ℝ (Fin n)` of `𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ`,
sending `k : Fin n` to `𝒱 (j, k.castSucc)`. -/
@[nolint defsWithUnderscore]
def kronSliceVec (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ 𝒱 (j, k.castSucc)

lemma kronSliceVec_def (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    kronSliceVec 𝒱 j = WithLp.toLp 2 fun k ↦ 𝒱 (j, k.castSucc) := by rfl

@[simp, grind =] lemma kronSliceVec_apply (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (k : Fin n) :
    kronSliceVec 𝒱 j k = 𝒱 (j, k.castSucc) := by rfl

/-- Scalar `j`-th slice `b_j ∈ ℝ` of `𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ`, equal to
`𝒱 (j, Fin.last n)`. -/
@[nolint defsWithUnderscore]
def kronSliceScalar (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  𝒱 (j, Fin.last n)

lemma kronSliceScalar_def (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    kronSliceScalar 𝒱 j = 𝒱 (j, Fin.last n) := by rfl

/-- Unscaled bilinear expansion of `(v^i, b_i)ᵀ ballArrow x c₁ r₁ (v^j, b_j)` for slices `i` and
`j` of `𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ`. -/
theorem dotProduct_ballArrow_mulVec_slice_unscaled
    (x c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    (fun p ↦ 𝒱 (i, p)) ⬝ᵥ (ballArrow x c₁ r₁ *ᵥ fun q ↦ 𝒱 (j, q)) =
      r₁ * inner ℝ (kronSliceVec 𝒱 i) (kronSliceVec 𝒱 j) +
        kronSliceScalar 𝒱 i * inner ℝ (kronSliceVec 𝒱 j) (x - c₁) +
        kronSliceScalar 𝒱 j * inner ℝ (kronSliceVec 𝒱 i) (x - c₁) +
        r₁ * kronSliceScalar 𝒱 i * kronSliceScalar 𝒱 j := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, ballArrow_castSucc_castSucc,
    ballArrow_castSucc_last, ballArrow_last_castSucc, ballArrow_last_last, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, kronSliceVec_apply, kronSliceScalar_def, PiLp.sub_apply]
  have hsum :
      ∑ k : Fin n, 𝒱 (i, k.castSucc) *
          (r₁ * 𝒱 (j, k.castSucc) + (x k - c₁ k) * 𝒱 (j, Fin.last n)) =
        r₁ * (∑ k : Fin n, 𝒱 (j, k.castSucc) * 𝒱 (i, k.castSucc)) +
          𝒱 (j, Fin.last n) * ∑ k : Fin n, (x k - c₁ k) * 𝒱 (i, k.castSucc) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Completed-square bilinear identity for `(v^i, b_i)ᵀ ballArrow x c₁ r₁ (v^j, b_j)` when
`0 < r₁`. -/
theorem dotProduct_ballArrow_mulVec_slice {r₁ : ℝ} (hr₁ : 0 < r₁)
    (x c₁ : EuclideanSpace ℝ (Fin n)) (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    (fun p ↦ 𝒱 (i, p)) ⬝ᵥ (ballArrow x c₁ r₁ *ᵥ fun q ↦ 𝒱 (j, q)) =
      (1 / r₁) *
        (inner ℝ (r₁ • kronSliceVec 𝒱 i + kronSliceScalar 𝒱 i • (x - c₁))
            (r₁ • kronSliceVec 𝒱 j + kronSliceScalar 𝒱 j • (x - c₁)) +
          kronSliceScalar 𝒱 i * kronSliceScalar 𝒱 j * (r₁ ^ 2 - ‖x - c₁‖ ^ 2)) := by
  have hr₁_ne : r₁ ≠ 0 := hr₁.ne'
  rw [dotProduct_ballArrow_mulVec_slice_unscaled]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (x - c₁)]
  field_simp
  ring

private lemma dotProduct_kronecker_mulVec {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ ℝ) (B : Matrix m₂ m₂ ℝ) (𝒱 : m₁ × m₂ → ℝ) :
    𝒱 ⬝ᵥ ((A ⊗ₖ B) *ᵥ 𝒱) =
      ∑ i : m₁, ∑ j : m₁, A i j * ((fun p ↦ 𝒱 (i, p)) ⬝ᵥ (B *ᵥ fun q ↦ 𝒱 (j, q))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ p : m₂, 𝒱 (i, p) * ∑ j : m₁, ∑ q : m₂, A i j * B p q * 𝒱 (j, q)
    _ = ∑ p : m₂, ∑ j : m₁, 𝒱 (i, p) * ∑ q : m₂, A i j * B p q * 𝒱 (j, q) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : m₁, ∑ p : m₂, 𝒱 (i, p) * ∑ q : m₂, A i j * B p q * 𝒱 (j, q) := Finset.sum_comm
    _ = ∑ j : m₁, A i j * ∑ p : m₂, 𝒱 (i, p) * ∑ q : m₂, B p q * 𝒱 (j, q) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_ballArrow_symm_quad (x c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (F : Fin (n + 1) → Fin (n + 1) → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ballArrow x c₂ r₂ i j * F i j =
      r₂ * (∑ i : Fin (n + 1), F i i) +
        2 * ∑ k : Fin n, (x k - c₂ k) * F k.castSucc (Fin.last n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, ballArrow_castSucc_castSucc, ballArrow_castSucc_last,
    ballArrow_last_castSucc, ballArrow_last_last, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  have hsymm : ∑ l : Fin n, (x l - c₂ l) * F (Fin.last n) l.castSucc =
      ∑ k : Fin n, (x k - c₂ k) * F k.castSucc (Fin.last n) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hF]
  rw [← Finset.mul_sum, hsymm]
  ring

private lemma vector_arrow_sos_eq (d : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    r₂ ^ 2 * (∑ i : Fin (n + 1), ‖u i‖ ^ 2) +
        2 * r₂ * (∑ k : Fin n, d k * inner ℝ (u k.castSucc) (u (Fin.last n))) =
      (r₂ ^ 2 - ‖d‖ ^ 2) * ‖u (Fin.last n)‖ ^ 2 +
        ∑ k : Fin n, ‖r₂ • u k.castSucc + d k • u (Fin.last n)‖ ^ 2 := by
  have hexp : ∀ k : Fin n,
      ‖r₂ • u k.castSucc + d k • u (Fin.last n)‖ ^ 2 =
        r₂ ^ 2 * ‖u k.castSucc‖ ^ 2 +
          2 * r₂ * (d k * inner ℝ (u k.castSucc) (u (Fin.last n))) +
          d k ^ 2 * ‖u (Fin.last n)‖ ^ 2 := fun k ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hd : ‖d‖ ^ 2 = ∑ k : Fin n, d k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd,
    Fin.sum_univ_castSucc]
  ring

private lemma scalar_arrow_sos_eq (d : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (b : Fin (n + 1) → ℝ) :
    r₂ ^ 2 * (∑ i : Fin (n + 1), b i ^ 2) +
        2 * r₂ * (∑ k : Fin n, d k * (b k.castSucc * b (Fin.last n))) =
      (r₂ ^ 2 - ‖d‖ ^ 2) * b (Fin.last n) ^ 2 +
        ∑ k : Fin n, (r₂ * b k.castSucc + d k * b (Fin.last n)) ^ 2 := by
  have hexp : ∀ k : Fin n,
      (r₂ * b k.castSucc + d k * b (Fin.last n)) ^ 2 =
        r₂ ^ 2 * b k.castSucc ^ 2 + 2 * r₂ * (d k * (b k.castSucc * b (Fin.last n))) +
          d k ^ 2 * b (Fin.last n) ^ 2 := fun _ ↦ by ring
  have hd : ‖d‖ ^ 2 = ∑ k : Fin n, d k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd,
    Fin.sum_univ_castSucc]
  ring

/-- Exact sum-of-squares decomposition of `𝒱 ⬝ᵥ ((ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁) *ᵥ 𝒱)`
for `0 < r₁` and `0 < r₂`. -/
theorem dotProduct_kronecker_ballArrow_eq
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝒱 ⬝ᵥ ((ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁) *ᵥ 𝒱) =
      (1 / (r₁ * r₂)) * (r₂ ^ 2 - ‖x - c₂‖ ^ 2) *
          ‖r₁ • kronSliceVec 𝒱 (Fin.last n) + kronSliceScalar 𝒱 (Fin.last n) • (x - c₁)‖ ^ 2 +
        (1 / (r₁ * r₂)) * (∑ k : Fin n,
          ‖r₂ • (r₁ • kronSliceVec 𝒱 k.castSucc + kronSliceScalar 𝒱 k.castSucc • (x - c₁)) +
            (x k - c₂ k) •
              (r₁ • kronSliceVec 𝒱 (Fin.last n) +
                kronSliceScalar 𝒱 (Fin.last n) • (x - c₁))‖ ^ 2) +
        ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / (r₁ * r₂)) *
          ((r₂ ^ 2 - ‖x - c₂‖ ^ 2) * kronSliceScalar 𝒱 (Fin.last n) ^ 2 +
            ∑ k : Fin n,
              (r₂ * kronSliceScalar 𝒱 k.castSucc +
                (x k - c₂ k) * kronSliceScalar 𝒱 (Fin.last n)) ^ 2) := by
  have hr₁_ne : r₁ ≠ 0 := hr₁.ne'
  have hr₂_ne : r₂ ≠ 0 := hr₂.ne'
  let u : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ r₁ • kronSliceVec 𝒱 i + kronSliceScalar 𝒱 i • (x - c₁)
  let b : Fin (n + 1) → ℝ := kronSliceScalar 𝒱
  have hF_symm : ∀ i j : Fin (n + 1),
      (fun p ↦ 𝒱 (i, p)) ⬝ᵥ (ballArrow x c₁ r₁ *ᵥ fun q ↦ 𝒱 (j, q)) =
        (fun p ↦ 𝒱 (j, p)) ⬝ᵥ (ballArrow x c₁ r₁ *ᵥ fun q ↦ 𝒱 (i, q)) := fun i j ↦ by
    rw [dotProduct_ballArrow_mulVec_slice_unscaled, dotProduct_ballArrow_mulVec_slice_unscaled,
      real_inner_comm (kronSliceVec 𝒱 i) (kronSliceVec 𝒱 j)]
    ring
  rw [dotProduct_kronecker_mulVec, sum_ballArrow_symm_quad x c₂ r₂ _ hF_symm]
  simp only [dotProduct_ballArrow_mulVec_slice hr₁ x c₁ 𝒱, real_inner_self_eq_norm_sq]
  change r₂ * (∑ i : Fin (n + 1), (1 / r₁) * (‖u i‖ ^ 2 + b i * b i * (r₁ ^ 2 - ‖x - c₁‖ ^ 2))) +
      2 * (∑ k : Fin n, (x k - c₂ k) *
        ((1 / r₁) * (inner ℝ (u k.castSucc) (u (Fin.last n)) +
          b k.castSucc * b (Fin.last n) * (r₁ ^ 2 - ‖x - c₁‖ ^ 2)))) =
    (1 / (r₁ * r₂)) * (r₂ ^ 2 - ‖x - c₂‖ ^ 2) * ‖u (Fin.last n)‖ ^ 2 +
      (1 / (r₁ * r₂)) * (∑ k : Fin n,
        ‖r₂ • u k.castSucc + (x k - c₂ k) • u (Fin.last n)‖ ^ 2) +
      ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / (r₁ * r₂)) *
        ((r₂ ^ 2 - ‖x - c₂‖ ^ 2) * b (Fin.last n) ^ 2 +
          ∑ k : Fin n, (r₂ * b k.castSucc + (x k - c₂ k) * b (Fin.last n)) ^ 2)
  have hv := vector_arrow_sos_eq (x - c₂) r₂ u
  have hs := scalar_arrow_sos_eq (x - c₂) r₂ b
  simp only [PiLp.sub_apply] at hv hs
  have hsplit1 :
      ∑ i : Fin (n + 1), (1 / r₁) * (‖u i‖ ^ 2 + b i * b i * (r₁ ^ 2 - ‖x - c₁‖ ^ 2)) =
        (1 / r₁) * (∑ i : Fin (n + 1), ‖u i‖ ^ 2) +
          ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / r₁) * (∑ i : Fin (n + 1), b i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit2 :
      ∑ k : Fin n, (x k - c₂ k) *
          ((1 / r₁) * (inner ℝ (u k.castSucc) (u (Fin.last n)) +
            b k.castSucc * b (Fin.last n) * (r₁ ^ 2 - ‖x - c₁‖ ^ 2))) =
        (1 / r₁) * (∑ k : Fin n, (x k - c₂ k) * inner ℝ (u k.castSucc) (u (Fin.last n))) +
          ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / r₁) *
            (∑ k : Fin n, (x k - c₂ k) * (b k.castSucc * b (Fin.last n))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit1, hsplit2]
  set V₁ : ℝ := ∑ i : Fin (n + 1), ‖u i‖ ^ 2
  set V₂ : ℝ := ∑ k : Fin n, (x k - c₂ k) * inner ℝ (u k.castSucc) (u (Fin.last n))
  set S₁ : ℝ := ∑ i : Fin (n + 1), b i ^ 2
  set S₂ : ℝ := ∑ k : Fin n, (x k - c₂ k) * (b k.castSucc * b (Fin.last n))
  have hcomb :
      r₂ * ((1 / r₁) * V₁ + ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / r₁) * S₁) +
          2 * ((1 / r₁) * V₂ + ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / r₁) * S₂) =
        (1 / (r₁ * r₂)) * (r₂ ^ 2 * V₁ + 2 * r₂ * V₂) +
          ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / (r₁ * r₂)) * (r₂ ^ 2 * S₁ + 2 * r₂ * S₂) := by
    field_simp; ring
  rw [hcomb, hv, hs]; ring

/-- Lower bound on `𝒱 ⬝ᵥ ((ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁) *ᵥ 𝒱)` in terms of the last
slice `(kronSliceVec 𝒱 (Fin.last n), kronSliceScalar 𝒱 (Fin.last n))` whenever `0 < r₁`, `0 < r₂`,
and either `‖x - c₁‖ = r₁` or `‖x - c₁‖ < r₁ ∧ ‖x - c₂‖ < r₂`. -/
theorem dotProduct_kronecker_ballArrow_ge
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (𝒱 : Fin (n + 1) × Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - c₁‖ = r₁ ∨ (‖x - c₁‖ < r₁ ∧ ‖x - c₂‖ < r₂)) :
    (1 / (r₁ * r₂)) * (r₂ ^ 2 - ‖x - c₂‖ ^ 2) *
        ‖r₁ • kronSliceVec 𝒱 (Fin.last n) + kronSliceScalar 𝒱 (Fin.last n) • (x - c₁)‖ ^ 2 ≤
      𝒱 ⬝ᵥ ((ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁) *ᵥ 𝒱) := by
  rw [dotProduct_kronecker_ballArrow_eq hr₁ hr₂ 𝒱 x]
  have hterm2 : 0 ≤ (1 / (r₁ * r₂)) * (∑ k : Fin n,
      ‖r₂ • (r₁ • kronSliceVec 𝒱 k.castSucc + kronSliceScalar 𝒱 k.castSucc • (x - c₁)) +
        (x k - c₂ k) •
          (r₁ • kronSliceVec 𝒱 (Fin.last n) +
            kronSliceScalar 𝒱 (Fin.last n) • (x - c₁))‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm3 : 0 ≤ ((r₁ ^ 2 - ‖x - c₁‖ ^ 2) / (r₁ * r₂)) *
      ((r₂ ^ 2 - ‖x - c₂‖ ^ 2) * kronSliceScalar 𝒱 (Fin.last n) ^ 2 +
        ∑ k : Fin n,
          (r₂ * kronSliceScalar 𝒱 k.castSucc +
            (x k - c₂ k) * kronSliceScalar 𝒱 (Fin.last n)) ^ 2) := by
    rcases hx with heq | ⟨hlt₁, hlt₂⟩
    · rw [heq, sub_self, zero_div, zero_mul]
    · have hd₁ : 0 ≤ r₁ ^ 2 - ‖x - c₁‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hlt₁.le 2)
      have hd₂ : 0 ≤ r₂ ^ 2 - ‖x - c₂‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hlt₂.le 2)
      exact mul_nonneg (div_nonneg hd₁ (mul_pos hr₁ hr₂).le)
        (add_nonneg (mul_nonneg hd₂ (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

end CompareKron

/-! ### 3. Lorentz-to-moment-matrix algebraic PSD engine -/

section MomentEngine
variable {n r : ℕ}

private lemma sum_liftVec {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n))
    (g h : ι → ℝ) :
    ∑ i ∈ s, liftVec (f i) (g i) (h i) =
      liftVec (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Action of `burerAct n (burerBallVecSingle c₂ r₂)` on a single lifted rank-one matrix
`outerSelf (liftVec x (‖x‖ ^ 2) 1)`. -/
theorem burerAct_burerBallVecSingle_outerSelf_liftVec_one
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    burerAct n (burerBallVecSingle c₂ r₂)
        (Matrix.SymmFrobenius.outerSelf (liftVec x (‖x‖ ^ 2) 1)) =
      (r₂ ^ 2 - ‖x - c₂‖ ^ 2) • liftVec ((2 : ℝ) • x) (‖x‖ ^ 2 - 1) (‖x‖ ^ 2 + 1) := by
  rw [burerAct_outerSelf, real_inner_comm, inner_burerBallVecSingle_liftVec_one,
    burerP_mulVec_liftVec]

/-- Action of `burerAct n (burerBallVecSingle c₂ r₂)` on a weighted sum of lifted rank-one matrices
`∑ i, α i • outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)`. -/
theorem burerAct_burerBallVecSingle_sum_outerSelf
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (α : Fin r → ℝ) :
    burerAct n (burerBallVecSingle c₂ r₂)
        (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) =
      ∑ i, (α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2)) •
        liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1) (‖x i‖ ^ 2 + 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, burerAct_burerBallVecSingle_outerSelf_liftVec_one, smul_smul]

/-- Lorentz-cone membership of `∑ i, (α i * η i) • liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1)
(‖x i‖ ^ 2 + 1)` implies nonnegativity of `∑ i, α i * η i * (‖x i‖ ^ 2 + 1)`, the Cauchy–Schwarz-
type bound `‖∑ i, (α i * η i) • x i‖ ^ 2 ≤ (∑ i, α i * η i) * (∑ i, α i * η i * ‖x i‖ ^ 2)`, and
individual nonnegativity of `∑ i, α i * η i` and `∑ i, α i * η i * ‖x i‖ ^ 2`. -/
theorem moment_bounds_of_sum_liftVec_mem_lorentzConeLast
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α η : Fin r → ℝ}
    (hL : ∑ i, (α i * η i) • liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1) (‖x i‖ ^ 2 + 1) ∈
      lorentzConeLast n) :
    0 ≤ ∑ i, α i * η i * (‖x i‖ ^ 2 + 1) ∧
      ‖∑ i, (α i * η i) • x i‖ ^ 2 ≤ (∑ i, α i * η i) * (∑ i, α i * η i * ‖x i‖ ^ 2) ∧
      0 ≤ ∑ i, α i * η i ∧
      0 ≤ ∑ i, α i * η i * ‖x i‖ ^ 2 := by
  have hvec :
      ∑ i, (α i * η i) • liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1) (‖x i‖ ^ 2 + 1) =
        liftVec ((2 : ℝ) • ∑ i, (α i * η i) • x i)
          ((∑ i, α i * η i * ‖x i‖ ^ 2) - ∑ i, α i * η i)
          ((∑ i, α i * η i * ‖x i‖ ^ 2) + ∑ i, α i * η i) := by
    have hterm : ∀ i : Fin r,
        (α i * η i) • liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1) (‖x i‖ ^ 2 + 1) =
          liftVec ((2 : ℝ) • ((α i * η i) • x i))
            (α i * η i * ‖x i‖ ^ 2 - α i * η i)
            (α i * η i * ‖x i‖ ^ 2 + α i * η i) := fun i ↦ by
      rw [smul_liftVec, smul_comm]
      congr 1 <;> ring
    simp only [hterm, sum_liftVec, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hvec, mem_lorentzConeLast_iff, liftVec_natAdd_one] at hL
  set A : ℝ := ∑ i, α i * η i
  set B : ℝ := ∑ i, α i * η i * ‖x i‖ ^ 2
  set w : EuclideanSpace ℝ (Fin n) := ∑ i, (α i * η i) • x i
  have hBA : 0 ≤ B + A := (norm_nonneg _).trans hL
  have hsum_eq : ∑ i, α i * η i * (‖x i‖ ^ 2 + 1) = B + A := by
    simp only [A, B, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hL 2
  rw [norm_sq_lorentzInit_liftVec, norm_smul, Real.norm_of_nonneg zero_le_two] at hsq
  have hprod : ‖w‖ ^ 2 ≤ A * B := by linarith
  have hAB_nonneg : 0 ≤ A * B := (sq_nonneg ‖w‖).trans hprod
  have hA : 0 ≤ A := by
    by_contra hneg
    nlinarith
  have hB : 0 ≤ B := by
    by_contra hneg
    nlinarith
  exact ⟨hsum_eq ▸ hBA, hprod, hA, hB⟩

/-- Moment inequalities deduced from `burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n`
for `Z = ∑ i, α i • outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)`. -/
theorem moment_bounds_of_burerAct_mem
    {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n) :
    0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * (‖x i‖ ^ 2 + 1) ∧
      ‖∑ i, (α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2)) • x i‖ ^ 2 ≤
        (∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2)) *
          (∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * ‖x i‖ ^ 2) ∧
      0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) ∧
      0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * ‖x i‖ ^ 2 := by
  rw [burerAct_burerBallVecSingle_sum_outerSelf] at hL
  exact moment_bounds_of_sum_liftVec_mem_lorentzConeLast hL

/-- Symmetric `(n + 1) × (n + 1)` moment-like block matrix
`[[ (∑ i, α i * η i) I_n, ∑ i, (α i * η i) • x i ],
  [ (∑ i, (α i * η i) • x i)ᵀ, ∑ i, α i * η i * ‖x i‖ ^ 2 ]]`
associated with weights `α, η : Fin r → ℝ` and points `x : Fin r → EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def kronMomentMatrix (α η : Fin r → ℝ) (x : Fin r → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun p q ↦ Fin.lastCases
    (Fin.lastCases (∑ i, α i * η i * ‖x i‖ ^ 2) (fun l ↦ ∑ i, α i * η i * x i l) q)
    (fun k ↦ Fin.lastCases (∑ i, α i * η i * x i k)
      (fun l ↦ if k = l then ∑ i, α i * η i else 0) q) p

lemma kronMomentMatrix_def (α η : Fin r → ℝ) (x : Fin r → EuclideanSpace ℝ (Fin n)) :
    kronMomentMatrix α η x = Matrix.of fun p q ↦ Fin.lastCases
      (Fin.lastCases (∑ i, α i * η i * ‖x i‖ ^ 2) (fun l ↦ ∑ i, α i * η i * x i l) q)
      (fun k ↦ Fin.lastCases (∑ i, α i * η i * x i k)
        (fun l ↦ if k = l then ∑ i, α i * η i else 0) q) p := by rfl

@[simp, grind =] lemma kronMomentMatrix_castSucc_castSucc (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    kronMomentMatrix α η x k.castSucc l.castSucc =
      if k = l then ∑ i, α i * η i else 0 := by
  simp [kronMomentMatrix]

@[simp, grind =] lemma kronMomentMatrix_castSucc_last (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    kronMomentMatrix α η x k.castSucc (Fin.last n) = ∑ i, α i * η i * x i k := by
  simp [kronMomentMatrix]

@[simp, grind =] lemma kronMomentMatrix_last_castSucc (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    kronMomentMatrix α η x (Fin.last n) l.castSucc = ∑ i, α i * η i * x i l := by
  simp [kronMomentMatrix]

@[simp, grind =] lemma kronMomentMatrix_last_last (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) :
    kronMomentMatrix α η x (Fin.last n) (Fin.last n) = ∑ i, α i * η i * ‖x i‖ ^ 2 := by
  simp [kronMomentMatrix]

/-- `kronMomentMatrix α η x` is symmetric. -/
theorem isSymm_kronMomentMatrix (α η : Fin r → ℝ) (x : Fin r → EuclideanSpace ℝ (Fin n)) :
    (kronMomentMatrix α η x).IsSymm := by
  ext p q
  refine Fin.lastCases ?_ (fun k ↦ ?_) p <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q <;>
    simp only [Matrix.transpose_apply, kronMomentMatrix_last_last, kronMomentMatrix_last_castSucc,
      kronMomentMatrix_castSucc_last, kronMomentMatrix_castSucc_castSucc]
  by_cases h : k = l <;> simp [h, eq_comm]

/-- Block quadratic-form expansion of `y ⬝ᵥ (kronMomentMatrix α η x *ᵥ y)`. -/
theorem dotProduct_kronMomentMatrix_mulVec (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (y : Fin (n + 1) → ℝ) :
    y ⬝ᵥ (kronMomentMatrix α η x *ᵥ y) =
      (∑ i, α i * η i) * ‖(WithLp.toLp 2 fun k ↦ y k.castSucc : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        2 * y (Fin.last n) *
          inner ℝ (∑ i, (α i * η i) • x i)
            (WithLp.toLp 2 fun k ↦ y k.castSucc : EuclideanSpace ℝ (Fin n)) +
        (∑ i, α i * η i * ‖x i‖ ^ 2) * y (Fin.last n) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, kronMomentMatrix_castSucc_castSucc,
    kronMomentMatrix_castSucc_last, kronMomentMatrix_last_castSucc, kronMomentMatrix_last_last,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Real.norm_eq_abs, sq_abs]
  have htop :
      ∑ k : Fin n, y k.castSucc *
          ((∑ i, α i * η i) * y k.castSucc + (∑ i, α i * (η i * x i k)) * y (Fin.last n)) =
        (∑ i, α i * η i) * (∑ k : Fin n, y k.castSucc ^ 2) +
          y (Fin.last n) * ∑ k : Fin n, y k.castSucc * ∑ i, α i * (η i * x i k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbot :
      ∑ l : Fin n, (∑ i, α i * (η i * x i l)) * y l.castSucc =
        ∑ k : Fin n, y k.castSucc * ∑ i, α i * (η i * x i k) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [htop, hbot]
  ring

/-- Weighted norm-square identity for `y ⬝ᵥ (kronMomentMatrix α η x *ᵥ y)`: for `u k = y k.castSucc`
and `s = y (Fin.last n)`, the quadratic form equals `∑ i, α i * η i * ‖u + s • x i‖ ^ 2`. -/
theorem dotProduct_kronMomentMatrix_mulVec_eq_sum_norm_sq (α η : Fin r → ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin n)) (y : Fin (n + 1) → ℝ) :
    y ⬝ᵥ (kronMomentMatrix α η x *ᵥ y) =
      ∑ i, α i * η i *
        ‖(WithLp.toLp 2 fun k ↦ y k.castSucc : EuclideanSpace ℝ (Fin n)) +
          y (Fin.last n) • x i‖ ^ 2 := by
  rw [dotProduct_kronMomentMatrix_mulVec]
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ y k.castSucc
  set s : ℝ := y (Fin.last n)
  have hexp : ∀ i : Fin r,
      α i * η i * ‖u + s • x i‖ ^ 2 =
        (α i * η i) * ‖u‖ ^ 2 + 2 * s * inner ℝ ((α i * η i) • x i) u +
          (α i * η i * ‖x i‖ ^ 2) * s ^ 2 := fun i ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm u (x i)]
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner]

/-- `kronMomentMatrix α η x` is positive semidefinite whenever `0 ≤ ∑ i, α i * η i`,
`0 ≤ ∑ i, α i * η i * ‖x i‖ ^ 2`, and
`‖∑ i, (α i * η i) • x i‖ ^ 2 ≤ (∑ i, α i * η i) * (∑ i, α i * η i * ‖x i‖ ^ 2)`. -/
theorem posSemidef_kronMomentMatrix_of_bounds {α η : Fin r → ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)}
    (hA : 0 ≤ ∑ i, α i * η i) (hB : 0 ≤ ∑ i, α i * η i * ‖x i‖ ^ 2)
    (hw : ‖∑ i, (α i * η i) • x i‖ ^ 2 ≤ (∑ i, α i * η i) * (∑ i, α i * η i * ‖x i‖ ^ 2)) :
    (kronMomentMatrix α η x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_kronMomentMatrix α η x)) fun y ↦ ?_
  rw [star_trivial, dotProduct_kronMomentMatrix_mulVec]
  set A : ℝ := ∑ i, α i * η i
  set B : ℝ := ∑ i, α i * η i * ‖x i‖ ^ 2
  set w : EuclideanSpace ℝ (Fin n) := ∑ i, (α i * η i) • x i
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ y k.castSucc
  set s : ℝ := y (Fin.last n)
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hw0 : w = 0 := by
      have h0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [hw, hA0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    rw [← hA0, hw0, inner_zero_left]
    nlinarith [mul_nonneg hB (sq_nonneg s)]
  · have hA_ne : A ≠ 0 := hA_pos.ne'
    have hsq_u : ‖A • u + s • w‖ ^ 2 =
        A ^ 2 * ‖u‖ ^ 2 + 2 * A * s * inner ℝ w u + s ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, real_inner_comm u w]
      simp only [RCLike.conj_to_real]
      ring
    have hid : A * ‖u‖ ^ 2 + 2 * s * inner ℝ w u + B * s ^ 2 =
        A⁻¹ * ‖A • u + s • w‖ ^ 2 + A⁻¹ * (A * B - ‖w‖ ^ 2) * s ^ 2 := by
      rw [hsq_u]
      field_simp
      ring
    rw [hid]
    have hdiff : 0 ≤ A * B - ‖w‖ ^ 2 := sub_nonneg.mpr hw
    positivity

/-- Positive semidefiniteness of `kronMomentMatrix α η x` when the lifted vector sum lies in
`lorentzConeLast n`. -/
theorem posSemidef_kronMomentMatrix_of_lorentz {α η : Fin r → ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)}
    (hL : ∑ i, (α i * η i) • liftVec ((2 : ℝ) • x i) (‖x i‖ ^ 2 - 1) (‖x i‖ ^ 2 + 1) ∈
      lorentzConeLast n) :
    (kronMomentMatrix α η x).PosSemidef := by
  obtain ⟨-, hw, hA, hB⟩ := moment_bounds_of_sum_liftVec_mem_lorentzConeLast hL
  exact posSemidef_kronMomentMatrix_of_bounds hA hB hw

/-- Positive semidefiniteness of `kronMomentMatrix α (fun i ↦ r₂ ^ 2 - ‖x i - c₂‖ ^ 2) x` when
`burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n`. -/
theorem posSemidef_kronMomentMatrix_of_burerAct_mem
    {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n) :
    (kronMomentMatrix α (fun i ↦ r₂ ^ 2 - ‖x i - c₂‖ ^ 2) x).PosSemidef := by
  rw [burerAct_burerBallVecSingle_sum_outerSelf] at hL
  exact posSemidef_kronMomentMatrix_of_lorentz hL

/-- Evaluating a positive-semidefinite `kronMomentMatrix α η x` on `(u, s)` yields
`0 ≤ ∑ i, α i * η i * ‖u + s • x i‖ ^ 2` for all `u : EuclideanSpace ℝ (Fin n)` and `s : ℝ`. -/
theorem sum_norm_add_smul_sq_nonneg_of_posSemidef {α η : Fin r → ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} (hM : (kronMomentMatrix α η x).PosSemidef)
    (u : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    0 ≤ ∑ i, α i * η i * ‖u + s • x i‖ ^ 2 := by
  let y : Fin (n + 1) → ℝ := Fin.lastCases s u.ofLp
  have hy := hM.dotProduct_mulVec_nonneg y
  rw [star_trivial, dotProduct_kronMomentMatrix_mulVec_eq_sum_norm_sq] at hy
  have hu : (WithLp.toLp 2 fun k ↦ y k.castSucc : EuclideanSpace ℝ (Fin n)) = u := by
    ext k; simp [y]
  have hs : y (Fin.last n) = s := by simp [y]
  rwa [hu, hs] at hy

/-- Nonnegativity `0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * ‖v + x i‖ ^ 2` for all
`v : EuclideanSpace ℝ (Fin n)` when
`burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n`. -/
theorem sum_norm_add_sq_nonneg_of_burerAct_mem
    {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * ‖v + x i‖ ^ 2 := by
  simpa only [one_smul] using
    sum_norm_add_smul_sq_nonneg_of_posSemidef (posSemidef_kronMomentMatrix_of_burerAct_mem hL) v 1

/-- Nonnegativity
`0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) * ‖r₁ • v_last + b_last • (x i - c₁)‖ ^ 2`
for all `v_last : EuclideanSpace ℝ (Fin n)` and `b_last : ℝ` when
`burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n`. -/
theorem sum_norm_scaled_shift_sq_nonneg_of_burerAct_mem
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n)
    (v_last : EuclideanSpace ℝ (Fin n)) (b_last : ℝ) :
    0 ≤ ∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) *
      ‖r₁ • v_last + b_last • (x i - c₁)‖ ^ 2 := by
  have h := sum_norm_add_smul_sq_nonneg_of_posSemidef
    (posSemidef_kronMomentMatrix_of_burerAct_mem hL) (r₁ • v_last - b_last • c₁) b_last
  have hshift : ∀ i : Fin r,
      (r₁ • v_last - b_last • c₁) + b_last • x i = r₁ • v_last + b_last • (x i - c₁) :=
    fun _ ↦ by module
  simpa only [hshift] using h

private lemma isSymm_kronecker_of_isSymm {m₁ m₂ : Type*} {A : Matrix m₁ m₁ ℝ}
    {B : Matrix m₂ m₂ ℝ} (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hApq : A q₁ p₁ = A p₁ q₁ := congrFun (congrFun hA p₁) q₁
  have hBpq : B q₂ p₂ = B p₂ q₂ := congrFun (congrFun hB p₂) q₂
  simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, hApq, hBpq]

/-- Turnkey positive-semidefiniteness theorem for weighted sums of Kronecker arrow matrices: if
`0 < r₁`, `0 < r₂`, `∀ i, 0 ≤ α i`, every `x i` satisfies either `‖x i - c₁‖ = r₁` or
`‖x i - c₁‖ < r₁ ∧ ‖x i - c₂‖ < r₂`, and `burerAct n (burerBallVecSingle c₂ r₂) Z ∈
lorentzConeLast n` for `Z = ∑ i, α i • outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)`, then
`∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁)` is positive semidefinite. -/
theorem posSemidef_sum_kronecker_of_burerAct_mem
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα : ∀ i, 0 ≤ α i)
    (hx : ∀ i, ‖x i - c₁‖ = r₁ ∨ (‖x i - c₁‖ < r₁ ∧ ‖x i - c₂‖ < r₂))
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n) :
    (∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁)).PosSemidef := by
  have hsymm : (∑ i, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul,
      (isSymm_kronecker_of_isSymm (isSymm_ballArrow (x i) c₂ r₂) (isSymm_ballArrow (x i) c₁ r₁)).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun 𝒱 ↦ ?_
  rw [star_trivial]
  have hquad_sum : ∀ s : Finset (Fin r),
      𝒱 ⬝ᵥ ((∑ i ∈ s, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁)) *ᵥ 𝒱) =
        ∑ i ∈ s, α i * (𝒱 ⬝ᵥ ((ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) *ᵥ 𝒱)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp [Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]
  rw [hquad_sum Finset.univ]
  have hge :
      (1 / (r₁ * r₂)) *
          (∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) *
            ‖r₁ • kronSliceVec 𝒱 (Fin.last n) + kronSliceScalar 𝒱 (Fin.last n) • (x i - c₁)‖ ^ 2) ≤
        ∑ i, α i * (𝒱 ⬝ᵥ ((ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) *ᵥ 𝒱)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := mul_le_mul_of_nonneg_left
      (dotProduct_kronecker_ballArrow_ge hr₁ hr₂ 𝒱 (hx i)) (hα i)
    linarith
  have hnonneg :
      0 ≤ (1 / (r₁ * r₂)) *
        (∑ i, α i * (r₂ ^ 2 - ‖x i - c₂‖ ^ 2) *
          ‖r₁ • kronSliceVec 𝒱 (Fin.last n) + kronSliceScalar 𝒱 (Fin.last n) • (x i - c₁)‖ ^ 2) :=
    mul_nonneg (by positivity)
      (sum_norm_scaled_shift_sq_nonneg_of_burerAct_mem c₁ r₁ hL
        (kronSliceVec 𝒱 (Fin.last n)) (kronSliceScalar 𝒱 (Fin.last n)))
  exact hnonneg.trans hge

/-- Homogenized Kronecker RLT corollary of `posSemidef_sum_kronecker_of_burerAct_mem`. -/
theorem posSemidef_homogKroneckerRLTTwo_of_burerAct_mem
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα : ∀ i, 0 ≤ α i)
    (hx : ∀ i, ‖x i - c₁‖ = r₁ ∨ (‖x i - c₁‖ < r₁ ∧ ‖x i - c₂‖ < r₂))
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n) :
    (homogKroneckerRLTTwo c₁ r₁ c₂ r₂
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1))).PosSemidef := by
  rw [homogKroneckerRLTTwo_sum_outerSelf_liftVec_one]
  exact posSemidef_sum_kronecker_of_burerAct_mem hr₁ hr₂ hα hx hL

/-- Affine Kronecker RLT corollary of `posSemidef_sum_kronecker_of_burerAct_mem` when
`∑ i, α i = 1`. -/
theorem posSemidef_kroneckerRLTTwo_of_burerAct_mem
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    {x : Fin r → EuclideanSpace ℝ (Fin n)} {α : Fin r → ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (hx : ∀ i, ‖x i - c₁‖ = r₁ ∨ (‖x i - c₁‖ < r₁ ∧ ‖x i - c₂‖ < r₂))
    (hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n) :
    (kroneckerRLTTwo c₁ r₁ c₂ r₂
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (x i)) (∑ i, α i • x i)).PosSemidef := by
  rw [kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one c₁ r₁ c₂ r₂ x α hα_sum]
  exact posSemidef_sum_kronecker_of_burerAct_mem hr₁ hr₂ hα hx hL

end MomentEngine

end Papers.arxiv_2407_14992
