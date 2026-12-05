module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.GaugeDuality
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fundamental Form Matrices, Equiaffine Support Functions, and Gram Determinants

Formalizes the first and second fundamental form matrices, unsigned and signed Gauss curvatures,
dual Gauss curvature, equiaffine support functions, and ambient Gram determinant
ratios from Section 4 (`\label{sec4}`, lines 273–298 and 322–330) of
Rolf Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`).

## Main declarations

- `firstFundFormMatrix`, `secondFundFormMatrix`, `dualSecondFundFormMatrix`, `gaussCurvature`,
  `signedGaussCurvature`, `dualGaussCurvature`, `equiaffineSupportFun`, `dualEquiaffineSupportFun`.
- `det_mul_det_eq_det_inner`, `det_cons_mul_det_cons_of_orth_right`,
  `det_cons_sq_eq_det_firstFundFormMatrix`, `det_cons_ne_zero_of_unit_orthogonal`,
  `det_cons_div_det_cons_eq`, `inner_normal_fderiv_eq_zero_of_eventually_norm_eq_one`,
  `det_cons_normal_div_det_cons_tangent`, `inner_fderiv_normal_eq_neg_inner_second_fderiv`,
  `det_shapeOperator_eq_signedGaussCurvature`, `gaussCurvature_eq_abs_signedGaussCurvature`,
  `gaussCurvature_eq_abs_det_cons_div`, `dualGaussCurvature_eq_abs_det_cons_div`,
  `dualGaussCurvature_eq_gaussCurvature_of_contDiffAt`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{4.2}` (lines 279–281): `equiaffineSupportFun`, `dualEquiaffineSupportFun`.
- `\label{4.4}` (lines 291–298): `firstFundFormMatrix`, `secondFundFormMatrix`, `gaussCurvature`,
  `signedGaussCurvature`, `det_cons_normal_div_det_cons_tangent`,
  `det_shapeOperator_eq_signedGaussCurvature`, `gaussCurvature_eq_abs_signedGaussCurvature`,
  `gaussCurvature_eq_abs_det_cons_div`.
- `\label{4.8}` (lines 322–329): `dualSecondFundFormMatrix`, `dualGaussCurvature`,
  `dualGaussCurvature_eq_abs_det_cons_div`, `dualGaussCurvature_eq_gaussCurvature_of_contDiffAt`.

## Formalization Notes

With `N` the outer unit normal of a convex set, `signedGaussCurvature = det b / det g` equals
`det (TauCeti.shapeOperator X p (N p))` (`det_shapeOperator_eq_signedGaussCurvature`) and carries
sign `(-1)^(n-1)`, which is negative when the ambient dimension `n` is even (witnessed on
`hyperbolaPseudoConeFinTwo` in `CurvatureWitnesses.lean`); positive Gauss curvature requires the
unsigned absolute value `gaussCurvature = |det S_{X, N}| = |det b / det g|` matching `\label{4.4}`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace Matrix

/-! ### Fundamental form matrices, Gauss curvatures, and equiaffine support function -/

section FundamentalFormDefs

/-- **First fundamental form matrix** $g_{\alpha\beta} = \langle X_\alpha, X_\beta \rangle$. -/
@[expose] noncomputable def firstFundFormMatrix {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X : V → E) (p : V) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ ⟪fderiv ℝ X p (bV α), fderiv ℝ X p (bV β)⟫

/-- Definitional unfolding of `firstFundFormMatrix`. -/
theorem firstFundFormMatrix_def {ι V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (bV : Module.Basis ι ℝ V) (X : V → E) (p : V) :
    firstFundFormMatrix bV X p =
      Matrix.of fun α β ↦ ⟪fderiv ℝ X p (bV α), fderiv ℝ X p (bV β)⟫ := rfl

/-- Entry evaluation of `firstFundFormMatrix`. -/
@[simp, grind =] theorem firstFundFormMatrix_apply {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X : V → E) (p : V) (α β : ι) :
    firstFundFormMatrix bV X p α β = ⟪fderiv ℝ X p (bV α), fderiv ℝ X p (bV β)⟫ := rfl

/-- **Second fundamental form matrix** $b_{\alpha\beta} = -\langle N_\alpha, X_\beta \rangle$. -/
@[expose] noncomputable def secondFundFormMatrix {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X N : V → E) (p : V) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ -⟪fderiv ℝ N p (bV α), fderiv ℝ X p (bV β)⟫

/-- Definitional unfolding of `secondFundFormMatrix`. -/
theorem secondFundFormMatrix_def {ι V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (bV : Module.Basis ι ℝ V) (X N : V → E)
    (p : V) : secondFundFormMatrix bV X N p =
      Matrix.of fun α β ↦ -⟪fderiv ℝ N p (bV α), fderiv ℝ X p (bV β)⟫ := rfl

/-- Entry evaluation of `secondFundFormMatrix`. -/
@[simp, grind =] theorem secondFundFormMatrix_apply {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X N : V → E) (p : V) (α β : ι) :
    secondFundFormMatrix bV X N p α β = -⟪fderiv ℝ N p (bV α), fderiv ℝ X p (bV β)⟫ := rfl

/-- **Dual second fundamental form matrix**
$b^*_{\alpha\beta} = \langle X^*_\alpha, N^*_\beta \rangle$. -/
@[expose] noncomputable def dualSecondFundFormMatrix {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ ⟪fderiv ℝ XStar p (bV α), fderiv ℝ NStar p (bV β)⟫

/-- Definitional unfolding of `dualSecondFundFormMatrix`. -/
theorem dualSecondFundFormMatrix_def {ι V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (bV : Module.Basis ι ℝ V) (XStar NStar : V → E)
    (p : V) : dualSecondFundFormMatrix bV XStar NStar p =
      Matrix.of fun α β ↦ ⟪fderiv ℝ XStar p (bV α), fderiv ℝ NStar p (bV β)⟫ := rfl

/-- Entry evaluation of `dualSecondFundFormMatrix`. -/
@[simp, grind =] theorem dualSecondFundFormMatrix_apply {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) (α β : ι) :
    dualSecondFundFormMatrix bV XStar NStar p α β =
      ⟪fderiv ℝ XStar p (bV α), fderiv ℝ NStar p (bV β)⟫ := rfl

/-- **Unsigned Gauss curvature** $\kappa(K, X(p)) = |\det S_{X, N(p)}|$. -/
@[expose] noncomputable def gaussCurvature {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X N : V → E) (p : V) : ℝ :=
  |LinearMap.det (TauCeti.shapeOperator X p (N p))|

/-- Definitional unfolding of `gaussCurvature`. -/
theorem gaussCurvature_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X N : V → E) (p : V) :
    gaussCurvature X N p = |LinearMap.det (TauCeti.shapeOperator X p (N p))| := rfl

/-- **Signed coordinate curvature ratio** $\det b / \det g$. -/
@[expose] noncomputable def signedGaussCurvature {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X N : V → E) (p : V) : ℝ :=
  (secondFundFormMatrix bV X N p).det / (firstFundFormMatrix bV X p).det

/-- Definitional unfolding of `signedGaussCurvature`. -/
theorem signedGaussCurvature_def {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (X N : V → E) (p : V) : signedGaussCurvature bV X N p =
      (secondFundFormMatrix bV X N p).det / (firstFundFormMatrix bV X p).det := rfl

/-- **Dual Gauss curvature** $\kappa(K^*, X^*(p)) = |\det e^* / \det b^*|$. -/
@[expose] noncomputable def dualGaussCurvature {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) : ℝ :=
  |(firstFundFormMatrix bV NStar p).det / (dualSecondFundFormMatrix bV XStar NStar p).det|

/-- Definitional unfolding of `dualGaussCurvature`. -/
theorem dualGaussCurvature_def {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) :
    dualGaussCurvature bV XStar NStar p =
      |(firstFundFormMatrix bV NStar p).det / (dualSecondFundFormMatrix bV XStar NStar p).det| :=
  rfl

/-- **Equiaffine support function**
$\varrho_{\mathrm{aff}}(K, X(p)) = \langle X(p), N(p) \rangle / \kappa(K, X(p))^{1/(n+1)}$. -/
@[expose] noncomputable def equiaffineSupportFun {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X N : V → E) (p : V) : ℝ :=
  ⟪X p, N p⟫ / (gaussCurvature X N p) ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1))

/-- Definitional unfolding of `equiaffineSupportFun`. -/
theorem equiaffineSupportFun_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X N : V → E) (p : V) : equiaffineSupportFun X N p =
      ⟪X p, N p⟫ / (gaussCurvature X N p) ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) := rfl

/-- **Dual equiaffine support function**
$\langle X^*(p), N^*(p) \rangle / \kappa(K^*, X^*(p))^{1/(n+1)}$. -/
@[expose] noncomputable def dualEquiaffineSupportFun {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) : ℝ :=
  ⟪XStar p, NStar p⟫ /
    (dualGaussCurvature bV XStar NStar p) ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1))

/-- Definitional unfolding of `dualEquiaffineSupportFun`. -/
theorem dualEquiaffineSupportFun_def {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis ι ℝ V) (XStar NStar : V → E) (p : V) :
    dualEquiaffineSupportFun bV XStar NStar p = ⟪XStar p, NStar p⟫ /
      (dualGaussCurvature bV XStar NStar p) ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) := rfl

end FundamentalFormDefs

/-! ### Gram pairing determinants and Gauss curvature formulas -/

section GramDeterminantIdentities

/-- **Gram pairing determinant identity**: `det(u) * det(v) = det(⟪u i, v j⟫)`. -/
theorem det_mul_det_eq_det_inner {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (bE : OrthonormalBasis ι ℝ E) (u v : ι → E) :
    bE.toBasis.det u * bE.toBasis.det v = Matrix.det (Matrix.of fun i j ↦ ⟪u i, v j⟫) := by
  have hmat : (Matrix.of fun i j ↦ ⟪u i, v j⟫) =
      (bE.toBasis.toMatrix u)ᵀ * (bE.toBasis.toMatrix v) := by
    ext i j; rw [Matrix.of_apply, Matrix.mul_apply, ← bE.repr.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Matrix.transpose_apply, Module.Basis.toMatrix_apply, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Module.Basis.det_apply, Module.Basis.det_apply]

private lemma det_cons_inner_block {m : ℕ} (x₀ : ℝ) (w : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun i j : Fin (m + 1) ↦ (Fin.cases (Fin.cases x₀ (fun _ ↦ (0 : ℝ)) j)
      (fun α ↦ Fin.cases (w α) (fun β ↦ A α β) j) i : ℝ)).det = x₀ * A.det := by
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j : Fin (m + 1) ↦ (Fin.cases (Fin.cases x₀ (fun _ ↦ (0 : ℝ)) j)
      (fun α ↦ Fin.cases (w α) (fun β ↦ A α β) j) i : ℝ)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : M.submatrix Fin.succ Fin.succ = A := by ext α β; rfl
  simp [M, hsub]

/-- Product of `Fin.cons` determinants when `u₀` is orthogonal to `v' α` for every `α`. -/
lemma det_cons_mul_det_cons_of_orth_right {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (u₀ v₀ : E) (u' v' : Fin m → E) (horth : ∀ α : Fin m, ⟪u₀, v' α⟫ = 0) :
    bE.toBasis.det (Fin.cons u₀ u') * bE.toBasis.det (Fin.cons v₀ v') =
      ⟪u₀, v₀⟫ * Matrix.det (Matrix.of fun α β : Fin m ↦ ⟪u' α, v' β⟫) := by
  rw [det_mul_det_eq_det_inner, ← det_cons_inner_block ⟪u₀, v₀⟫ (fun α ↦ ⟪u' α, v₀⟫)]
  congr 1; ext i j
  refine Fin.cases ?_ (fun α ↦ ?_) i <;> refine Fin.cases (by simp) (fun β ↦ by simp [horth]) j

/-- **Ambient determinant squared**: `det(n₀, DX(bV α))² = det g` for unit orthogonal `n₀`. -/
theorem det_cons_sq_eq_det_firstFundFormMatrix {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X : V → E} {p : V} {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ α : Fin m, ⟪n₀, fderiv ℝ X p (bV α)⟫ = 0) :
    (bE.toBasis.det (Fin.cons n₀ (fun α ↦ fderiv ℝ X p (bV α)))) ^ 2 =
      (firstFundFormMatrix bV X p).det := by
  rw [sq, det_cons_mul_det_cons_of_orth_right bE n₀ n₀ _ _ horth,
    real_inner_self_eq_norm_sq, hn₀, one_pow, one_mul, firstFundFormMatrix_def]

/-- Invertibility of `(n₀, DX(bV α))` and positivity of `det g` for immersions. -/
theorem det_cons_ne_zero_of_unit_orthogonal {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X : V → E} {p : V} (hX_inj : Injective (fderiv ℝ X p)) {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ α : Fin m, ⟪n₀, fderiv ℝ X p (bV α)⟫ = 0) :
    bE.toBasis.det (Fin.cons n₀ (fun α ↦ fderiv ℝ X p (bV α))) ≠ 0 ∧
      0 < (firstFundFormMatrix bV X p).det := by
  have hli : LinearIndependent ℝ (fun α : Fin m ↦ fderiv ℝ X p (bV α)) :=
    bV.linearIndependent.map' (fderiv ℝ X p : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hX_inj)
  have hgram : firstFundFormMatrix bV X p = Matrix.gram ℝ (fun α ↦ fderiv ℝ X p (bV α)) := by
    ext α β; simp [firstFundFormMatrix_apply, Matrix.gram_apply]
  have hne : (firstFundFormMatrix bV X p).det ≠ 0 :=
    hgram ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  have hnonneg : 0 ≤ (firstFundFormMatrix bV X p).det := by
    simpa [hgram] using Matrix.re_det_gram_nonneg (𝕜 := ℝ) (fun α : Fin m ↦ fderiv ℝ X p (bV α))
  refine ⟨fun h0 ↦ hne ?_, lt_of_le_of_ne hnonneg hne.symm⟩
  rw [← det_cons_sq_eq_det_firstFundFormMatrix bV bE hn₀ horth, h0]; norm_num

/-- **Pairing quotient formula**: `det(n₀, w) / det(n₀, DX(bV α)) = det(⟪w α, DX(bV β)⟫) / det g`.
-/
theorem det_cons_div_det_cons_eq {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X : V → E} {p : V} (hX_inj : Injective (fderiv ℝ X p)) {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ α : Fin m, ⟪n₀, fderiv ℝ X p (bV α)⟫ = 0) (w : Fin m → E) :
    bE.toBasis.det (Fin.cons n₀ w) /
        bE.toBasis.det (Fin.cons n₀ (fun α ↦ fderiv ℝ X p (bV α))) =
      Matrix.det (Matrix.of fun α β : Fin m ↦ ⟪w α, fderiv ℝ X p (bV β)⟫) /
        (firstFundFormMatrix bV X p).det := by
  obtain ⟨hden_ne, _⟩ := det_cons_ne_zero_of_unit_orthogonal bV bE hX_inj hn₀ horth
  have hprod := det_cons_mul_det_cons_of_orth_right bE n₀ n₀ w (fun α ↦ fderiv ℝ X p (bV α)) horth
  rw [real_inner_self_eq_norm_sq, hn₀, one_pow, one_mul] at hprod
  rw [← det_cons_sq_eq_det_firstFundFormMatrix bV bE hn₀ horth, sq, ← hprod,
    mul_div_mul_right _ _ hden_ne]

/-- Differentiating `‖N q‖ = 1` near `p` shows `N p` is orthogonal to `fderiv ℝ N p v`. -/
lemma inner_normal_fderiv_eq_zero_of_eventually_norm_eq_one {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : V → E} {p : V} (hN_norm : ∀ᶠ q in 𝓝 p, ‖N q‖ = 1)
    (hN_diff : DifferentiableAt ℝ N p) (v : V) : ⟪N p, fderiv ℝ N p v⟫ = 0 := by
  have hev : (fun q ↦ ⟪N q, N q⟫) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    hN_norm.mono fun q (hq : ‖N q‖ = 1) ↦ by
      change ⟪N q, N q⟫ = 1; rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hd := fderiv_inner_apply ℝ hN_diff hN_diff v
  rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, real_inner_comm (N p) (fderiv ℝ N p v)] at hd
  linarith

/-- **Ambient normal-to-tangent determinant ratio**:
`det(N, N₁, …, Nₘ) / det(N, X₁, …, Xₘ) = (-1)^m * (det b / det g)`. -/
theorem det_cons_normal_div_det_cons_tangent {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N : V → E} {p : V} (hX_inj : Injective (fderiv ℝ X p)) (hN_norm : ‖N p‖ = 1)
    (horth : ∀ α : Fin m, ⟪N p, fderiv ℝ X p (bV α)⟫ = 0) :
    bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) /
        bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α))) =
      (-1 : ℝ) ^ m * signedGaussCurvature bV X N p := by
  rw [det_cons_div_det_cons_eq bV bE hX_inj hN_norm horth (fun α ↦ fderiv ℝ N p (bV α)),
    signedGaussCurvature_def]
  have hneg : (Matrix.of fun α β : Fin m ↦ ⟪fderiv ℝ N p (bV α), fderiv ℝ X p (bV β)⟫) =
      -(secondFundFormMatrix bV X N p) := by ext α β; simp [secondFundFormMatrix_apply]
  rw [hneg, Matrix.det_neg, Fintype.card_fin, mul_div_assoc]

/-- Differentiating `⟪N q, fderiv ℝ X q w⟫ = 0` near `p` relates `-⟪N_u, X_w⟫` to `⟪N, D²X(u, w)⟫`.
-/
lemma inner_fderiv_normal_eq_neg_inner_second_fderiv {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X N : V → E} {p : V} (hXC2 : ContDiffAt ℝ 2 X p) (hN_diff : DifferentiableAt ℝ N p)
    (horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) (u w : V) :
    -⟪fderiv ℝ N p u, fderiv ℝ X p w⟫ = ⟪N p, fderiv ℝ (fderiv ℝ X) p u w⟫ := by
  have hev0 : (fun q ↦ ⟪N q, fderiv ℝ X q w⟫) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    horth_ev.mono fun q hq ↦ hq w
  have hDw := hXC2.hasFDerivAt_fderiv_apply le_rfl w
  have hd := fderiv_inner_apply ℝ hN_diff hDw.differentiableAt u
  rw [hev0.fderiv_eq, fderiv_const_apply, zero_apply, hDw.fderiv,
    ContinuousLinearMap.flip_apply] at hd
  linarith

/-- **Exact determinant of the Weingarten shape operator**:
`LinearMap.det (TauCeti.shapeOperator X p (N p)) = signedGaussCurvature bV X N p`. -/
theorem det_shapeOperator_eq_signedGaussCurvature {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) {X N : V → E} {p : V}
    (hX_inj : Injective (fderiv ℝ X p)) (hXC2 : ContDiffAt ℝ 2 X p)
    (hN_diff : DifferentiableAt ℝ N p)
    (horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) :
    LinearMap.det (TauCeti.shapeOperator X p (N p)) = signedGaussCurvature bV X N p := by
  have hx_orth' : ∀ z ∈ LinearMap.range (fderiv ℝ X p : V →ₗ[ℝ] E), ⟪z, N p⟫ = 0 := by
    rintro _ ⟨v, rfl⟩; rw [real_inner_comm]; exact horth_ev.self_of_nhds v
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix bV bV (TauCeti.shapeOperator X p (N p))
  have hb_eq : secondFundFormMatrix bV X N p = Mᵀ * firstFundFormMatrix bV X p := by
    ext α β
    rw [secondFundFormMatrix_apply, Matrix.mul_apply,
      inner_fderiv_normal_eq_neg_inner_second_fderiv hXC2 hN_diff horth_ev (bV α) (bV β),
      ← TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hx_orth',
      ← TauCeti.inner_fderiv_shapeOperator_apply hX_inj (N p) (bV α) (bV β),
      ← bV.sum_repr (TauCeti.shapeOperator X p (N p) (bV α)), map_sum, sum_inner]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, real_inner_smul_left, Matrix.transpose_apply, firstFundFormMatrix_apply,
      ← LinearMap.toMatrix_apply]
  have hli : LinearIndependent ℝ (fun α : Fin m ↦ fderiv ℝ X p (bV α)) :=
    bV.linearIndependent.map' (fderiv ℝ X p : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot.mpr hX_inj)
  have hgram : firstFundFormMatrix bV X p = Matrix.gram ℝ (fun α ↦ fderiv ℝ X p (bV α)) := by
    ext α β; simp [firstFundFormMatrix_apply, Matrix.gram_apply]
  have hg_ne : (firstFundFormMatrix bV X p).det ≠ 0 :=
    hgram ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  rw [signedGaussCurvature_def, hb_eq, Matrix.det_mul, Matrix.det_transpose,
    mul_div_cancel_right₀ _ hg_ne, LinearMap.det_toMatrix]

/-- **Unsigned Gauss curvature identity**: `gaussCurvature X N p = |signedGaussCurvature bV X N p|`.
-/
theorem gaussCurvature_eq_abs_signedGaussCurvature {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) {X N : V → E} {p : V}
    (hX_inj : Injective (fderiv ℝ X p)) (hXC2 : ContDiffAt ℝ 2 X p)
    (hN_diff : DifferentiableAt ℝ N p)
    (horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) :
    gaussCurvature X N p = |signedGaussCurvature bV X N p| := by
  rw [gaussCurvature_def, det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2 hN_diff horth_ev]

/-- **Ambient determinant ratio for Gauss curvature**:
`gaussCurvature X N p = |det(N, N₁, …, Nₘ) / det(N, X₁, …, Xₘ)|`. -/
theorem gaussCurvature_eq_abs_det_cons_div {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {X N : V → E} {p : V} (hX_inj : Injective (fderiv ℝ X p)) (hXC2 : ContDiffAt ℝ 2 X p)
    (hN_norm : ‖N p‖ = 1) (hN_diff : DifferentiableAt ℝ N p)
    (horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪N q, fderiv ℝ X q v⟫ = 0) :
    gaussCurvature X N p =
      |bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ N p (bV α))) /
        bE.toBasis.det (Fin.cons (N p) (fun α ↦ fderiv ℝ X p (bV α)))| := by
  rw [gaussCurvature_eq_abs_signedGaussCurvature bV hX_inj hXC2 hN_diff horth_ev,
    det_cons_normal_div_det_cons_tangent bV bE hX_inj hN_norm
      (fun α ↦ horth_ev.self_of_nhds (bV α)),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Ambient determinant ratio for dual Gauss curvature**:
`dualGaussCurvature bV XStar NStar p = |det(N*, N*₁, …, N*ₘ) / det(N*, X*₁, …, X*ₘ)|`. -/
theorem dualGaussCurvature_eq_abs_det_cons_div {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {XStar NStar : V → E} {p : V} (hNStar_inj : Injective (fderiv ℝ NStar p))
    (hNStar_norm : ∀ᶠ q in 𝓝 p, ‖NStar q‖ = 1) (hNStar_diff : DifferentiableAt ℝ NStar p)
    (horth : ∀ α : Fin m, ⟪NStar p, fderiv ℝ XStar p (bV α)⟫ = 0) :
    dualGaussCurvature bV XStar NStar p =
      |bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ NStar p (bV α))) /
        bE.toBasis.det (Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α)))| := by
  let u : Fin (m + 1) → E := Fin.cons (NStar p) (fun α ↦ fderiv ℝ NStar p (bV α))
  let v : Fin (m + 1) → E := Fin.cons (NStar p) (fun α ↦ fderiv ℝ XStar p (bV α))
  have hu_orth : ∀ α : Fin m, ⟪NStar p, fderiv ℝ NStar p (bV α)⟫ = 0 := fun α ↦
    inner_normal_fderiv_eq_zero_of_eventually_norm_eq_one hNStar_norm hNStar_diff (bV α)
  obtain ⟨hu_ne, _⟩ :=
    det_cons_ne_zero_of_unit_orthogonal bV bE hNStar_inj hNStar_norm.self_of_nhds hu_orth
  have hprod : bE.toBasis.det u * bE.toBasis.det v =
      (dualSecondFundFormMatrix bV XStar NStar p).det := by
    rw [det_cons_mul_det_cons_of_orth_right bE (NStar p) (NStar p) _ _ horth,
      real_inner_self_eq_norm_sq, hNStar_norm.self_of_nhds, one_pow, one_mul,
      ← Matrix.det_transpose]
    congr 1; ext α β
    simp [dualSecondFundFormMatrix_apply, Matrix.transpose_apply, real_inner_comm]
  rw [dualGaussCurvature_def,
    ← det_cons_sq_eq_det_firstFundFormMatrix bV bE hNStar_norm.self_of_nhds hu_orth, ← hprod]
  change |(bE.toBasis.det u) ^ 2 / (bE.toBasis.det u * bE.toBasis.det v)| =
    |bE.toBasis.det u / bE.toBasis.det v|
  rw [sq, mul_div_mul_left _ _ hu_ne]

/-- When `XStar` is $C^2$ regular, `dualGaussCurvature` equals `gaussCurvature XStar NStar p`. -/
theorem dualGaussCurvature_eq_gaussCurvature_of_contDiffAt {m : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bV : Module.Basis (Fin m) ℝ V) (bE : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {XStar NStar : V → E} {p : V}
    (hXStar_inj : Injective (fderiv ℝ XStar p)) (hXStarC2 : ContDiffAt ℝ 2 XStar p)
    (hNStar_inj : Injective (fderiv ℝ NStar p))
    (hNStar_norm : ∀ᶠ q in 𝓝 p, ‖NStar q‖ = 1) (hNStar_diff : DifferentiableAt ℝ NStar p)
    (horth_ev : ∀ᶠ q in 𝓝 p, ∀ v : V, ⟪NStar q, fderiv ℝ XStar q v⟫ = 0) :
    dualGaussCurvature bV XStar NStar p = gaussCurvature XStar NStar p := by
  rw [dualGaussCurvature_eq_abs_det_cons_div bV bE hNStar_inj hNStar_norm hNStar_diff
      (fun α ↦ horth_ev.self_of_nhds (bV α)),
    gaussCurvature_eq_abs_det_cons_div bV bE hXStar_inj hXStarC2 hNStar_norm.self_of_nhds
      hNStar_diff horth_ev]

end GramDeterminantIdentities

end Papers.arxiv_2407_17320
