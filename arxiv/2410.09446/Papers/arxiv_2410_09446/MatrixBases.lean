module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "Operators for
   matrix-valued Riesz bases over LCA groups", arXiv:2410.09446,
   https://arxiv.org/abs/2410.09446, DOI: https://doi.org/10.1007/s00025-025-02541-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2410_09446.MatrixL2

/-!
# Matrix-Valued Orthonormal Bases, Riesz Bases, Frames, and Separation Witnesses

Theory of matrix-valued orthonormal bases, matrix-valued Riesz bases, matrix-valued frames, and
concrete separation witnesses on `MatrixL2 G μ s r` inside `Papers.arxiv_2410_09446`.

## Main declarations

* `firstRowSwapOp`, `bijective_firstRowSwapOp`, `firstRowSwapOp_mul_self`,
  `adjoint_firstRowSwapOp`, `not_isMatrixAdjointable_firstRowSwapOp`: bounded, linear, bijective,
  and Hilbert-self-adjoint involution on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ that fails
  matrix-valued adjointability.
* `IsMatrixOrthonormalBasis`, `isMatrixOrthonormalBasis_nat_iff`,
  `IsMatrixOrthonormalBasis.hasSum_norm_matrixInner_sq`,
  `IsMatrixOrthonormalBasis.eq_of_isMatrixAdjointable`, `diagMatrixL2`,
  `IsMatrixOrthonormalBasis.diag_of_hilbertBasis`, `nonempty_hilbertBasis_nat_lp`,
  `exists_isMatrixOrthonormalBasis`, `not_isMatrixOrthonormalBasis_of_finite`,
  `memLp_and_not_isMatrixOrthonormalBasis_of_finite_borel`: matrix-valued orthonormal bases,
  Parseval's identity, uniqueness for matrix-adjointable operators, diagonal lift from scalar
  `HilbertBasis`, existence over infinite metrizable $\sigma$-compact LCA groups, and nonexistence
  over finite groups.
* `IsMatrixRieszBasis`, `isMatrixRieszBasis_map_iff_bijective`, `IsMatrixFrameWith`,
  `IsMatrixFrame`, `IsTightMatrixFrame`, `IsParsevalMatrixFrame`,
  `IsMatrixOrthonormalBasis.isParsevalMatrixFrame`,
  `IsMatrixOrthonormalBasis.isMatrixFrameWith_map`, `IsMatrixRieszBasis.isMatrixFrame`:
  matrix-valued Riesz bases and frames, bijective characterization, and quantitative frame bounds.
* `realDiagMatrixOrthonormalBasis`, `isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis`,
  `exists_ne_zero_tsum_norm_matrixInner_firstRowSwapOp_eq_zero`,
  `not_isMatrixFrame_firstRowSwapOp_diag`, `not_isMatrixRieszBasis_firstRowSwapOp_diag`:
  $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ witness showing the bijective non-matrix-adjointable
  image of a matrix-valued orthonormal basis need not be a matrix-valued frame or Riesz basis.

## Source correspondence

* `main.tex`:
  * `\label{remb}`: `firstRowSwapOp`, `bijective_firstRowSwapOp`, `firstRowSwapOp_mul_self`,
    `adjoint_firstRowSwapOp`, `not_isMatrixAdjointable_firstRowSwapOp`.
  * `\label{don}`: `IsMatrixOrthonormalBasis`, `isMatrixOrthonormalBasis_nat_iff`,
    `IsMatrixOrthonormalBasis.hasSum_norm_matrixInner_sq`, `diagMatrixL2`,
    `IsMatrixOrthonormalBasis.diag_of_hilbertBasis`, `exists_isMatrixOrthonormalBasis`,
    `not_isMatrixOrthonormalBasis_of_finite`.
  * `\label{def3.2x}`: `IsMatrixRieszBasis`, `isMatrixRieszBasis_map_iff_bijective`,
    `IsMatrixFrameWith`, `IsMatrixFrame`, `IsTightMatrixFrame`, `IsParsevalMatrixFrame`,
    `IsMatrixOrthonormalBasis.isParsevalMatrixFrame`,
    `IsMatrixOrthonormalBasis.isMatrixFrameWith_map`, `IsMatrixRieszBasis.isMatrixFrame`.
  * `\label{Hdaki}`: `realDiagMatrixOrthonormalBasis`,
    `isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis`,
    `exists_ne_zero_tsum_norm_matrixInner_firstRowSwapOp_eq_zero`,
    `not_isMatrixFrame_firstRowSwapOp_diag`, `not_isMatrixRieszBasis_firstRowSwapOp_diag`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_09446

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2410_09446

/-! ### 1. Non-matrix-adjointable involution on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section FirstRowSwapExample

/-- `ℂ`-linear isometric involution on `Matrix (Fin 2) (Fin 2) ℂ` swapping columns `0` and `1` of
row `0` and fixing row `1`. -/
def firstRowSwapMatCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.of fun i j ↦ if i = 0 then A i (Equiv.swap 0 1 j) else A i j
      map_add' := fun A B ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply]
        split_ifs <;> rfl
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply]
        split_ifs <;> rfl }
    1 fun A ↦ by
      rw [one_mul]
      refine le_of_eq ?_
      rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
      congr 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h h10, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring

@[simp]
theorem firstRowSwapMatCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    firstRowSwapMatCLM A i j = if i = 0 then A i (Equiv.swap 0 1 j) else A i j := rfl

private lemma firstRowSwapMatCLM_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    firstRowSwapMatCLM (firstRowSwapMatCLM A) = A := by
  ext i j
  simp only [firstRowSwapMatCLM_apply]
  split_ifs <;> simp

private lemma inner_firstRowSwapMatCLM (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪firstRowSwapMatCLM A, B⟫_ℂ = ⟪A, firstRowSwapMatCLM B⟫_ℂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.frobenius_inner_def, Fin.sum_univ_two, firstRowSwapMatCLM_apply, ite_true,
    ite_eq_right_iff.mpr fun h ↦ absurd h h10, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- The bounded linear operator on `MatrixL2 ℝ volume 2 2` swapping entries `(0, 0)` and `(0, 1)`
of row `0` and leaving row `1` unchanged. -/
def firstRowSwapOp : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 :=
  firstRowSwapMatCLM.compLpL 2 volume

private lemma coeFn_firstRowSwapOp (f : MatrixL2 ℝ volume 2 2) :
    ⇑(firstRowSwapOp f) =ᵐ[volume] fun x ↦ firstRowSwapMatCLM (f x) :=
  firstRowSwapMatCLM.coeFn_compLpL f

/-- Coordinate action of `firstRowSwapOp` under `matrixEntryLpCLM`. -/
@[simp]
theorem matrixEntryLpCLM_firstRowSwapOp (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2) :
    matrixEntryLpCLM i j (firstRowSwapOp f) =
      if i = 0 then matrixEntryLpCLM i (Equiv.swap 0 1 j) f else matrixEntryLpCLM i j f := by
  split_ifs with hi
  · subst hi
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrixEntryLpCLM 0 j (firstRowSwapOp f), coeFn_firstRowSwapOp f,
      coeFn_matrixEntryLpCLM 0 (Equiv.swap 0 1 j) f] with x h1 h2 h3
    rw [h1, h2, firstRowSwapMatCLM_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h3]
  · rw [Lp.ext_iff]
    filter_upwards [coeFn_matrixEntryLpCLM i j (firstRowSwapOp f), coeFn_firstRowSwapOp f,
      coeFn_matrixEntryLpCLM i j f] with x h1 h2 h3
    rw [h1, h2, firstRowSwapMatCLM_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), h3]

/-- Pointwise involution `firstRowSwapOp (firstRowSwapOp f) = f`. -/
@[simp]
theorem firstRowSwapOp_apply_self (f : MatrixL2 ℝ volume 2 2) :
    firstRowSwapOp (firstRowSwapOp f) = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_firstRowSwapOp (firstRowSwapOp f), coeFn_firstRowSwapOp f] with x h1 h2
  rw [h1, h2, firstRowSwapMatCLM_involutive]

/-- `firstRowSwapOp` is an involution (`firstRowSwapOp * firstRowSwapOp = 1`). -/
@[simp]
theorem firstRowSwapOp_mul_self : firstRowSwapOp * firstRowSwapOp = 1 := by
  ext1 f
  exact firstRowSwapOp_apply_self f

/-- `firstRowSwapOp` is a bijection on `MatrixL2 ℝ volume 2 2`. -/
theorem bijective_firstRowSwapOp : Function.Bijective firstRowSwapOp :=
  Function.Involutive.bijective firstRowSwapOp_apply_self

/-- `firstRowSwapOp` is Hilbert self-adjoint (`firstRowSwapOp† = firstRowSwapOp`). -/
@[simp]
theorem adjoint_firstRowSwapOp : firstRowSwapOp† = firstRowSwapOp := by
  ext1 g
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_firstRowSwapOp f, coeFn_firstRowSwapOp g] with x hf hg
  rw [hf, hg, inner_firstRowSwapMatCLM]

/-- Although `firstRowSwapOp` is bounded, linear, bijective, and Hilbert self-adjoint, it is not
adjointable with respect to the matrix-valued inner product on `MatrixL2 ℝ volume 2 2`. -/
theorem not_isMatrixAdjointable_firstRowSwapOp : ¬ IsMatrixAdjointable firstRowSwapOp := by
  intro hadj
  have hfin : (volume : Measure ℝ) (Set.Ioo 0 1) ≠ ⊤ := by simp
  let φ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hfin 1
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real]
  have hφ_inner : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ_norm]
    simp
  let f : MatrixL2 ℝ volume 2 2 := matrixSingleLpCLM 0 0 φ
  let g : MatrixL2 ℝ volume 2 2 := matrixSingleLpCLM 1 1 φ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hg_swap : firstRowSwapOp g = g := by
    apply matrixL2EntryEquiv.injective
    ext i j : 2
    simp only [matrixL2EntryEquiv_apply, matrixEntryLpCLM_firstRowSwapOp]
    split_ifs with hi
    · subst hi
      simp [g, h10.symm]
    · rfl
  have heq := congr_fun₂ (isMatrixAdjointable_iff.mp hadj f g) 0 1
  rw [adjoint_firstRowSwapOp, hg_swap] at heq
  simp only [matrixInner_apply, Fin.sum_univ_two, matrixL2EntryEquiv_apply,
    matrixEntryLpCLM_firstRowSwapOp, Equiv.swap_apply_left, Equiv.swap_apply_right, f, g,
    matrixEntryLpCLM_matrixSingleLpCLM, h10, h10.symm, and_self, and_false, ↓reduceIte,
    inner_zero_left, inner_zero_right, zero_add, add_zero, hφ_inner] at heq
  exact one_ne_zero heq

end FirstRowSwapExample

/-! ### 4. Matrix-valued orthonormal bases, Riesz bases, frames, and LCA existence -/

section BasesAndFrames

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- A family `E : ι → MatrixL2 G μ s r` is a **matrix-valued orthonormal basis** of
`MatrixL2 G μ s r` if `matrixInner (E k) (E k) = 1` for all `k`,
`matrixInner (E k) (E j) = 0` for all `k ≠ j`, and every `f : MatrixL2 G μ s r` has the
unconditional norm-convergent expansion `HasSum (fun k ↦ matrixInner f (E k) • E k) f`. -/
def IsMatrixOrthonormalBasis {ι : Type*} (E : ι → MatrixL2 G μ s r) : Prop :=
  (∀ k : ι, matrixInner (E k) (E k) = 1) ∧
    Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0) ∧
    ∀ f : MatrixL2 G μ s r, HasSum (fun k ↦ matrixInner f (E k) • E k) f

/-- Definitional formula for `MeasureTheory.IsMatrixOrthonormalBasis`. -/
theorem isMatrixOrthonormalBasis_def {ι : Type*} (E : ι → MatrixL2 G μ s r) :
    IsMatrixOrthonormalBasis E =
      ((∀ k : ι, matrixInner (E k) (E k) = 1) ∧
        Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0) ∧
        ∀ f : MatrixL2 G μ s r, HasSum (fun k ↦ matrixInner f (E k) • E k) f) := rfl

/-- Characterization of `MeasureTheory.IsMatrixOrthonormalBasis`. -/
@[simp, grind =]
theorem isMatrixOrthonormalBasis_iff {ι : Type*} {E : ι → MatrixL2 G μ s r} :
    IsMatrixOrthonormalBasis E ↔
      (∀ k : ι, matrixInner (E k) (E k) = 1) ∧
        Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0) ∧
        ∀ f : MatrixL2 G μ s r, HasSum (fun k ↦ matrixInner f (E k) • E k) f := Iff.rfl

/-- Kronecker-delta formula for the matrix inner products of a matrix-valued orthonormal basis. -/
theorem IsMatrixOrthonormalBasis.matrixInner_eq_ite {ι : Type*} [DecidableEq ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) (k j : ι) :
    matrixInner (E k) (E j) = if k = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact hE.1 k
  · exact hE.2.1 h

private lemma matrixInner_sum_left {ι : Type*} (S : Finset ι)
    (M : ι → Matrix (Fin s) (Fin s) ℂ) (E : ι → MatrixL2 G μ s r) (v : MatrixL2 G μ s r) :
    matrixInner (∑ k ∈ S, M k • E k) v = ∑ k ∈ S, M k * matrixInner (E k) v := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, matrixInner_add_left, matrixInner_matrix_smul_left, ih,
      Finset.sum_insert ha]

private lemma matrixInner_sum_right {ι : Type*} (S : Finset ι)
    (M : ι → Matrix (Fin s) (Fin s) ℂ) (E : ι → MatrixL2 G μ s r) (u : MatrixL2 G μ s r) :
    matrixInner u (∑ j ∈ S, M j • E j) = ∑ j ∈ S, matrixInner u (E j) * (M j)ᴴ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, matrixInner_add_right, matrixInner_matrix_smul_right, ih,
      Finset.sum_insert ha]

private lemma matrixInner_sum_sum {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (h1 : ∀ k : ι, matrixInner (E k) (E k) = 1)
    (h2 : Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0))
    (M : ι → Matrix (Fin s) (Fin s) ℂ) (S : Finset ι) :
    matrixInner (∑ k ∈ S, M k • E k) (∑ j ∈ S, M j • E j) = ∑ k ∈ S, M k * (M k)ᴴ := by
  classical
  rw [matrixInner_sum_left]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [matrixInner_sum_right, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [h1 k, Matrix.one_mul]
  · intro j _ hj
    rw [h2 (Ne.symm hj), Matrix.zero_mul, Matrix.mul_zero]
  · intro hnk
    exact absurd hk hnk

private lemma norm_sum_matrix_smul_sq {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (h1 : ∀ k : ι, matrixInner (E k) (E k) = 1)
    (h2 : Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0))
    (M : ι → Matrix (Fin s) (Fin s) ℂ) (S : Finset ι) :
    ‖∑ k ∈ S, M k • E k‖ ^ 2 = ∑ k ∈ S, ‖M k‖ ^ 2 := by
  rw [← re_trace_matrixInner_self, matrixInner_sum_sum h1 h2, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : (M k * (M k)ᴴ).trace = ⟪(M k)ᴴ, (M k)ᴴ⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr, inner_self_eq_norm_sq, Matrix.frobenius_norm_conjTranspose]

private lemma summable_matrix_smul_of_norm_sq {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (h1 : ∀ k : ι, matrixInner (E k) (E k) = 1)
    (h2 : Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0))
    {M : ι → Matrix (Fin s) (Fin s) ℂ}
    (hsq : Summable (fun k ↦ ‖M k‖ ^ 2)) :
    Summable (fun k ↦ M k • E k) := by
  rw [summable_iff_cauchySeq_finset] at hsq ⊢
  rw [cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  obtain ⟨B, hB⟩ := cauchySeq_finset_iff_vanishing_norm.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨B, fun S hS ↦ ?_⟩
  have hnorm : ‖∑ k ∈ S, M k • E k‖ ^ 2 = ‖∑ k ∈ S, ‖M k‖ ^ 2‖ := by
    rw [norm_sum_matrix_smul_sq h1 h2 M S,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hlt := hB S hS
  rw [← hnorm] at hlt
  have hlt' : ‖∑ k ∈ S, M k • E k‖ ^ 2 < ε ^ 2 := hlt
  nlinarith [norm_nonneg (∑ k ∈ S, M k • E k), hε.le]

/-- Equivalence between unconditional expansion `HasSum` and ordered partial-sum convergence for an
`ℕ`-indexed matrix-valued orthonormal basis. -/
theorem isMatrixOrthonormalBasis_nat_iff {E : ℕ → MatrixL2 G μ s r} :
    IsMatrixOrthonormalBasis E ↔
      (∀ k : ℕ, matrixInner (E k) (E k) = 1) ∧
        Pairwise (fun k j ↦ matrixInner (E k) (E j) = 0) ∧
        ∀ f : MatrixL2 G μ s r,
          Tendsto (fun N ↦ ∑ k ∈ Finset.range N, matrixInner f (E k) • E k) atTop (𝓝 f) := by
  refine ⟨fun hE ↦ ⟨hE.1, hE.2.1, fun f ↦ (hE.2.2 f).tendsto_sum_nat⟩, fun ⟨h1, h2, hlim⟩ ↦ ?_⟩
  refine ⟨h1, h2, fun f ↦ ?_⟩
  have hsum_orth : ∀ S : Finset ℕ,
      ‖∑ k ∈ S, matrixInner f (E k) • E k‖ ^ 2 = ∑ k ∈ S, ‖matrixInner f (E k)‖ ^ 2 :=
    fun S ↦ norm_sum_matrix_smul_sq h1 h2 (fun k ↦ matrixInner f (E k)) S
  have hnorm_sq : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖matrixInner f (E k)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro N
    let S := ∑ k ∈ Finset.range N, matrixInner f (E k) • E k
    have hS1 : matrixInner f S = ∑ k ∈ Finset.range N,
        matrixInner f (E k) * (matrixInner f (E k))ᴴ := by
      rw [matrixInner_sum_right]
    have hS2 : matrixInner S S = ∑ k ∈ Finset.range N,
        matrixInner f (E k) * (matrixInner f (E k))ᴴ :=
      matrixInner_sum_sum h1 h2 (fun k ↦ matrixInner f (E k)) (Finset.range N)
    have hcross : matrixInner f S = matrixInner S S := hS1.trans hS2.symm
    have hcross' : matrixInner S f = matrixInner S S := by
      rw [← matrixInner_conjTranspose, hcross, matrixInner_conjTranspose]
    have hsub : matrixInner (f - S) (f - S) + matrixInner S S = matrixInner f f := by
      rw [matrixInner_sub_left, matrixInner_sub_right, matrixInner_sub_right, hcross, hcross']
      abel
    have hre := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ RCLike.re M.trace) hsub
    simp only [Matrix.trace_add, map_add, re_trace_matrixInner_self] at hre
    have hS_eq : ‖S‖ ^ 2 = ∑ k ∈ Finset.range N, ‖matrixInner f (E k)‖ ^ 2 :=
      hsum_orth (Finset.range N)
    linarith [sq_nonneg ‖f - S‖]
  have hsumm_norm_sq : Summable (fun k : ℕ ↦ ‖matrixInner f (E k)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hnorm_sq
  have hsumm : Summable (fun k : ℕ ↦ matrixInner f (E k) • E k) :=
    summable_matrix_smul_of_norm_sq h1 h2 hsumm_norm_sq
  have htsum_eq : (∑' k : ℕ, matrixInner f (E k) • E k) = f :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat (hlim f)
  simpa only [htsum_eq] using hsumm.hasSum

/-- Parseval's identity for a matrix-valued orthonormal basis:
`HasSum (fun k ↦ ‖matrixInner f (E k)‖ ^ 2) (‖f‖ ^ 2)`. -/
theorem IsMatrixOrthonormalBasis.hasSum_norm_matrixInner_sq {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) (f : MatrixL2 G μ s r) :
    HasSum (fun k ↦ ‖matrixInner f (E k)‖ ^ 2) (‖f‖ ^ 2) := by
  have hnorm : ∀ S : Finset ι,
      ‖∑ k ∈ S, matrixInner f (E k) • E k‖ ^ 2 = ∑ k ∈ S, ‖matrixInner f (E k)‖ ^ 2 :=
    fun S ↦ norm_sum_matrix_smul_sq hE.1 hE.2.1 (fun k ↦ matrixInner f (E k)) S
  have hcont : Continuous (fun v : MatrixL2 G μ s r ↦ ‖v‖ ^ 2) :=
    continuous_norm.pow 2
  have htend : Tendsto (fun S : Finset ι ↦ ∑ k ∈ S, ‖matrixInner f (E k)‖ ^ 2)
      atTop (𝓝 (‖f‖ ^ 2)) := by
    have h1 := (hcont.tendsto f).comp (hE.2.2 f)
    exact h1.congr fun S ↦ hnorm S
  exact htend

/-- Summability of `k ↦ ‖matrixInner f (E k)‖ ^ 2` for a matrix-valued orthonormal basis. -/
theorem IsMatrixOrthonormalBasis.summable_norm_matrixInner_sq {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) (f : MatrixL2 G μ s r) :
    Summable (fun k ↦ ‖matrixInner f (E k)‖ ^ 2) :=
  (hE.hasSum_norm_matrixInner_sq f).summable

/-- Parseval's `tsum` identity `∑' k, ‖matrixInner f (E k)‖ ^ 2 = ‖f‖ ^ 2` for a matrix-valued
orthonormal basis. -/
theorem IsMatrixOrthonormalBasis.tsum_norm_matrixInner_sq {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) (f : MatrixL2 G μ s r) :
    (∑' k, ‖matrixInner f (E k)‖ ^ 2) = ‖f‖ ^ 2 :=
  (hE.hasSum_norm_matrixInner_sq f).tsum_eq

/-- Uniqueness on a matrix-valued orthonormal basis: two matrix-adjointable bounded linear
operators agreeing on all `E k` are equal. -/
theorem IsMatrixOrthonormalBasis.eq_of_isMatrixAdjointable {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T₁ T₂ : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (h₁ : IsMatrixAdjointable T₁) (h₂ : IsMatrixAdjointable T₂)
    (heq : ∀ k, T₁ (E k) = T₂ (E k)) : T₁ = T₂ := by
  ext1 f
  have hs₁ : HasSum (fun k ↦ matrixInner f (E k) • T₁ (E k)) (T₁ f) :=
    (T₁.hasSum (hE.2.2 f)).congr_fun fun k ↦ (h₁.map_matrix_smul (matrixInner f (E k)) (E k)).symm
  have hs₂ : HasSum (fun k ↦ matrixInner f (E k) • T₂ (E k)) (T₂ f) :=
    (T₂.hasSum (hE.2.2 f)).congr_fun fun k ↦ (h₂.map_matrix_smul (matrixInner f (E k)) (E k)).symm
  simp_rw [heq] at hs₁
  exact hs₁.unique hs₂

/-- Diagonal matrix lift `diagMatrixL2 s f : MatrixL2 G μ s s` placing `f : Lp ℂ 2 μ` on every
diagonal entry. -/
def diagMatrixL2 (s : ℕ) (f : Lp ℂ 2 μ) : MatrixL2 G μ s s :=
  matrixL2EntryEquiv.symm (Matrix.diagonal fun _ : Fin s ↦ f)

/-- Definitional formula for `MeasureTheory.diagMatrixL2`. -/
theorem diagMatrixL2_def (s : ℕ) (f : Lp ℂ 2 μ) :
    diagMatrixL2 s f = matrixL2EntryEquiv.symm (Matrix.diagonal fun _ : Fin s ↦ f) := rfl

@[simp]
theorem matrixEntryLpCLM_diagMatrixL2 (s : ℕ) (f : Lp ℂ 2 μ) (i j : Fin s) :
    matrixEntryLpCLM i j (diagMatrixL2 s f) = if i = j then f else 0 := by
  rw [← matrixL2EntryEquiv_apply, diagMatrixL2_def, LinearIsometryEquiv.apply_symm_apply,
    Matrix.diagonal_apply]

theorem matrixL2EntryEquiv_diagMatrixL2 (s : ℕ) (f : Lp ℂ 2 μ) (i j : Fin s) :
    matrixL2EntryEquiv (diagMatrixL2 s f) i j = if i = j then f else 0 :=
  matrixEntryLpCLM_diagMatrixL2 s f i j

/-- Matrix inner product of two diagonal lifts equals `⟪g, f⟫_ℂ • 1`. -/
@[simp]
theorem matrixInner_diagMatrixL2 (s : ℕ) (f g : Lp ℂ 2 μ) :
    matrixInner (diagMatrixL2 s f) (diagMatrixL2 s g) =
      ⟪g, f⟫_ℂ • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  ext i k
  simp only [matrixInner_apply, matrixL2EntryEquiv_diagMatrixL2, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with hik
  · subst hik
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp [hik]
    · simp [hkj]

/-- Lifting any scalar `HilbertBasis ι ℂ (Lp ℂ 2 μ)` diagonally gives a matrix-valued orthonormal
basis of `MatrixL2 G μ s s`. -/
theorem IsMatrixOrthonormalBasis.diag_of_hilbertBasis {ι : Type*} (s : ℕ)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    IsMatrixOrthonormalBasis (fun k ↦ diagMatrixL2 s (b k)) := by
  refine ⟨fun k ↦ ?_, fun k j hkj ↦ ?_, fun f ↦ ?_⟩
  · have h1 : ⟪b k, b k⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k]
      simp
    rw [matrixInner_diagMatrixL2, h1, one_smul]
  · change matrixInner (diagMatrixL2 s (b k)) (diagMatrixL2 s (b j)) = 0
    rw [matrixInner_diagMatrixL2, b.orthonormal.2 (Ne.symm hkj), zero_smul]
  · have heq : (fun k ↦ matrixInner f (diagMatrixL2 s (b k)) • diagMatrixL2 s (b k)) =
        fun k ↦ ∑ i : Fin s, ∑ j : Fin s,
          matrixSingleLpCLM i j (⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k) := by
      funext k
      have hrhs : (∑ i : Fin s, ∑ j : Fin s,
          matrixSingleLpCLM i j (⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k)) =
            matrixL2EntryEquiv.symm
              (Matrix.of fun i j ↦ ⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k) := rfl
      rw [hrhs]
      apply matrixL2EntryEquiv.injective
      refine Matrix.ext fun i j ↦ ?_
      rw [LinearIsometryEquiv.apply_symm_apply, Matrix.of_apply,
        matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrix_smul, Finset.sum_eq_single j]
      · simp only [← matrixL2EntryEquiv_apply, matrixL2EntryEquiv_diagMatrixL2, ↓reduceIte,
          matrixInner_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          simp [hl.symm]
        · simp
      · intro l _ hl
        simp only [← matrixL2EntryEquiv_apply, matrixL2EntryEquiv_diagMatrixL2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hl, smul_zero]
      · simp
    rw [heq]
    have hcoord : ∀ i j : Fin s,
        HasSum (fun k ↦ matrixSingleLpCLM i j (⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k))
          (matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) := fun i j ↦
      (matrixSingleLpCLM i j).hasSum <| by
        simpa [b.repr_apply_apply] using b.hasSum_repr (matrixL2EntryEquiv f i j)
    have hrow : ∀ i : Fin s,
        HasSum (fun k ↦ ∑ j : Fin s,
          matrixSingleLpCLM i j (⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k))
          (∑ j : Fin s, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
      fun i ↦ hasSum_sum fun j _ ↦ hcoord i j
    have htotal : HasSum (fun k ↦ ∑ i : Fin s, ∑ j : Fin s,
          matrixSingleLpCLM i j (⟪b k, matrixL2EntryEquiv f i j⟫_ℂ • b k))
        (∑ i : Fin s, ∑ j : Fin s, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
      hasSum_sum fun i _ ↦ hrow i
    simpa only [← matrixL2EntryEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply] using htotal

end BasesAndFrames

section LCAExistence

private lemma exists_infinite_disjoint_open {G : Type*} [TopologicalSpace G] [T2Space G]
    [Infinite G] :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧
      Pairwise (Function.onFun Disjoint U) := by
  have step : ∀ S : Set G, IsOpen S → S.Infinite →
      ∃ U W : Set G, IsOpen U ∧ U.Nonempty ∧ IsOpen W ∧ W.Infinite ∧ U ⊆ S ∧ W ⊆ S ∧
        Disjoint U W := by
    intro S hSopen hSinf
    obtain ⟨x, hx⟩ := hSinf.nonempty
    obtain ⟨y, hy⟩ := (hSinf.sdiff (Set.finite_singleton x)).nonempty
    have hyS : y ∈ S := hy.1
    have hyx : y ≠ x := fun h ↦ hy.2 (by simp [h])
    obtain ⟨Ux, Uy, hUx, hUy, hxU, hyU, hdisj⟩ := t2_separation hyx.symm
    have hsplit : S = (S ∩ (closure Ux)ᶜ) ∪ (S ∩ closure Ux) := by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    have hinf_or : (S ∩ (closure Ux)ᶜ).Infinite ∨ (S ∩ closure Ux).Infinite := by
      by_contra hcon
      push Not at hcon
      exact hSinf (hsplit ▸ hcon.1.union hcon.2)
    rcases hinf_or with hcomp | hcl
    · exact ⟨S ∩ Ux, S ∩ (closure Ux)ᶜ, hSopen.inter hUx, ⟨x, hx, hxU⟩,
        hSopen.inter isClosed_closure.isOpen_compl, hcomp, Set.inter_subset_left,
        Set.inter_subset_left, Set.disjoint_left.mpr fun z ⟨_, hz1⟩ ⟨_, hz2⟩ ↦
          hz2 (subset_closure hz1)⟩
    · have hynot : y ∉ closure Ux := by
        rw [mem_closure_iff]
        push Not
        exact ⟨Uy, hUy, hyU, Set.disjoint_iff_inter_eq_empty.mp hdisj.symm⟩
      refine ⟨S ∩ (closure Ux)ᶜ, S ∩ Ux, hSopen.inter isClosed_closure.isOpen_compl,
        ⟨y, hyS, hynot⟩, hSopen.inter hUx, ?_, Set.inter_subset_left, Set.inter_subset_left,
        Set.disjoint_left.mpr fun z ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ hz1 (subset_closure hz2)⟩
      by_contra hfin
      have hfin' : (S ∩ Ux).Finite := Set.not_infinite.mp hfin
      have hsub : S ∩ closure Ux ⊆ S ∩ Ux := by
        intro z ⟨hzS, hzcl⟩
        have hz' : z ∈ closure (S ∩ Ux) := by
          rw [mem_closure_iff]
          intro V hV hzV
          have hnz := mem_closure_iff.mp hzcl (V ∩ S) (hV.inter hSopen) ⟨hzV, hzS⟩
          obtain ⟨w, hw1, hw2⟩ := hnz
          exact ⟨w, hw1.1, hw1.2, hw2⟩
        rw [hfin'.isClosed.closure_eq] at hz'
        exact hz'
      exact hcl (hfin'.subset hsub)
  choose! nextU nextW hnext using step
  let W : ℕ → Set G := Nat.rec Set.univ (fun _ wn ↦ nextW wn)
  let U : ℕ → Set G := fun n ↦ nextU (W n)
  have hW : ∀ n, IsOpen (W n) ∧ (W n).Infinite := by
    intro n
    induction n with
    | zero => exact ⟨isOpen_univ, Set.infinite_univ⟩
    | succ n ih => exact ⟨(hnext (W n) ih.1 ih.2).2.2.1, (hnext (W n) ih.1 ih.2).2.2.2.1⟩
  have hU_sub : ∀ n, U n ⊆ W n := fun n ↦ (hnext (W n) (hW n).1 (hW n).2).2.2.2.2.1
  have hW_mono : ∀ m n, m ≤ n → W n ⊆ W m := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step hkm ih =>
      rename_i k
      exact Subset.trans (hnext (W k) (hW k).1 (hW k).2).2.2.2.2.2.1 ih
  refine ⟨U, fun n ↦ (hnext (W n) (hW n).1 (hW n).2).1,
    fun n ↦ (hnext (W n) (hW n).1 (hW n).2).2.1, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hdisj : Disjoint (U i) (W (i + 1)) :=
      (hnext (W i) (hW i).1 (hW i).2).2.2.2.2.2.2
    exact hdisj.mono_right ((hU_sub j).trans (hW_mono (i + 1) j hlt))
  · have hdisj : Disjoint (U j) (W (j + 1)) :=
      (hnext (W j) (hW j).1 (hW j).2).2.2.2.2.2.2
    exact (hdisj.mono_right ((hU_sub i).trans (hW_mono (j + 1) i hlt))).symm

/-- For a locally compact $T_2$ space `G` that is infinite and equipped with a Borel measure
`μ` that is finite on compact sets and positive on nonempty open sets, `Lp ℂ 2 μ` is
infinite-dimensional. -/
private theorem not_finiteDimensional_lp_of_infinite {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [Infinite G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) := by
  intro hfd
  obtain ⟨U, hUopen, hUne, hUdisj⟩ := exists_infinite_disjoint_open (G := G)
  have hfin_open : ∀ n, ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ V ⊆ U n ∧ μ V ≠ ⊤ := by
    intro n
    obtain ⟨x, hx⟩ := hUne n
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds x
    refine ⟨U n ∩ interior K, (hUopen n).inter isOpen_interior,
      ⟨x, hx, mem_interior_iff_mem_nhds.mpr hKnhds⟩, Set.inter_subset_left, ?_⟩
    exact (lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans interior_subset))
      hKcomp.measure_lt_top).ne
  choose V hVopen hVne hVsub hVfin using hfin_open
  have hVpos : ∀ n, 0 < μ (V n) := fun n ↦ (hVopen n).measure_pos μ (hVne n)
  let e : ℕ → Lp ℂ 2 μ := fun n ↦
    ((μ.real (V n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      indicatorConstLp 2 (hVopen n).measurableSet (hVfin n) (1 : ℂ)
  have hnorm_e : ∀ n, ‖e n‖ = 1 := by
    intro n
    have hμpos : 0 < μ.real (V n) := ENNReal.toReal_pos (hVpos n).ne' (hVfin n)
    rw [norm_smul, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hμpos.le _)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_add hμpos]
    norm_num
  have horth : Orthonormal ℂ e := by
    refine ⟨hnorm_e, fun m n hmn ↦ ?_⟩
    have hdisj_mn : Disjoint (V m) (V n) := (hUdisj hmn).mono (hVsub m) (hVsub n)
    dsimp only [e]
    rw [inner_smul_left, inner_smul_right, L2.inner_def]
    have h0 : ∫ x, ⟪indicatorConstLp 2 (hVopen m).measurableSet (hVfin m) (1 : ℂ) x,
        indicatorConstLp 2 (hVopen n).measurableSet (hVfin n) (1 : ℂ) x⟫_ℂ ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [indicatorConstLp_coeFn (s := V m) (p := 2) (hs := (hVopen m).measurableSet)
          (hμs := hVfin m) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (s := V n) (p := 2) (hs := (hVopen n).measurableSet)
          (hμs := hVfin n) (c := (1 : ℂ))] with x hm hn
      rw [hm, hn]
      by_cases hxm : x ∈ V m
      · have hxn : x ∉ V n := Set.disjoint_left.mp hdisj_mn hxm
        simp [hxm, hxn]
      · simp [hxm]
    rw [h0, mul_zero, mul_zero]
  have hlin' := (horth.comp (Fin.val : Fin (Module.finrank ℂ (Lp ℂ 2 μ) + 1) → ℕ)
    Fin.val_injective).linearIndependent
  have hcard := hlin'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Every infinite metrizable $\sigma$-compact locally compact additive group equipped with the
Borel $\sigma$-algebra and an additive Haar measure admits an `ℕ`-indexed `HilbertBasis` of
`Lp ℂ 2 μ`. -/
theorem nonempty_hilbertBasis_nat_lp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [SigmaCompactSpace G] [Infinite G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] :
    Nonempty (HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) := by
  have : SecondCountableTopology G := by
    have : LindelofSpace G := inferInstance
    infer_instance
  have : SecondCountableTopology (Lp ℂ 2 μ) := by
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    infer_instance
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := inferInstance
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have hcount : Countable ι := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i ↦ Metric.ball (b i) (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
    intro i j hij
    change Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hdist_lt : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) z + dist z (b j) := dist_triangle _ _ _
        _ = dist z (b i) + dist z (b j) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hzi) (Metric.mem_ball.mp hzj)
        _ = 1 := by norm_num
    have hdist_sq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), b.orthonormal.2 hij, RCLike.zero_re, mul_zero,
        sub_zero, b.orthonormal.1 i, b.orthonormal.1 j]
      norm_num
    have hsq_lt : dist (b i) (b j) ^ 2 < 1 := by nlinarith [dist_nonneg (x := b i) (y := b j)]
    linarith
  have hinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have := Fintype.ofFinite ι
    exact not_finiteDimensional_lp_of_infinite μ
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨hden⟩ := nonempty_denumerable ι
  let e : ι ≃ ℕ := Denumerable.eqv ι
  let bNat : HilbertBasis ℕ ℂ (Lp ℂ 2 μ) :=
    HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective)
      (by rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge)
  exact ⟨bNat⟩

/-- Construction of an `ℕ`-indexed matrix-valued orthonormal basis for `MatrixL2 G μ s r` over an
infinite metrizable $\sigma$-compact locally compact additive group whenever `r ≠ 0`. -/
theorem exists_isMatrixOrthonormalBasis {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [SigmaCompactSpace G] [Infinite G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (s r : ℕ) [NeZero r] :
    ∃ E : ℕ → MatrixL2 G μ s r, IsMatrixOrthonormalBasis E := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun f ↦ ?_⟩
    have hf : f = 0 := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_zero (Matrix (Fin 0) (Fin r) ℂ) 2 μ] with _ _
      exact Subsingleton.elim _ _
    subst hf
    simpa only [matrixInner_zero_left, zero_smul] using hasSum_zero
  · have : NeZero s := ⟨hs.ne'⟩
    obtain ⟨b⟩ := nonempty_hilbertBasis_nat_lp μ
    let eR : ℕ ≃ ℕ × Fin r := Nat.divModEquiv r
    let eS : ℕ × Fin s ≃ ℕ := (Nat.divModEquiv s).symm
    let φ : ℕ × Fin s ≃ ℕ × Fin r := eS.trans eR
    let w : ℕ × Fin r → (Fin r → Lp ℂ 2 μ) := fun ⟨n, j⟩ j' ↦ if j' = j then b n else 0
    let E : ℕ → MatrixL2 G μ s r := fun k ↦
      matrixL2EntryEquiv.symm (Matrix.of fun i j ↦ w (φ (k, i)) j)
    have hw_inner : ∀ p q : ℕ × Fin r,
        (∑ j : Fin r, ⟪w q j, w p j⟫_ℂ) = if q = p then 1 else 0 := by
      rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩
      by_cases h12 : (n₂, j₂) = (n₁, j₁)
      · rcases Prod.ext_iff.mp h12 with ⟨rfl, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single j₂]
        · simp [w, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
        · intro j _ hj
          simp [w, hj]
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
        by_cases hj : j₁ = j₂
        · subst hj
          have hn : n₂ ≠ n₁ := fun h ↦ h12 (by subst h; rfl)
          rw [Finset.sum_eq_single j₁]
          · simp [w, b.orthonormal.2 hn]
          · intro j _ hj'
            simp [w, hj']
          · simp
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjj : j = j₁
          · subst hjj
            simp [w, hj]
          · simp [w, hjj]
    have hE_inner : ∀ k₁ k₂ : ℕ,
        matrixInner (E k₁) (E k₂) = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      ext i₁ i₂
      simp only [matrixInner_apply, E, LinearIsometryEquiv.apply_symm_apply, Matrix.of_apply]
      rw [hw_inner (φ (k₁, i₁)) (φ (k₂, i₂))]
      simp only [Equiv.apply_eq_iff_eq, Prod.ext_iff]
      by_cases hk : k₁ = k₂
      · subst hk
        simp [Matrix.one_apply, eq_comm]
      · simp [hk, Ne.symm hk]
    refine ⟨E, fun k ↦ by simpa using hE_inner k k,
      fun k₁ k₂ hne ↦ by simpa [hne] using hE_inner k₁ k₂, fun f ↦ ?_⟩
    have hrow_coord : ∀ (i : Fin s) (j : Fin r),
        HasSum (fun kp : ℕ × Fin s ↦
          matrixSingleLpCLM i j
            ((∑ j' : Fin r, ⟪w (φ kp) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ kp) j))
          (matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) := by
      intro i j
      let c : ℕ × Fin r → ℂ := fun nj ↦ ⟪b nj.1, matrixL2EntryEquiv f i nj.2⟫_ℂ
      have hc : ∀ kp : ℕ × Fin s,
          (∑ j' : Fin r, ⟪w (φ kp) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ kp) j =
            if (φ kp).2 = j then c (φ kp) • b (φ kp).1 else 0 := by
        intro kp
        obtain ⟨n, j₀⟩ := φ kp
        have hsum : (∑ j' : Fin r, ⟪w (n, j₀) j', matrixL2EntryEquiv f i j'⟫_ℂ) =
            ⟪b n, matrixL2EntryEquiv f i j₀⟫_ℂ := by
          rw [Finset.sum_eq_single j₀]
          · simp [w]
          · intro j' _ hj'
            simp [w, hj']
          · simp
        rw [hsum]
        dsimp only [w]
        by_cases hj0 : j₀ = j
        · subst hj0
          simp [c]
        · simp [hj0, Ne.symm hj0]
      have hhas_b : HasSum (fun n : ℕ ↦ matrixSingleLpCLM i j (c (n, j) • b n))
          (matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
        (matrixSingleLpCLM i j).hasSum <| by
          simpa [c, b.repr_apply_apply] using b.hasSum_repr (matrixL2EntryEquiv f i j)
      have hhas_r : HasSum
          (fun nj : ℕ × Fin r ↦
            if nj.2 = j then matrixSingleLpCLM i j (c nj • b nj.1) else 0)
          (matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) := by
        have hinj : Function.Injective (fun n : ℕ ↦ (n, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
        rw [← (Function.Injective.hasSum_iff hinj ?_)]
        · refine hhas_b.congr_fun fun n ↦ ?_
          simp
        · rintro ⟨n', j'⟩ hmem
          by_cases hjj' : j' = j
          · subst hjj'
            exact absurd ⟨n', rfl⟩ hmem
          · simp [hjj']
      have hhas_phi := (φ.hasSum_iff).mpr hhas_r
      refine hhas_phi.congr_fun fun kp ↦ ?_
      rw [Function.comp_apply, hc kp]
      split_ifs <;> simp
    have hrow : ∀ i : Fin s,
        HasSum (fun kp : ℕ × Fin s ↦ ∑ j : Fin r,
          matrixSingleLpCLM i j
            ((∑ j' : Fin r, ⟪w (φ kp) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ kp) j))
          (∑ j : Fin r, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
      fun i ↦ hasSum_sum fun j _ ↦ hrow_coord i j
    have htot : HasSum (fun kp : ℕ × Fin s ↦ ∑ i : Fin s, ∑ j : Fin r,
          matrixSingleLpCLM i j
            ((∑ j' : Fin r, ⟪w (φ kp) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ kp) j))
          (∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
      hasSum_sum fun i _ ↦ hrow i
    have hprod : HasSum (fun k : ℕ ↦ ∑ p : Fin s, ∑ i : Fin s, ∑ j : Fin r,
          matrixSingleLpCLM i j
            ((∑ j' : Fin r, ⟪w (φ (k, p)) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ (k, p)) j))
          (∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) :=
      htot.prod_fiberwise fun k ↦ hasSum_fintype _
    have hcongr : ∀ k : ℕ, matrixInner f (E k) • E k =
        ∑ p : Fin s, ∑ i : Fin s, ∑ j : Fin r,
          matrixSingleLpCLM i j
            ((∑ j' : Fin r, ⟪w (φ (k, p)) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ (k, p)) j) := by
      intro k
      apply matrixL2EntryEquiv.injective
      refine Matrix.ext fun i₀ j₀ ↦ ?_
      rw [matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrix_smul]
      have hinner_eq : ∀ p : Fin s,
          matrixInner f (E k) i₀ p =
            ∑ j' : Fin r, ⟪w (φ (k, p)) j', matrixL2EntryEquiv f i₀ j'⟫_ℂ := fun p ↦ by
        rw [matrixInner_apply]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [E, LinearIsometryEquiv.apply_symm_apply, Matrix.of_apply]
      have hEk : ∀ p : Fin s, matrixEntryLpCLM p j₀ (E k) = w (φ (k, p)) j₀ := fun p ↦ by
        simp only [E, ← matrixL2EntryEquiv_apply, LinearIsometryEquiv.apply_symm_apply,
          Matrix.of_apply]
      simp_rw [hinner_eq, hEk]
      have hsymm : ∀ p : Fin s,
          (∑ i : Fin s, ∑ j : Fin r,
            matrixSingleLpCLM i j
              ((∑ j' : Fin r, ⟪w (φ (k, p)) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ (k, p)) j)) =
            matrixL2EntryEquiv.symm (Matrix.of fun i j ↦
              (∑ j' : Fin r, ⟪w (φ (k, p)) j', matrixL2EntryEquiv f i j'⟫_ℂ) • w (φ (k, p)) j) :=
        fun _ ↦ rfl
      simp_rw [hsymm]
      rw [matrixL2EntryEquiv_apply, map_sum (matrixEntryLpCLM i₀ j₀)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← matrixL2EntryEquiv_apply, LinearIsometryEquiv.apply_symm_apply, Matrix.of_apply]
    have htarget :
        (∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (matrixL2EntryEquiv f i j)) = f := by
      rw [← matrixL2EntryEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    simpa only [htarget] using hprod.congr_fun fun k ↦ hcongr k

/-- Over any finite measurable space `(G, μ)` with `s ≠ 0`, there is no `ℕ`-indexed matrix-valued
orthonormal basis of `MatrixL2 G μ s r`. -/
theorem not_isMatrixOrthonormalBasis_of_finite {G : Type*} [Finite G] [MeasurableSpace G]
    (μ : Measure G) (s r : ℕ) [NeZero s] (E : ℕ → MatrixL2 G μ s r) :
    ¬ IsMatrixOrthonormalBasis E := by
  intro hE
  have := Fintype.ofFinite G
  let S : Submodule ℂ (G → Matrix (Fin s) (Fin r) ℂ) :=
    { carrier := {f | MemLp f 2 μ}
      zero_mem' := MemLp.zero
      add_mem' := fun ha hb ↦ ha.add hb
      smul_mem' := fun c _ hf ↦ hf.const_smul c }
  let toLpMap : S →ₗ[ℂ] MatrixL2 G μ s r :=
    { toFun := fun f ↦ f.2.toLp f.1
      map_add' := fun f g ↦ (MemLp.toLp_add f.2 g.2).symm
      map_smul' := fun c f ↦ (MemLp.toLp_const_smul c f.2).symm }
  have hsurj : Function.Surjective toLpMap := fun f ↦
    ⟨⟨⇑f, Lp.memLp f⟩, Lp.toLp_coeFn f (Lp.memLp f)⟩
  have hfd : FiniteDimensional ℂ (MatrixL2 G μ s r) :=
    Module.Finite.of_surjective toLpMap hsurj
  have hnorm_E : ∀ k : ℕ, ‖E k‖ = Real.sqrt s := by
    intro k
    rw [norm_eq_sqrt_re_trace_matrixInner, hE.1 k]
    simp
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let e : ℕ → MatrixL2 G μ s r := fun k ↦ ((Real.sqrt s)⁻¹ : ℂ) • E k
  have horth : Orthonormal ℂ e := by
    refine ⟨fun k ↦ ?_, fun k j hkj ↦ ?_⟩
    · rw [norm_smul, hnorm_E k, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hspos)]
    · change ⟪e k, e j⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, ← trace_matrixInner, hE.2.1 hkj.symm]
      simp
  have hlin := (horth.comp (Fin.val : Fin (Module.finrank ℂ (MatrixL2 G μ s r) + 1) → ℕ)
    Fin.val_injective).linearIndependent
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- On a finite Borel $T_1$ space `(G, μ)` with finite measure, every function into
`Matrix (Fin s) (Fin r) ℂ` belongs to `MemLp · 2 μ`, and for `s ≠ 0` there is no `ℕ`-indexed
matrix-valued orthonormal basis of `MatrixL2 G μ s r`. -/
theorem memLp_and_not_isMatrixOrthonormalBasis_of_finite_borel {G : Type*}
    [TopologicalSpace G] [T1Space G] [Finite G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (s r : ℕ) [NeZero s] :
    (∀ f : G → Matrix (Fin s) (Fin r) ℂ, MemLp f 2 μ) ∧
      ∀ E : ℕ → MatrixL2 G μ s r, ¬ IsMatrixOrthonormalBasis E := by
  refine ⟨fun f ↦ ?_, not_isMatrixOrthonormalBasis_of_finite μ s r⟩
  have := Fintype.ofFinite G
  have : DiscreteTopology G := inferInstance
  exact MemLp.of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable
    (∑ x : G, ‖f x‖) (Filter.Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x))

end LCAExistence

section RieszAndFrames

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- A family `F : ι → MatrixL2 G μ s r` is a **matrix-valued Riesz basis** of `MatrixL2 G μ s r`
if `F k = U (E k)` for some matrix-valued orthonormal basis `E` and some bijective
matrix-adjointable bounded `ℂ`-linear operator `U`. -/
def IsMatrixRieszBasis {ι : Type*} (F : ι → MatrixL2 G μ s r) : Prop :=
  ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (E : ι → MatrixL2 G μ s r),
    IsMatrixOrthonormalBasis E ∧ Function.Bijective U ∧ IsMatrixAdjointable U ∧ ∀ k, F k = U (E k)

/-- Definitional formula for `MeasureTheory.IsMatrixRieszBasis`. -/
theorem isMatrixRieszBasis_def {ι : Type*} (F : ι → MatrixL2 G μ s r) :
    IsMatrixRieszBasis F =
      ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (E : ι → MatrixL2 G μ s r),
        IsMatrixOrthonormalBasis E ∧ Function.Bijective U ∧ IsMatrixAdjointable U ∧
          ∀ k, F k = U (E k) := rfl

/-- Characterization of `MeasureTheory.IsMatrixRieszBasis`. -/
@[simp, grind =]
theorem isMatrixRieszBasis_iff {ι : Type*} {F : ι → MatrixL2 G μ s r} :
    IsMatrixRieszBasis F ↔
      ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (E : ι → MatrixL2 G μ s r),
        IsMatrixOrthonormalBasis E ∧ Function.Bijective U ∧ IsMatrixAdjointable U ∧
          ∀ k, F k = U (E k) := Iff.rfl

/-- Image of a matrix-valued orthonormal basis under a bijective matrix-adjointable operator is a
matrix-valued Riesz basis. -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis_map {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    IsMatrixRieszBasis (fun k ↦ U (E k)) :=
  ⟨U, E, hE, hU_bij, hU_adj, fun _ ↦ rfl⟩

/-- Every matrix-valued orthonormal basis is a matrix-valued Riesz basis (via the identity
operator). -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis E :=
  ⟨1, E, hE, Function.bijective_id, isMatrixAdjointable_one, fun _ ↦ rfl⟩

/-- Unitary basis-change operator mapping a matrix-valued orthonormal basis `E` to another
matrix-valued orthonormal basis `E'`. -/
private def basisChangeCLM {ι : Type*} {E E' : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) (hE' : IsMatrixOrthonormalBasis E') :
    MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r := by
  have hsumm : ∀ f : MatrixL2 G μ s r, Summable (fun k ↦ matrixInner f (E k) • E' k) :=
    fun f ↦ summable_matrix_smul_of_norm_sq hE'.1 hE'.2.1 (hE.summable_norm_matrixInner_sq f)
  have hnorm_eq : ∀ f : MatrixL2 G μ s r, ‖∑' k, matrixInner f (E k) • E' k‖ = ‖f‖ := by
    intro f
    have hcont : Continuous (fun v : MatrixL2 G μ s r ↦ ‖v‖ ^ 2) := continuous_norm.pow 2
    have ht1 : Tendsto (fun S : Finset ι ↦ ‖∑ k ∈ S, matrixInner f (E k) • E' k‖ ^ 2)
        atTop (𝓝 (‖∑' k, matrixInner f (E k) • E' k‖ ^ 2)) :=
      (hcont.tendsto _).comp (hsumm f).hasSum
    have ht2 : Tendsto (fun S : Finset ι ↦ ∑ k ∈ S, ‖matrixInner f (E k)‖ ^ 2)
        atTop (𝓝 (‖f‖ ^ 2)) := hE.hasSum_norm_matrixInner_sq f
    have hsq : ‖∑' k, matrixInner f (E k) • E' k‖ ^ 2 = ‖f‖ ^ 2 := by
      refine tendsto_nhds_unique (ht1.congr fun S ↦ ?_) ht2
      exact norm_sum_matrix_smul_sq hE'.1 hE'.2.1 (fun k ↦ matrixInner f (E k)) S
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' k, matrixInner f (E k) • E' k
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [matrixInner_add_left, add_smul]
        exact (hsumm f₁).tsum_add (hsumm f₂)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        simp_rw [matrixInner_smul_left, smul_assoc]
        exact ((hsumm f).hasSum.const_smul c).tsum_eq }
    1 fun f ↦ by
      rw [one_mul]
      exact (hnorm_eq f).le

private lemma basisChangeCLM_apply_basis {ι : Type*} {E E' : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) (hE' : IsMatrixOrthonormalBasis E') (k : ι) :
    basisChangeCLM hE hE' (E k) = E' k := by
  classical
  change (∑' j, matrixInner (E k) (E j) • E' j) = E' k
  rw [tsum_eq_single k]
  · rw [hE.1 k, one_smul]
  · intro j hj
    rw [hE.2.1 hj.symm, zero_smul]

private lemma isMatrixAdjointable_basisChangeCLM {ι : Type*} {E E' : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) (hE' : IsMatrixOrthonormalBasis E') :
    IsMatrixAdjointable (basisChangeCLM hE hE') := by
  rw [isMatrixAdjointable_iff_map_matrix_smul]
  intro M f
  change (∑' k, matrixInner (M • f) (E k) • E' k) =
    M • ∑' k, matrixInner f (E k) • E' k
  have hsumm : Summable (fun k ↦ matrixInner f (E k) • E' k) :=
    summable_matrix_smul_of_norm_sq hE'.1 hE'.2.1 (hE.summable_norm_matrixInner_sq f)
  have hM := (matrixMulLeftCLM M).hasSum hsumm.hasSum
  have hM' : HasSum (fun k ↦ matrixInner (M • f) (E k) • E' k)
      (M • ∑' k, matrixInner f (E k) • E' k) := by
    refine hM.congr_fun fun k ↦ ?_
    change matrixInner (M • f) (E k) • E' k = M • (matrixInner f (E k) • E' k)
    rw [← mul_smul, matrixInner_matrix_smul_left]
  exact hM'.tsum_eq

private lemma bijective_basisChangeCLM {ι : Type*} {E E' : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) (hE' : IsMatrixOrthonormalBasis E') :
    Function.Bijective (basisChangeCLM hE hE') := by
  have hinv₁ : (basisChangeCLM hE' hE).comp (basisChangeCLM hE hE') = 1 :=
    hE.eq_of_isMatrixAdjointable
      ((isMatrixAdjointable_basisChangeCLM hE' hE).comp (isMatrixAdjointable_basisChangeCLM hE hE'))
      isMatrixAdjointable_one fun k ↦ by
        rw [ContinuousLinearMap.comp_apply, basisChangeCLM_apply_basis, basisChangeCLM_apply_basis]
        rfl
  have hinv₂ : (basisChangeCLM hE hE').comp (basisChangeCLM hE' hE) = 1 :=
    hE'.eq_of_isMatrixAdjointable
      ((isMatrixAdjointable_basisChangeCLM hE hE').comp (isMatrixAdjointable_basisChangeCLM hE' hE))
      isMatrixAdjointable_one fun k ↦ by
        rw [ContinuousLinearMap.comp_apply, basisChangeCLM_apply_basis, basisChangeCLM_apply_basis]
        rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨basisChangeCLM hE' hE,
    fun f ↦ by simpa using congrArg (fun T ↦ T f) hinv₁,
    fun g ↦ by simpa using congrArg (fun T ↦ T g) hinv₂⟩

/-- Fundamental characterization of matrix-valued Riesz bases: for a matrix-adjointable operator
`T` and a matrix-valued orthonormal basis `E`, `{T (E k)}` is a matrix-valued Riesz basis if and
only if `T` is bijective. -/
theorem isMatrixRieszBasis_map_iff_bijective {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT : IsMatrixAdjointable T) :
    IsMatrixRieszBasis (fun k ↦ T (E k)) ↔ Function.Bijective T := by
  refine ⟨?_, fun hbij ↦ hE.isMatrixRieszBasis_map hbij hT⟩
  rintro ⟨U, E', hE', hU_bij, hU_adj, hEq⟩
  let W := basisChangeCLM hE hE'
  have hW_adj : IsMatrixAdjointable W := isMatrixAdjointable_basisChangeCLM hE hE'
  have hW_bij : Function.Bijective W := bijective_basisChangeCLM hE hE'
  have hTUW : T = U.comp W :=
    hE.eq_of_isMatrixAdjointable hT (hU_adj.comp hW_adj) fun k ↦ by
      rw [ContinuousLinearMap.comp_apply, basisChangeCLM_apply_basis]
      exact hEq k
  rw [hTUW]
  exact hU_bij.comp hW_bij

/-- A family `F : ι → MatrixL2 G μ s r` is a **matrix-valued frame with bounds `(A, B)`** if
`0 < A ≤ B`, `k ↦ ‖matrixInner f (F k)‖ ^ 2` is summable for every `f`, and
`A * ‖f‖ ^ 2 ≤ ∑' k, ‖matrixInner f (F k)‖ ^ 2 ≤ B * ‖f‖ ^ 2`. -/
def IsMatrixFrameWith {ι : Type*} (A B : ℝ) (F : ι → MatrixL2 G μ s r) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : MatrixL2 G μ s r,
    Summable (fun k ↦ ‖matrixInner f (F k)‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' k, ‖matrixInner f (F k)‖ ^ 2) ∧
      (∑' k, ‖matrixInner f (F k)‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional formula for `MeasureTheory.IsMatrixFrameWith`. -/
theorem isMatrixFrameWith_def {ι : Type*} (A B : ℝ) (F : ι → MatrixL2 G μ s r) :
    IsMatrixFrameWith A B F =
      (0 < A ∧ A ≤ B ∧ ∀ f : MatrixL2 G μ s r,
        Summable (fun k ↦ ‖matrixInner f (F k)‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' k, ‖matrixInner f (F k)‖ ^ 2) ∧
          (∑' k, ‖matrixInner f (F k)‖ ^ 2) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `MeasureTheory.IsMatrixFrameWith`. -/
@[simp, grind =]
theorem isMatrixFrameWith_iff {ι : Type*} {A B : ℝ} {F : ι → MatrixL2 G μ s r} :
    IsMatrixFrameWith A B F ↔
      0 < A ∧ A ≤ B ∧ ∀ f : MatrixL2 G μ s r,
        Summable (fun k ↦ ‖matrixInner f (F k)‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' k, ‖matrixInner f (F k)‖ ^ 2) ∧
          (∑' k, ‖matrixInner f (F k)‖ ^ 2) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- A family `F : ι → MatrixL2 G μ s r` is a **matrix-valued frame** if it is a matrix-valued
frame with some positive bounds `(A, B)`. -/
def IsMatrixFrame {ι : Type*} (F : ι → MatrixL2 G μ s r) : Prop :=
  ∃ A B : ℝ, IsMatrixFrameWith A B F

/-- Definitional formula for `MeasureTheory.IsMatrixFrame`. -/
theorem isMatrixFrame_def {ι : Type*} (F : ι → MatrixL2 G μ s r) :
    IsMatrixFrame F = ∃ A B : ℝ, IsMatrixFrameWith A B F := rfl

/-- Characterization of `MeasureTheory.IsMatrixFrame`. -/
@[simp, grind =]
theorem isMatrixFrame_iff {ι : Type*} {F : ι → MatrixL2 G μ s r} :
    IsMatrixFrame F ↔ ∃ A B : ℝ, IsMatrixFrameWith A B F := Iff.rfl

/-- A family `F : ι → MatrixL2 G μ s r` is a **tight matrix-valued frame** if it is a
matrix-valued frame with equal lower and upper bounds `A = B`. -/
def IsTightMatrixFrame {ι : Type*} (F : ι → MatrixL2 G μ s r) : Prop :=
  ∃ A : ℝ, IsMatrixFrameWith A A F

/-- Definitional formula for `MeasureTheory.IsTightMatrixFrame`. -/
theorem isTightMatrixFrame_def {ι : Type*} (F : ι → MatrixL2 G μ s r) :
    IsTightMatrixFrame F = ∃ A : ℝ, IsMatrixFrameWith A A F := rfl

/-- Characterization of `MeasureTheory.IsTightMatrixFrame`. -/
@[simp, grind =]
theorem isTightMatrixFrame_iff {ι : Type*} {F : ι → MatrixL2 G μ s r} :
    IsTightMatrixFrame F ↔ ∃ A : ℝ, IsMatrixFrameWith A A F := Iff.rfl

/-- A family `F : ι → MatrixL2 G μ s r` is a **Parseval matrix-valued frame** if it is a
`(1, 1)`-matrix-valued frame. -/
def IsParsevalMatrixFrame {ι : Type*} (F : ι → MatrixL2 G μ s r) : Prop :=
  IsMatrixFrameWith 1 1 F

/-- Definitional formula for `MeasureTheory.IsParsevalMatrixFrame`. -/
theorem isParsevalMatrixFrame_def {ι : Type*} (F : ι → MatrixL2 G μ s r) :
    IsParsevalMatrixFrame F = IsMatrixFrameWith 1 1 F := rfl

/-- Characterization of `MeasureTheory.IsParsevalMatrixFrame`. -/
@[simp, grind =]
theorem isParsevalMatrixFrame_iff {ι : Type*} {F : ι → MatrixL2 G μ s r} :
    IsParsevalMatrixFrame F ↔ IsMatrixFrameWith 1 1 F := Iff.rfl

/-- Every matrix-valued orthonormal basis is a Parseval matrix-valued frame. -/
theorem IsMatrixOrthonormalBasis.isParsevalMatrixFrame {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsParsevalMatrixFrame E := by
  refine ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have htsum := hE.tsum_norm_matrixInner_sq f
  refine ⟨hE.summable_norm_matrixInner_sq f, ?_, ?_⟩
  · rw [htsum, one_mul]
  · rw [htsum, one_mul]

/-- Every matrix-valued orthonormal basis is a tight matrix-valued frame. -/
theorem IsMatrixOrthonormalBasis.isTightMatrixFrame {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsTightMatrixFrame E :=
  ⟨1, hE.isParsevalMatrixFrame⟩

/-- Every matrix-valued orthonormal basis is a matrix-valued frame. -/
theorem IsMatrixOrthonormalBasis.isMatrixFrame {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixFrame E :=
  ⟨1, 1, hE.isParsevalMatrixFrame⟩

/-- Quantitative frame bounds for the image of a matrix-valued orthonormal basis under a bijective
matrix-adjointable operator: `‖eU.symm‖⁻¹ ^ 2` and `‖U‖ ^ 2`. -/
theorem IsMatrixOrthonormalBasis.isMatrixFrameWith_map [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    let eU : MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r :=
      ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
        (LinearMap.range_eq_top.mpr hU_bij.2)
    IsMatrixFrameWith (‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ 2)
      (‖U‖ ^ 2) (fun k ↦ U (E k)) := by
  intro eU
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hEk₀_ne : E k₀ ≠ 0 := by
    intro h0
    have h1 := hE.1 k₀
    rw [h0, matrixInner_zero_left] at h1
    have htr := congrArg Matrix.trace h1
    simp only [Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin] at htr
    exact (Nat.cast_ne_zero.mpr (NeZero.ne s)) htr.symm
  have hU_pos : 0 < ‖U‖ := by
    by_contra hcon
    push Not at hcon
    have hU0 : U = 0 := norm_le_zero_iff.mp hcon
    have h0 : U (E k₀) = U 0 := by simp [hU0]
    exact hEk₀_ne (hU_bij.1 h0)
  have heU_pos : 0 < ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ := by
    by_contra hcon
    push Not at hcon
    have h0 : (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) = 0 := norm_le_zero_iff.mp hcon
    have hEk : E k₀ = 0 := by
      have := congrArg (fun T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r ↦ T (U (E k₀))) h0
      simpa only [ContinuousLinearEquiv.coe_coe, zero_apply] using
        (eU.symm_apply_apply (E k₀)).symm.trans this
    exact hEk₀_ne hEk
  have hinv_le : ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ≤ ‖U‖ := by
    rw [inv_le_iff_one_le_mul₀' heU_pos]
    have hbd : ‖E k₀‖ ≤
        ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖U‖ * ‖E k₀‖ := by
      calc
        ‖E k₀‖ = ‖eU.symm (eU (E k₀))‖ := by rw [eU.symm_apply_apply]
        _ = ‖eU.symm (U (E k₀))‖ := rfl
        _ ≤ ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖U (E k₀)‖ :=
            (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r).le_opNorm _
        _ ≤ ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * (‖U‖ * ‖E k₀‖) :=
            mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
        _ = ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖U‖ * ‖E k₀‖ := by ring
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) (norm_pos_iff.mpr hEk₀_ne)
  have hA_pos : 0 < ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr heU_pos)
  have hAB : ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ 2 ≤ ‖U‖ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr heU_pos.le) hinv_le 2
  refine ⟨hA_pos, hAB, fun f ↦ ?_⟩
  have heq : ∀ k, matrixInner f (U (E k)) = matrixInner ((U†) f) (E k) := fun k ↦ by
    rw [← matrixInner_conjTranspose f (U (E k)), isMatrixAdjointable_iff.mp hU_adj (E k) f,
      matrixInner_conjTranspose]
  have hsum : HasSum (fun k ↦ ‖matrixInner f (U (E k))‖ ^ 2) (‖(U†) f‖ ^ 2) :=
    (hE.hasSum_norm_matrixInner_sq ((U†) f)).congr_fun fun k ↦ by rw [heq k]
  refine ⟨hsum.summable, ?_, ?_⟩
  · dsimp only
    rw [hsum.tsum_eq]
    have hlow : ‖f‖ ≤ ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖(U†) f‖ := by
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have hsq : ‖f‖ ^ 2 ≤
            (‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖(U†) f‖) * ‖f‖ := by
          calc
            ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq f).symm
            _ = RCLike.re ⟪eU (eU.symm f), f⟫_ℂ := by rw [eU.apply_symm_apply]
            _ = RCLike.re ⟪U (eU.symm f), f⟫_ℂ := rfl
            _ = RCLike.re ⟪eU.symm f, (U†) f⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
            _ ≤ ‖⟪eU.symm f, (U†) f⟫_ℂ‖ := RCLike.re_le_norm _
            _ ≤ ‖eU.symm f‖ * ‖(U†) f‖ := norm_inner_le_norm _ _
            _ ≤ (‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖f‖) * ‖(U†) f‖ :=
                mul_le_mul_of_nonneg_right
                  ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r).le_opNorm f)
                  (norm_nonneg _)
            _ = (‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ * ‖(U†) f‖) * ‖f‖ := by
                ring
        rw [sq] at hsq
        exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hf0)
    have hlow' : ‖(eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ * ‖f‖ ≤ ‖(U†) f‖ := by
      rw [inv_mul_le_iff₀ heU_pos]
      exact hlow
    have hsq := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr heU_pos.le) (norm_nonneg f)) hlow' 2
    simpa only [mul_pow] using hsq
  · dsimp only
    rw [hsum.tsum_eq]
    have hup : ‖(U†) f‖ ≤ ‖U‖ * ‖f‖ := by
      calc
        ‖(U†) f‖ ≤ ‖U†‖ * ‖f‖ := (U†).le_opNorm f
        _ = ‖U‖ * ‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hup 2
    simpa only [mul_pow] using hsq

/-- Every matrix-valued Riesz basis on a nontrivial space (`s ≠ 0`) with nonempty index type is a
matrix-valued frame. -/
theorem IsMatrixRieszBasis.isMatrixFrame [NeZero s] {ι : Type*} [Nonempty ι]
    {F : ι → MatrixL2 G μ s r} (hF : IsMatrixRieszBasis F) :
    IsMatrixFrame F := by
  rcases hF with ⟨U, E, hE, hU_bij, hU_adj, hEq⟩
  have heq_fun : F = fun k ↦ U (E k) := funext hEq
  rw [heq_fun]
  exact ⟨_, _, hE.isMatrixFrameWith_map hU_bij hU_adj⟩

end RieszAndFrames

/-! ### 3. Non-frame bijective image witness on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section NonFrameWitness

/-- Canonical diagonal matrix-valued orthonormal basis of `MatrixL2 ℝ volume 2 2` obtained by
lifting a countable Hilbert basis of `Lp ℂ 2 volume`. -/
def realDiagMatrixOrthonormalBasis : ℕ → MatrixL2 ℝ volume 2 2 :=
  fun k ↦ diagMatrixL2 2 ((nonempty_hilbertBasis_nat_lp (volume : Measure ℝ)).some k)

/-- `realDiagMatrixOrthonormalBasis` is a matrix-valued orthonormal basis of
`MatrixL2 ℝ volume 2 2`. -/
theorem isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis :
    IsMatrixOrthonormalBasis realDiagMatrixOrthonormalBasis :=
  IsMatrixOrthonormalBasis.diag_of_hilbertBasis 2
    (nonempty_hilbertBasis_nat_lp (volume : Measure ℝ)).some

/-- For any `b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))`, there exists a nonzero element
`f : MatrixL2 ℝ volume 2 2` orthogonal (under `matrixInner`) to every
`firstRowSwapOp (diagMatrixL2 2 (b k))`. -/
theorem exists_ne_zero_tsum_norm_matrixInner_firstRowSwapOp_eq_zero
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ∃ f : MatrixL2 ℝ volume 2 2, f ≠ 0 ∧
      (∑' k : ℕ, ‖matrixInner f (firstRowSwapOp (diagMatrixL2 2 (b k)))‖ ^ 2) = 0 := by
  have hfin : (volume : Measure ℝ) (Set.Ioo 0 1) ≠ ⊤ := by simp
  let φ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hfin 1
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real]
  let f : MatrixL2 ℝ volume 2 2 := matrixSingleLpCLM 1 0 φ
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hentry : matrixL2EntryEquiv f 1 0 = φ := by
      simp [f, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrixSingleLpCLM]
    rw [hf0, map_zero, Matrix.zero_apply] at hentry
    have hn : (0 : ℝ) = 1 := by
      simpa [hφ_norm] using congrArg norm hentry
    exact zero_ne_one hn
  · have hzero : ∀ k : ℕ, matrixInner f (firstRowSwapOp (diagMatrixL2 2 (b k))) = 0 := by
      intro k
      ext p q
      rw [matrixInner_apply, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hf00 : matrixL2EntryEquiv f 0 0 = 0 := by
        simp [f, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrixSingleLpCLM, h10.symm]
      have hf01 : matrixL2EntryEquiv f 0 1 = 0 := by
        simp [f, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrixSingleLpCLM, h10.symm]
      have hf11 : matrixL2EntryEquiv f 1 1 = 0 := by
        simp [f, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrixSingleLpCLM]
      have hswap_col0 : ∀ q : Fin 2,
          matrixL2EntryEquiv (firstRowSwapOp (diagMatrixL2 2 (b k))) q 0 = 0 := by
        intro q
        rw [matrixL2EntryEquiv_apply, matrixEntryLpCLM_firstRowSwapOp]
        split_ifs with hq
        · subst hq
          simp only [← matrixL2EntryEquiv_apply, matrixL2EntryEquiv_diagMatrixL2,
            Equiv.swap_apply_left, h10.symm, ↓reduceIte]
        · have hq1 : q = 1 := by fin_cases q <;> simp_all
          subst hq1
          simp only [← matrixL2EntryEquiv_apply, matrixL2EntryEquiv_diagMatrixL2,
            ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      fin_cases p
      · simp [hf00, hf01]
      · simp [hf11, hswap_col0 q]
    simp [hzero]

/-- The image of `diagMatrixL2 2 (b k)` under the bijective bounded linear operator
`firstRowSwapOp` is not a matrix-valued frame for `MatrixL2 ℝ volume 2 2`. -/
theorem not_isMatrixFrame_firstRowSwapOp_diag
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ¬ IsMatrixFrame (fun k ↦ firstRowSwapOp (diagMatrixL2 2 (b k))) := by
  rintro ⟨A, B, hA, _, hbd⟩
  obtain ⟨f, hf0, htsum⟩ := exists_ne_zero_tsum_norm_matrixInner_firstRowSwapOp_eq_zero b
  have hle := (hbd f).2.1
  rw [htsum] at hle
  have hpos : 0 < A * ‖f‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hf0))
  linarith

/-- The image of `diagMatrixL2 2 (b k)` under the bijective bounded linear operator
`firstRowSwapOp` is not a matrix-valued Riesz basis for `MatrixL2 ℝ volume 2 2`. -/
theorem not_isMatrixRieszBasis_firstRowSwapOp_diag
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))) :
    ¬ IsMatrixRieszBasis (fun k ↦ firstRowSwapOp (diagMatrixL2 2 (b k))) :=
  fun hR ↦ not_isMatrixFrame_firstRowSwapOp_diag b hR.isMatrixFrame

end NonFrameWitness

end Papers.arxiv_2410_09446
