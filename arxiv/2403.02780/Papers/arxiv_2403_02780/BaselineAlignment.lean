module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiyu Nosaka, Yamato Suetake, Yuichi
   Takano, Akiko Yoshise, "Data Collaboration Analysis with Orthonormal Basis Selection and
   Alignment", arXiv:2403.02780 (v9), https://arxiv.org/abs/2403.02780, DOI:
   https://doi.org/10.1016/j.compeleceng.2026.111192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2403_02780.Defs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Baseline Basis Alignment Methods: Imakura-DC and Kawakami-DC

This module formalizes the anchor-equation formulation, non-compactness degeneracy, Imakura-DC,
and Kawakami-DC from `arXiv:2403.02780v9` (*Data Collaboration Analysis with Orthonormal Basis
Selection and Alignment* by Keiyu Nosaka, Yamato Suetake, Yuichi Takano, and Akiko Yoshise).

## Main declarations

- `Papers.arxiv_2403_02780.concatAnchor`, `Papers.arxiv_2403_02780.pairwiseAnchorObj`,
  `Papers.arxiv_2403_02780.DCAssumption.anchor_equation_iff_basis_equation`: horizontal anchor
  concatenation `[A_1 ⋯ A_c]`, pairwise Frobenius objective, and equivalence with `F_i G_i`.
- `Papers.arxiv_2403_02780.isUnit_smul_one`,
  `Papers.arxiv_2403_02780.tendsto_smul_one_nhdsNE_zero`,
  `Papers.arxiv_2403_02780.tendsto_pairwiseAnchorObj_smul_one_nhdsNE_zero`: vanishing
  non-compactness degeneracy along invertible scalings `t • 1 → 0`.
- `Papers.arxiv_2403_02780.imakuraLeastSquaresObj`,
  `Papers.arxiv_2403_02780.imakuraLeastSquares_pythagorean`,
  `Papers.arxiv_2403_02780.imakuraLeastSquares_isLeast`,
  `Papers.arxiv_2403_02780.imakuraLeastSquares_unique_minimizer`,
  `Papers.arxiv_2403_02780.topLeftSingularVectors`, `Papers.arxiv_2403_02780.imakuraTarget`,
  `Papers.arxiv_2403_02780.imakuraAlignFromSVD`, `Papers.arxiv_2403_02780.imakuraAlign`,
  `Papers.arxiv_2403_02780.imakura_concordance`,
  `Papers.arxiv_2403_02780.imakuraAlign_weaklyConcordant`,
  `Papers.arxiv_2403_02780.imakura_concordance_of_fullSVD`,
  `Papers.arxiv_2403_02780.imakura_concordance_arbitrary_scaling`: Imakura-DC least-squares
  optimality, alignment construction, weak concordance, and arbitrary scaling invariance.
- `Papers.arxiv_2403_02780.kawakamiConstraint`,
  `Papers.arxiv_2403_02780.kawakami_rescaling_admissible`,
  `Papers.arxiv_2403_02780.kawakamiThinQ`, `Papers.arxiv_2403_02780.kawakamiThinR`,
  `Papers.arxiv_2403_02780.kawakamiGHat`, `Papers.arxiv_2403_02780.kawakamiAlign`,
  `Papers.arxiv_2403_02780.kawakamiAlign_R_isUnit`,
  `Papers.arxiv_2403_02780.kawakami_minimizer_not_necessarily_invertible`: Kawakami-DC
  normalization constraints, QR–SVD procedure, and non-invertible global minimizers.

## Source correspondence

- `arxiv.tex` Section 4.1 (`eq:anchor_equation`, `problem:non-compact`): `concatAnchor`,
  `pairwiseAnchorObj`, `DCAssumption.anchor_equation_iff_basis_equation`, `isUnit_smul_one`,
  `tendsto_smul_one_nhdsNE_zero`, `tendsto_pairwiseAnchorObj_smul_one_nhdsNE_zero`.
- `arxiv.tex` Section 4.1 (Algorithm 2, `eq:DC_Gi`, Theorem 4.3):
  `imakuraLeastSquaresObj`, `imakuraLeastSquares_pythagorean`, `imakuraLeastSquares_isLeast`,
  `imakuraLeastSquares_unique_minimizer`, `topLeftSingularVectors`, `imakuraTarget`,
  `imakuraAlignFromSVD`, `imakuraAlign`, `imakura_concordance`,
  `imakuraAlign_weaklyConcordant`, `imakura_concordance_of_fullSVD`,
  `imakura_concordance_arbitrary_scaling`.
- `arxiv.tex` Section 4.2 (`prob: Kawakami`, `alg: Kawakami-DC`): `kawakamiConstraint`,
  `kawakamiConstraint_iff_sum_sq_norm`, `kawakami_rescaling_admissible`, `kawakamiThinQ`,
  `kawakamiThinR`, `kawakamiGHat`, `kawakamiAlign`, `kawakamiAlign_R_isUnit`,
  `kawakami_minimizer_not_necessarily_invertible_of_dc`,
  `kawakami_minimizer_not_necessarily_invertible`,
  `exists_kawakami_minimizer_not_invertible_witness`.
-/

public section

namespace Papers.arxiv_2403_02780

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius Topology
open Filter

/-! ### 1. Concatenated anchor representation and non-compactness degeneracy -/

section AnchorConcatAndDegeneracy

/-- Horizontal concatenation `[A_1 ⋯ A_c] ∈ ℝ^{a × cℓ}` of user anchor representations. -/
def concatAnchor {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) :
    Matrix (Fin a) (Fin (c * ℓ)) ℝ :=
  Matrix.of fun r k ↦ let p := finProdFinEquiv.symm k; A_rep p.1 r p.2

theorem concatAnchor_def {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) :
    concatAnchor A_rep =
      Matrix.of fun r k ↦ let p := finProdFinEquiv.symm k; A_rep p.1 r p.2 := by rfl

@[simp, grind =]
theorem concatAnchor_apply {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (r : Fin a) (k : Fin (c * ℓ)) :
    concatAnchor A_rep r k =
      A_rep (finProdFinEquiv.symm k).1 r (finProdFinEquiv.symm k).2 := by rfl

/-- Block-column evaluation of `concatAnchor` at index `finProdFinEquiv (i, j)`. -/
theorem concatAnchor_apply_finProd {c a ℓ : ℕ}
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (r : Fin a) (i : Fin c) (j : Fin ℓ) :
    concatAnchor A_rep r (finProdFinEquiv (i, j)) = A_rep i r j := by
  simp only [concatAnchor_apply, Equiv.symm_apply_apply]

/-- Matrix-vector action of `concatAnchor` decomposes as the sum of block actions. -/
theorem concatAnchor_mulVec {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (x : Fin (c * ℓ) → ℝ) :
    concatAnchor A_rep *ᵥ x = ∑ i : Fin c, A_rep i *ᵥ fun j ↦ x (finProdFinEquiv (i, j)) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [concatAnchor_apply_finProd]

/-- Action of `concatAnchor` on a standard basis vector in the `i`-th block recovers column `j`
of `A_rep i`. -/
theorem concatAnchor_mulVec_single {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (i : Fin c) (j : Fin ℓ) :
    concatAnchor A_rep *ᵥ Pi.single (finProdFinEquiv (i, j)) (1 : ℝ) =
      A_rep i *ᵥ Pi.single j 1 := by
  ext r
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    concatAnchor_apply_finProd]

private lemma range_mulVecLin_le_concatAnchor {c a ℓ : ℕ}
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) :
    LinearMap.range (A_rep i).mulVecLin ≤ LinearMap.range (concatAnchor A_rep).mulVecLin := by
  rintro y ⟨v, rfl⟩
  refine ⟨fun k ↦ if (finProdFinEquiv.symm k).1 = i then v (finProdFinEquiv.symm k).2 else 0, ?_⟩
  change concatAnchor A_rep *ᵥ _ = A_rep i *ᵥ v
  rw [concatAnchor_mulVec, Finset.sum_eq_single i]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte]
  · intro i' _ hi'
    have hzero : (fun j : Fin ℓ ↦
        if (finProdFinEquiv.symm (finProdFinEquiv (i', j))).1 = i then
          v (finProdFinEquiv.symm (finProdFinEquiv (i', j))).2 else 0) = 0 := by
      ext j; simp [hi']
    rw [hzero, Matrix.mulVec_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma range_concatAnchor_eq_of_sameSpan {c a ℓ : ℕ} [NeZero c]
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (hspan : ∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, A_rep i = A_rep 0 * E) :
    LinearMap.range (concatAnchor A_rep).mulVecLin = LinearMap.range (A_rep 0).mulVecLin := by
  refine le_antisymm ?_ (range_mulVecLin_le_concatAnchor A_rep 0)
  rintro y ⟨x, rfl⟩
  change concatAnchor A_rep *ᵥ x ∈ LinearMap.range (A_rep 0).mulVecLin
  rw [concatAnchor_mulVec]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨E, hEi⟩ := hspan i
  refine ⟨E *ᵥ fun j ↦ x (finProdFinEquiv (i, j)), ?_⟩
  change A_rep 0 *ᵥ (E *ᵥ _) = A_rep i *ᵥ _
  rw [Matrix.mulVec_mulVec, ← hEi]

/-- Under `DCAssumption`, the concatenated anchor `[A_1 ⋯ A_c]` has rank `ℓ`. -/
theorem DCAssumption.rank_concatAnchor {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (hDC : DCAssumption A F) :
    (concatAnchor fun i ↦ anchorRep A (F i)).rank = ℓ := by
  have hrange : LinearMap.range (concatAnchor fun i ↦ anchorRep A (F i)).mulVecLin =
      LinearMap.range (anchorRep A (F 0)).mulVecLin := by
    refine range_concatAnchor_eq_of_sameSpan _ fun i ↦ ?_
    obtain ⟨E, _, hFi⟩ := hDC.sameSpan i
    exact ⟨E, by simp only [anchorRep_def, hFi, Matrix.mul_assoc]⟩
  rw [Matrix.rank, hrange, ← Matrix.rank, hDC.rank_anchorRep 0]

/-- Pairwise Frobenius alignment objective `∑ i, ∑ j, ‖A_i G_i - A_j G_j‖_F²`. -/
noncomputable def pairwiseAnchorObj {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : ℝ :=
  ∑ i : Fin c, ∑ j : Fin c, ‖A_rep i * G i - A_rep j * G j‖ ^ 2

theorem pairwiseAnchorObj_def {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    pairwiseAnchorObj A_rep G =
      ∑ i : Fin c, ∑ j : Fin c, ‖A_rep i * G i - A_rep j * G j‖ ^ 2 := by rfl

/-- The pairwise alignment objective is always nonnegative. -/
theorem pairwiseAnchorObj_nonneg {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : 0 ≤ pairwiseAnchorObj A_rep G := by
  rw [pairwiseAnchorObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The pairwise alignment objective vanishes iff all aligned anchors `A_i G_i` coincide. -/
theorem pairwiseAnchorObj_eq_zero_iff {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    pairwiseAnchorObj A_rep G = 0 ↔ ∀ i j : Fin c, A_rep i * G i = A_rep j * G j := by
  rw [pairwiseAnchorObj_def, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h i j]⟩
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))

private lemma mul_eq_mul_iff_of_mulVec_injective {a m ℓ : ℕ} {A : Matrix (Fin a) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) {M₁ M₂ : Matrix (Fin m) (Fin ℓ) ℝ} :
    A * M₁ = A * M₂ ↔ M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext r k
  exact congrFun (hA (funext fun i ↦ congrFun (congrFun h i) k)) r

/-- Under `DCAssumption`, the anchor equations `A_i G_i = A_j G_j` are equivalent to the basis
equations `F_i G_i = F_j G_j`. -/
theorem DCAssumption.anchor_equation_iff_basis_equation {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    (∀ i j : Fin c, anchorRep A (F i) * G i = anchorRep A (F j) * G j) ↔
      ∀ i j : Fin c, F i * G i = F j * G j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [anchorRep_def, Matrix.mul_assoc, anchorRep_def, Matrix.mul_assoc]
  exact mul_eq_mul_iff_of_mulVec_injective hDC.anchor_mulVec_injective

/-- Under `DCAssumption`, `pairwiseAnchorObj` vanishes iff `F_i G_i = F_j G_j` for all `i, j`. -/
theorem DCAssumption.pairwiseAnchorObj_eq_zero_iff {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    pairwiseAnchorObj (fun i ↦ anchorRep A (F i)) G = 0 ↔
      ∀ i j : Fin c, F i * G i = F j * G j := by
  rw [Papers.arxiv_2403_02780.pairwiseAnchorObj_eq_zero_iff,
    hDC.anchor_equation_iff_basis_equation]

/-- Any nonzero scalar multiple `t • 1` of the identity matrix lies in `GL(ℓ)`. -/
theorem isUnit_smul_one {ℓ : ℕ} {t : ℝ} (ht : t ≠ 0) :
    IsUnit (t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) :=
  ⟨⟨t • 1, t⁻¹ • 1,
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht,
      one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ht,
      one_smul]⟩, rfl⟩

/-- As `t → 0` through nonzero scalars, the invertible matrices `t • 1 ∈ GL(ℓ)` converge to `0`. -/
theorem tendsto_smul_one_nhdsNE_zero {ℓ : ℕ} :
    Tendsto (fun t : ℝ ↦ t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) :=
    continuous_id.smul continuous_const
  have h0 : Tendsto (fun t : ℝ ↦ t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hcont.tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Exact quadratic scaling formula for `pairwiseAnchorObj` along `G_t _ = t • 1`. -/
theorem pairwiseAnchorObj_smul_one {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (t : ℝ) :
    pairwiseAnchorObj A_rep (fun _ ↦ t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) =
      t ^ 2 * ∑ i : Fin c, ∑ j : Fin c, ‖A_rep i - A_rep j‖ ^ 2 := by
  rw [pairwiseAnchorObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, ← smul_sub,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Vanishing non-compactness degeneracy: for arbitrary (even discordant) `A_rep`, evaluating
`pairwiseAnchorObj` at invertible scalings `t • 1 ∈ GL(ℓ)` tends to `0` as `t → 0`. -/
theorem tendsto_pairwiseAnchorObj_smul_one_nhdsNE_zero {c a ℓ : ℕ}
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) :
    Tendsto
      (fun t : ℝ ↦ pairwiseAnchorObj A_rep (fun _ ↦ t • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)))
      (𝓝[≠] 0) (𝓝 0) := by
  simp_rw [pairwiseAnchorObj_smul_one]
  have hcont : Continuous (fun t : ℝ ↦
      t ^ 2 * ∑ i : Fin c, ∑ j : Fin c, ‖A_rep i - A_rep j‖ ^ 2) :=
    (continuous_pow 2).mul continuous_const
  have h0 : Tendsto
      (fun t : ℝ ↦ t ^ 2 * ∑ i : Fin c, ∑ j : Fin c, ‖A_rep i - A_rep j‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
      hcont.tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

end AnchorConcatAndDegeneracy

/-! ### 2. Imakura-DC least squares, alignment algorithm, and weak concordance -/

section ImakuraDC

/-- Imakura-DC per-user least-squares objective `‖A_i * G_i - Z‖_F²`. -/
noncomputable def imakuraLeastSquaresObj {a ℓ : ℕ} (A_i Z : Matrix (Fin a) (Fin ℓ) ℝ)
    (G_i : Matrix (Fin ℓ) (Fin ℓ) ℝ) : ℝ :=
  ‖A_i * G_i - Z‖ ^ 2

theorem imakuraLeastSquaresObj_def {a ℓ : ℕ} (A_i Z : Matrix (Fin a) (Fin ℓ) ℝ)
    (G_i : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    imakuraLeastSquaresObj A_i Z G_i = ‖A_i * G_i - Z‖ ^ 2 := by rfl

private lemma transpose_mul_one_sub_mul_pinv {a ℓ : ℕ} (A_i : Matrix (Fin a) (Fin ℓ) ℝ) :
    A_iᵀ * (1 - A_i * A_i.pinv) = 0 := by
  have hnormal : A_iᵀ * A_i * A_i.pinv = A_iᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv A_i
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hnormal, sub_self]

/-- Pythagorean decomposition for the Imakura-DC least-squares objective around `A_i.pinv * Z`. -/
theorem imakuraLeastSquares_pythagorean {a ℓ : ℕ} (A_i Z : Matrix (Fin a) (Fin ℓ) ℝ)
    (G_i : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    imakuraLeastSquaresObj A_i Z G_i =
      ‖A_i * (G_i - A_i.pinv * Z)‖ ^ 2 + ‖(1 - A_i * A_i.pinv) * Z‖ ^ 2 := by
  let X : Matrix (Fin a) (Fin ℓ) ℝ := A_i * (G_i - A_i.pinv * Z)
  let Y : Matrix (Fin a) (Fin ℓ) ℝ := (1 - A_i * A_i.pinv) * Z
  have hsplit : A_i * G_i - Z = X - Y := by
    dsimp [X, Y]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]; abel
  have hortho : Xᵀ * Y = 0 := by
    dsimp [X, Y]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A_iᵀ,
      transpose_mul_one_sub_mul_pinv, Matrix.zero_mul, Matrix.mul_zero]
  have hortho' : Yᵀ * X = 0 := by
    calc Yᵀ * X = (Xᵀ * Y)ᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hortho, Matrix.transpose_zero]
  have hgram : (X - Y)ᵀ * (X - Y) = Xᵀ * X + Yᵀ * Y := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hortho, hortho']; abel
  rw [imakuraLeastSquaresObj_def, hsplit, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hgram, Matrix.trace_add]

/-- Evaluation of `imakuraLeastSquaresObj` at the pseudoinverse solution `A_i.pinv * Z`. -/
theorem imakuraLeastSquaresObj_pinv {a ℓ : ℕ} (A_i Z : Matrix (Fin a) (Fin ℓ) ℝ) :
    imakuraLeastSquaresObj A_i Z (A_i.pinv * Z) = ‖(1 - A_i * A_i.pinv) * Z‖ ^ 2 := by
  rw [imakuraLeastSquares_pythagorean, sub_self, Matrix.mul_zero, norm_zero, sq, mul_zero,
    zero_add]

/-- `A_i.pinv * Z` globally minimizes `imakuraLeastSquaresObj A_i Z` over `ℝ^{ℓ × ℓ}`. -/
theorem imakuraLeastSquares_isLeast {a ℓ : ℕ} (A_i Z : Matrix (Fin a) (Fin ℓ) ℝ) :
    IsLeast (Set.range (imakuraLeastSquaresObj A_i Z))
      (imakuraLeastSquaresObj A_i Z (A_i.pinv * Z)) := by
  refine ⟨⟨A_i.pinv * Z, rfl⟩, ?_⟩
  rintro _ ⟨G_i, rfl⟩
  rw [imakuraLeastSquaresObj_pinv, imakuraLeastSquares_pythagorean]
  linarith [sq_nonneg ‖A_i * (G_i - A_i.pinv * Z)‖]

/-- When `A_i.mulVec` is injective, `A_i.pinv * Z` is the unique global minimizer of
`imakuraLeastSquaresObj A_i Z`. -/
theorem imakuraLeastSquares_unique_minimizer {a ℓ : ℕ} {A_i : Matrix (Fin a) (Fin ℓ) ℝ}
    (hA : Function.Injective A_i.mulVec) (Z : Matrix (Fin a) (Fin ℓ) ℝ)
    (G_i : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    imakuraLeastSquaresObj A_i Z G_i = ‖(1 - A_i * A_i.pinv) * Z‖ ^ 2 ↔
      G_i = A_i.pinv * Z := by
  rw [imakuraLeastSquares_pythagorean]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖A_i * (G_i - A_i.pinv * Z)‖ ^ 2 = 0 := by linarith
  have hzero : A_i * (G_i - A_i.pinv * Z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [← Matrix.mul_zero A_i] at hzero
  exact sub_eq_zero.mp ((mul_eq_mul_iff_of_mulVec_injective hA).mp hzero)

/-- Under `DCAssumption`, `A_i.pinv * Z` is the unique global minimizer for each user `i`. -/
theorem DCAssumption.imakuraLeastSquares_unique_minimizer {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (i : Fin c) (Z : Matrix (Fin a) (Fin ℓ) ℝ)
    (G_i : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    imakuraLeastSquaresObj (anchorRep A (F i)) Z G_i =
        ‖(1 - anchorRep A (F i) * (anchorRep A (F i)).pinv) * Z‖ ^ 2 ↔
      G_i = (anchorRep A (F i)).pinv * Z :=
  Papers.arxiv_2403_02780.imakuraLeastSquares_unique_minimizer
    (hDC.anchorRep_mulVec_injective i) Z G_i

/-- Top `ℓ` left singular vectors `U ∈ ℝ^{a × ℓ}` extracted from a thin SVD of
`concatAnchor A_rep`. -/
def topLeftSingularVectors {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) : Matrix (Fin a) (Fin ℓ) ℝ :=
  D.U.submatrix id (Fin.castLE h)

theorem topLeftSingularVectors_def {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) :
    topLeftSingularVectors h D = D.U.submatrix id (Fin.castLE h) := by rfl

@[simp, grind =]
theorem topLeftSingularVectors_apply {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (r : Fin a) (k : Fin ℓ) :
    topLeftSingularVectors h D r k = D.U r (Fin.castLE h k) := by rfl

/-- Extracting top `ℓ` left singular vectors from `D.toThin` keeps the leading `ℓ` columns of
a full SVD `D.U`. -/
theorem topLeftSingularVectors_toThin {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.FullSVD a (c * ℓ)) :
    topLeftSingularVectors h D.toThin =
      D.U.submatrix id (Fin.castLE (h.trans (min_le_left a (c * ℓ)))) := by ext r k; rfl

/-- Top `ℓ` left singular vectors extracted from any compact SVD have orthonormal columns. -/
theorem isOrthonormalCols_topLeftSingularVectors {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    {D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))} {M : Matrix (Fin a) (Fin (c * ℓ)) ℝ}
    (hD : D.IsCompactSVD M) : (topLeftSingularVectors h D).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hUU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  ext i j
  have hij := congrFun (congrFun hUU (Fin.castLE h i)) (Fin.castLE h j)
  simpa only [topLeftSingularVectors_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Fin.castLE_inj] using hij

/-- Target representation matrix `Z = U * R` in Imakura-DC. -/
def imakuraTarget {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Fin a) (Fin ℓ) ℝ :=
  topLeftSingularVectors h D * R

theorem imakuraTarget_def {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    imakuraTarget h D R = topLeftSingularVectors h D * R := by rfl

@[simp, grind =]
theorem imakuraTarget_apply {a c ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (r : Fin a) (k : Fin ℓ) :
    imakuraTarget h D R r k = (topLeftSingularVectors h D * R) r k := by rfl

/-- Imakura-DC alignment matrices `G_i^* = A_i.pinv * (U * R)` from a given thin SVD `D`. -/
noncomputable def imakuraAlignFromSVD {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (A_rep i).pinv * imakuraTarget h D R

theorem imakuraAlignFromSVD_def {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) :
    imakuraAlignFromSVD h A_rep D R i = (A_rep i).pinv * imakuraTarget h D R := by rfl

@[simp, grind =]
theorem imakuraAlignFromSVD_apply {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) (r k : Fin ℓ) :
    imakuraAlignFromSVD h A_rep D R i r k =
      ((A_rep i).pinv * imakuraTarget h D R) r k := by rfl

/-- Imakura-DC basis alignment procedure using `Matrix.canonicalThinSVD (concatAnchor A_rep)`. -/
noncomputable def imakuraAlign {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  imakuraAlignFromSVD h A_rep (Matrix.canonicalThinSVD (concatAnchor A_rep)) R i

theorem imakuraAlign_def {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) :
    imakuraAlign h A_rep R i =
      imakuraAlignFromSVD h A_rep (Matrix.canonicalThinSVD (concatAnchor A_rep)) R i := by rfl

@[simp, grind =]
theorem imakuraAlign_apply {c a ℓ : ℕ} (h : ℓ ≤ min a (c * ℓ))
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (R : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (i : Fin c) (r k : Fin ℓ) :
    imakuraAlign h A_rep R i r k =
      imakuraAlignFromSVD h A_rep (Matrix.canonicalThinSVD (concatAnchor A_rep)) R i r k := by
  rfl

/-- Under `DCAssumption`, the subspace dimension `ℓ` satisfies `ℓ ≤ min a (c * ℓ)`. -/
theorem DCAssumption.le_min_anchor_concat {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) : ℓ ≤ min a (c * ℓ) :=
  le_min hDC.le_anchor_height (Nat.le_mul_of_pos_left ℓ (NeZero.pos c))

/-- **Weak concordance of Imakura-DC**: under `DCAssumption`, for any ordered thin SVD `D` of
`[A_1 ⋯ A_c]` and any invertible `R ∈ GL(ℓ)`, the Imakura-DC matrices
`G_i^* = A_i.pinv * (U * R)` satisfy weak concordance. -/
theorem imakura_concordance {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (hDC : DCAssumption A F)
    {D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))}
    (hD : D.IsOrderedThinSVD (concatAnchor fun i ↦ anchorRep A (F i)))
    {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hR : IsUnit R) :
    IsWeaklyConcordant F
      (imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D R) := by
  let A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ := fun i ↦ anchorRep A (F i)
  let hmin : ℓ ≤ min a (c * ℓ) := hDC.le_min_anchor_concat
  let U : Matrix (Fin a) (Fin ℓ) ℝ := topLeftSingularVectors hmin D
  have hrank : (concatAnchor A_rep).rank = ℓ := hDC.rank_concatAnchor
  have hrange : LinearMap.range (concatAnchor A_rep).mulVecLin =
      LinearMap.range (A_rep 0).mulVecLin := by
    refine range_concatAnchor_eq_of_sameSpan A_rep fun i ↦ ?_
    obtain ⟨E, _, hFi⟩ := hDC.sameSpan i
    exact ⟨E, by simp only [A_rep, anchorRep_def, hFi, Matrix.mul_assoc]⟩
  have hcol_range : ∀ k : Fin ℓ, (fun r ↦ U r k) ∈ LinearMap.range (A_rep 0).mulVecLin := by
    intro k
    let k' : Fin (min a (c * ℓ)) := Fin.castLE hmin k
    have hk_pos : 0 < D.s k' := by
      rw [hD.singularValues_pos_iff_lt_rank k', hrank]; exact k.isLt
    have hu_eq : (fun r ↦ U r k) =
        concatAnchor A_rep *ᵥ ((D.s k')⁻¹ • (fun j ↦ D.V j k')) := by
      rw [Matrix.mulVec_smul, hD.1.mulVec_col_V k', inv_smul_smul₀ hk_pos.ne']; rfl
    rw [← hrange]
    exact ⟨(D.s k')⁻¹ • (fun j ↦ D.V j k'), hu_eq.symm⟩
  let C : Matrix (Fin ℓ) (Fin ℓ) ℝ := (A_rep 0).pinv * U
  have hU_factor : U = A_rep 0 * C := by
    ext r k
    obtain ⟨w, hw⟩ := hcol_range k
    change A_rep 0 *ᵥ w = fun r ↦ U r k at hw
    have hmul : (A_rep 0 * C) r k = ((A_rep 0 * (A_rep 0).pinv) *ᵥ fun i ↦ U i k) r := by
      dsimp [C]; rw [← Matrix.mul_assoc]; rfl
    rw [hmul, ← hw, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
    exact (congrFun hw r).symm
  have hC_rank : C.rank = ℓ := by
    refine le_antisymm (by simpa only [Fintype.card_fin] using C.rank_le_card_width) ?_
    calc ℓ = U.rank := (isOrthonormalCols_topLeftSingularVectors hmin hD.1).rank_eq.symm
      _ = (A_rep 0 * C).rank := congrArg Matrix.rank hU_factor
      _ ≤ C.rank := Matrix.rank_mul_le_right (A_rep 0) C
  let Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := C * R
  have hQ_unit : IsUnit Q := ((isUnit_iff_rank_eq C).mpr hC_rank).mul hR
  have hZ_eq : imakuraTarget hmin D R = A_rep 0 * Q := by
    rw [imakuraTarget_def, show topLeftSingularVectors hmin D = U from rfl, hU_factor,
      Matrix.mul_assoc]
  have hG_eq : ∀ i : Fin c, ∃ E Einv : Matrix (Fin ℓ) (Fin ℓ) ℝ,
      E * Einv = 1 ∧ IsUnit Einv ∧ F i = F 0 * E ∧
        imakuraAlignFromSVD hmin A_rep D R i = Einv * Q := by
    intro i
    obtain ⟨E, hE, hFi⟩ := hDC.sameSpan i
    obtain ⟨u, rfl⟩ := hE
    let Einv : Matrix (Fin ℓ) (Fin ℓ) ℝ := ↑(u⁻¹)
    have hEEinv : (u : Matrix (Fin ℓ) (Fin ℓ) ℝ) * Einv = 1 := u.mul_inv
    have hZ_i : imakuraTarget hmin D R = A_rep i * (Einv * Q) := by
      rw [hZ_eq]; dsimp only [A_rep]; rw [anchorRep_def, anchorRep_def, hFi]
      calc (A * F 0) * Q = (A * F 0) * (1 * Q) := by rw [Matrix.one_mul]
        _ = (A * F 0) * (((u : Matrix (Fin ℓ) (Fin ℓ) ℝ) * Einv) * Q) := by rw [hEEinv]
        _ = A * (F 0 * (u : Matrix (Fin ℓ) (Fin ℓ) ℝ)) * (Einv * Q) := by
            simp only [Matrix.mul_assoc]
    have hGi : imakuraAlignFromSVD hmin A_rep D R i = Einv * Q := by
      rw [imakuraAlignFromSVD_def, hZ_i, ← Matrix.mul_assoc]
      dsimp only [A_rep]; rw [hDC.pinv_mul_anchorRep i, Matrix.one_mul]
    exact ⟨u, Einv, hEEinv, u⁻¹.isUnit, hFi, hGi⟩
  rw [isWeaklyConcordant_def]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨_, _, _, hEinv, _, hGi⟩ := hG_eq i
    rw [hGi]; exact hEinv.mul hQ_unit
  · have hconst : ∀ k : Fin c, F k * imakuraAlignFromSVD hmin A_rep D R k = F 0 * Q := fun k ↦ by
      obtain ⟨E, Einv, hEEinv, _, hFk, hGk⟩ := hG_eq k
      rw [hGk, hFk, Matrix.mul_assoc, ← Matrix.mul_assoc E Einv, hEEinv, Matrix.one_mul]
    rw [hconst i, hconst j]

/-- **Weak concordance of `imakuraAlign`**: canonical thin-SVD Imakura-DC yields weakly
concordant alignment matrices under `DCAssumption`. -/
theorem imakuraAlign_weaklyConcordant {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hR : IsUnit R) :
    IsWeaklyConcordant F
      (imakuraAlign hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) R) :=
  imakura_concordance hDC (Matrix.isOrderedThinSVD_canonicalThinSVD _) hR

/-- **Weak concordance from a full SVD**: any full ordered SVD `D` of `[A_1 ⋯ A_c]` yields
weakly concordant Imakura-DC alignment matrices. -/
theorem imakura_concordance_of_fullSVD {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) {D : Matrix.FullSVD a (c * ℓ)}
    (hD : D.IsFullSVD (concatAnchor fun i ↦ anchorRep A (F i)))
    {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hR : IsUnit R) :
    IsWeaklyConcordant F
      (imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D.toThin R) :=
  imakura_concordance hDC hD.toOrderedThinSVD hR

/-- Arbitrary nonzero scalar scaling `R = α • 1` preserves weak concordance while scaling every
aligned matrix `G_i^*` and aligned user representation by `α`. -/
theorem imakura_concordance_arbitrary_scaling {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) {D : Matrix.CompactSVD a (c * ℓ) (min a (c * ℓ))}
    (hD : D.IsOrderedThinSVD (concatAnchor fun i ↦ anchorRep A (F i)))
    {α : ℝ} (hα : α ≠ 0) :
    IsWeaklyConcordant F
        (imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D (α • 1)) ∧
      (∀ i : Fin c,
        imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D (α • 1) i =
          α • imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D 1 i) ∧
      (∀ (k : ℕ) (X : Matrix (Fin k) (Fin m) ℝ) (i : Fin c),
        alignedData (intermediateRep X (F i))
            (imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D (α • 1) i) =
          α • alignedData (intermediateRep X (F i))
            (imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D 1 i)) := by
  have hscale : ∀ i : Fin c,
      imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D (α • 1) i =
        α • imakuraAlignFromSVD hDC.le_min_anchor_concat (fun i ↦ anchorRep A (F i)) D 1 i :=
    fun i ↦ by simp only [imakuraAlignFromSVD_def, imakuraTarget_def, Matrix.mul_smul,
      Matrix.mul_one]
  refine ⟨imakura_concordance hDC hD (isUnit_smul_one hα), hscale, fun k X i ↦ ?_⟩
  rw [hscale i, alignedData_def, alignedData_def, Matrix.mul_smul]

end ImakuraDC

/-! ### 3. Kawakami-DC normalization, QR–SVD procedure, and non-invertible minimizers -/

section KawakamiDC

/-- Kawakami-DC column-wise anchor normalization constraint:
`∑ i, ∑ r, ((A_i * G_i) r k) ^ 2 = 1` for every column `k : Fin ℓ`. -/
def kawakamiConstraint {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : Prop :=
  ∀ k : Fin ℓ, ∑ i : Fin c, ∑ r : Fin a, ((A_rep i * G i) r k) ^ 2 = 1

theorem kawakamiConstraint_def {c a ℓ : ℕ} (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    kawakamiConstraint A_rep G ↔
      ∀ k : Fin ℓ, ∑ i : Fin c, ∑ r : Fin a, ((A_rep i * G i) r k) ^ 2 = 1 := by rfl

/-- Equivalence between `kawakamiConstraint` and `∀ k, ∑ i, ‖A_i g_{i,k}‖_2^2 = 1`. -/
theorem kawakamiConstraint_iff_sum_sq_norm {c a ℓ : ℕ}
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    kawakamiConstraint A_rep G ↔
      ∀ k : Fin ℓ,
        ∑ i : Fin c, ‖WithLp.toLp 2 (A_rep i *ᵥ fun j ↦ G i j k)‖ ^ 2 = 1 := by
  rw [kawakamiConstraint_def]
  refine forall_congr' fun k ↦ ?_
  have hterm : ∀ i : Fin c,
      ‖WithLp.toLp 2 (A_rep i *ᵥ fun j ↦ G i j k)‖ ^ 2 =
        ∑ r : Fin a, ((A_rep i * G i) r k) ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; rfl
  simp_rw [hterm]

/-- Under `DCAssumption`, any family `G` with at least one nonzero entry in every column `k` has
strictly positive total squared anchor norm `s k > 0`, and rescaling column `k` by `1 / √(s k)`
satisfies `kawakamiConstraint` while preserving `pairwiseAnchorObj = 0`. -/
theorem kawakami_rescaling_admissible {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hG : ∀ k : Fin ℓ, ∃ (i : Fin c) (j : Fin ℓ), G i j k ≠ 0) :
    let A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ := fun i ↦ anchorRep A (F i)
    let s : Fin ℓ → ℝ := fun k ↦ ∑ i : Fin c, ∑ r : Fin a, ((A_rep i * G i) r k) ^ 2
    let G' : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      fun i ↦ Matrix.of fun j k ↦ (1 / Real.sqrt (s k)) * G i j k
    (∀ k : Fin ℓ, 0 < s k) ∧ kawakamiConstraint A_rep G' ∧
      (pairwiseAnchorObj A_rep G = 0 → pairwiseAnchorObj A_rep G' = 0) := by
  intro A_rep s G'
  have hs_pos : ∀ k : Fin ℓ, 0 < s k := fun k ↦ by
    obtain ⟨i, j, hij⟩ := hG k
    let g : Fin ℓ → ℝ := fun r ↦ G i r k
    have hg_ne : g ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
    have hAg_ne : A_rep i *ᵥ g ≠ 0 := fun h0 ↦
      hg_ne (hDC.anchorRep_mulVec_injective i (by simpa only [Matrix.mulVec_zero] using h0))
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hAg_ne
    have hr' : (A_rep i * G i) r k ≠ 0 := hr
    have hinner : ((A_rep i * G i) r k) ^ 2 ≤ ∑ r' : Fin a, ((A_rep i * G i) r' k) ^ 2 :=
      Finset.single_le_sum (fun r' _ ↦ sq_nonneg ((A_rep i * G i) r' k)) (Finset.mem_univ r)
    have houter : ∑ r' : Fin a, ((A_rep i * G i) r' k) ^ 2 ≤ s k :=
      Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ sq_nonneg ((A_rep i' * G i') r' k))
        (Finset.mem_univ i)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hr') (hinner.trans houter)
  have hmul' : ∀ (i : Fin c) (r : Fin a) (k : Fin ℓ),
      (A_rep i * G' i) r k = (1 / Real.sqrt (s k)) * (A_rep i * G i) r k := fun i r k ↦ by
    simp only [G', Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcon : kawakamiConstraint A_rep G' := by
    rw [kawakamiConstraint_def]
    intro k
    have hsqrt : (Real.sqrt (s k)) ^ 2 = s k := Real.sq_sqrt (hs_pos k).le
    calc ∑ i : Fin c, ∑ r : Fin a, ((A_rep i * G' i) r k) ^ 2
        = ∑ i : Fin c, ∑ r : Fin a, (1 / s k) * ((A_rep i * G i) r k) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hmul', mul_pow, one_div, inv_pow, hsqrt, ← one_div]
      _ = (1 / s k) * s k := by simp_rw [← Finset.mul_sum]; rfl
      _ = 1 := one_div_mul_cancel (hs_pos k).ne'
  refine ⟨hs_pos, hcon, fun hzero ↦ ?_⟩
  rw [pairwiseAnchorObj_eq_zero_iff] at hzero ⊢
  intro i j; ext r k; rw [hmul', hmul', congrFun (congrFun (hzero i j) r) k]

/-- Thin QR orthonormal factor `Q` of `M : Matrix (Fin a) (Fin ℓ) ℝ` when `ℓ ≤ a`. -/
noncomputable def kawakamiThinQ {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    Matrix (Fin a) (Fin ℓ) ℝ :=
  (Matrix.exists_thin_qr_factorization h M).choose

/-- Thin QR upper-triangular factor `R` of `M : Matrix (Fin a) (Fin ℓ) ℝ` when `ℓ ≤ a`. -/
noncomputable def kawakamiThinR {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (Matrix.exists_thin_qr_factorization h M).choose_spec.choose

theorem kawakamiThinQ_def {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    kawakamiThinQ h M = (Matrix.exists_thin_qr_factorization h M).choose := by rfl

theorem kawakamiThinR_def {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    kawakamiThinR h M = (Matrix.exists_thin_qr_factorization h M).choose_spec.choose := by rfl

/-- The thin QR factor `kawakamiThinQ h M` has unitary (orthonormal) columns. -/
theorem kawakamiThinQ_isUnitaryCols {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    (kawakamiThinQ h M).IsUnitaryCols :=
  (Matrix.exists_thin_qr_factorization h M).choose_spec.choose_spec.1

/-- Over `ℝ`, `kawakamiThinQ h M` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem kawakamiThinQ_isOrthonormalCols {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    (kawakamiThinQ h M).IsOrthonormalCols := by
  have hQ := kawakamiThinQ_isUnitaryCols h M
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  exact Matrix.isOrthonormalCols_iff.mpr hQ

/-- The thin QR factor `kawakamiThinR h M` is upper triangular. -/
theorem kawakamiThinR_isUpperTriangular {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    (kawakamiThinR h M).IsUpperTriangular :=
  (Matrix.exists_thin_qr_factorization h M).choose_spec.choose_spec.2.1

/-- Every diagonal entry of `kawakamiThinR h M` is nonnegative. -/
theorem kawakamiThinR_diag_nonneg {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ)
    (j : Fin ℓ) : 0 ≤ kawakamiThinR h M j j :=
  (Matrix.exists_thin_qr_factorization h M).choose_spec.choose_spec.2.2.1 j

/-- Thin QR reconstruction identity `kawakamiThinQ h M * kawakamiThinR h M = M`. -/
theorem kawakamiThinQ_mul_thinR {a ℓ : ℕ} (h : ℓ ≤ a) (M : Matrix (Fin a) (Fin ℓ) ℝ) :
    kawakamiThinQ h M * kawakamiThinR h M = M :=
  ((Matrix.exists_thin_qr_factorization h M).choose_spec.choose_spec.2.2.2.1).symm

/-- When `M.rank = ℓ`, every diagonal entry of `kawakamiThinR h M` is strictly positive. -/
theorem kawakamiThinR_diag_pos_of_rank_eq {a ℓ : ℕ} (h : ℓ ≤ a)
    {M : Matrix (Fin a) (Fin ℓ) ℝ} (hM : M.rank = ℓ) (j : Fin ℓ) :
    0 < kawakamiThinR h M j j :=
  (Matrix.exists_thin_qr_factorization h M).choose_spec.choose_spec.2.2.2.2 hM j

/-- Partitioned right-singular blocks `Ĝ_i` in Algorithm `alg: Kawakami-DC` from the top `ℓ`
right singular vectors of `[Q_1 ⋯ Q_c]`. -/
noncomputable def kawakamiGHat {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  let W_Q := concatAnchor fun j ↦ kawakamiThinQ h (A_rep j)
  let D := Matrix.canonicalThinSVD W_Q
  let hmin : ℓ ≤ min a (c * ℓ) := le_min h (Nat.le_mul_of_pos_left ℓ (NeZero.pos c))
  Matrix.of fun j k ↦ D.V (finProdFinEquiv (i, j)) (Fin.castLE hmin k)

theorem kawakamiGHat_def {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) :
    kawakamiGHat h A_rep i =
      let W_Q := concatAnchor fun j ↦ kawakamiThinQ h (A_rep j)
      let D := Matrix.canonicalThinSVD W_Q
      let hmin : ℓ ≤ min a (c * ℓ) := le_min h (Nat.le_mul_of_pos_left ℓ (NeZero.pos c))
      Matrix.of fun j k ↦ D.V (finProdFinEquiv (i, j)) (Fin.castLE hmin k) := by rfl

@[simp, grind =]
theorem kawakamiGHat_apply {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) (j k : Fin ℓ) :
    kawakamiGHat h A_rep i j k =
      (Matrix.canonicalThinSVD (concatAnchor fun m ↦ kawakamiThinQ h (A_rep m))).V
        (finProdFinEquiv (i, j))
        (Fin.castLE (le_min h (Nat.le_mul_of_pos_left ℓ (NeZero.pos c))) k) := by rfl

/-- Kawakami-DC QR–SVD basis alignment procedure (`G_i^* = R_i⁻¹ * Ĝ_i`). -/
noncomputable def kawakamiAlign {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (kawakamiThinR h (A_rep i))⁻¹ * kawakamiGHat h A_rep i

theorem kawakamiAlign_def {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) :
    kawakamiAlign h A_rep i = (kawakamiThinR h (A_rep i))⁻¹ * kawakamiGHat h A_rep i := by rfl

@[simp, grind =]
theorem kawakamiAlign_apply {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) (r k : Fin ℓ) :
    kawakamiAlign h A_rep i r k =
      ((kawakamiThinR h (A_rep i))⁻¹ * kawakamiGHat h A_rep i) r k := by rfl

/-- Column-wise form of `kawakamiAlign`: column `k` of `G_i^*` equals `R_i⁻¹ *ᵥ ĝ_{i,k}`. -/
theorem kawakamiAlign_col {c a ℓ : ℕ} [NeZero c] (h : ℓ ≤ a)
    (A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ) (i : Fin c) (k : Fin ℓ) :
    (fun r ↦ kawakamiAlign h A_rep i r k) =
      (kawakamiThinR h (A_rep i))⁻¹ *ᵥ fun j ↦ kawakamiGHat h A_rep i j k := by
  ext r; rw [kawakamiAlign_apply]; rfl

/-- Under `DCAssumption`, every thin QR factor `R_i` used by `kawakamiAlign` has rank `ℓ` and
is a genuine two-sided invertible matrix (`IsUnit R_i`). -/
theorem kawakamiAlign_R_isUnit {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (i : Fin c) :
    (kawakamiThinR hDC.le_anchor_height (anchorRep A (F i))).rank = ℓ ∧
      IsUnit (kawakamiThinR hDC.le_anchor_height (anchorRep A (F i))) := by
  let R_i := kawakamiThinR hDC.le_anchor_height (anchorRep A (F i))
  have hrank : R_i.rank = ℓ := by
    refine le_antisymm (by simpa only [Fintype.card_fin] using R_i.rank_le_card_width) ?_
    calc ℓ = (anchorRep A (F i)).rank := (hDC.rank_anchorRep i).symm
      _ = (kawakamiThinQ hDC.le_anchor_height (anchorRep A (F i)) * R_i).rank := by
          rw [kawakamiThinQ_mul_thinR]
      _ ≤ R_i.rank := Matrix.rank_mul_le_right _ _
  exact ⟨hrank, (isUnit_iff_rank_eq R_i).mpr hrank⟩

/-- Under `DCAssumption` and `2 ≤ ℓ`, Problem `prob: Kawakami` admits non-invertible global
minimizers `G_i` achieving `pairwiseAnchorObj = 0` and `kawakamiConstraint`. -/
theorem kawakami_minimizer_not_necessarily_invertible_of_dc {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (hℓ : 2 ≤ ℓ) :
    ∃ G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ,
      kawakamiConstraint (fun i ↦ anchorRep A (F i)) G ∧
        pairwiseAnchorObj (fun i ↦ anchorRep A (F i)) G = 0 ∧
        ∀ i : Fin c, ¬ IsUnit (G i) := by
  classical
  let A_rep : Fin c → Matrix (Fin a) (Fin ℓ) ℝ := fun i ↦ anchorRep A (F i)
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i1 : Fin ℓ := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by simp [i0, i1, Fin.ext_iff] at h
  let v : Fin ℓ → ℝ := Pi.single i0 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by have hval := congrFun h0 i0; simp [v] at hval
  have hAv_ne : A_rep 0 *ᵥ v ≠ 0 := fun h0 ↦
    hv_ne (hDC.anchorRep_mulVec_injective 0 (by simpa only [Matrix.mulVec_zero] using h0))
  let s : ℝ := ‖WithLp.toLp 2 (A_rep 0 *ᵥ v)‖
  have hs_pos : 0 < s := norm_pos_iff.mpr fun h0 ↦ hAv_ne (congrArg WithLp.ofLp h0)
  have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hsc_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  let w : Fin ℓ → ℝ := (1 / (Real.sqrt (c : ℝ) * s)) • v
  have hAw_norm : ∑ r : Fin a, ((A_rep 0 *ᵥ w) r) ^ 2 = 1 / (c : ℝ) := by
    have hlp : WithLp.toLp 2 (A_rep 0 *ᵥ w) =
        (1 / (Real.sqrt (c : ℝ) * s)) • WithLp.toLp 2 (A_rep 0 *ᵥ v) := by
      rw [Matrix.mulVec_smul]; rfl
    have hnorm : ‖WithLp.toLp 2 (A_rep 0 *ᵥ w)‖ ^ 2 = 1 / (c : ℝ) := by
      rw [hlp, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (mul_pos hsc_pos hs_pos)),
        mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hc_pos.le,
        show (1 / ((c : ℝ) * s ^ 2)) * s ^ 2 = 1 / (c : ℝ) by field_simp [hs_pos.ne']]
    rw [← hnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  let Einv : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    fun i ↦ ↑((hDC.sameSpan i).choose_spec.1.unit⁻¹)
  have hAE : ∀ i : Fin c, A_rep i * Einv i = A_rep 0 := fun i ↦ by
    let E := (hDC.sameSpan i).choose
    have hspec := (hDC.sameSpan i).choose_spec
    have hEEinv : E * Einv i = 1 := by
      simpa only [E, Einv, IsUnit.unit_spec] using hspec.1.unit.mul_inv
    dsimp only [A_rep]
    rw [anchorRep_def, anchorRep_def, hspec.2, Matrix.mul_assoc A, Matrix.mul_assoc (F 0),
      show (hDC.sameSpan i).choose * Einv i = 1 from hEEinv, Matrix.mul_one]
  let G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun i ↦ Matrix.of fun r _ ↦ (Einv i *ᵥ w) r
  have hAG : ∀ (i : Fin c) (r : Fin a) (k : Fin ℓ), (A_rep i * G i) r k = (A_rep 0 *ᵥ w) r := by
    intro i r k; change (A_rep i *ᵥ (Einv i *ᵥ w)) r = (A_rep 0 *ᵥ w) r
    rw [Matrix.mulVec_mulVec, hAE i]
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [kawakamiConstraint_def]; intro k
    calc ∑ i : Fin c, ∑ r : Fin a, ((A_rep i * G i) r k) ^ 2
        = ∑ _ : Fin c, ∑ r : Fin a, ((A_rep 0 *ᵥ w) r) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hAG i r k]
      _ = (c : ℝ) * (1 / (c : ℝ)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          hAw_norm]
      _ = 1 := mul_one_div_cancel hc_pos.ne'
  · rw [pairwiseAnchorObj_eq_zero_iff]; intro i j; ext r k; rw [hAG i r k, hAG j r k]
  · intro i hu
    have hinj : Function.Injective (G i).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hu
    let d : Fin ℓ → ℝ := Pi.single i0 1 - Pi.single i1 1
    have hd_ne : d ≠ 0 := fun h0 ↦ by have hval := congrFun h0 i0; simp [d, hi01] at hval
    have hGd : (G i) *ᵥ d = 0 := by
      ext r
      have hsum : ∑ k : Fin ℓ, d k = 0 := by simp [d, Finset.sum_sub_distrib]
      calc ((G i) *ᵥ d) r = ∑ k : Fin ℓ, (Einv i *ᵥ w) r * d k := by
            simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
        _ = (Einv i *ᵥ w) r * ∑ k : Fin ℓ, d k := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsum, mul_zero]
    exact hd_ne (hinj (by simpa only [Matrix.mulVec_zero] using hGd))

/-- Even under the stronger `ODCAssumption`, Problem `prob: Kawakami` admits non-invertible
global minimizers whenever `2 ≤ ℓ`. -/
theorem kawakami_minimizer_not_necessarily_invertible {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hODC : ODCAssumption A F) (hℓ : 2 ≤ ℓ) :
    ∃ G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ,
      kawakamiConstraint (fun i ↦ anchorRep A (F i)) G ∧
        pairwiseAnchorObj (fun i ↦ anchorRep A (F i)) G = 0 ∧
        ∀ i : Fin c, ¬ IsUnit (G i) :=
  kawakami_minimizer_not_necessarily_invertible_of_dc hODC.toDCAssumption hℓ

/-- Concrete non-vacuity witness instantiating `imakuraAlign_weaklyConcordant` on the Givens-rotated
2-user problem `exists_odcAssumption_witness`. -/
theorem exists_imakura_weaklyConcordant_witness :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ),
      ODCAssumption A F ∧ F 0 ≠ F 1 ∧
        IsWeaklyConcordant F
          (imakuraAlign (by decide : 2 ≤ min 4 (2 * 2)) (fun i ↦ anchorRep A (F i)) 1) := by
  obtain ⟨A, F, hODC, hDC, hne⟩ := exists_odcAssumption_witness
  exact ⟨A, F, hODC, hne, imakuraAlign_weaklyConcordant hDC isUnit_one⟩

/-- Concrete non-vacuity witness instantiating `kawakami_minimizer_not_necessarily_invertible`
on the Givens-rotated 2-user problem `exists_odcAssumption_witness`. -/
theorem exists_kawakami_minimizer_not_invertible_witness :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ODCAssumption A F ∧ F 0 ≠ F 1 ∧
        kawakamiConstraint (fun i ↦ anchorRep A (F i)) G ∧
        pairwiseAnchorObj (fun i ↦ anchorRep A (F i)) G = 0 ∧
        ∀ i : Fin 2, ¬ IsUnit (G i) := by
  obtain ⟨A, F, hODC, _, hne⟩ := exists_odcAssumption_witness
  obtain ⟨G, hcon, hobj, hnonunit⟩ := kawakami_minimizer_not_necessarily_invertible hODC le_rfl
  exact ⟨A, F, G, hODC, hne, hcon, hobj, hnonunit⟩

end KawakamiDC

end Papers.arxiv_2403_02780
