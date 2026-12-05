module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v2, https://arxiv.org/abs/2403.05315v2, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05315.InnerApproximation
public import Papers.arxiv_2403_05315.OuterApproximation

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Set-Membership ARX System Identification, Least Squares, and Prior Knowledge

Formalizes Section 4.1–4.3 (`\label{sec:III}`, lines 760–981) of `arXiv:2403.05315`: MIMO
autoregressive models with exogenous input (ARX models), data-consistent system sets `\Sigma`,
QMI equivalence `\mathcal{Z}_s(N)`, `Proposition 3` (`\label{prop:xu}`), best worst-case
estimation across all unitarily invariant matrix norms (`\label{subsec:UniEs}`), generalized and
ordinary least-squares equivalence (`\label{subsec:LS}`), and affine prior knowledge
(`\label{eq:pk1}`, `\label{eq:HinZ}`).

## Main declarations

- **ARX model, data matrices, and QMI equivalence**: `IsArxTrajectory`, `arxStateParam`,
  `arxInputParam`, `arxParamMat`, `arxParamPairEquiv`, `arxNoiseMat`, `arxOutputHankel`,
  `arxInputHankel`, `arxFutureOutput`, `arxDataMat`, `arxParamMat_mul_arxDataMat`,
  `arx_trajectory_matrix_eq`, `dataConsistentSet`, `mem_dataConsistentSet_iff`,
  `true_mem_dataConsistentSet`, `arxQmiMat`, `mem_dataConsistentSet_iff_mem_qmiSet`,
  `arxQmiMat_mem_piSet`, `arxQmiMat_mem_piSetStrict_iff`, `prop_xu_a`, `prop_xu_b`.
- **Best worst-case estimation**: `arxEstCenter`, `arxEstCenter_paramMat_eq_qmiCenter_transpose`,
  `arxEstCenter_paramMat_eq_neg_mul_inv`, `arxEstCenter_paramMat_explicit`,
  `arxEstCenter_mem_dataConsistentSet`, `prop_xu_c`, `arxEstCenter_best_worst_case`,
  `arx_chebyshevRadius`, `arx_seminormInradius`.
- **Least-squares equivalence**: `prop_gls`, `prop_ols`.
- **Prior knowledge**: `priorKnowledgeSet`, `arxPriorQmiMat`,
  `mem_dataConsistentSet_inter_priorKnowledgeSet_iff`, `arxPriorQmiMat_mem_piSet`,
  `arxPriorQmiMat_mem_piSetStrict_iff`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 4 (`\label{sec:III}`,
lines 760–981):
- `\label{eq:2}`–`\label{eq:10}`, `\label{eq:Sigma->QMI}`: `IsArxTrajectory`, `dataConsistentSet`,
  `arxQmiMat`, `mem_dataConsistentSet_iff_mem_qmiSet`.
- `\label{prop:xu}` (`(a)`, `(b)`, `(c)`): `prop_xu_a`, `prop_xu_b`, `prop_xu_c`.
- Section 4.1 (`\label{subsec:UniEs}`, `\label{eq:chebcent_app}`–`\label{eq:inner_app}`):
  `arxEstCenter`, `arxEstCenter_paramMat_explicit`, `arx_chebyshevRadius`, `arx_seminormInradius`.
- Section 4.2 (`\label{subsec:LS}`, `\label{eq:GLS}`): `prop_gls`, `prop_ols`.
- Section 4.3 (`\label{eq:pk1}`, `\label{eq:HinZ}`): `priorKnowledgeSet`, `arxPriorQmiMat`,
  `mem_dataConsistentSet_inter_priorKnowledgeSet_iff`.
-/

@[expose] public section

noncomputable section

open Set
open scoped MatrixOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2403_05315

open Metric TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### 1. ARX Systems, Data-Consistent Sets, and QMI Equivalence -/

section ArxModel

/-- MIMO ARX system dynamics (`\label{eq:2}`):
`y(t + L) = ∑_{i=0}^{L-1} P_i y(t + i) + ∑_{j=0}^{M} Q_j u(t + j) + w(t)`. -/
def IsArxTrajectory (p m L M : ℕ)
    (P : Fin L → Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (y w : ℕ → Fin p → ℝ) : Prop :=
  ∀ t : ℕ, y (t + L) =
    (∑ i : Fin L, P i *ᵥ y (t + i.1)) + (∑ j : Fin (M + 1), Q j *ᵥ u (t + j.1)) + w t

/-- Horizontal concatenation `P_true = [P_0  ⋯  P_{L-1}] ∈ ℝ^{p × (L p)}` (`\label{eq:3}`). -/
def arxStateParam {p L : ℕ} (P : Fin L → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin (L * p)) ℝ :=
  Matrix.of fun r idx ↦
    let pair := finProdFinEquiv.symm idx
    P pair.1 r pair.2

/-- Horizontal concatenation `Q_true = [Q_0  ⋯  Q_M] ∈ ℝ^{p × ((M + 1) m)}` (`\label{eq:3}`). -/
def arxInputParam {p m M : ℕ} (Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin ((M + 1) * m)) ℝ :=
  Matrix.of fun r idx ↦
    let pair := finProdFinEquiv.symm idx
    Q pair.1 r pair.2

/-- Joint parameter matrix `[P  Q] ∈ ℝ^{p × s}` with `s = L * p + (M + 1) * m`. -/
def arxParamMat {p s₁ s₂ : ℕ} (P : Matrix (Fin p) (Fin s₁) ℝ)
    (Q : Matrix (Fin p) (Fin s₂) ℝ) : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ :=
  (fromCols P Q).submatrix id finSumFinEquiv.symm

/-- Linear equivalence splitting `[P  Q]ᵀ ∈ ℝ^{s × p}` into `(P, Q)`. -/
def arxParamPairEquiv (p s₁ s₂ : ℕ) :
    (Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ) ≃ₗ[ℝ]
      Matrix (Fin (s₁ + s₂)) (Fin p) ℝ where
  toFun pq := (arxParamMat pq.1 pq.2)ᵀ
  map_add' pq₁ pq₂ := by
    ext i j
    simp only [arxParamMat, transpose_apply, submatrix_apply, id_eq, Matrix.add_apply]
    cases finSumFinEquiv.symm i <;> simp
  map_smul' c pq := by
    ext i j
    simp only [arxParamMat, transpose_apply, submatrix_apply, id_eq, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    cases finSumFinEquiv.symm i <;> simp
  invFun Z :=
    (Matrix.of fun r c ↦ Z (finSumFinEquiv (Sum.inl c)) r,
     Matrix.of fun r c ↦ Z (finSumFinEquiv (Sum.inr c)) r)
  left_inv pq := by ext r c <;> simp [arxParamMat]
  right_inv Z := by
    ext i j
    simp only [arxParamMat, transpose_apply, submatrix_apply, id_eq]
    cases h : finSumFinEquiv.symm i with
    | inl c =>
      have hi : i = finSumFinEquiv (Sum.inl c) := finSumFinEquiv.symm.injective (by simpa using h)
      subst hi; simp
    | inr c =>
      have hi : i = finSumFinEquiv (Sum.inr c) := finSumFinEquiv.symm.injective (by simpa using h)
      subst hi; simp

/-- Process noise data matrix `W_- = [w(0)  ⋯  w(T - L)] ∈ ℝ^{p × (T - L + 1)}`. -/
def arxNoiseMat {p T L : ℕ} (w : ℕ → Fin p → ℝ) : Matrix (Fin p) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun i k ↦ w k.1 i

/-- Output Hankel regressor matrix `Y_- ∈ ℝ^{(L p) × (T - L + 1)}`. -/
def arxOutputHankel {p T L : ℕ} (y : ℕ → Fin p → ℝ) :
    Matrix (Fin (L * p)) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun idx k ↦
    let pair := finProdFinEquiv.symm idx
    y (k.1 + pair.1.1) pair.2

/-- Input Hankel regressor matrix `U_- ∈ ℝ^{((M + 1) m) × (T - L + 1)}`. -/
def arxInputHankel {m T L M : ℕ} (u : ℕ → Fin m → ℝ) :
    Matrix (Fin ((M + 1) * m)) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun idx k ↦
    let pair := finProdFinEquiv.symm idx
    u (k.1 + pair.1.1) pair.2

/-- Future output matrix `Y_+ = [y(L)  ⋯  y(T)] ∈ ℝ^{p × (T - L + 1)}`. -/
def arxFutureOutput {p T L : ℕ} (y : ℕ → Fin p → ℝ) :
    Matrix (Fin p) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun i k ↦ y (k.1 + L) i

/-- Stacked regressor data matrix `[Y_-; U_-] ∈ ℝ^{(s₁ + s₂) × K}`. -/
def arxDataMat {s₁ s₂ K : ℕ} (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ) : Matrix (Fin (s₁ + s₂)) (Fin K) ℝ :=
  (fromRows Ym Um).submatrix finSumFinEquiv.symm id

/-- Product identity `[P  Q] * [Y_-; U_-] = P * Y_- + Q * U_-`. -/
theorem arxParamMat_mul_arxDataMat {p s₁ s₂ K : ℕ}
    (P : Matrix (Fin p) (Fin s₁) ℝ) (Q : Matrix (Fin p) (Fin s₂) ℝ)
    (Ym : Matrix (Fin s₁) (Fin K) ℝ) (Um : Matrix (Fin s₂) (Fin K) ℝ) :
    arxParamMat P Q * arxDataMat Ym Um = P * Ym + Q * Um := by
  ext r k
  simp only [arxParamMat, arxDataMat, Matrix.mul_apply, submatrix_apply, id_eq, Matrix.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

/-- Data matrix equation (`\label{eq:7}`): `Y_+ = P_true Y_- + Q_true U_- + W_-` along any ARX
trajectory. -/
theorem arx_trajectory_matrix_eq {p m L M T : ℕ}
    {P : Fin L → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ}
    {u : ℕ → Fin m → ℝ} {y w : ℕ → Fin p → ℝ}
    (htraj : IsArxTrajectory p m L M P Q u y w) :
    arxFutureOutput (T := T) (L := L) y =
      arxStateParam P * arxOutputHankel (T := T) (L := L) y +
        arxInputParam Q * arxInputHankel (T := T) (L := L) (M := M) u +
        arxNoiseMat (T := T) (L := L) w := by
  ext r k
  have hk := congrFun (htraj k.1) r
  have hP : (arxStateParam P * arxOutputHankel (T := T) (L := L) y) r k =
      ∑ i : Fin L, (P i *ᵥ y (k.1 + i.1)) r := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
    rw [← Fintype.sum_prod_type
      (fun idx : Fin L × Fin p ↦ P idx.1 r idx.2 * y (k.1 + idx.1.1) idx.2)]
    refine Finset.sum_equiv (s := Finset.univ) (t := Finset.univ) finProdFinEquiv.symm
      (by simp) fun idx _ ↦ ?_
    simp [arxStateParam, arxOutputHankel]
  have hQ : (arxInputParam Q * arxInputHankel (T := T) (L := L) (M := M) u) r k =
      ∑ j : Fin (M + 1), (Q j *ᵥ u (k.1 + j.1)) r := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
    rw [← Fintype.sum_prod_type
      (fun idx : Fin (M + 1) × Fin m ↦ Q idx.1 r idx.2 * u (k.1 + idx.1.1) idx.2)]
    refine Finset.sum_equiv (s := Finset.univ) (t := Finset.univ) finProdFinEquiv.symm
      (by simp) fun idx _ ↦ ?_
    simp [arxInputParam, arxInputHankel]
  simp only [arxFutureOutput, arxNoiseMat, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
    Finset.sum_apply] at hk ⊢
  rw [hP, hQ]
  exact hk

/-- Set of data-consistent systems (`\label{eq:8}`):
`Σ = {(P, Q) : (Y_+ - P Y_- - Q U_-)ᵀ ∈ 𝓩_K(Φ)}`. -/
def dataConsistentSet {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ) :
    Set (Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ) :=
  {pq | (Yp - pq.1 * Ym - pq.2 * Um)ᵀ ∈ qmiSet p K Φ}

/-- Membership characterization for `dataConsistentSet`. -/
@[simp, grind =]
theorem mem_dataConsistentSet_iff {p s₁ s₂ K : ℕ}
    {Yp : Matrix (Fin p) (Fin K) ℝ} {Ym : Matrix (Fin s₁) (Fin K) ℝ}
    {Um : Matrix (Fin s₂) (Fin K) ℝ}
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ}
    {pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ} :
    pq ∈ dataConsistentSet Yp Ym Um Φ ↔ (Yp - pq.1 * Ym - pq.2 * Um)ᵀ ∈ qmiSet p K Φ :=
  Iff.rfl

/-- Any true ARX system whose noise sequence satisfies `(W_-)ᵀ ∈ 𝓩_{T-L+1}(Φ)` (`\label{eq:ass1-1}`)
belongs to `dataConsistentSet`. -/
theorem true_mem_dataConsistentSet {p m L M T : ℕ}
    {P : Fin L → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ}
    {u : ℕ → Fin m → ℝ} {y w : ℕ → Fin p → ℝ}
    {Φ : Matrix (Fin p ⊕ Fin (T - L + 1)) (Fin p ⊕ Fin (T - L + 1)) ℝ}
    (htraj : IsArxTrajectory p m L M P Q u y w)
    (hw : (arxNoiseMat (T := T) (L := L) w)ᵀ ∈ qmiSet p (T - L + 1) Φ) :
    (arxStateParam P, arxInputParam Q) ∈
      dataConsistentSet (arxFutureOutput (T := T) (L := L) y)
        (arxOutputHankel (T := T) (L := L) y) (arxInputHankel (T := T) (L := L) (M := M) u) Φ := by
  rw [mem_dataConsistentSet_iff, arx_trajectory_matrix_eq (T := T) htraj]
  have hsub :
      arxStateParam P * arxOutputHankel (T := T) (L := L) y +
        arxInputParam Q * arxInputHankel (T := T) (L := L) (M := M) u +
        arxNoiseMat (T := T) (L := L) w -
        arxStateParam P * arxOutputHankel (T := T) (L := L) y -
        arxInputParam Q * arxInputHankel (T := T) (L := L) (M := M) u =
      arxNoiseMat (T := T) (L := L) w := by abel
  rwa [hsub]

/-- Data-induced QMI block matrix `N ∈ ℝ^{(p + s) × (p + s)}` (`\label{eq:10}`):
`N = [I  Y_+; 0  -[Y_-; U_-]] * Φ * [I  Y_+; 0  -[Y_-; U_-]]ᵀ`. -/
def arxQmiMat {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ) :
    Matrix (Fin p ⊕ Fin (s₁ + s₂)) (Fin p ⊕ Fin (s₁ + s₂)) ℝ :=
  fromBlocks 1 Yp 0 (-arxDataMat Ym Um) * Φ * (fromBlocks 1 Yp 0 (-arxDataMat Ym Um))ᵀ

/-- QMI equivalence (`\label{eq:Sigma->QMI}`): `(P, Q) ∈ Σ` iff `[P  Q]ᵀ ∈ 𝓩_s(N)`. -/
theorem mem_dataConsistentSet_iff_mem_qmiSet {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ)
    (pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ) :
    pq ∈ dataConsistentSet Yp Ym Um Φ ↔
      (arxParamMat pq.1 pq.2)ᵀ ∈ qmiSet p (s₁ + s₂) (arxQmiMat Yp Ym Um Φ) := by
  rw [arxQmiMat, qmiSet_congr_mul, mem_dataConsistentSet_iff]
  have heq :
      Ypᵀ + (-arxDataMat Ym Um)ᵀ * (arxParamMat pq.1 pq.2)ᵀ =
        (Yp - pq.1 * Ym - pq.2 * Um)ᵀ := by
    rw [transpose_neg, Matrix.neg_mul, ← transpose_mul, arxParamMat_mul_arxDataMat,
      ← sub_eq_add_neg, ← transpose_sub, sub_sub]
  rw [heq]

lemma congr_mul_blocks {q p p' : ℕ}
    (E₁₂ : Matrix (Fin q) (Fin p) ℝ) (E₂₂ : Matrix (Fin p') (Fin p) ℝ)
    (Φ : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    fromBlocks 1 E₁₂ 0 E₂₂ * Φ * (fromBlocks 1 E₁₂ 0 E₂₂)ᵀ =
      fromBlocks
        (Φ.toBlocks₁₁ + E₁₂ * Φ.toBlocks₂₁ + Φ.toBlocks₁₂ * E₁₂ᵀ + E₁₂ * Φ.toBlocks₂₂ * E₁₂ᵀ)
        ((Φ.toBlocks₁₂ + E₁₂ * Φ.toBlocks₂₂) * E₂₂ᵀ)
        (E₂₂ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * E₁₂ᵀ))
        (E₂₂ * Φ.toBlocks₂₂ * E₂₂ᵀ) := by
  conv_lhs =>
    rw [← Matrix.fromBlocks_toBlocks Φ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
  congr 1 <;>
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      transpose_one, transpose_zero, zero_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, add_assoc]

lemma congr_mul_mem_piSet {q p p' : ℕ}
    (E₁₂ : Matrix (Fin q) (Fin p) ℝ) (E₂₂ : Matrix (Fin p') (Fin p) ℝ)
    {Φ : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hΦ : Φ ∈ PiSet q p)
    (hne : (qmiSet q p' (fromBlocks 1 E₁₂ 0 E₂₂ * Φ * (fromBlocks 1 E₁₂ 0 E₂₂)ᵀ)).Nonempty) :
    fromBlocks 1 E₁₂ 0 E₂₂ * Φ * (fromBlocks 1 E₁₂ 0 E₂₂)ᵀ ∈ PiSet q p' := by
  let E : Matrix (Fin q ⊕ Fin p') (Fin q ⊕ Fin p) ℝ := fromBlocks 1 E₁₂ 0 E₂₂
  let M := E * Φ * Eᵀ
  have hSymm : M.IsSymm := by
    rw [IsSymm]; simp only [M, transpose_mul, transpose_transpose, hΦ.1.eq, Matrix.mul_assoc]
  have hM_eq : M = fromBlocks
      (Φ.toBlocks₁₁ + E₁₂ * Φ.toBlocks₂₁ + Φ.toBlocks₁₂ * E₁₂ᵀ + E₁₂ * Φ.toBlocks₂₂ * E₁₂ᵀ)
      ((Φ.toBlocks₁₂ + E₁₂ * Φ.toBlocks₂₂) * E₂₂ᵀ)
      (E₂₂ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * E₁₂ᵀ))
      (E₂₂ * Φ.toBlocks₂₂ * E₂₂ᵀ) :=
    congr_mul_blocks E₁₂ E₂₂ Φ
  have h12_eq : M.toBlocks₁₂ = (Φ.toBlocks₁₂ + E₁₂ * Φ.toBlocks₂₂) * E₂₂ᵀ := by
    rw [hM_eq, toBlocks_fromBlocks₁₂]
  have h22_eq : M.toBlocks₂₂ = E₂₂ * Φ.toBlocks₂₂ * E₂₂ᵀ := by
    rw [hM_eq, toBlocks_fromBlocks₂₂]
  have hnegΦ22 : (-Φ.toBlocks₂₂).PosSemidef := PiSet.neg_toBlocks₂₂_posSemidef hΦ
  have h22_le : M.toBlocks₂₂ ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, h22_eq]
    have hcongr : (E₂₂ * (-Φ.toBlocks₂₂) * E₂₂ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hnegΦ22.conjTranspose_mul_mul_same E₂₂ᵀ
    simpa only [Matrix.mul_neg, Matrix.neg_mul] using hcongr
  have hker : LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply, h22_eq] at hv
    rw [LinearMap.mem_ker, mulVecLin_apply, h12_eq]
    have hq : (E₂₂ᵀ *ᵥ v) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (E₂₂ᵀ *ᵥ v) = 0 := by
      calc (E₂₂ᵀ *ᵥ v) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (E₂₂ᵀ *ᵥ v)
          = -((E₂₂ᵀ *ᵥ v) ⬝ᵥ (Φ.toBlocks₂₂ *ᵥ (E₂₂ᵀ *ᵥ v))) := by
              rw [Matrix.neg_mulVec, dotProduct_neg]
        _ = -((v ᵥ* E₂₂) ⬝ᵥ (Φ.toBlocks₂₂ *ᵥ (E₂₂ᵀ *ᵥ v))) := by
              rw [← Matrix.mulVec_transpose]
        _ = -(v ⬝ᵥ (E₂₂ *ᵥ (Φ.toBlocks₂₂ *ᵥ (E₂₂ᵀ *ᵥ v)))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = -(v ⬝ᵥ ((E₂₂ * Φ.toBlocks₂₂ * E₂₂ᵀ) *ᵥ v)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hv, dotProduct_zero, neg_zero]
    have hΦ22v : Φ.toBlocks₂₂ *ᵥ (E₂₂ᵀ *ᵥ v) = 0 := by
      have hneg := hnegΦ22.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hq)
      rwa [Matrix.neg_mulVec, neg_eq_zero] at hneg
    have hΦ12v : Φ.toBlocks₁₂ *ᵥ (E₂₂ᵀ *ᵥ v) = 0 := by
      have hmem := hΦ.2.2.2 (by rwa [LinearMap.mem_ker, mulVecLin_apply])
      rwa [LinearMap.mem_ker, mulVecLin_apply] at hmem
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, hΦ12v, ← Matrix.mulVec_mulVec, hΦ22v,
      Matrix.mulVec_zero, add_zero]
  exact mem_piSet_of_nonempty hSymm h22_le hker hne

/-- Under `Φ ∈ PiSet p K` and data consistency (`(dataConsistentSet Yp Ym Um Φ).Nonempty`,
implied by Assumption 1 `\label{eq:ass1-1}`), the data-induced QMI matrix `arxQmiMat Yp Ym Um Φ`
belongs to `PiSet p (s₁ + s₂)` (line 859). -/
theorem arxQmiMat_mem_piSet {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSet p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty) :
    arxQmiMat Yp Ym Um Φ ∈ PiSet p (s₁ + s₂) := by
  obtain ⟨pq, hpq⟩ := hne
  exact congr_mul_mem_piSet Yp (-arxDataMat Ym Um) hΦ
    ⟨(arxParamMat pq.1 pq.2)ᵀ, (mem_dataConsistentSet_iff_mem_qmiSet Yp Ym Um Φ pq).mp hpq⟩

/-- Under Assumption 1 (`\label{eq:ass1-1}`) along a true ARX trajectory, the trajectory-induced
QMI matrix belongs to `PiSet p (L * p + (M + 1) * m)`. -/
theorem arxQmiMat_mem_piSet_of_trajectory {p m L M T : ℕ}
    {P : Fin L → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ}
    {u : ℕ → Fin m → ℝ} {y w : ℕ → Fin p → ℝ}
    {Φ : Matrix (Fin p ⊕ Fin (T - L + 1)) (Fin p ⊕ Fin (T - L + 1)) ℝ}
    (hΦ : Φ ∈ PiSet p (T - L + 1))
    (htraj : IsArxTrajectory p m L M P Q u y w)
    (hw : (arxNoiseMat (T := T) (L := L) w)ᵀ ∈ qmiSet p (T - L + 1) Φ) :
    arxQmiMat (arxFutureOutput (T := T) (L := L) y)
        (arxOutputHankel (T := T) (L := L) y) (arxInputHankel (T := T) (L := L) (M := M) u) Φ ∈
      PiSet p (L * p + (M + 1) * m) :=
  arxQmiMat_mem_piSet _ _ _ hΦ ⟨_, true_mem_dataConsistentSet htraj hw⟩

lemma neg_arxQmiMat_toBlocks₂₂ {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ) :
    -(arxQmiMat Yp Ym Um Φ).toBlocks₂₂ =
      (arxDataMat Ym Um)ᵀᵀ * (-Φ.toBlocks₂₂) * (arxDataMat Ym Um)ᵀ := by
  rw [arxQmiMat, congr_mul_blocks, toBlocks_fromBlocks₂₂, transpose_neg, transpose_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

lemma posDef_transpose_mul_mul_iff_rank_eq {K s : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.PosDef) (D : Matrix (Fin K) (Fin s) ℝ) :
    (Dᵀ * A * D).PosDef ↔ D.rank = s := by
  have hsym : (Dᵀ * A * D).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [posDef_iff_dotProduct_mulVec]
  have hker_iff : (∀ v : Fin s → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (Dᵀ * A * D) *ᵥ v) ↔
      LinearMap.ker D.toEuclideanLin = ⊥ := by
    constructor
    · intro hpos
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦ hv0 (WithLp.ofLp_injective _ h0)
      have hv_pos := hpos v.ofLp hv_ofLp
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose] at hv_pos
      have hDv0 : D *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hv
      rw [hDv0, Matrix.mulVec_zero, dotProduct_zero] at hv_pos
      exact lt_irrefl 0 hv_pos
    · intro hker v hv0
      have hDv0 : D *ᵥ v ≠ 0 := fun h0 ↦ hv0 <| by
        have hv_mem : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin s)) ∈
            LinearMap.ker D.toEuclideanLin := by
          rw [LinearMap.mem_ker]; exact WithLp.ofLp_injective _ h0
        rw [hker] at hv_mem
        exact congrArg WithLp.ofLp hv_mem
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simpa only [star_trivial] using (posDef_iff_dotProduct_mulVec.mp hA).2 hDv0
  have hrk_iff : LinearMap.ker D.toEuclideanLin = ⊥ ↔ D.rank = s := by
    have hsum := LinearMap.finrank_range_add_finrank_ker D.toEuclideanLin
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace, Fintype.card_fin] at hsum
    constructor
    · intro hker; rw [hker, finrank_bot, add_zero] at hsum; exact hsum
    · intro hrk; exact Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨fun ⟨_, hpos⟩ ↦ hrk_iff.mp (hker_iff.mp fun v hv0 ↦ by simpa using hpos hv0),
    fun hrk ↦ ⟨hsym, fun v hv0 ↦ by simpa using hker_iff.mpr (hrk_iff.mpr hrk) v hv0⟩⟩

/-- For `Φ ∈ PiSetStrict p K` and `(dataConsistentSet Yp Ym Um Φ).Nonempty`,
`arxQmiMat Yp Ym Um Φ ∈ PiSetStrict p (s₁ + s₂)` iff the transposed data matrix `[Y_-ᵀ  U_-ᵀ]`
has full column rank `s₁ + s₂`. -/
theorem arxQmiMat_mem_piSetStrict_iff {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty) :
    arxQmiMat Yp Ym Um Φ ∈ PiSetStrict p (s₁ + s₂) ↔
      (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂ := by
  refine ⟨fun hN ↦ ?_, fun hrk ↦ ⟨arxQmiMat_mem_piSet Yp Ym Um hΦ.1 hne, ?_⟩⟩
  · have h22 := hN.2
    rw [neg_arxQmiMat_toBlocks₂₂] at h22
    exact (posDef_transpose_mul_mul_iff_rank_eq hΦ.2 (arxDataMat Ym Um)ᵀ).mp h22
  · rw [neg_arxQmiMat_toBlocks₂₂]
    exact (posDef_transpose_mul_mul_iff_rank_eq hΦ.2 (arxDataMat Ym Um)ᵀ).mpr hrk

/-- **Proposition 3(a)** (`\label{prop:xu-a}`): under Assumption 1 (`\label{eq:ass1-1}`) along a
true ARX trajectory, the set of data-consistent systems `Σ` is nonempty. -/
theorem prop_xu_a {p m L M T : ℕ}
    {P : Fin L → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (M + 1) → Matrix (Fin p) (Fin m) ℝ}
    {u : ℕ → Fin m → ℝ} {y w : ℕ → Fin p → ℝ}
    {Φ : Matrix (Fin p ⊕ Fin (T - L + 1)) (Fin p ⊕ Fin (T - L + 1)) ℝ}
    (htraj : IsArxTrajectory p m L M P Q u y w)
    (hw : (arxNoiseMat (T := T) (L := L) w)ᵀ ∈ qmiSet p (T - L + 1) Φ) :
    (dataConsistentSet (arxFutureOutput (T := T) (L := L) y)
      (arxOutputHankel (T := T) (L := L) y)
      (arxInputHankel (T := T) (L := L) (M := M) u) Φ).Nonempty :=
  ⟨_, true_mem_dataConsistentSet htraj hw⟩

open scoped Matrix.Norms.Elementwise in
/-- **Proposition 3(b)** (`\label{prop:xu-b}`): for `[NeZero p]`, `Φ ∈ PiSetStrict p K`, and
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, `dataConsistentSet Yp Ym Um Φ` is bounded if and only if
`rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`. -/
theorem prop_xu_b {p s₁ s₂ K : ℕ} [NeZero p]
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty) :
    Bornology.IsBounded (dataConsistentSet Yp Ym Um Φ) ↔
      (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂ := by
  let e := arxParamPairEquiv p s₁ s₂
  have hbdd_iff : Bornology.IsBounded (dataConsistentSet Yp Ym Um Φ) ↔
      Bornology.IsBounded (qmiSet p (s₁ + s₂) (arxQmiMat Yp Ym Um Φ)) := by
    rw [Metric.isBounded_iff_subset_closedBall
        (0 : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ),
      Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ)]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨max C 0, fun Z hZ ↦ ?_⟩
      let pq := e.symm Z
      have hpq_mem : pq ∈ dataConsistentSet Yp Ym Um Φ := by
        rw [mem_dataConsistentSet_iff_mem_qmiSet]
        change e (e.symm Z) ∈ _
        rwa [LinearEquiv.apply_symm_apply]
      have hpq_dist := Metric.mem_closedBall.mp (hC hpq_mem)
      rw [dist_zero_right] at hpq_dist
      rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right C 0)]
      intro i j
      have hfst : ‖pq.1‖ ≤ C := (le_max_left _ _).trans hpq_dist
      have hsnd : ‖pq.2‖ ≤ C := (le_max_right _ _).trans hpq_dist
      have hZ_eq : Z = e pq := (LinearEquiv.apply_symm_apply e Z).symm
      rw [hZ_eq]
      simp only [e, arxParamPairEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        arxParamMat, transpose_apply, submatrix_apply, id_eq]
      cases finSumFinEquiv.symm i with
      | inl c =>
        simp only [fromCols_apply_inl]
        exact (Matrix.norm_apply_le_norm _).trans (hfst.trans (le_max_left C 0))
      | inr c =>
        simp only [fromCols_apply_inr]
        exact (Matrix.norm_apply_le_norm _).trans (hsnd.trans (le_max_left C 0))
    · rintro ⟨C, hC⟩
      refine ⟨max C 0, fun pq hpq ↦ ?_⟩
      have hZ_dist := Metric.mem_closedBall.mp
        (hC ((mem_dataConsistentSet_iff_mem_qmiSet Yp Ym Um Φ pq).mp hpq))
      rw [dist_zero_right] at hZ_dist
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Matrix.norm_le_iff (le_max_right C 0)]; intro r c
        have hentry : ‖(arxParamMat pq.1 pq.2)ᵀ (finSumFinEquiv (Sum.inl c)) r‖ ≤ C :=
          (Matrix.norm_apply_le_norm _).trans hZ_dist
        simpa [arxParamMat] using hentry.trans (le_max_left C 0)
      · rw [Matrix.norm_le_iff (le_max_right C 0)]; intro r c
        have hentry : ‖(arxParamMat pq.1 pq.2)ᵀ (finSumFinEquiv (Sum.inr c)) r‖ ≤ C :=
          (Matrix.norm_apply_le_norm _).trans hZ_dist
        simpa [arxParamMat] using hentry.trans (le_max_left C 0)
  have hqmi_bdd :
      Bornology.IsBounded (qmiSet p (s₁ + s₂) (arxQmiMat Yp Ym Um Φ)) ↔
      arxQmiMat Yp Ym Um Φ ∈ PiSetStrict p (s₁ + s₂) := by
    have hq := prop_qmi_b (arxQmiMat_mem_piSet Yp Ym Um hΦ.1 hne)
    rw [@Metric.isBounded_iff_subset_closedBall _ _
      (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ instL2OpNormedAddCommGroup))
      (0 : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ)] at hq
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ)]
    refine ⟨fun ⟨C, hC⟩ ↦ hq.mp ⟨max C 0 * (s₁ + s₂) * p, fun Z hZ ↦ ?_⟩, fun hs ↦ ?_⟩
    · let C₀ := max C 0
      have hZ_elem : ‖Z‖ ≤ C₀ := by
        have h1 := Metric.mem_closedBall.mp (hC hZ)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left C 0)
      rw [Matrix.norm_le_iff (le_max_right C 0)] at hZ_elem
      suffices hZ_op :
          @Norm.norm _ instL2OpNormedAddCommGroup.toNorm Z ≤ C₀ * (s₁ + s₂) * p by
        have hZ_dist : @Dist.dist _ (@PseudoMetricSpace.toDist _
            (@SeminormedAddCommGroup.toPseudoMetricSpace _
              instL2OpNormedAddCommGroup.toSeminormedAddCommGroup)) Z 0 ≤ C₀ * (s₁ + s₂) * p := by
          rwa [@dist_eq_norm _ instL2OpNormedAddCommGroup.toSeminormedAddCommGroup, sub_zero]
        exact hZ_dist
      rw [l2_opNorm_def]
      have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (i : Fin (s₁ + s₂)) : ‖(Z.toEuclideanLin v) i‖ ^ 2 ≤ (p * C₀ * ‖v‖) ^ 2 := by
        refine (sq_le_sq₀ (norm_nonneg ((Z.toEuclideanLin v) i))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hC₀_nonneg) (norm_nonneg v))).mpr ?_
        calc ‖(Z.toEuclideanLin v) i‖
            = |∑ j : Fin p, Z i j * v.ofLp j| := by
                simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Real.norm_eq_abs]
          _ ≤ ∑ j : Fin p, |Z i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin p, C₀ * ‖v‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hZ_elem i j)
                  (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
                  (abs_nonneg _) hC₀_nonneg
          _ = p * C₀ * ‖v‖ := by simp [mul_assoc]
      calc ∑ i : Fin (s₁ + s₂), ‖(Z.toEuclideanLin v) i‖ ^ 2
          ≤ ∑ _i : Fin (s₁ + s₂), (p * C₀ * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = ((s₁ + s₂ : ℕ) : ℝ) * (p * C₀ * ‖v‖) ^ 2 := by simp
        _ ≤ ((s₁ + s₂ : ℕ) : ℝ) ^ 2 * (p * C₀ * ‖v‖) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact_mod_cast Nat.le_self_pow two_ne_zero (s₁ + s₂)
        _ = (C₀ * (s₁ + s₂) * p * ‖v‖) ^ 2 := by push_cast; ring
    · obtain ⟨C, hC⟩ := hq.mpr hs
      refine ⟨max C 0, fun Z hZ ↦ ?_⟩
      have hZ_op : @Norm.norm _ instL2OpNormedAddCommGroup.toNorm Z ≤ C := by
        have h1 : @Dist.dist _ (@PseudoMetricSpace.toDist _
            (@SeminormedAddCommGroup.toPseudoMetricSpace _
              instL2OpNormedAddCommGroup.toSeminormedAddCommGroup)) Z 0 ≤ C := hC hZ
        rwa [@dist_eq_norm _ instL2OpNormedAddCommGroup.toSeminormedAddCommGroup, sub_zero] at h1
      rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right C 0)]
      intro i j
      have hentry : |Z i j| ≤ @Norm.norm _ instL2OpNormedAddCommGroup.toNorm Z :=
        norm_apply_le_l2_opNorm Z i j
      simpa [Real.norm_eq_abs] using hentry.trans (hZ_op.trans (le_max_left C 0))
  exact (hbdd_iff.trans hqmi_bdd).trans (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne)

end ArxModel

/-! ### 2. Best Worst-Case Estimation -/

section BestWorstCase

/-- Common Chebyshev-center estimator `(\hat{P}, \hat{Q})` (`\label{eq:chebcent_app}`), defined so
that `[\hat{P}  \hat{Q}]ᵀ = qmiCenter (arxQmiMat Yp Ym Um Φ)`. -/
def arxEstCenter {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ) :
    Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ :=
  (arxParamPairEquiv p s₁ s₂).symm (qmiCenter (arxQmiMat Yp Ym Um Φ))

/-- The joint estimator matrix `[\hat{P}  \hat{Q}]` equals `(qmiCenter N)ᵀ`. -/
theorem arxEstCenter_paramMat_eq_qmiCenter_transpose {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ) :
    arxParamMat (arxEstCenter Yp Ym Um Φ).1 (arxEstCenter Yp Ym Um Φ).2 =
      (qmiCenter (arxQmiMat Yp Ym Um Φ))ᵀ :=
  congrArg Matrix.transpose
    (LinearEquiv.apply_symm_apply (arxParamPairEquiv p s₁ s₂) (qmiCenter (arxQmiMat Yp Ym Um Φ)))

/-- Block formula `[\hat{P}  \hat{Q}] = -N_{12} N_{22}^{-1}` when `N` is symmetric. -/
theorem arxEstCenter_paramMat_eq_neg_mul_inv {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ.IsSymm) :
    arxParamMat (arxEstCenter Yp Ym Um Φ).1 (arxEstCenter Yp Ym Um Φ).2 =
      -(arxQmiMat Yp Ym Um Φ).toBlocks₁₂ * (arxQmiMat Yp Ym Um Φ).toBlocks₂₂⁻¹ := by
  let N := arxQmiMat Yp Ym Um Φ
  have hNSymm : N.IsSymm := by
    rw [IsSymm]; simp only [N, arxQmiMat, transpose_mul, transpose_transpose, hΦ.eq,
      Matrix.mul_assoc]
  have h12 : N.toBlocks₁₂ᵀ = N.toBlocks₂₁ := by
    rw [← fromBlocks_toBlocks N, isSymm_fromBlocks_iff] at hNSymm; exact hNSymm.2.1
  have h22 : N.toBlocks₂₂.IsSymm := by
    rw [← fromBlocks_toBlocks N, isSymm_fromBlocks_iff] at hNSymm; exact hNSymm.2.2.2
  rw [arxEstCenter_paramMat_eq_qmiCenter_transpose, qmiCenter_def, transpose_mul, transpose_neg,
    transpose_nonsing_inv, h22.eq, ← h12, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul]

/-- Explicit data-space formula (`\label{eq:chebcent_app}`):
`[\hat{P}  \hat{Q}] = (Φ_{12} + Y_+ Φ_{22}) [Y_-; U_-]ᵀ ([Y_-; U_-] Φ_{22} [Y_-; U_-]ᵀ)^{-1}`. -/
theorem arxEstCenter_paramMat_explicit {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ.IsSymm) :
    arxParamMat (arxEstCenter Yp Ym Um Φ).1 (arxEstCenter Yp Ym Um Φ).2 =
      (Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * (arxDataMat Ym Um)ᵀ *
        (arxDataMat Ym Um * Φ.toBlocks₂₂ * (arxDataMat Ym Um)ᵀ)⁻¹ := by
  rw [arxEstCenter_paramMat_eq_neg_mul_inv Yp Ym Um hΦ]
  have h12 : (arxQmiMat Yp Ym Um Φ).toBlocks₁₂ =
      -((Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * (arxDataMat Ym Um)ᵀ) := by
    rw [arxQmiMat, congr_mul_blocks, toBlocks_fromBlocks₁₂, transpose_neg, Matrix.mul_neg]
  have h22 : (arxQmiMat Yp Ym Um Φ).toBlocks₂₂ =
      arxDataMat Ym Um * Φ.toBlocks₂₂ * (arxDataMat Ym Um)ᵀ := by
    rw [arxQmiMat, congr_mul_blocks, toBlocks_fromBlocks₂₂, transpose_neg]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [h12, h22, neg_neg]

/-- The Chebyshev-center estimator `(\hat{P}, \hat{Q})` is data-consistent
(`(\hat{P}, \hat{Q}) ∈ Σ`). -/
theorem arxEstCenter_mem_dataConsistentSet {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    arxEstCenter Yp Ym Um Φ ∈ dataConsistentSet Yp Ym Um Φ := by
  rw [mem_dataConsistentSet_iff_mem_qmiSet, arxEstCenter_paramMat_eq_qmiCenter_transpose,
    transpose_transpose]
  exact qmiCenter_mem_qmiSet ((arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk)

/-- **Proposition 3(c)** (`\label{prop:xu-c}`): under `[NeZero (s₁ + s₂)]`, `Φ ∈ PiSetStrict p K`,
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, and full column rank `rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`,
`dataConsistentSet Yp Ym Um Φ` is a subsingleton if and only if
`schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) = 0`. -/
theorem prop_xu_c {p s₁ s₂ K : ℕ} [NeZero (s₁ + s₂)]
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    (dataConsistentSet Yp Ym Um Φ).Subsingleton ↔
      schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) = 0 := by
  let N := arxQmiMat Yp Ym Um Φ
  have hN : N ∈ PiSetStrict p (s₁ + s₂) :=
    (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hQ_psd : (schurComplement₂₂ N).PosSemidef := PiSet.schurComplement₂₂_posSemidef hN.1
  constructor
  · intro hsub
    have hsqrt_zero : CFC.sqrt (schurComplement₂₂ N) = 0 := by
      ext i j
      let r₀ : Fin (s₁ + s₂) := ⟨0, NeZero.pos (s₁ + s₂)⟩
      let S : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ :=
        Matrix.of fun a b ↦ if a = r₀ ∧ b = i then 1 else 0
      have hS_con : S * Sᵀ ≤ 1 := by
        open scoped Matrix.Norms.L2Operator in
        rw [← l2_opNorm_le_one_iff_mul_transpose_le_one, l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum0 : (∑ a : Fin (s₁ + s₂), ‖(S.toEuclideanLin v) a‖ ^ 2) = v i ^ 2 := by
          rw [Finset.sum_eq_single r₀]
          · simp [S, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
          · intro a _ ha0
            simp [S, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, ha0]
          · intro h0; exact absurd (Finset.mem_univ r₀) h0
        change ∑ a : Fin (s₁ + s₂), ‖(S.toEuclideanLin v) a‖ ^ 2 ≤ ∑ b : Fin p, ‖v b‖ ^ 2
        rw [hsum0]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun b _ ↦ sq_nonneg (v b)) (Finset.mem_univ i)
      let Z : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ :=
        qmiCenter N + (CFC.sqrt (-N.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ N)
      have hZ_mem : Z ∈ qmiSet p (s₁ + s₂) N :=
        (prop_qmi_c hN Z).mpr ⟨S, hS_con, rfl⟩
      have hpq_mem : (arxParamPairEquiv p s₁ s₂).symm Z ∈ dataConsistentSet Yp Ym Um Φ := by
        rw [mem_dataConsistentSet_iff_mem_qmiSet]
        change arxParamPairEquiv p s₁ s₂ ((arxParamPairEquiv p s₁ s₂).symm Z) ∈ _
        rwa [LinearEquiv.apply_symm_apply]
      have hcenter_mem := arxEstCenter_mem_dataConsistentSet Yp Ym Um hΦ hne hrk
      have hpq_eq := congrArg (arxParamPairEquiv p s₁ s₂) (hsub hpq_mem hcenter_mem)
      rw [LinearEquiv.apply_symm_apply, arxEstCenter, LinearEquiv.apply_symm_apply] at hpq_eq
      have hterm0 : (CFC.sqrt (-N.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ N) = 0 := by
        have := congrArg (· - qmiCenter N) hpq_eq
        dsimp only [N] at this
        rw [add_sub_cancel_left] at this
        rwa [sub_self] at this
      have hdet : IsUnit (CFC.sqrt (-N.toBlocks₂₂)).det :=
        (isUnit_iff_isUnit_det _).mp hN.2.cfc_sqrt.isUnit
      have hmul := congrArg (CFC.sqrt (-N.toBlocks₂₂) * ·) hterm0
      rw [Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet,
        Matrix.one_mul] at hmul
      simpa [S, Matrix.mul_apply] using congrFun (congrFun hmul r₀) j
    calc schurComplement₂₂ N = CFC.sqrt (schurComplement₂₂ N) * CFC.sqrt (schurComplement₂₂ N) :=
          (CFC.sqrt_mul_sqrt_self _ hQ_psd.nonneg).symm
      _ = 0 := by rw [hsqrt_zero, Matrix.zero_mul]
  · intro hQ0 pq₁ hpq₁ pq₂ hpq₂
    have hZ₁ : (arxParamMat pq₁.1 pq₁.2)ᵀ ∈ qmiSet p (s₁ + s₂) N :=
      (mem_dataConsistentSet_iff_mem_qmiSet Yp Ym Um Φ pq₁).mp hpq₁
    have hZ₂ : (arxParamMat pq₂.1 pq₂.2)ᵀ ∈ qmiSet p (s₁ + s₂) N :=
      (mem_dataConsistentSet_iff_mem_qmiSet Yp Ym Um Φ pq₂).mp hpq₂
    obtain ⟨S₁, _, hZ₁_eq⟩ := (prop_qmi_c hN _).mp hZ₁
    obtain ⟨S₂, _, hZ₂_eq⟩ := (prop_qmi_c hN _).mp hZ₂
    have hsqrt0 : CFC.sqrt (schurComplement₂₂ N) = 0 := by rw [hQ0]; exact CFC.sqrt_zero
    have hZ_eq : (arxParamMat pq₁.1 pq₁.2)ᵀ = (arxParamMat pq₂.1 pq₂.2)ᵀ := by
      rw [hZ₁_eq, hZ₂_eq, hsqrt0, Matrix.mul_zero, Matrix.mul_zero]
    exact (arxParamPairEquiv p s₁ s₂).injective hZ_eq

/-- Worst-case optimality of `arxEstCenter` (`\label{subsec:UniEs}`): for any matrix seminorm
`N_norm` on `p × s` matrices, `(\hat{P}, \hat{Q})` minimizes the worst-case identification error
over `Σ`. -/
theorem arxEstCenter_best_worst_case {p s₁ s₂ K : ℕ}
    (N_norm : Seminorm ℝ (Matrix (Fin p) (Fin (s₁ + s₂)) ℝ))
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (P : Matrix (Fin p) (Fin s₁) ℝ) (Q : Matrix (Fin p) (Fin s₂) ℝ) :
    Metric.seminormEccentricity N_norm
        ((fun pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ ↦
          arxParamMat pq.1 pq.2) '' dataConsistentSet Yp Ym Um Φ)
        (arxParamMat (arxEstCenter Yp Ym Um Φ).1 (arxEstCenter Yp Ym Um Φ).2) ≤
      Metric.seminormEccentricity N_norm
        ((fun pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ ↦
          arxParamMat pq.1 pq.2) '' dataConsistentSet Yp Ym Um Φ)
        (arxParamMat P Q) := by
  let N := arxQmiMat Yp Ym Um Φ
  have hN : N ∈ PiSetStrict p (s₁ + s₂) :=
    (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  let trMap : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin (s₁ + s₂)) ℝ :=
    { toFun := Matrix.transpose
      map_add' := transpose_add
      map_smul' := fun c A ↦ by simp }
  let N_tr : Seminorm ℝ (Matrix (Fin (s₁ + s₂)) (Fin p) ℝ) := N_norm.comp trMap
  have himg : ((fun pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ ↦
      arxParamMat pq.1 pq.2) '' dataConsistentSet Yp Ym Um Φ) =
      Matrix.transpose '' qmiSet p (s₁ + s₂) N := by
    ext X
    simp only [Set.mem_image]
    constructor
    · rintro ⟨pq, hpq, rfl⟩
      exact ⟨(arxParamMat pq.1 pq.2)ᵀ,
        (mem_dataConsistentSet_iff_mem_qmiSet Yp Ym Um Φ pq).mp hpq, transpose_transpose _⟩
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨(arxParamPairEquiv p s₁ s₂).symm Z, ?_, ?_⟩
      · rw [mem_dataConsistentSet_iff_mem_qmiSet]
        change arxParamPairEquiv p s₁ s₂ ((arxParamPairEquiv p s₁ s₂).symm Z) ∈ _
        rwa [LinearEquiv.apply_symm_apply]
      · exact congrArg Matrix.transpose (LinearEquiv.apply_symm_apply (arxParamPairEquiv p s₁ s₂) Z)
  have hcomp : IsCompact (qmiSet p (s₁ + s₂) N) := isCompact_qmiSet hN
  have hcenter : qmiCenter N ∈ Metric.chebyshevCenters N_tr (qmiSet p (s₁ + s₂) N) :=
    (th_1_center_and_diam N_tr hN).1
  have hecc_eq (Z : Matrix (Fin (s₁ + s₂)) (Fin p) ℝ) :
      Metric.seminormEccentricity N_norm (Matrix.transpose '' qmiSet p (s₁ + s₂) N) Zᵀ =
        Metric.seminormEccentricity N_tr (qmiSet p (s₁ + s₂) N) Z := by
    simp only [Metric.seminormEccentricity_def, N_tr, Seminorm.comp_apply]
    congr 1
    ext r
    simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun W ↦ and_congr_right fun _ ↦ by
      rw [← transpose_sub]; rfl
  rw [himg, arxEstCenter_paramMat_eq_qmiCenter_transpose, hecc_eq,
    ← transpose_transpose (arxParamMat P Q), hecc_eq]
  exact (((Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq N_tr hcomp).mp hcenter).le).trans
    (Metric.seminormChebyshevRadius_le_seminormEccentricity N_tr _ _)

/-- Worst-case Chebyshev radius formula (`\label{eq:Chebrad_app}`) for `qmiSet p s N` under any
unitarily invariant matrix norm. -/
theorem arx_chebyshevRadius {p s₁ s₂ K : ℕ}
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    Metric.seminormChebyshevRadius N_norm.toMatrixSeminorm
        (qmiSet p (s₁ + s₂) (arxQmiMat Yp Ym Um Φ)) =
      matrixGauge N_norm
        (singularValuesPad (min (s₁ + s₂) p)
            (CFC.sqrt (-(arxQmiMat Yp Ym Um Φ).toBlocks₂₂))⁻¹ *
          singularValuesPad (min (s₁ + s₂) p)
            (CFC.sqrt (schurComplement₂₂ (arxQmiMat Yp Ym Um Φ)))) :=
  th_1_rad N_norm ((arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk)

/-- Largest inner-ball radius formula (`\label{eq:inner_app}`) for `qmiSet p s N` under any
normalized unitarily invariant matrix norm. -/
theorem arx_seminormInradius {p s₁ s₂ K : ℕ} [NeZero (s₁ + s₂)]
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (hNorm : IsNormalized N_norm)
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (hS : schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0) :
    Metric.seminormInradius N_norm.toMatrixSeminorm
        (qmiSet p (s₁ + s₂) (arxQmiMat Yp Ym Um Φ))
        (qmiCenter (arxQmiMat Yp Ym Um Φ)) =
      (CFC.sqrt (schurComplement₂₂ (arxQmiMat Yp Ym Um Φ))).minNonzeroSingularValue *
        (CFC.sqrt (-(arxQmiMat Yp Ym Um Φ).toBlocks₂₂))⁻¹.toEuclideanLin.singularValues
          (s₁ + s₂ - 1) :=
  th_2_of_isNormalized ((arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk) hS N_norm hNorm

end BestWorstCase

/-! ### 3. Generalized and Ordinary Least-Squares Equivalence -/

section LeastSquares

lemma frobeniusSeminorm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSeminorm m n A ^ 2 = (A * Aᵀ).trace := by
  have hD := isOrderedThinSVD_canonicalThinSVD A
  rw [frobeniusSeminorm_def, toMatrixSeminorm_eq_matrixGauge_singularValues,
    matrixGauge_frobenius_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum : (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) = (A * Aᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, sq]
  rw [← hD.1.sum_sq_eq_sum_sq_entries] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hD.singularValues_eq k]

/-- **Section 4.2 Proposition** (`\label{eq:GLS}`): when `Φ ∈ PiSetStrict p K`,
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, and `rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`, the common
Chebyshev center `arxEstCenter Yp Ym Um Φ` is the unique minimizer of the weighted Frobenius
residual `‖(P Y_- + Q U_- - Y_+ - Φ_{12} Φ_{22}^{-1}) (-Φ_{22})^{1/2}‖_F`. -/
theorem prop_gls {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (P : Matrix (Fin p) (Fin s₁) ℝ) (Q : Matrix (Fin p) (Fin s₂) ℝ) :
    let phat := arxEstCenter Yp Ym Um Φ
    frobeniusSeminorm p K
        ((phat.1 * Ym + phat.2 * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) *
          CFC.sqrt (-Φ.toBlocks₂₂)) ≤
      frobeniusSeminorm p K
        ((P * Ym + Q * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) *
          CFC.sqrt (-Φ.toBlocks₂₂)) ∧
    (frobeniusSeminorm p K
        ((phat.1 * Ym + phat.2 * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) *
          CFC.sqrt (-Φ.toBlocks₂₂)) =
      frobeniusSeminorm p K
        ((P * Ym + Q * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) *
          CFC.sqrt (-Φ.toBlocks₂₂)) ↔
      (P, Q) = phat) := by
  intro phat
  let D₀ : Matrix (Fin (s₁ + s₂)) (Fin K) ℝ := arxDataMat Ym Um
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt (-Φ.toBlocks₂₂)
  let A : Matrix (Fin (s₁ + s₂)) (Fin K) ℝ := D₀ * R
  let B : Matrix (Fin p) (Fin K) ℝ := (Yp + Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) * R
  let Xhat : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ := arxParamMat phat.1 phat.2
  let X : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ := arxParamMat P Q
  have hR_pd : R.PosDef := hΦ.2.cfc_sqrt
  have hR_symm : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR_pd.isHermitian.eq]
  have hR_sq : R * R = -Φ.toBlocks₂₂ := CFC.sqrt_mul_sqrt_self _ hΦ.2.posSemidef.nonneg
  have hΦ22_det : IsUnit Φ.toBlocks₂₂.det :=
    (isUnit_iff_isUnit_det _).mp (by simpa using hΦ.2.isUnit.neg)
  have hAAT : A * Aᵀ = -(D₀ * Φ.toBlocks₂₂ * D₀ᵀ) := by
    calc A * Aᵀ = D₀ * (R * R) * D₀ᵀ := by
          simp only [A, transpose_mul, hR_symm, Matrix.mul_assoc]
      _ = D₀ * (-Φ.toBlocks₂₂) * D₀ᵀ := by rw [hR_sq]
      _ = -(D₀ * Φ.toBlocks₂₂ * D₀ᵀ) := by simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hBAT : B * Aᵀ = -((Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * D₀ᵀ) := by
    calc B * Aᵀ = (Yp + Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) * (R * R) * D₀ᵀ := by
          simp only [B, A, transpose_mul, hR_symm, Matrix.mul_assoc]
      _ = (Yp + Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) * (-Φ.toBlocks₂₂) * D₀ᵀ := by rw [hR_sq]
      _ = -((Yp * Φ.toBlocks₂₂ + Φ.toBlocks₁₂ * (Φ.toBlocks₂₂⁻¹ * Φ.toBlocks₂₂)) * D₀ᵀ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = -((Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * D₀ᵀ) := by
          rw [nonsing_inv_mul _ hΦ22_det, Matrix.mul_one, add_comm (Yp * Φ.toBlocks₂₂)]
  have hN : arxQmiMat Yp Ym Um Φ ∈ PiSetStrict p (s₁ + s₂) :=
    (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hAAT_pd : (A * Aᵀ).PosDef := by
    have heq : -(arxQmiMat Yp Ym Um Φ).toBlocks₂₂ = A * Aᵀ := by
      rw [neg_arxQmiMat_toBlocks₂₂, transpose_transpose, hAAT, Matrix.mul_neg, Matrix.neg_mul]
    rw [← heq]; exact hN.2
  have hAAT_det : IsUnit (A * Aᵀ).det := (isUnit_iff_isUnit_det _).mp hAAT_pd.isUnit
  have hinv_neg : (-(A * Aᵀ))⁻¹ = -(A * Aᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv (A := -(A * Aᵀ)) (B := -(A * Aᵀ)⁻¹) ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_nonsing_inv _ hAAT_det]
  have hXhat_eq : Xhat = B * Aᵀ * (A * Aᵀ)⁻¹ := by
    have hexp := arxEstCenter_paramMat_explicit Yp Ym Um hΦ.1.1
    change Xhat = _ at hexp
    have hBAT' : (Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * (arxDataMat Ym Um)ᵀ = -(B * Aᵀ) := by
      rw [hBAT, neg_neg]
    have hAAT' : arxDataMat Ym Um * Φ.toBlocks₂₂ * (arxDataMat Ym Um)ᵀ = -(A * Aᵀ) := by
      rw [hAAT, neg_neg]
    rw [hexp, hBAT', hAAT', hinv_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hnormal : (Xhat * A - B) * Aᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hXhat_eq, Matrix.mul_assoc,
      nonsing_inv_mul _ hAAT_det, Matrix.mul_one, sub_self]
  have hres (pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ) :
      (pq.1 * Ym + pq.2 * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) * R =
        arxParamMat pq.1 pq.2 * A - B := by
    have h1 : pq.1 * Ym + pq.2 * Um - Yp - Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹ =
        arxParamMat pq.1 pq.2 * D₀ - (Yp + Φ.toBlocks₁₂ * Φ.toBlocks₂₂⁻¹) := by
      rw [arxParamMat_mul_arxDataMat]; abel
    rw [h1, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hres phat, hres (P, Q)]
  change frobeniusSeminorm p K (Xhat * A - B) ≤ frobeniusSeminorm p K (X * A - B) ∧
    (frobeniusSeminorm p K (Xhat * A - B) = frobeniusSeminorm p K (X * A - B) ↔ (P, Q) = phat)
  let E : Matrix (Fin p) (Fin K) ℝ := (X - Xhat) * A
  let F : Matrix (Fin p) (Fin K) ℝ := Xhat * A - B
  have hdecomp : X * A - B = E + F := by
    dsimp only [E, F]; rw [Matrix.sub_mul]; abel
  have horth1 : E * Fᵀ = 0 := by
    calc E * Fᵀ = (X - Xhat) * (F * Aᵀ)ᵀ := by
          simp only [E, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hnormal, transpose_zero, Matrix.mul_zero]
  have horth2 : F * Eᵀ = 0 := by
    calc F * Eᵀ = (F * Aᵀ) * (X - Xhat)ᵀ := by
          simp only [E, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hnormal, Matrix.zero_mul]
  have hpyth : frobeniusSeminorm p K (X * A - B) ^ 2 =
      frobeniusSeminorm p K E ^ 2 + frobeniusSeminorm p K F ^ 2 := by
    rw [frobeniusSeminorm_sq_eq_trace, frobeniusSeminorm_sq_eq_trace, frobeniusSeminorm_sq_eq_trace,
      hdecomp, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth1, horth2,
      add_zero, zero_add, trace_add]
  have hle : frobeniusSeminorm p K F ≤ frobeniusSeminorm p K (X * A - B) := by
    refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp ?_
    linarith [sq_nonneg (frobeniusSeminorm p K E)]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hE0_sq : frobeniusSeminorm p K E ^ 2 = 0 := by
      have hsq : frobeniusSeminorm p K F ^ 2 = frobeniusSeminorm p K (X * A - B) ^ 2 :=
        congrArg (· ^ 2) heq
      linarith
    have hE0 : E = 0 :=
      frobeniusSeminorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hE0_sq)
    have hX_eq : X = Xhat := by
      have hsub0 : (X - Xhat) * (A * Aᵀ) = 0 := by
        rw [← Matrix.mul_assoc]; change E * Aᵀ = 0; rw [hE0, Matrix.zero_mul]
      have hmul := congrArg (· * (A * Aᵀ)⁻¹) hsub0
      rw [Matrix.zero_mul, Matrix.mul_assoc, mul_nonsing_inv _ hAAT_det, Matrix.mul_one,
        sub_eq_zero] at hmul
      exact hmul
    exact (arxParamPairEquiv p s₁ s₂).injective (congrArg Matrix.transpose hX_eq)
  · intro hpq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    rfl

/-- Ordinary least-squares special case (`\label{subsec:LS}`, line 944): when `Φ_{12} = 0` and
`Φ_{22} = -I`, `arxEstCenter Yp Ym Um Φ` uniquely minimizes `‖P Y_- + Q U_- - Y_+‖_F`. -/
theorem prop_ols {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (h12 : Φ.toBlocks₁₂ = 0) (h22 : Φ.toBlocks₂₂ = -1)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (P : Matrix (Fin p) (Fin s₁) ℝ) (Q : Matrix (Fin p) (Fin s₂) ℝ) :
    let phat := arxEstCenter Yp Ym Um Φ
    frobeniusSeminorm p K (phat.1 * Ym + phat.2 * Um - Yp) ≤
      frobeniusSeminorm p K (P * Ym + Q * Um - Yp) ∧
    (frobeniusSeminorm p K (phat.1 * Ym + phat.2 * Um - Yp) =
      frobeniusSeminorm p K (P * Ym + Q * Um - Yp) ↔ (P, Q) = phat) := by
  have hsqrt1 : CFC.sqrt (-Φ.toBlocks₂₂) = 1 := by
    rw [h22, neg_neg]
    exact CFC.sqrt_unique (Matrix.mul_one 1) PosSemidef.one.nonneg
  have hgls := prop_gls Yp Ym Um hΦ hne hrk P Q
  simpa only [h12, Matrix.zero_mul, sub_zero, hsqrt1, Matrix.mul_one] using hgls

end LeastSquares

/-! ### 4. Prior Knowledge -/

section PriorKnowledge

/-- Affine prior-knowledge parameter set (`\label{eq:pk1}`):
`Σ_pk = {(P, Q) : [P  Q] = H Ω_2 + Ω_1 for some H ∈ ℝ^{p × h}}`. -/
def priorKnowledgeSet {p s₁ s₂ h : ℕ}
    (Ω₂ : Matrix (Fin h) (Fin (s₁ + s₂)) ℝ)
    (Ω₁ : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ) :
    Set (Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ) :=
  {pq | ∃ H : Matrix (Fin p) (Fin h) ℝ, arxParamMat pq.1 pq.2 = H * Ω₂ + Ω₁}

/-- Prior-knowledge reduced QMI block matrix `N_pk ∈ ℝ^{(p + h) × (p + h)}` (eq. at line 970):
`N_pk = [I  Ω_1; 0  Ω_2] * N * [I  Ω_1; 0  Ω_2]ᵀ`. -/
def arxPriorQmiMat {p s h : ℕ}
    (Ω₁ : Matrix (Fin p) (Fin s) ℝ) (Ω₂ : Matrix (Fin h) (Fin s) ℝ)
    (N : Matrix (Fin p ⊕ Fin s) (Fin p ⊕ Fin s) ℝ) :
    Matrix (Fin p ⊕ Fin h) (Fin p ⊕ Fin h) ℝ :=
  fromBlocks 1 Ω₁ 0 Ω₂ * N * (fromBlocks 1 Ω₁ 0 Ω₂)ᵀ

/-- Prior-knowledge QMI equivalence (`\label{eq:HinZ}`): for `[P  Q] = H Ω_2 + Ω_1`,
`(P, Q) ∈ Σ ∩ Σ_pk` iff `Hᵀ ∈ 𝓩_h(N_pk)`. -/
theorem mem_dataConsistentSet_inter_priorKnowledgeSet_iff {p s₁ s₂ h K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    (Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ)
    (Ω₁ : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ)
    (Ω₂ : Matrix (Fin h) (Fin (s₁ + s₂)) ℝ)
    (pq : Matrix (Fin p) (Fin s₁) ℝ × Matrix (Fin p) (Fin s₂) ℝ)
    (H : Matrix (Fin p) (Fin h) ℝ) (hH : arxParamMat pq.1 pq.2 = H * Ω₂ + Ω₁) :
    pq ∈ dataConsistentSet Yp Ym Um Φ ∩ priorKnowledgeSet Ω₂ Ω₁ ↔
      Hᵀ ∈ qmiSet p h (arxPriorQmiMat Ω₁ Ω₂ (arxQmiMat Yp Ym Um Φ)) := by
  have hpk : pq ∈ priorKnowledgeSet Ω₂ Ω₁ := ⟨H, hH⟩
  rw [Set.mem_inter_iff, and_iff_left hpk, mem_dataConsistentSet_iff_mem_qmiSet,
    arxPriorQmiMat, qmiSet_congr_mul]
  have heq : Ω₁ᵀ + Ω₂ᵀ * Hᵀ = (arxParamMat pq.1 pq.2)ᵀ := by
    rw [hH, transpose_add, transpose_mul]; exact add_comm _ _
  rw [heq]

/-- For `N ∈ PiSet p s` and `(qmiSet p h (arxPriorQmiMat Ω₁ Ω₂ N)).Nonempty`,
`arxPriorQmiMat Ω₁ Ω₂ N ∈ PiSet p h`. -/
theorem arxPriorQmiMat_mem_piSet {p s h : ℕ}
    (Ω₁ : Matrix (Fin p) (Fin s) ℝ) (Ω₂ : Matrix (Fin h) (Fin s) ℝ)
    {N : Matrix (Fin p ⊕ Fin s) (Fin p ⊕ Fin s) ℝ} (hN : N ∈ PiSet p s)
    (hne : (qmiSet p h (arxPriorQmiMat Ω₁ Ω₂ N)).Nonempty) :
    arxPriorQmiMat Ω₁ Ω₂ N ∈ PiSet p h :=
  congr_mul_mem_piSet Ω₁ Ω₂ hN hne

/-- Under `Φ ∈ PiSetStrict p K` and
`(dataConsistentSet Yp Ym Um Φ ∩ priorKnowledgeSet Ω₂ Ω₁).Nonempty`,
`arxPriorQmiMat Ω₁ Ω₂ (arxQmiMat Yp Ym Um Φ) ∈ PiSetStrict p h` iff `[Y_-ᵀ  U_-ᵀ] Ω_2ᵀ` has full
column rank `h` (line 979). -/
theorem arxPriorQmiMat_mem_piSetStrict_iff {p s₁ s₂ h K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (Ω₁ : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ)
    (Ω₂ : Matrix (Fin h) (Fin (s₁ + s₂)) ℝ)
    (hne : (dataConsistentSet Yp Ym Um Φ ∩ priorKnowledgeSet Ω₂ Ω₁).Nonempty) :
    arxPriorQmiMat Ω₁ Ω₂ (arxQmiMat Yp Ym Um Φ) ∈ PiSetStrict p h ↔
      ((arxDataMat Ym Um)ᵀ * Ω₂ᵀ).rank = h := by
  obtain ⟨pq, hpq_mem, H, hH⟩ := hne
  let N := arxQmiMat Yp Ym Um Φ
  have hN : N ∈ PiSet p (s₁ + s₂) := arxQmiMat_mem_piSet Yp Ym Um hΦ.1 ⟨pq, hpq_mem⟩
  have hNpk_ne : (qmiSet p h (arxPriorQmiMat Ω₁ Ω₂ N)).Nonempty :=
    ⟨Hᵀ, (mem_dataConsistentSet_inter_priorKnowledgeSet_iff Yp Ym Um Φ Ω₁ Ω₂ pq H hH).mp
      ⟨hpq_mem, H, hH⟩⟩
  have h22_eq : -(arxPriorQmiMat Ω₁ Ω₂ N).toBlocks₂₂ =
      ((arxDataMat Ym Um)ᵀ * Ω₂ᵀ)ᵀ * (-Φ.toBlocks₂₂) * ((arxDataMat Ym Um)ᵀ * Ω₂ᵀ) := by
    dsimp only [N]
    rw [arxPriorQmiMat, congr_mul_blocks, toBlocks_fromBlocks₂₂, ← Matrix.neg_mul,
      ← Matrix.mul_neg, neg_arxQmiMat_toBlocks₂₂, transpose_mul, transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, transpose_transpose, Matrix.mul_assoc]
  refine ⟨fun hpk ↦ ?_, fun hrk ↦ ⟨arxPriorQmiMat_mem_piSet Ω₁ Ω₂ hN hNpk_ne, ?_⟩⟩
  · have h22 := hpk.2
    rw [h22_eq] at h22
    exact (posDef_transpose_mul_mul_iff_rank_eq hΦ.2 ((arxDataMat Ym Um)ᵀ * Ω₂ᵀ)).mp h22
  · rw [h22_eq]
    exact (posDef_transpose_mul_mul_iff_rank_eq hΦ.2 ((arxDataMat Ym Um)ᵀ * Ω₂ᵀ)).mpr hrk

end PriorKnowledge

end Papers.arxiv_2403_05315

end
