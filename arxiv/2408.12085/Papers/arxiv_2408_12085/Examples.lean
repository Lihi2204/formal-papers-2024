module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12085.SyntheticExample

/-!
# Numerical Examples: Higher-Order Ecological Networks (Section V.B)
Section V.B of *Controllability and Observability of Temporal Hypergraphs* by Anqi Dong, Xin Mao,
and Can Chen (`arXiv:2408.12085v1`) in Lean with standard axioms. Re-exports Section V.A from
`Papers.arxiv_2408_12085.SyntheticExample`.
## Main declarations
- **Section V.B(a) — Higher-order ecological network 1**: `ecoNet1Edges2`, `ecoNet1Edges3`,
  `ecoNet1A₂`, `ecoNet1A₃`, `ecoNet1A`, `isSymmetricTemporalFamily_ecoNet1A`, `ecoNet1B_paper`,
  `ecoNet1B_lie`, `ecoSampleX`, `rank_paperControllabilityMatrix_ecoNet1B_paper`,
  `ecoNet1Invariant`, `ecoNet1Covector`, `hasDerivAt_ecoNet1Invariant_zero`,
  `ecoNet1Invariant_conserved`, `not_isLocallyWeaklyControllableAt_ecoNet1B_paper`,
  `not_isWeaklyControllable_ecoNet1B_paper`,
  `ecoNet1Covector_vecMul_lieControllabilityMatrix_eq_zero`,
  `rank_lieControllabilityMatrix_ecoNet1B_paper`, `rank_lieControllabilityMatrix_ecoNet1B_lie`,
  `rank_paperControllabilityMatrix_ecoNet1B_lie`, `not_isFullRankDriverSet_ecoNet1_paper`,
  `isFullRankDriverSet_ecoNet1_lie`, `minDriverNodeCount_ecoNet1_le_three`.
- **Section V.B(b) — Higher-order ecological network 2**: `ecoNet2Edges2`, `ecoNet2Edges3`,
  `ecoNet2A₂`, `ecoNet2A₃`, `ecoNet2A`, `isSymmetricTemporalFamily_ecoNet2A`, `ecoNet2B_s1s2`,
  `ecoNet2B_s6s7`, `ecoNet2B_s3s7`, `rank_lieControllabilityMatrix_ecoNet2B_s1s2`,
  `rank_paperControllabilityMatrix_ecoNet2B_s1s2`, `rank_lieControllabilityMatrix_ecoNet2B_s6s7`,
  `rank_paperControllabilityMatrix_ecoNet2B_s6s7`, `rank_paperControllabilityMatrix_ecoNet2B_s3s7`,
  `ecoNet2Invariant`, `ecoNet2Covector`, `hasDerivAt_ecoNet2Invariant_zero`,
  `ecoNet2Invariant_conserved`, `not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`,
  `not_isWeaklyControllable_ecoNet2B_s3s7`,
  `ecoNet2Covector_vecMul_lieControllabilityMatrix_eq_zero`,
  `rank_lieControllabilityMatrix_ecoNet2B_s3s7`, `not_isFullRankDriverSet_ecoNet2_s3s7`,
  `isFullRankDriverSet_ecoNet2_s1s2`, `isFullRankDriverSet_ecoNet2_s6s7`,
  `minDriverNodeCount_ecoNet2_le_two`.
## Source correspondence
- **Section V.B (`manuscript.tex`, lines 485–490, Fig. 3 `\label{fig:example2}`)**: `ecoNet1A`,
  `ecoNet1B_paper`, `ecoNet1B_lie`, `ecoNet2A`, `ecoNet2B_s1s2`, `ecoNet2B_s6s7`, `ecoNet2B_s3s7`,
  `rank_paperControllabilityMatrix_ecoNet1B_paper`, `rank_lieControllabilityMatrix_ecoNet1B_lie`,
  `rank_lieControllabilityMatrix_ecoNet2B_s1s2`, `rank_lieControllabilityMatrix_ecoNet2B_s6s7`,
  `rank_paperControllabilityMatrix_ecoNet2B_s3s7`, `not_isFullRankDriverSet_ecoNet1_paper`,
  `isFullRankDriverSet_ecoNet1_lie`, `minDriverNodeCount_ecoNet1_le_three`,
  `not_isFullRankDriverSet_ecoNet2_s3s7`, `isFullRankDriverSet_ecoNet2_s1s2`,
  `isFullRankDriverSet_ecoNet2_s6s7`, `minDriverNodeCount_ecoNet2_le_two`.
## Formalization notes
1. **Section V.B(a) (`manuscript.tex`, line 489, Fig. 3(a)) — driver set
   $\mathcal{D}_1 = \{s_1, s_2, s_3\}$**: achieves rank $7$ under `paperControllabilityMatrix`
   (`rank_paperControllabilityMatrix_ecoNet1B_paper`), but conserves $x_4^2 - x_7^2$
   (`ecoNet1Invariant_conserved`), is not locally weakly controllable
   (`not_isLocallyWeaklyControllableAt_ecoNet1B_paper`), and has Lie-bracket rank $6 < 7$
   (`rank_lieControllabilityMatrix_ecoNet1B_paper`, `not_isFullRankDriverSet_ecoNet1_paper`),
   whereas $\mathcal{D}_1' = \{s_1, s_2, s_4\}$ (`ecoNet1B_lie`) achieves full rank $7$
   (`rank_lieControllabilityMatrix_ecoNet1B_lie`, `isFullRankDriverSet_ecoNet1_lie`).
2. **Section V.B(b) (`manuscript.tex`, lines 489–490, Fig. 3(b)) — driver set
   $\mathcal{D}_2 = \{s_3, s_7\}$ vs. $\{s_1, s_2\}$ and $\{s_6, s_7\}$**: both $\{s_1, s_2\}$ and
   $\{s_6, s_7\}$ achieve full Lie-bracket rank $7$ (`rank_lieControllabilityMatrix_ecoNet2B_s1s2`,
   `rank_lieControllabilityMatrix_ecoNet2B_s6s7`, `isFullRankDriverSet_ecoNet2_s1s2`,
   `isFullRankDriverSet_ecoNet2_s6s7`), whereas $\mathcal{D}_2 = \{s_3, s_7\}$ has rank
   $7$ under `paperControllabilityMatrix` (`rank_paperControllabilityMatrix_ecoNet2B_s3s7`),
   conserves $x_1^2 - x_5^2 + x_6^2$ (`ecoNet2Invariant_conserved`), fails local weak
   controllability (`not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`), and has Lie-bracket rank
   $6 < 7$ (`rank_lieControllabilityMatrix_ecoNet2B_s3s7`, `not_isFullRankDriverSet_ecoNet2_s3s7`).
-/

@[expose] public section

open scoped ContDiff Finset Matrix Topology

namespace Papers.arxiv_2408_12085

/-! ### Section 1: Section V.B(a) — Higher-Order Ecological Network 1 -/

attribute [local simp] Matrix.vecHead Matrix.vecTail

private lemma baseDrift_def {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (x : Fin n → ℝ) : baseDrift A₂ A₃ x = A₂.toMatrix *ᵥ x + A₃.vecContract x := rfl
private lemma baseJac_def {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (x : Fin n → ℝ) : baseJac A₂ A₃ x = A₂.toMatrix + (2 : ℝ) • A₃.matContract x := rfl
private lemma constCtrlG1_def {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) :
    constCtrlG1 A₂ A₃ B₀ q x = (baseJac A₂ A₃ x) *ᵥ fun i ↦ B₀ i q := rfl
private lemma constCtrlDG1_def {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin m) (v : Fin n → ℝ) :
    constCtrlDG1 A₃ B₀ q v = (2 : ℝ) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ v) := rfl
private lemma constCtrlG2Paper_def {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) :
    constCtrlG2Paper A₂ A₃ B₀ q x = (baseJac A₂ A₃ x) *ᵥ constCtrlG1 A₂ A₃ B₀ q x := rfl
private lemma constCtrlDG2Paper_def {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x v : Fin n → ℝ) :
    constCtrlDG2Paper A₂ A₃ B₀ q x v = (baseJac A₂ A₃ x) *ᵥ constCtrlDG1 A₃ B₀ q v +
      (2 : ℝ) • ((A₃.matContract (constCtrlG1 A₂ A₃ B₀ q x)) *ᵥ v) := rfl
private lemma constCtrlG2Lie_def {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) :
    constCtrlG2Lie A₂ A₃ B₀ q x =
      constCtrlG2Paper A₂ A₃ B₀ q x - constCtrlDG1 A₃ B₀ q (baseDrift A₂ A₃ x) := rfl
private lemma constCtrlDG2Lie_def {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x v : Fin n → ℝ) :
    constCtrlDG2Lie A₂ A₃ B₀ q x v =
      constCtrlDG2Paper A₂ A₃ B₀ q x v - constCtrlDG1 A₃ B₀ q ((baseJac A₂ A₃ x) *ᵥ v) := rfl

/-- Pairwise interactions $\{s_2, s_5\}$ (`{1, 4}`) and $\{s_3, s_6\}$ (`{2, 5}`) of Ecological
Network 1. -/
def ecoNet1Edges2 : Finset (Finset (Fin 7)) := {{1, 4}, {2, 5}}
/-- Third-order interactions $\{s_1, s_3, s_5\}$ (`{0, 2, 4}`) and $\{s_2, s_4, s_7\}$
(`{1, 3, 6}`) of Ecological Network 1. -/
def ecoNet1Edges3 : Finset (Finset (Fin 7)) := {{0, 2, 4}, {1, 3, 6}}
/-- Unit-weight order-2 adjacency tensor of Ecological Network 1. -/
def ecoNet1A₂ : CubicTensor 2 7 ℝ := edgeWeightedTensor ecoNet1Edges2 1
/-- Unit-weight order-3 adjacency tensor of Ecological Network 1. -/
def ecoNet1A₃ : CubicTensor 3 7 ℝ := edgeWeightedTensor ecoNet1Edges3 1
/-- Time-linear multi-order tensor family `ecoNet1A = timeLinearFamily ecoNet1A₂ ecoNet1A₃` of
Ecological Network 1. -/
def ecoNet1A : (j : ℕ) → ℝ → CubicTensor j 7 ℝ := timeLinearFamily ecoNet1A₂ ecoNet1A₃
/-- `ecoNet1A₂` is symmetric under mode permutations. -/
theorem isSymmetric_ecoNet1A₂ : ecoNet1A₂.IsSymmetric :=
  isSymmetric_edgeWeightedTensor ecoNet1Edges2 1
/-- `ecoNet1A₃` is symmetric under mode permutations. -/
theorem isSymmetric_ecoNet1A₃ : ecoNet1A₃.IsSymmetric :=
  isSymmetric_edgeWeightedTensor ecoNet1Edges3 1
/-- `ecoNet1A` is a symmetric temporal tensor family up to order `3`. -/
theorem isSymmetricTemporalFamily_ecoNet1A : IsSymmetricTemporalFamily ecoNet1A 3 :=
  isSymmetricTemporalFamily_timeLinearFamily isSymmetric_ecoNet1A₂ isSymmetric_ecoNet1A₃

private lemma ecoNet1A₂_apply_eq (i j : Fin 7) : ecoNet1A₂ ![i, j] =
      if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
private lemma ecoNet1A₃_apply_eq (i j k : Fin 7) : ecoNet1A₃ ![i, j, k] =
      if (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
         ((i ∈ ({0, 2, 4} : Finset (Fin 7)) ∧ j ∈ ({0, 2, 4} : Finset (Fin 7)) ∧
           k ∈ ({0, 2, 4} : Finset (Fin 7))) ∨
          (i ∈ ({1, 3, 6} : Finset (Fin 7)) ∧ j ∈ ({1, 3, 6} : Finset (Fin 7)) ∧
           k ∈ ({1, 3, 6} : Finset (Fin 7)))) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Explicit $7 \times 7$ pairwise adjacency matrix `ecoNet1A₂.toMatrix`. -/
@[simp] theorem ecoNet1A₂_toMatrix : ecoNet1A₂.toMatrix =
      Matrix.of ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
                  ![0, 0, 0, 0, 0, 0, 0]] := by
  ext i j; rw [CubicTensor.toMatrix_apply, ecoNet1A₂_apply_eq]; fin_cases i <;> fin_cases j <;> rfl
/-- Explicit $7 \times 7$ contracted matrix `ecoNet1A₃.matContract x`. -/
@[simp] theorem ecoNet1A₃_matContract (x : Fin 7 → ℝ) :
    ecoNet1A₃.matContract x = Matrix.of ![![0, 0, x 4, 0, x 2, 0, 0], ![0, 0, 0, x 6, 0, 0, x 3],
                  ![x 4, 0, 0, 0, x 0, 0, 0], ![0, x 6, 0, 0, 0, 0, x 1],
                  ![x 2, 0, x 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0],
                  ![0, x 3, 0, x 1, 0, 0, 0]] := by
  ext i j; rw [matContract_three_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_seven, ecoNet1A₃_apply_eq]
/-- Explicit third-order vector contraction `ecoNet1A₃.vecContract x`. -/
@[simp] theorem ecoNet1A₃_vecContract (x : Fin 7 → ℝ) :
    ecoNet1A₃.vecContract x = ![2 * x 2 * x 4, 2 * x 3 * x 6, 2 * x 0 * x 4, 2 * x 1 * x 6,
        2 * x 0 * x 2, 0, 2 * x 1 * x 3] := by
  rw [← CubicTensor.mulVec_matContract (by decide : 2 ≤ 3), ecoNet1A₃_matContract]
  funext i; fin_cases i <;> simp <;> ring
/-- Explicit base drift `baseDrift ecoNet1A₂ ecoNet1A₃ x`. -/
theorem baseDrift_ecoNet1 (x : Fin 7 → ℝ) : baseDrift ecoNet1A₂ ecoNet1A₃ x =
      ![2 * x 2 * x 4, x 4 + 2 * x 3 * x 6, x 5 + 2 * x 0 * x 4,
        2 * x 1 * x 6, x 1 + 2 * x 0 * x 2, x 2, 2 * x 1 * x 3] := by
  funext i; rw [baseDrift_def, Pi.add_apply, ecoNet1A₂_toMatrix, ecoNet1A₃_vecContract]
  fin_cases i <;> simp

/-- The paper's 3-node driver matrix for $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ (`![0, 1, 2]`). -/
def ecoNet1B_paper : Matrix (Fin 7) (Fin 3) ℝ := driverBasisMatrix ![0, 1, 2]
/-- The repaired 3-node driver matrix for $\mathcal{D}_1' = \{s_1, s_2, s_4\}$ (`![0, 1, 3]`). -/
def ecoNet1B_lie : Matrix (Fin 7) (Fin 3) ℝ := driverBasisMatrix ![0, 1, 3]
/-- Benchmark positive state $\mathbf{x} = [2, 1, 1, 1, 1, 1, 2]^\top \in \mathbb{R}^7$ for
Section V.B. -/
def ecoSampleX : Fin 7 → ℝ := ![2, 1, 1, 1, 1, 1, 2]

@[simp] private lemma baseJac_ecoNet1_sample : baseJac ecoNet1A₂ ecoNet1A₃ ecoSampleX =
      Matrix.of ![![0, 0, 2, 0, 2, 0, 0], ![0, 0, 0, 4, 1, 0, 2], ![2, 0, 0, 0, 4, 1, 0],
                  ![0, 4, 0, 0, 0, 0, 2], ![2, 1, 4, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
                  ![0, 2, 0, 2, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [baseJac_def, ecoSampleX] <;> norm_num
@[simp] private lemma baseDrift_ecoNet1_sample :
    baseDrift ecoNet1A₂ ecoNet1A₃ ecoSampleX = ![2, 5, 5, 4, 5, 1, 2] := by
  rw [baseDrift_ecoNet1]; funext i; fin_cases i <;> simp [ecoSampleX] <;> norm_num
@[simp] private lemma constCtrlG1_ecoNet1B_paper_q0 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper 0 ecoSampleX = ![0, 0, 2, 0, 2, 0, 0] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_paper]
@[simp] private lemma constCtrlG1_ecoNet1B_paper_q1 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper 1 ecoSampleX = ![0, 0, 0, 4, 1, 0, 2] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_paper]
@[simp] private lemma constCtrlG1_ecoNet1B_paper_q2 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper 2 ecoSampleX = ![2, 0, 0, 0, 4, 1, 0] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_paper]
@[simp] private lemma constCtrlG2Paper_ecoNet1B_paper_q1 :
    constCtrlG2Paper ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper 1 ecoSampleX = ![2, 21, 4, 4, 0, 0, 8] := by
  rw [constCtrlG2Paper_def]; funext i; fin_cases i <;> simp <;> norm_num
private def ecoNet1PaperColsIdx : Fin 7 → Σ i : Fin 7, CtrlColIdx 3 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨1, Sum.inl 2⟩,
    ⟨2, Sum.inl (Sum.inl 1)⟩]
private def ecoNet1PaperMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![1, 0, 0, 0, 0, 4, 8], ![0, 1, 0, 0, 0, 0, 84], ![0, 0, 1, 4, 0, 0, 16],
              ![0, 0, 0, 0, 8, 0, 12], ![0, 0, 0, 4, 2, 8, -1], ![0, 0, 0, 0, 0, 2, 0],
              ![0, 0, 0, 0, 4, 0, 30]]
private def ecoNet1PaperAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![96, 0, 0, 16, 0, -192, -32], ![0, 96, 0, 168, 0, 0, -336],
              ![0, 0, 96, 64, -96, 384, -80], ![0, 0, 0, -8, 24, -96, 4],
              ![0, 0, 0, 15, 0, 0, -6], ![0, 0, 0, 0, 0, 48, 0], ![0, 0, 0, -2, 0, 0, 4]]
private lemma ecoNet1B_paper_cols (j : Fin 7) : (fun i : Fin 7 ↦
      paperControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 ecoSampleX 2 i
        (ecoNet1PaperColsIdx j)) = fun i : Fin 7 ↦ (ecoNet1PaperMatZ i j : ℝ) := by
  rw [paperControllabilityMatrix_col_eq, ecoNet1A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet1PaperColsIdx, ecoNet1B_paper, ecoNet1PaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1PaperColsIdx, ecoNet1B_paper, ecoNet1PaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1PaperColsIdx, ecoNet1B_paper, ecoNet1PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet1PaperMatZ] <;> norm_num

/-- **Full rank $7$ under the paper's stated recursion for $\mathcal{D}_1 = \{s_1, s_2, s_3\}$**
on Ecological Network 1 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_paperControllabilityMatrix_ecoNet1B_paper :
    (paperControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet1PaperColsIdx ecoNet1PaperMatZ ecoNet1PaperAdjZ
    (by decide : (96 : ℤ) ≠ 0) ecoNet1B_paper_cols (by decide)
/-- Quadratic state invariant $I_1(\mathbf{x}) = x_4^2 - x_7^2$ (`(x 3)^2 - (x 6)^2`) of Ecological
Network 1 when neither $s_4$ (`3`) nor $s_7$ (`6`) is actuated. -/
def ecoNet1Invariant (x : Fin 7 → ℝ) : ℝ := (x 3) ^ 2 - (x 6) ^ 2
/-- Covector $[0, 0, 0, x_4, 0, 0, -x_7]^\top$ (`![0, 0, 0, x 3, 0, 0, - x 6]`) annihilating the
Lie-bracket controllability matrix of Ecological Network 1 when neither $s_4$ nor $s_7$ is
actuated. -/
def ecoNet1Covector (x : Fin 7 → ℝ) : Fin 7 → ℝ := ![0, 0, 0, x 3, 0, 0, - x 6]

private def ecoNet1Weights : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, -1]
private lemma quadCovector_ecoNet1Weights (x : Fin 7 → ℝ) :
    quadCovector ecoNet1Weights x = ecoNet1Covector x := by
  funext i; fin_cases i <;> simp [quadCovector_apply, ecoNet1Weights, ecoNet1Covector]
private lemma quadInvariant_ecoNet1Weights (x : Fin 7 → ℝ) :
    quadInvariant ecoNet1Weights x = ecoNet1Invariant x := by
  simp [quadInvariant_apply, Fin.sum_univ_seven, ecoNet1Weights, ecoNet1Invariant]; ring
private lemma ecoNet1Covector_orth_baseDrift (x : Fin 7 → ℝ) :
    quadCovector ecoNet1Weights x ⬝ᵥ baseDrift ecoNet1A₂ ecoNet1A₃ x = 0 := by
  rw [quadCovector_ecoNet1Weights, baseDrift_ecoNet1]
  simp [ecoNet1Covector, dotProduct, Fin.sum_univ_seven]; ring
private lemma ecoNet1Covector_orth_B_paper (q : Fin 3) :
    quadCovector ecoNet1Weights (fun r ↦ ecoNet1B_paper r q) = 0 := by
  funext r; fin_cases q <;> fin_cases r <;>
    simp [quadCovector_apply, ecoNet1Weights, ecoNet1B_paper]

/-- Along any controlled trajectory of `(ecoNet1A, fun _ ↦ ecoNet1B_paper, 3)`, the quadratic
invariant `ecoNet1Invariant (x t) = (x t 3)^2 - (x t 6)^2` has time derivative $0$. -/
theorem hasDerivAt_ecoNet1Invariant_zero {x : ℝ → (Fin 7 → ℝ)} {u : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ ecoNet1Invariant (x s)) 0 t := by
  simp_rw [← quadInvariant_ecoNet1Weights]
  exact hasDerivAt_quadInvariant_zero_of_orth ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper
    ecoNet1Covector_orth_baseDrift ecoNet1Covector_orth_B_paper hx
/-- **Conservation of $x_4^2 - x_7^2$ on Ecological Network 1** for
$\mathcal{D}_1 = \{s_1, s_2, s_3\}$. -/
theorem ecoNet1Invariant_conserved {u : ℝ → (Fin 3 → ℝ)} {x : ℝ → (Fin 7 → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 u x t₀ t₁) :
    ecoNet1Invariant (x t₁) = ecoNet1Invariant (x t₀) := by
  rw [← quadInvariant_ecoNet1Weights, ← quadInvariant_ecoNet1Weights]
  exact quadInvariant_conserved_of_orth ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper
    ecoNet1Covector_orth_baseDrift ecoNet1Covector_orth_B_paper hx
/-- Ecological Network 1 with driver set $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ (`ecoNet1B_paper`) is
not locally weakly controllable at any state `x₀` and time `t₀`. -/
theorem not_isLocallyWeaklyControllableAt_ecoNet1B_paper (x₀ : Fin 7 → ℝ) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 x₀ t₀ :=
  not_isLocallyWeaklyControllableAt_of_quadInvariant_orth ecoNet1A₂ ecoNet1A₃ ecoNet1B_paper
    ecoNet1Covector_orth_baseDrift ecoNet1Covector_orth_B_paper 3 (by norm_num [ecoNet1Weights])
    x₀ t₀
/-- Ecological Network 1 with driver set $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ (`ecoNet1B_paper`) is
not weakly controllable. -/
theorem not_isWeaklyControllable_ecoNet1B_paper :
    ¬ IsWeaklyControllable ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 :=
  fun h ↦ not_isLocallyWeaklyControllableAt_ecoNet1B_paper ecoSampleX 2 (h ecoSampleX 2 zero_lt_two)
/-- For every state `x` and time `t`, `ecoNet1Covector x` annihilates
`lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 x t` on the left. -/
theorem ecoNet1Covector_vecMul_lieControllabilityMatrix_eq_zero (x : Fin 7 → ℝ) (t : ℝ) :
    ecoNet1Covector x ᵥ* lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 x t = 0 := by
  rw [← quadCovector_ecoNet1Weights]
  exact quadCovector_vecMul_lieControllabilityMatrix_eq_zero isSymmetric_ecoNet1A₂
    isSymmetric_ecoNet1A₃ ecoNet1B_paper ecoNet1Covector_orth_baseDrift
    ecoNet1Covector_orth_B_paper x t

private def ecoNet1Lie6ColsIdx : Fin 6 → Σ i : Fin 7, CtrlColIdx 3 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨1, Sum.inl 2⟩]
private def ecoNet1Lie6RowsIdx : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 5]
private def ecoNet1Lie6MatZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![1, 0, 0, 0, 0, 4], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 4, 0, 0],
              ![0, 0, 0, 0, 8, 0], ![0, 0, 0, 4, 2, 8], ![0, 0, 0, 0, 0, 2]]
private def ecoNet1Lie6AdjZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![16, 0, 0, 0, 0, -32], ![0, 16, 0, 0, 0, 0], ![0, 0, 16, 4, -16, 64],
              ![0, 0, 0, -1, 4, -16], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 8]]
private lemma ecoNet1B_paper_lie6Cols (j : Fin 6) : (fun i : Fin 6 ↦
      lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 ecoSampleX 2
        (ecoNet1Lie6RowsIdx i) (ecoNet1Lie6ColsIdx j)) =
    fun i : Fin 6 ↦ (ecoNet1Lie6MatZ i j : ℝ) := by
  rw [lieControllabilityMatrix_subcol_eq, ecoNet1A]; fin_cases j
  · funext i; fin_cases i <;>
      simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6ColsIdx, ecoNet1B_paper, ecoNet1Lie6MatZ]
  · funext i; fin_cases i <;>
      simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6ColsIdx, ecoNet1B_paper, ecoNet1Lie6MatZ]
  · funext i; fin_cases i <;>
      simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6ColsIdx, ecoNet1B_paper, ecoNet1Lie6MatZ]
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6MatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6MatZ]; norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1Lie6RowsIdx, ecoNet1Lie6MatZ] <;> norm_num

/-- **Exact Lie-bracket rank $6 < 7$ for $\mathcal{D}_1 = \{s_1, s_2, s_3\}$** on Ecological
Network 1 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_lieControllabilityMatrix_ecoNet1B_paper :
    (lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 ecoSampleX 2).rank = 6 := by
  have hne : ecoNet1Covector ecoSampleX ≠ 0 := by
    intro h; have h3 := congrFun h 3; simp [ecoNet1Covector, ecoSampleX] at h3
  refine le_antisymm
    (rank_le_sub_one_of_vecMul_eq_zero _ hne
      (ecoNet1Covector_vecMul_lieControllabilityMatrix_eq_zero ecoSampleX 2)) ?_
  exact le_rank_of_int_submatrix_mul _ ecoNet1Lie6RowsIdx ecoNet1Lie6ColsIdx
    ecoNet1Lie6MatZ ecoNet1Lie6AdjZ (by decide : (16 : ℤ) ≠ 0) ecoNet1B_paper_lie6Cols (by decide)

private def ecoNet1LieColsIdx : Fin 7 → Σ i : Fin 7, CtrlColIdx 3 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨1, Sum.inl 2⟩,
    ⟨2, Sum.inl (Sum.inl 0)⟩]
private def ecoNet1RepairedLieMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 32], ![0, 1, 0, 0, 0, 8, 8], ![0, 0, 0, 4, 0, 0, -10],
              ![0, 0, 1, 0, 8, 0, 0], ![0, 0, 0, 4, 2, 0, -10], ![0, 0, 0, 0, 0, 0, 8],
              ![0, 0, 0, 0, 4, 4, 0]]
private def ecoNet1RepairedLieAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![16, 0, 0, 0, 0, -64, 0], ![0, 16, -64, 0, 64, -16, -32],
              ![0, 0, 64, 16, -64, 0, 0], ![0, 0, 4, 0, 0, 5, 0],
              ![0, 0, -8, 0, 8, 0, 0], ![0, 0, 8, 0, -8, 0, 4], ![0, 0, 0, 0, 0, 2, 0]]
private def ecoNet1RepairedPaperMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 32], ![0, 1, 0, 0, 0, 8, 8], ![0, 0, 0, 4, 0, 0, 30],
              ![0, 0, 1, 0, 8, 0, 0], ![0, 0, 0, 4, 2, 0, 30], ![0, 0, 0, 0, 0, 0, 8],
              ![0, 0, 0, 0, 4, 4, 0]]
private def ecoNet1RepairedPaperAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![16, 0, 0, 0, 0, -64, 0], ![0, 16, -64, 0, 64, -16, -32],
              ![0, 0, 64, 16, -64, 0, 0], ![0, 0, 4, 0, 0, -15, 0],
              ![0, 0, -8, 0, 8, 0, 0], ![0, 0, 8, 0, -8, 0, 4], ![0, 0, 0, 0, 0, 2, 0]]
@[simp] private lemma constCtrlG1_ecoNet1B_lie_q0 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_lie 0 ecoSampleX = ![0, 0, 2, 0, 2, 0, 0] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_lie]
@[simp] private lemma constCtrlG1_ecoNet1B_lie_q1 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_lie 1 ecoSampleX = ![0, 0, 0, 4, 1, 0, 2] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_lie]
@[simp] private lemma constCtrlG1_ecoNet1B_lie_q2 :
    constCtrlG1 ecoNet1A₂ ecoNet1A₃ ecoNet1B_lie 2 ecoSampleX = ![0, 4, 0, 0, 0, 0, 2] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet1B_lie]
@[simp] private lemma constCtrlG2Paper_ecoNet1B_lie_q0 :
    constCtrlG2Paper ecoNet1A₂ ecoNet1A₃ ecoNet1B_lie 0 ecoSampleX = ![8, 2, 8, 0, 8, 2, 0] := by
  rw [constCtrlG2Paper_def]; funext i; fin_cases i <;> simp <;> norm_num
@[simp] private lemma constCtrlG2Lie_ecoNet1B_lie_q0 :
    constCtrlG2Lie ecoNet1A₂ ecoNet1A₃ ecoNet1B_lie 0 ecoSampleX = ![8, 2, -2, 0, -2, 2, 0] := by
  rw [constCtrlG2Lie_def, constCtrlG2Paper_ecoNet1B_lie_q0, constCtrlDG1_def,
    baseDrift_ecoNet1_sample]
  funext i; fin_cases i <;> simp [ecoNet1B_lie] <;> norm_num
private lemma ecoNet1B_lie_lieCols (j : Fin 7) : (fun i : Fin 7 ↦
      lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_lie) 3 ecoSampleX 2 i
        (ecoNet1LieColsIdx j)) = fun i : Fin 7 ↦ (ecoNet1RepairedLieMatZ i j : ℝ) := by
  rw [lieControllabilityMatrix_col_eq, ecoNet1A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedLieMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedLieMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedLieMatZ]
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedLieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedLieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedLieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step2_inl_inl ecoNet1A₂ isSymmetric_ecoNet1A₃]
    funext i; fin_cases i <;> simp [ecoNet1RepairedLieMatZ] <;> norm_num
private lemma ecoNet1B_lie_paperCols (j : Fin 7) : (fun i : Fin 7 ↦
      paperControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_lie) 3 ecoSampleX 2 i
        (ecoNet1LieColsIdx j)) = fun i : Fin 7 ↦ (ecoNet1RepairedPaperMatZ i j : ℝ) := by
  rw [paperControllabilityMatrix_col_eq, ecoNet1A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedPaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedPaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet1LieColsIdx, ecoNet1B_lie, ecoNet1RepairedPaperMatZ]
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedPaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedPaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedPaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet1RepairedPaperMatZ] <;> norm_num

/-- **Full Lie-bracket rank $7$ for the repaired 3-node driver set
$\mathcal{D}_1' = \{s_1, s_2, s_4\}$** (`ecoNet1B_lie`) on Ecological Network 1 at
$(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_lieControllabilityMatrix_ecoNet1B_lie :
    (lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_lie) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet1LieColsIdx ecoNet1RepairedLieMatZ ecoNet1RepairedLieAdjZ
    (by decide : (16 : ℤ) ≠ 0) ecoNet1B_lie_lieCols (by decide)
/-- **Full rank $7$ under the paper's recursion for the repaired 3-node driver set
$\mathcal{D}_1' = \{s_1, s_2, s_4\}$** (`ecoNet1B_lie`) on Ecological Network 1 at
$(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_paperControllabilityMatrix_ecoNet1B_lie :
    (paperControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_lie) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet1LieColsIdx ecoNet1RepairedPaperMatZ
    ecoNet1RepairedPaperAdjZ (by decide : (16 : ℤ) ≠ 0) ecoNet1B_lie_paperCols (by decide)

private lemma ecoNet1_paper_image :
    (Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 7)) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide
private lemma ecoNet1_lie_image :
    (Finset.univ.image (![0, 1, 3] : Fin 3 → Fin 7)) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide

/-- The paper's 3-node driver set $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ (`{0, 1, 2}`) is not a
full-rank driver set (`IsFullRankDriverSet`) on Ecological Network 1 at `(ecoSampleX, 2)`. -/
theorem not_isFullRankDriverSet_ecoNet1_paper :
    ¬ IsFullRankDriverSet ecoNet1A 3 {0, 1, 2} ecoSampleX 2 := by
  rw [← ecoNet1_paper_image, isFullRankDriverSet_image_iff_rank_driverBasisMatrix]
  change (lieControllabilityMatrix ecoNet1A (fun _ ↦ ecoNet1B_paper) 3 ecoSampleX 2).rank ≠ 7
  rw [rank_lieControllabilityMatrix_ecoNet1B_paper]
  decide

/-- The repaired 3-node driver set $\mathcal{D}_1' = \{s_1, s_2, s_4\}$ (`{0, 1, 3}`) is a
full-rank driver set (`IsFullRankDriverSet`) on Ecological Network 1 at `(ecoSampleX, 2)`. -/
theorem isFullRankDriverSet_ecoNet1_lie :
    IsFullRankDriverSet ecoNet1A 3 {0, 1, 3} ecoSampleX 2 := by
  rw [← ecoNet1_lie_image, isFullRankDriverSet_image_iff_rank_driverBasisMatrix]
  exact rank_lieControllabilityMatrix_ecoNet1B_lie

/-- The minimum number of driver nodes (`minDriverNodeCount`) on Ecological Network 1 at
`(ecoSampleX, 2)` is at most $3$. -/
theorem minDriverNodeCount_ecoNet1_le_three :
    minDriverNodeCount ecoNet1A 3 ecoSampleX 2 ≤ 3 := by
  have hcard : ({0, 1, 3} : Finset (Fin 7)).card ≤ 3 := by decide
  exact (minDriverNodeCount_le_of_isFullRankDriverSet isFullRankDriverSet_ecoNet1_lie).trans hcard

/-! ### Section 2: Section V.B(b) — Higher-Order Ecological Network 2 -/

/-- Pairwise interactions $\{s_3, s_7\}$ (`{2, 6}`), $\{s_4, s_7\}$ (`{3, 6}`), and $\{s_5, s_6\}$
(`{4, 5}`) of Ecological Network 2. -/
def ecoNet2Edges2 : Finset (Finset (Fin 7)) := {{2, 6}, {3, 6}, {4, 5}}
/-- Third-order interactions $\{s_1, s_3, s_5\}$ (`{0, 2, 4}`), $\{s_2, s_5, s_6\}$ (`{1, 4, 5}`),
and $\{s_1, s_2, s_5\}$ (`{0, 1, 4}`) of Ecological Network 2. -/
def ecoNet2Edges3 : Finset (Finset (Fin 7)) := {{0, 2, 4}, {1, 4, 5}, {0, 1, 4}}
/-- Unit-weight order-2 adjacency tensor of Ecological Network 2. -/
def ecoNet2A₂ : CubicTensor 2 7 ℝ := edgeWeightedTensor ecoNet2Edges2 1
/-- Unit-weight order-3 adjacency tensor of Ecological Network 2. -/
def ecoNet2A₃ : CubicTensor 3 7 ℝ := edgeWeightedTensor ecoNet2Edges3 1
/-- Time-linear multi-order tensor family `ecoNet2A = timeLinearFamily ecoNet2A₂ ecoNet2A₃` of
Ecological Network 2. -/
def ecoNet2A : (j : ℕ) → ℝ → CubicTensor j 7 ℝ := timeLinearFamily ecoNet2A₂ ecoNet2A₃
/-- `ecoNet2A₂` is symmetric under mode permutations. -/
theorem isSymmetric_ecoNet2A₂ : ecoNet2A₂.IsSymmetric :=
  isSymmetric_edgeWeightedTensor ecoNet2Edges2 1
/-- `ecoNet2A₃` is symmetric under mode permutations. -/
theorem isSymmetric_ecoNet2A₃ : ecoNet2A₃.IsSymmetric :=
  isSymmetric_edgeWeightedTensor ecoNet2Edges3 1
/-- `ecoNet2A` is a symmetric temporal tensor family up to order `3`. -/
theorem isSymmetricTemporalFamily_ecoNet2A : IsSymmetricTemporalFamily ecoNet2A 3 :=
  isSymmetricTemporalFamily_timeLinearFamily isSymmetric_ecoNet2A₂ isSymmetric_ecoNet2A₃

private lemma ecoNet2A₂_apply_eq (i j : Fin 7) : ecoNet2A₂ ![i, j] =
      if (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨ (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
         (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
private lemma ecoNet2A₃_apply_eq (i j k : Fin 7) : ecoNet2A₃ ![i, j, k] =
      if (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
         ((i ∈ ({0, 2, 4} : Finset (Fin 7)) ∧ j ∈ ({0, 2, 4} : Finset (Fin 7)) ∧
           k ∈ ({0, 2, 4} : Finset (Fin 7))) ∨
          (i ∈ ({1, 4, 5} : Finset (Fin 7)) ∧ j ∈ ({1, 4, 5} : Finset (Fin 7)) ∧
           k ∈ ({1, 4, 5} : Finset (Fin 7))) ∨
          (i ∈ ({0, 1, 4} : Finset (Fin 7)) ∧ j ∈ ({0, 1, 4} : Finset (Fin 7)) ∧
           k ∈ ({0, 1, 4} : Finset (Fin 7)))) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Explicit $7 \times 7$ pairwise adjacency matrix `ecoNet2A₂.toMatrix`. -/
@[simp] theorem ecoNet2A₂_toMatrix : ecoNet2A₂.toMatrix =
      Matrix.of ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1],
                  ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0],
                  ![0, 0, 1, 1, 0, 0, 0]] := by
  ext i j; rw [CubicTensor.toMatrix_apply, ecoNet2A₂_apply_eq]; fin_cases i <;> fin_cases j <;> rfl
/-- Explicit $7 \times 7$ contracted matrix `ecoNet2A₃.matContract x`. -/
@[simp] theorem ecoNet2A₃_matContract (x : Fin 7 → ℝ) : ecoNet2A₃.matContract x =
      Matrix.of ![![0, x 4, x 4, 0, x 1 + x 2, 0, 0], ![x 4, 0, 0, 0, x 0 + x 5, x 4, 0],
                  ![x 4, 0, 0, 0, x 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0],
                  ![x 1 + x 2, x 0 + x 5, x 0, 0, 0, x 1, 0], ![0, x 4, 0, 0, x 1, 0, 0],
                  ![0, 0, 0, 0, 0, 0, 0]] := by
  ext i j; rw [matContract_three_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_seven, ecoNet2A₃_apply_eq]
/-- Explicit third-order vector contraction `ecoNet2A₃.vecContract x`. -/
@[simp] theorem ecoNet2A₃_vecContract (x : Fin 7 → ℝ) :
    ecoNet2A₃.vecContract x = ![2 * x 4 * (x 1 + x 2), 2 * x 4 * (x 0 + x 5), 2 * x 0 * x 4, 0,
        2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 5), 2 * x 1 * x 4, 0] := by
  rw [← CubicTensor.mulVec_matContract (by decide : 2 ≤ 3), ecoNet2A₃_matContract]
  funext i; fin_cases i <;> simp <;> ring
/-- Explicit base drift `baseDrift ecoNet2A₂ ecoNet2A₃ x`. -/
theorem baseDrift_ecoNet2 (x : Fin 7 → ℝ) : baseDrift ecoNet2A₂ ecoNet2A₃ x =
      ![2 * x 4 * (x 1 + x 2), 2 * x 4 * (x 0 + x 5), x 6 + 2 * x 0 * x 4, x 6,
        x 5 + 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 5), x 4 + 2 * x 1 * x 4, x 2 + x 3] := by
  funext i; rw [baseDrift_def, Pi.add_apply, ecoNet2A₂_toMatrix, ecoNet2A₃_vecContract]
  fin_cases i <;> simp

/-- 2-node driver matrix for $\mathcal{D}_2 = \{s_1, s_2\}$ (`![0, 1]`) on Ecological Network 2. -/
def ecoNet2B_s1s2 : Matrix (Fin 7) (Fin 2) ℝ := driverBasisMatrix ![0, 1]
/-- 2-node driver matrix for $\mathcal{D}_2 = \{s_6, s_7\}$ (`![5, 6]`) on Ecological Network 2. -/
def ecoNet2B_s6s7 : Matrix (Fin 7) (Fin 2) ℝ := driverBasisMatrix ![5, 6]
/-- 2-node driver matrix for $\mathcal{D}_2 = \{s_3, s_7\}$ (`![2, 6]`) on Ecological Network 2. -/
def ecoNet2B_s3s7 : Matrix (Fin 7) (Fin 2) ℝ := driverBasisMatrix ![2, 6]

@[simp] private lemma baseDrift_ecoNet2_sample :
    baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX = ![4, 6, 6, 2, 11, 3, 2] := by
  rw [baseDrift_ecoNet2]; funext i; fin_cases i <;> simp [ecoSampleX] <;> norm_num
@[simp] private lemma baseJac_ecoNet2_sample : baseJac ecoNet2A₂ ecoNet2A₃ ecoSampleX =
      Matrix.of ![![0, 2, 2, 0, 4, 0, 0], ![2, 0, 0, 0, 6, 2, 0], ![2, 0, 0, 0, 4, 0, 1],
                  ![0, 0, 0, 0, 0, 0, 1], ![4, 6, 4, 0, 0, 3, 0], ![0, 2, 0, 0, 3, 0, 0],
                  ![0, 0, 1, 1, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [baseJac_def, ecoSampleX] <;> norm_num
@[simp] private lemma constCtrlG1_ecoNet2_s1s2_q0 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s1s2 0 ecoSampleX = ![0, 2, 2, 0, 4, 0, 0] := by
  rw [constCtrlG1_def, baseJac_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s1s2]
@[simp] private lemma constCtrlG1_ecoNet2_s1s2_q1 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s1s2 1 ecoSampleX = ![2, 0, 0, 0, 6, 2, 0] := by
  rw [constCtrlG1_def, baseJac_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s1s2]
@[simp] private lemma constCtrlG2Paper_ecoNet2_s1s2_q0 :
    constCtrlG2Paper ecoNet2A₂ ecoNet2A₃ ecoNet2B_s1s2 0 ecoSampleX =
      ![24, 24, 16, 0, 20, 16, 2] := by
  rw [constCtrlG2Paper_def, baseJac_ecoNet2_sample, constCtrlG1_ecoNet2_s1s2_q0]
  funext i; fin_cases i <;> simp <;> norm_num
private lemma constCtrlDG1_ecoNet2_s1s2_q0_drift :
    constCtrlDG1 ecoNet2A₃ ecoNet2B_s1s2 0 (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) =
      ![0, 22, 22, 0, 24, 0, 0] := by
  rw [constCtrlDG1_def, baseDrift_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s1s2] <;> norm_num
@[simp] private lemma constCtrlG2Lie_ecoNet2_s1s2_q0 :
    constCtrlG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s1s2 0 ecoSampleX = ![24, 2, -6, 0, -4, 16, 2] := by
  rw [constCtrlG2Lie_def, constCtrlG2Paper_ecoNet2_s1s2_q0, constCtrlDG1_ecoNet2_s1s2_q0_drift]
  funext i; fin_cases i <;> simp; all_goals norm_num
private lemma constCtrlDG2Lie_ecoNet2_s1s2_q0_drift :
    constCtrlDG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s1s2 0 ecoSampleX
      (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) = ![368, 30, -42, 0, -4, 208, 22] := by
  rw [constCtrlDG2Lie_def, constCtrlDG2Paper_def, constCtrlDG1_ecoNet2_s1s2_q0_drift,
    constCtrlG1_ecoNet2_s1s2_q0, baseJac_ecoNet2_sample, baseDrift_ecoNet2_sample, constCtrlDG1_def]
  funext i; fin_cases i <;> simp [ecoNet2B_s1s2] <;> norm_num
private def ecoNet2S1S2ColsIdx : Fin 7 → Σ i : Fin 7, CtrlColIdx 2 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨2, Sum.inr (Sum.inl 0, 1)⟩,
    ⟨2, Sum.inl (Sum.inl 0)⟩, ⟨3, Sum.inl (Sum.inl (Sum.inl 0))⟩]
private def ecoNet2S1S2LieMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![1, 0, 0, 4, 0, 96, -3280], ![0, 1, 4, 0, 0, 6, 196], ![0, 0, 4, 0, 0, -26, 644],
              ![0, 0, 0, 0, 0, 0, 16], ![0, 0, 8, 12, -4, -20, 1112],
              ![0, 0, 0, 4, 0, 64, -1824], ![0, 0, 0, 0, 0, 8, -236]]
private def ecoNet2S1S2LieAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![64, 0, 0, 2048, 0, -64, -256], ![0, 64, -64, -1984, 0, 0, -256],
              ![0, 0, 16, 123, 0, 0, 52], ![0, 0, 0, -64, 0, 16, -128],
              ![0, 0, 32, 576, -16, 48, -320], ![0, 0, 0, 118, 0, 0, 8], ![0, 0, 0, 4, 0, 0, 0]]
private def ecoNet2S1S2PaperMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![1, 0, 0, 4, 0, 96, 1136], ![0, 1, 4, 0, 0, 94, 1456], ![0, 0, 4, 0, 0, 62, 944],
              ![0, 0, 0, 0, 0, 0, 16], ![0, 0, 8, 12, -4, 76, 2696],
              ![0, 0, 0, 4, 0, 64, 768], ![0, 0, 0, 0, 0, 8, 116]]
private def ecoNet2S1S2PaperAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![64, 0, 0, 384, 0, -64, -256], ![0, 64, -64, -192, 0, 0, -256],
              ![0, 0, 16, -45, 0, 0, -124], ![0, 0, 0, 160, 0, 16, -128],
              ![0, 0, 32, 1984, -16, 48, -480], ![0, 0, 0, -58, 0, 0, 8], ![0, 0, 0, 4, 0, 0, 0]]
private lemma ecoNet2B_s1s2_lieCols (j : Fin 7) : (fun i : Fin 7 ↦
      lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s1s2) 3 ecoSampleX 2 i
        (ecoNet2S1S2ColsIdx j)) = fun i : Fin 7 ↦ (ecoNet2S1S2LieMatZ i j : ℝ) := by
  rw [lieControllabilityMatrix_col_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet2S1S2ColsIdx, ecoNet2B_s1s2, ecoNet2S1S2LieMatZ]
  · funext i; fin_cases i <;> simp [ecoNet2S1S2ColsIdx, ecoNet2B_s1s2, ecoNet2S1S2LieMatZ]
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step2_inr_inl ecoNet2A₂ isSymmetric_ecoNet2A₃, constCtrlDG1_def]
    funext i; fin_cases i <;> simp [ecoNet2B_s1s2, ecoNet2S1S2LieMatZ]; norm_num
  · erw [lieCtrlCol_constCtrl_step2_inl_inl ecoNet2A₂ isSymmetric_ecoNet2A₃]
    funext i; fin_cases i <;> simp [ecoNet2S1S2LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step3_inl_inl_inl isSymmetric_ecoNet2A₂ isSymmetric_ecoNet2A₃,
      constCtrlDG2Lie_ecoNet2_s1s2_q0_drift, constCtrlDG1_ecoNet2_s1s2_q0_drift]
    funext i; fin_cases i <;> simp [ecoNet2S1S2LieMatZ] <;> norm_num
private lemma ecoNet2B_s1s2_paperCols (j : Fin 7) : (fun i : Fin 7 ↦
      paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s1s2) 3 ecoSampleX 2 i
        (ecoNet2S1S2ColsIdx j)) = fun i : Fin 7 ↦ (ecoNet2S1S2PaperMatZ i j : ℝ) := by
  rw [paperControllabilityMatrix_col_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet2S1S2ColsIdx, ecoNet2B_s1s2, ecoNet2S1S2PaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet2S1S2ColsIdx, ecoNet2B_s1s2, ecoNet2S1S2PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step2_inr_inl ecoNet2A₂ isSymmetric_ecoNet2A₃, constCtrlDG1_def]
    funext i; fin_cases i <;> simp [ecoNet2B_s1s2, ecoNet2S1S2PaperMatZ]; norm_num
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step3_inl_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S1S2PaperMatZ] <;> norm_num

/-- **Full Lie-bracket rank $7$ for the 2-node driver set $\mathcal{D}_2 = \{s_1, s_2\}$**
(`ecoNet2B_s1s2`) on Ecological Network 2 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_lieControllabilityMatrix_ecoNet2B_s1s2 :
    (lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s1s2) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet2S1S2ColsIdx ecoNet2S1S2LieMatZ ecoNet2S1S2LieAdjZ
    (by decide : (64 : ℤ) ≠ 0) ecoNet2B_s1s2_lieCols (by decide)
/-- **Full rank $7$ under the paper's recursion for the 2-node driver set
$\mathcal{D}_2 = \{s_1, s_2\}$** (`ecoNet2B_s1s2`) on Ecological Network 2 at
$(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_paperControllabilityMatrix_ecoNet2B_s1s2 :
    (paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s1s2) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet2S1S2ColsIdx ecoNet2S1S2PaperMatZ ecoNet2S1S2PaperAdjZ
    (by decide : (64 : ℤ) ≠ 0) ecoNet2B_s1s2_paperCols (by decide)

@[simp] private lemma constCtrlG1_ecoNet2_s6s7_q0 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 0 ecoSampleX = ![0, 2, 0, 0, 3, 0, 0] := by
  rw [constCtrlG1_def, baseJac_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s6s7]
@[simp] private lemma constCtrlG1_ecoNet2_s6s7_q1 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 1 ecoSampleX = ![0, 0, 1, 1, 0, 0, 0] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet2B_s6s7]
@[simp] private lemma constCtrlG1_ecoNet2_s3s7_q1 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7 1 ecoSampleX = ![0, 0, 1, 1, 0, 0, 0] := by
  rw [constCtrlG1_def]; funext i; fin_cases i <;> simp [ecoNet2B_s3s7]
@[simp] private lemma constCtrlG2Paper_ecoNet2_s6s7_q0 :
    constCtrlG2Paper ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 0 ecoSampleX =
      ![16, 18, 12, 0, 12, 13, 0] := by
  rw [constCtrlG2Paper_def]; funext i; fin_cases i <;> simp <;> norm_num
@[simp] private lemma constCtrlG2Paper_ecoNet2_s6s7_q1 :
    constCtrlG2Paper ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 1 ecoSampleX = ![2, 0, 0, 0, 4, 0, 2] := by
  rw [constCtrlG2Paper_def]; funext i; fin_cases i <;> simp; norm_num
private lemma constCtrlDG1_ecoNet2_s6s7_q0_drift :
    constCtrlDG1 ecoNet2A₃ ecoNet2B_s6s7 0 (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) =
      ![0, 22, 0, 0, 12, 0, 0] := by
  rw [constCtrlDG1_def, baseDrift_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s6s7] <;> norm_num
@[simp] private lemma constCtrlG2Lie_ecoNet2_s6s7_q0 :
    constCtrlG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 0 ecoSampleX = ![16, -4, 12, 0, 0, 13, 0] := by
  rw [constCtrlG2Lie_def, constCtrlG2Paper_ecoNet2_s6s7_q0, constCtrlDG1_ecoNet2_s6s7_q0_drift]
  funext i; fin_cases i <;> simp; norm_num
@[simp] private lemma constCtrlG2Lie_ecoNet2_s6s7_q1 :
    constCtrlG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 1 ecoSampleX = ![2, 0, 0, 0, 4, 0, 2] := by
  rw [constCtrlG2Lie_def, constCtrlG2Paper_ecoNet2_s6s7_q1, constCtrlDG1_def,
    baseDrift_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s6s7]
private lemma constCtrlDG2Lie_ecoNet2_s6s7_q0_drift :
    constCtrlDG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s6s7 0 ecoSampleX
      (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) = ![208, -56, 72, 0, 0, 160, 0] := by
  rw [constCtrlDG2Lie_def, constCtrlDG2Paper_def, constCtrlDG1_ecoNet2_s6s7_q0_drift,
    constCtrlG1_ecoNet2_s6s7_q0, baseJac_ecoNet2_sample, baseDrift_ecoNet2_sample, constCtrlDG1_def]
  funext i; fin_cases i <;> simp [ecoNet2B_s6s7] <;> norm_num
private def ecoNet2S6S7ColsIdx : Fin 7 → Σ i : Fin 7, CtrlColIdx 2 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨2, Sum.inl (Sum.inl 0)⟩,
    ⟨2, Sum.inl (Sum.inl 1)⟩, ⟨3, Sum.inl (Sum.inl (Sum.inl 0))⟩]
private def ecoNet2S6S7LieMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, 0, 0, 0, 64, 8, -1632], ![0, 0, 4, 0, -18, 0, 936],
              ![0, 0, 0, 2, 48, -1, -392], ![0, 0, 0, 2, 0, -1, 0], ![0, 0, 6, 0, -3, 16, 1016],
              ![1, 0, 0, 0, 52, 0, -1422], ![0, 1, 0, 0, 0, 8, 96]]
private def ecoNet2S6S7LieAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![-47872, -35904, -832, 832, 23936, 48640, 0],
              ![9216, 43392, 2176, -2176, -28928, 0, 48640],
              ![9468, 19261, -5697, 5697, -4734, 0, 0], ![-288, -2496, -448, 24768, 1664, 0, 0],
              ![-392, -294, 1438, -1438, 196, 0, 0],
              ![-576, -4992, -896, 896, 3328, 0, 0], ![-48, -36, 52, -52, 24, 0, 0]]
private def ecoNet2S6S7PaperMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, 0, 0, 0, 64, 8, 768], ![0, 0, 4, 0, 70, 0, 932], ![0, 0, 0, 2, 48, -1, 568],
              ![0, 0, 0, 2, 0, -1, 0], ![0, 0, 6, 0, 45, 16, 2000], ![1, 0, 0, 0, 52, 0, 498],
              ![0, 1, 0, 0, 0, 8, 96]]
private def ecoNet2S6S7PaperAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![-11264, -8448, -45056, 45056, 5632, 61952, 0],
              ![-53760, 6144, 66560, -66560, -4096, 0, 61952],
              ![2488, 17354, -27459, 27459, -1244, 0, 0], ![3936, 48, -5288, 36264, -32, 0, 0],
              ![1136, 852, -934, 934, -568, 0, 0],
              ![7872, 96, -10576, 10576, -64, 0, 0], ![-96, -72, 188, -188, 48, 0, 0]]
private lemma ecoNet2B_s6s7_lieCols (j : Fin 7) : (fun i : Fin 7 ↦
      lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s6s7) 3 ecoSampleX 2 i
        (ecoNet2S6S7ColsIdx j)) = fun i : Fin 7 ↦ (ecoNet2S6S7LieMatZ i j : ℝ) := by
  rw [lieControllabilityMatrix_col_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet2S6S7ColsIdx, ecoNet2B_s6s7, ecoNet2S6S7LieMatZ]
  · funext i; fin_cases i <;> simp [ecoNet2S6S7ColsIdx, ecoNet2B_s6s7, ecoNet2S6S7LieMatZ]
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S6S7LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]; funext i; fin_cases i <;> simp [ecoNet2S6S7LieMatZ]
  · erw [lieCtrlCol_constCtrl_step2_inl_inl ecoNet2A₂ isSymmetric_ecoNet2A₃]
    funext i; fin_cases i <;> simp [ecoNet2S6S7LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step2_inl_inl ecoNet2A₂ isSymmetric_ecoNet2A₃]
    funext i; fin_cases i <;> simp [ecoNet2S6S7LieMatZ] <;> norm_num
  · erw [lieCtrlCol_constCtrl_step3_inl_inl_inl isSymmetric_ecoNet2A₂ isSymmetric_ecoNet2A₃,
      constCtrlDG2Lie_ecoNet2_s6s7_q0_drift, constCtrlDG1_ecoNet2_s6s7_q0_drift]
    funext i; fin_cases i <;> simp [ecoNet2S6S7LieMatZ] <;> norm_num
private lemma ecoNet2B_s6s7_paperCols (j : Fin 7) : (fun i : Fin 7 ↦
      paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s6s7) 3 ecoSampleX 2 i
        (ecoNet2S6S7ColsIdx j)) = fun i : Fin 7 ↦ (ecoNet2S6S7PaperMatZ i j : ℝ) := by
  rw [paperControllabilityMatrix_col_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet2S6S7ColsIdx, ecoNet2B_s6s7, ecoNet2S6S7PaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet2S6S7ColsIdx, ecoNet2B_s6s7, ecoNet2S6S7PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S6S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]; funext i; fin_cases i <;> simp [ecoNet2S6S7PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S6S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S6S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step3_inl_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S6S7PaperMatZ] <;> norm_num

/-- **Full Lie-bracket rank $7$ for the 2-node driver set $\mathcal{D}_2 = \{s_6, s_7\}$**
(`ecoNet2B_s6s7`) on Ecological Network 2 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_lieControllabilityMatrix_ecoNet2B_s6s7 :
    (lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s6s7) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet2S6S7ColsIdx ecoNet2S6S7LieMatZ ecoNet2S6S7LieAdjZ
    (by decide : (48640 : ℤ) ≠ 0) ecoNet2B_s6s7_lieCols (by decide)
/-- **Full rank $7$ under the paper's recursion for the 2-node driver set
$\mathcal{D}_2 = \{s_6, s_7\}$** (`ecoNet2B_s6s7`) on Ecological Network 2 at
$(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_paperControllabilityMatrix_ecoNet2B_s6s7 :
    (paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s6s7) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet2S6S7ColsIdx ecoNet2S6S7PaperMatZ ecoNet2S6S7PaperAdjZ
    (by decide : (61952 : ℤ) ≠ 0) ecoNet2B_s6s7_paperCols (by decide)

@[simp] private lemma constCtrlG1_ecoNet2_s3s7_q0 :
    constCtrlG1 ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7 0 ecoSampleX = ![2, 0, 0, 0, 4, 0, 1] := by
  rw [constCtrlG1_def, baseJac_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s3s7]
@[simp] private lemma constCtrlG2Paper_ecoNet2_s3s7_q0 :
    constCtrlG2Paper ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7 0 ecoSampleX =
      ![16, 28, 21, 1, 8, 12, 0] := by
  rw [constCtrlG2Paper_def, baseJac_ecoNet2_sample, constCtrlG1_ecoNet2_s3s7_q0]
  funext i; fin_cases i <;> simp <;> norm_num
private lemma constCtrlDG1_ecoNet2_s3s7_q0_drift :
    constCtrlDG1 ecoNet2A₃ ecoNet2B_s3s7 0 (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) =
      ![22, 0, 0, 0, 8, 0, 0] := by
  rw [constCtrlDG1_def, baseDrift_ecoNet2_sample]
  funext i; fin_cases i <;> simp [ecoNet2B_s3s7] <;> norm_num
@[simp] private lemma constCtrlG2Lie_ecoNet2_s3s7_q0 :
    constCtrlG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7 0 ecoSampleX = ![-6, 28, 21, 1, 0, 12, 0] := by
  rw [constCtrlG2Lie_def, constCtrlG2Paper_ecoNet2_s3s7_q0, constCtrlDG1_ecoNet2_s3s7_q0_drift]
  funext i; fin_cases i <;> simp; norm_num
private lemma constCtrlDG2Lie_ecoNet2_s3s7_q0_drift :
    constCtrlDG2Lie ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7 0 ecoSampleX
      (baseDrift ecoNet2A₂ ecoNet2A₃ ecoSampleX) = ![-42, 192, 152, 0, 0, 72, 0] := by
  rw [constCtrlDG2Lie_def, constCtrlDG2Paper_def, constCtrlDG1_ecoNet2_s3s7_q0_drift,
    constCtrlG1_ecoNet2_s3s7_q0, baseJac_ecoNet2_sample, baseDrift_ecoNet2_sample, constCtrlDG1_def]
  funext i; fin_cases i <;> simp [ecoNet2B_s3s7] <;> norm_num
private def ecoNet2S3S7PaperColsIdx : Fin 7 → Σ i : Fin 7, CtrlColIdx 2 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨2, Sum.inl (Sum.inl 0)⟩,
    ⟨3, Sum.inr (Sum.inl (Sum.inl 0), 0)⟩, ⟨3, Sum.inl (Sum.inl (Sum.inl 0))⟩]
private def ecoNet2S3S7PaperMatZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, 0, 4, 0, 62, -32, 944], ![0, 0, 0, 0, 112, 0, 664],
              ![1, 0, 0, 2, 84, 0, 386], ![0, 0, 0, 2, 4, 0, -6], ![0, 0, 8, 0, 28, -16, 2768],
              ![0, 0, 0, 0, 48, 0, 568], ![0, 1, 2, 0, -1, 0, 176]]
private def ecoNet2S3S7PaperAdjZ : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![![0, -19968, 23808, -23808, 0, 6912, 0], ![3968, -21216, 0, 0, -7936, 49504, 23808],
              ![-1984, 13989, 0, 0, 3968, -32393, 0], ![0, -960, 0, 11904, 0, 1248, 0],
              ![0, 426, 0, 0, 0, -498, 0], ![-992, 1512, 0, 0, 496, -2536, 0],
              ![0, -36, 0, 0, 0, 84, 0]]
private lemma ecoNet2B_s3s7_paperCols (j : Fin 7) : (fun i : Fin 7 ↦
      paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 ecoSampleX 2 i
        (ecoNet2S3S7PaperColsIdx j)) = fun i : Fin 7 ↦ (ecoNet2S3S7PaperMatZ i j : ℝ) := by
  rw [paperControllabilityMatrix_col_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;> simp [ecoNet2S3S7PaperColsIdx, ecoNet2B_s3s7, ecoNet2S3S7PaperMatZ]
  · funext i; fin_cases i <;> simp [ecoNet2S3S7PaperColsIdx, ecoNet2B_s3s7, ecoNet2S3S7PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S3S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step1_inl]; funext i; fin_cases i <;> simp [ecoNet2S3S7PaperMatZ]
  · erw [paperCtrlCol_constCtrl_step2_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S3S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step3_inr_inl_inl ecoNet2A₂ isSymmetric_ecoNet2A₃,
      constCtrlDG2Paper_def, constCtrlG1_ecoNet2_s3s7_q0, constCtrlDG1_def]
    funext i; fin_cases i <;> simp [ecoNet2B_s3s7, ecoNet2S3S7PaperMatZ] <;> norm_num
  · erw [paperCtrlCol_constCtrl_step3_inl_inl_inl]
    funext i; fin_cases i <;> simp [ecoNet2S3S7PaperMatZ] <;> norm_num

/-- **Full rank $7$ under the paper's stated recursion for $\mathcal{D}_2 = \{s_3, s_7\}$**
(`ecoNet2B_s3s7`) on Ecological Network 2 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_paperControllabilityMatrix_ecoNet2B_s3s7 :
    (paperControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 ecoSampleX 2).rank = 7 :=
  rank_eq_of_int_submatrix_mul _ ecoNet2S3S7PaperColsIdx ecoNet2S3S7PaperMatZ ecoNet2S3S7PaperAdjZ
    (by decide : (23808 : ℤ) ≠ 0) ecoNet2B_s3s7_paperCols (by decide)
/-- Quadratic state invariant $I_2(\mathbf{x}) = x_1^2 - x_5^2 + x_6^2$
(`(x 0)^2 - (x 4)^2 + (x 5)^2`) of Ecological Network 2 when none of $\{s_1, s_5, s_6\}$
(`{0, 4, 5}`) is actuated. -/
def ecoNet2Invariant (x : Fin 7 → ℝ) : ℝ := (x 0) ^ 2 - (x 4) ^ 2 + (x 5) ^ 2
/-- Covector $[x_1, 0, 0, 0, -x_5, x_6, 0]^\top$ (`![x 0, 0, 0, 0, - x 4, x 5, 0]`) annihilating the
Lie-bracket controllability matrix of Ecological Network 2 when none of $\{s_1, s_5, s_6\}$ is
actuated. -/
def ecoNet2Covector (x : Fin 7 → ℝ) : Fin 7 → ℝ := ![x 0, 0, 0, 0, - x 4, x 5, 0]

private def ecoNet2Weights : Fin 7 → ℝ := ![1, 0, 0, 0, -1, 1, 0]
private lemma quadCovector_ecoNet2Weights (x : Fin 7 → ℝ) :
    quadCovector ecoNet2Weights x = ecoNet2Covector x := by
  funext i; fin_cases i <;> simp [quadCovector_apply, ecoNet2Weights, ecoNet2Covector]
private lemma quadInvariant_ecoNet2Weights (x : Fin 7 → ℝ) :
    quadInvariant ecoNet2Weights x = ecoNet2Invariant x := by
  simp [quadInvariant_apply, Fin.sum_univ_seven, ecoNet2Weights, ecoNet2Invariant]; ring
private lemma ecoNet2Covector_orth_baseDrift (x : Fin 7 → ℝ) :
    quadCovector ecoNet2Weights x ⬝ᵥ baseDrift ecoNet2A₂ ecoNet2A₃ x = 0 := by
  rw [quadCovector_ecoNet2Weights, baseDrift_ecoNet2]
  simp [ecoNet2Covector, dotProduct, Fin.sum_univ_seven]; ring
private lemma ecoNet2Covector_orth_B_s3s7 (q : Fin 2) :
    quadCovector ecoNet2Weights (fun r ↦ ecoNet2B_s3s7 r q) = 0 := by
  funext r; fin_cases q <;> fin_cases r <;>
    simp [quadCovector_apply, ecoNet2Weights, ecoNet2B_s3s7]

/-- Along any controlled trajectory of `(ecoNet2A, fun _ ↦ ecoNet2B_s3s7, 3)`, the quadratic
invariant `ecoNet2Invariant (x t) = (x t 0)^2 - (x t 4)^2 + (x t 5)^2` has time derivative $0$. -/
theorem hasDerivAt_ecoNet2Invariant_zero {x : ℝ → (Fin 7 → ℝ)} {u : ℝ → (Fin 2 → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (temporalControlRHS ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 (x t) (u t) t) t) :
    HasDerivAt (fun s ↦ ecoNet2Invariant (x s)) 0 t := by
  simp_rw [← quadInvariant_ecoNet2Weights]
  exact hasDerivAt_quadInvariant_zero_of_orth ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7
    ecoNet2Covector_orth_baseDrift ecoNet2Covector_orth_B_s3s7 hx
/-- **Conservation of $x_1^2 - x_5^2 + x_6^2$ on Ecological Network 2** for
$\mathcal{D}_2 = \{s_3, s_7\}$. -/
theorem ecoNet2Invariant_conserved {u : ℝ → (Fin 2 → ℝ)} {x : ℝ → (Fin 7 → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 u x t₀ t₁) :
    ecoNet2Invariant (x t₁) = ecoNet2Invariant (x t₀) := by
  rw [← quadInvariant_ecoNet2Weights, ← quadInvariant_ecoNet2Weights]
  exact quadInvariant_conserved_of_orth ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7
    ecoNet2Covector_orth_baseDrift ecoNet2Covector_orth_B_s3s7 hx
/-- Ecological Network 2 with driver set $\mathcal{D}_2 = \{s_3, s_7\}$ (`ecoNet2B_s3s7`) is not
locally weakly controllable at any state `x₀` and time `t₀`. -/
theorem not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7 (x₀ : Fin 7 → ℝ) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 x₀ t₀ :=
  not_isLocallyWeaklyControllableAt_of_quadInvariant_orth ecoNet2A₂ ecoNet2A₃ ecoNet2B_s3s7
    ecoNet2Covector_orth_baseDrift ecoNet2Covector_orth_B_s3s7 0 (by norm_num [ecoNet2Weights])
    x₀ t₀
/-- Ecological Network 2 with driver set $\mathcal{D}_2 = \{s_3, s_7\}$ (`ecoNet2B_s3s7`) is not
weakly controllable. -/
theorem not_isWeaklyControllable_ecoNet2B_s3s7 :
    ¬ IsWeaklyControllable ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 :=
  fun h ↦ not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7 ecoSampleX 2 (h ecoSampleX 2 zero_lt_two)
/-- For every state `x` and time `t`, `ecoNet2Covector x` annihilates
`lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 x t` on the left. -/
theorem ecoNet2Covector_vecMul_lieControllabilityMatrix_eq_zero (x : Fin 7 → ℝ) (t : ℝ) :
    ecoNet2Covector x ᵥ* lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 x t = 0 := by
  rw [← quadCovector_ecoNet2Weights]
  exact quadCovector_vecMul_lieControllabilityMatrix_eq_zero isSymmetric_ecoNet2A₂
    isSymmetric_ecoNet2A₃ ecoNet2B_s3s7 ecoNet2Covector_orth_baseDrift
    ecoNet2Covector_orth_B_s3s7 x t

private def ecoNet2S3S7Lie6ColsIdx : Fin 6 → Σ i : Fin 7, CtrlColIdx 2 i.val :=
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, Sum.inl 0⟩, ⟨1, Sum.inl 1⟩, ⟨2, Sum.inl (Sum.inl 0)⟩,
    ⟨3, Sum.inl (Sum.inl (Sum.inl 0))⟩]
private def ecoNet2S3S7Lie6RowsIdx : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]
private def ecoNet2S3S7Lie6MatZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![0, 0, 4, 0, -26, 1156], ![0, 0, 0, 0, 112, -1608], ![1, 0, 0, 2, 84, -1438],
              ![0, 0, 0, 2, 4, -6], ![0, 0, 8, 0, -4, 2112], ![0, 1, 2, 0, -1, 176]]
private def ecoNet2S3S7Lie6AdjZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![-15872, -13184, 13696, -13696, 7936, 0], ![-19712, -4224, 0, 0, 6432, 13696],
              ![14382, 3143, 0, 0, -5479, 0], ![1440, 64, 0, 6848, -720, 0],
              ![-804, -50, 0, 0, 402, 0], ![-56, -12, 0, 0, 28, 0]]
private lemma ecoNet2B_s3s7_lie6Cols (j : Fin 6) : (fun i : Fin 6 ↦
      lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 ecoSampleX 2
        (ecoNet2S3S7Lie6RowsIdx i) (ecoNet2S3S7Lie6ColsIdx j)) =
    fun i : Fin 6 ↦ (ecoNet2S3S7Lie6MatZ i j : ℝ) := by
  rw [lieControllabilityMatrix_subcol_eq, ecoNet2A]; fin_cases j
  · funext i; fin_cases i <;>
      simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6ColsIdx, ecoNet2B_s3s7, ecoNet2S3S7Lie6MatZ]
  · funext i; fin_cases i <;>
      simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6ColsIdx, ecoNet2B_s3s7, ecoNet2S3S7Lie6MatZ]
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6MatZ]; all_goals norm_num
  · erw [lieCtrlCol_constCtrl_step1_inl]
    funext i; fin_cases i <;> simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6MatZ]
  · erw [lieCtrlCol_constCtrl_step2_inl_inl ecoNet2A₂ isSymmetric_ecoNet2A₃]
    funext i; fin_cases i <;> simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6MatZ]; all_goals norm_num
  · erw [lieCtrlCol_constCtrl_step3_inl_inl_inl isSymmetric_ecoNet2A₂ isSymmetric_ecoNet2A₃,
      constCtrlDG2Lie_ecoNet2_s3s7_q0_drift, constCtrlDG1_ecoNet2_s3s7_q0_drift]
    funext i; fin_cases i <;> simp [ecoNet2S3S7Lie6RowsIdx, ecoNet2S3S7Lie6MatZ] <;> norm_num

/-- **Exact Lie-bracket rank $6 < 7$ for $\mathcal{D}_2 = \{s_3, s_7\}$** (`ecoNet2B_s3s7`) on
Ecological Network 2 at $(\mathbf{x}, t) = ([2, 1, 1, 1, 1, 1, 2]^\top, 2)$. -/
theorem rank_lieControllabilityMatrix_ecoNet2B_s3s7 :
    (lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 ecoSampleX 2).rank = 6 := by
  have hne : ecoNet2Covector ecoSampleX ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [ecoNet2Covector, ecoSampleX] at h0
  refine le_antisymm
    (rank_le_sub_one_of_vecMul_eq_zero _ hne
      (ecoNet2Covector_vecMul_lieControllabilityMatrix_eq_zero ecoSampleX 2)) ?_
  exact le_rank_of_int_submatrix_mul _ ecoNet2S3S7Lie6RowsIdx ecoNet2S3S7Lie6ColsIdx
    ecoNet2S3S7Lie6MatZ ecoNet2S3S7Lie6AdjZ (by decide : (13696 : ℤ) ≠ 0)
    ecoNet2B_s3s7_lie6Cols (by decide)

private lemma ecoNet2_s3s7_image :
    (Finset.univ.image (![2, 6] : Fin 2 → Fin 7)) = ({2, 6} : Finset (Fin 7)) := by
  decide
private lemma ecoNet2_s1s2_image :
    (Finset.univ.image (![0, 1] : Fin 2 → Fin 7)) = ({0, 1} : Finset (Fin 7)) := by
  decide
private lemma ecoNet2_s6s7_image :
    (Finset.univ.image (![5, 6] : Fin 2 → Fin 7)) = ({5, 6} : Finset (Fin 7)) := by
  decide

/-- The 2-node driver set $\mathcal{D}_2 = \{s_3, s_7\}$ (`{2, 6}`) is not a full-rank driver
set (`IsFullRankDriverSet`) on Ecological Network 2 at `(ecoSampleX, 2)`. -/
theorem not_isFullRankDriverSet_ecoNet2_s3s7 :
    ¬ IsFullRankDriverSet ecoNet2A 3 {2, 6} ecoSampleX 2 := by
  rw [← ecoNet2_s3s7_image, isFullRankDriverSet_image_iff_rank_driverBasisMatrix]
  change (lieControllabilityMatrix ecoNet2A (fun _ ↦ ecoNet2B_s3s7) 3 ecoSampleX 2).rank ≠ 7
  rw [rank_lieControllabilityMatrix_ecoNet2B_s3s7]
  decide

/-- The 2-node driver set $\{s_1, s_2\}$ (`{0, 1}`) is a full-rank driver set
(`IsFullRankDriverSet`) on Ecological Network 2 at `(ecoSampleX, 2)`. -/
theorem isFullRankDriverSet_ecoNet2_s1s2 :
    IsFullRankDriverSet ecoNet2A 3 {0, 1} ecoSampleX 2 := by
  rw [← ecoNet2_s1s2_image, isFullRankDriverSet_image_iff_rank_driverBasisMatrix]
  exact rank_lieControllabilityMatrix_ecoNet2B_s1s2

/-- The 2-node driver set $\{s_6, s_7\}$ (`{5, 6}`) is a full-rank driver set
(`IsFullRankDriverSet`) on Ecological Network 2 at `(ecoSampleX, 2)`. -/
theorem isFullRankDriverSet_ecoNet2_s6s7 :
    IsFullRankDriverSet ecoNet2A 3 {5, 6} ecoSampleX 2 := by
  rw [← ecoNet2_s6s7_image, isFullRankDriverSet_image_iff_rank_driverBasisMatrix]
  exact rank_lieControllabilityMatrix_ecoNet2B_s6s7

/-- The minimum number of driver nodes (`minDriverNodeCount`) on Ecological Network 2 at
`(ecoSampleX, 2)` is at most $2$. -/
theorem minDriverNodeCount_ecoNet2_le_two :
    minDriverNodeCount ecoNet2A 3 ecoSampleX 2 ≤ 2 := by
  have hcard : ({0, 1} : Finset (Fin 7)).card ≤ 2 := by decide
  exact (minDriverNodeCount_le_of_isFullRankDriverSet isFullRankDriverSet_ecoNet2_s1s2).trans hcard

end Papers.arxiv_2408_12085
