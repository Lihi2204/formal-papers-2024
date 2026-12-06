module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.IncrementalPODQR

import Mathlib.Algebra.Order.Star.Real

/-!
# Incremental POD Compression Error Estimates and Energy Capture Ratio

Formalization of Section 2.2 (`\label{iPOD}`) and Section 4.1 (`\label{ErrorAnalysis}`) of
Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323`), built on
`Papers.arxiv_2404_09323.IncrementalPODQR`.

## Main declarations

* `Papers.arxiv_2404_09323.IncrementalPOD.sq_hilbertSchmidtNorm_appendCol`,
  `hilbertSchmidtNorm_sub_pTruncate`, `hilbertSchmidtNorm_weightedMatrixOp_sub_pTruncate`,
  `sq_hilbertSchmidtNorm_sub_svTruncate`, `hilbertSchmidtNorm_sub_svTruncate`,
  `hilbertSchmidtNorm_weightedMatrixOp_sub_svTruncate`, `isCoreWeightedSVD_svTruncateUpdate`:
  single-step `p`-truncation and `SV`-truncation error formulas and complete iPOD SVD update.
* `Papers.arxiv_2404_09323.IncrementalPOD.IPODStep`, `hilbertSchmidtNorm_sub_ipodStep_le`,
  `hilbertSchmidtNorm_sub_ipodChain_le`, `hilbertSchmidtNorm_sub_ipodChain_split_le`,
  `ipodEnergyRatio`, `hilbertSchmidtNorm_weightedMatrixOp_pos_of_ne_zero`,
  `ipodEnergyRatio_eq`, `ipodEnergyRatio_svTruncate_eq_filter`,
  `witnessWeightMatrix`, `posDef_witnessWeightMatrix`, `witnessWeightMatrix_ne_one`,
  `exists_ipodChain_finTwo_witness`: accumulated `e_p + e_sv` bounds, energy capture ratio, and
  multi-step `Fin 2 × Fin 3` witness with `M = diag(4, 9) ≠ 1`.

## Source correspondence

Section 2.2 (`\label{iPOD}`) and Section 4.1 (`\label{ErrorAnalysis}`) of
`sn-article.tex`: `\label{Innorm}`, `\label{pt}`, `\label{last}`,
`\label{thm0}`, `\label{errorestimate}`, `\label{ratio}`.

## Formalization notes: None.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal Matrix

namespace Papers.arxiv_2404_09323.IncrementalPOD

section ErrorEstimates
variable {m n j l r s : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}

private def takeCols (U : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i c ↦ U i ⟨c.1, c.2.trans_le hk⟩

private theorem takeCols_succ (U : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k + 1 ≤ n) :
    takeCols U (k + 1) hk =
      appendCol (takeCols U k (Nat.le_of_succ_le hk)) (fun i ↦ U i ⟨k, hk⟩) := by
  ext i c; refine Fin.lastCases ?_ (fun _ ↦ ?_) c <;> simp [takeCols]

private theorem takeCols_self (U : Matrix (Fin m) (Fin n) ℝ) : takeCols U n le_rfl = U := by
  ext i c; simp [takeCols]

@[simp] theorem weightedMatrixOp_zero (hM : M.PosDef) :
    weightedMatrixOp hM (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext z i; simp [weightedMatrixOp_apply]

@[simp] theorem weightedMatrixOp_add (hM : M.PosDef) (A B : Matrix (Fin m) (Fin n) ℝ) :
    weightedMatrixOp hM (A + B) = weightedMatrixOp hM A + weightedMatrixOp hM B := by
  ext z i; simp [weightedMatrixOp_apply, Matrix.add_mulVec]

@[simp] theorem weightedMatrixOp_sub (hM : M.PosDef) (A B : Matrix (Fin m) (Fin n) ℝ) :
    weightedMatrixOp hM (A - B) = weightedMatrixOp hM A - weightedMatrixOp hM B := by
  ext z i; simp [weightedMatrixOp_apply, Matrix.sub_mulVec]

@[simp] theorem weightedMatrixOp_smul (hM : M.PosDef) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedMatrixOp hM (c • A) = c • weightedMatrixOp hM A := by
  ext z i; simp [weightedMatrixOp_apply, Matrix.smul_mulVec]

@[simp] theorem hilbertSchmidtNorm_weightedMatrixOp_fin_zero (hM : M.PosDef)
    (U : Matrix (Fin m) (Fin 0) ℝ) : (weightedMatrixOp hM U).hilbertSchmidtNorm = 0 := by
  simpa using sq_hilbertSchmidtNorm_weightedMatrixOp hM U

private theorem hilbertSchmidtNorm_weightedMatrixOp_sub_triangle (hM : M.PosDef)
    (A B C : Matrix (Fin m) (Fin n) ℝ) : (weightedMatrixOp hM (A - C)).hilbertSchmidtNorm ≤
      (weightedMatrixOp hM (A - B)).hilbertSchmidtNorm +
        (weightedMatrixOp hM (B - C)).hilbertSchmidtNorm := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis
  rw [← sub_add_sub_cancel A B C, weightedMatrixOp_add]
  exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b
    ((ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _).hilbertSchmidtEnergy_ne_top b)

/-- Incremental Hilbert–Schmidt norm identity `‖[U  u]‖_HS^2 = ‖U‖_HS^2 + ‖u‖_{ℝ^m_M}^2`. -/
theorem sq_hilbertSchmidtNorm_appendCol (hM : M.PosDef) (U : Matrix (Fin m) (Fin j) ℝ)
    (u : Fin m → ℝ) : (weightedMatrixOp hM (appendCol U u)).hilbertSchmidtNorm ^ 2 =
      (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 +
        ‖(WeightedEuclidean.ofVec u : WeightedEuclidean M hM)‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_weightedMatrixOp, sq_hilbertSchmidtNorm_weightedMatrixOp,
    Fin.sum_univ_castSucc, WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec]; simp

@[simp] theorem hilbertSchmidtNorm_appendCol_zero (hM : M.PosDef) (U : Matrix (Fin m) (Fin j) ℝ) :
    (weightedMatrixOp hM (appendCol U 0)).hilbertSchmidtNorm =
      (weightedMatrixOp hM U).hilbertSchmidtNorm := by
  refine (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).mp ?_
  rw [sq_hilbertSchmidtNorm_appendCol]
  simp [show (WeightedEuclidean.ofVec (0 : Fin m → ℝ) : WeightedEuclidean M hM) = 0 from rfl]

@[simp] theorem hilbertSchmidtNorm_appendCol_zero_left (hM : M.PosDef) (u : Fin m → ℝ) :
    (weightedMatrixOp hM (appendCol (0 : Matrix (Fin m) (Fin j) ℝ) u)).hilbertSchmidtNorm =
      ‖(WeightedEuclidean.ofVec u : WeightedEuclidean M hM)‖ := by
  refine (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_hilbertSchmidtNorm_appendCol]; simp

/-- Exact `p`-truncation Hilbert–Schmidt error formula (matrix difference form). -/
theorem hilbertSchmidtNorm_sub_pTruncate (hM : M.PosDef) (U : Matrix (Fin m) (Fin j) ℝ)
    (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) :
    (weightedMatrixOp hM (appendCol U u - appendCol U ((V * (Vᵀ * M)) *ᵥ u))).hilbertSchmidtNorm =
      ipodResidualNorm hM V u := by
  rw [← appendCol_sub, sub_self, hilbertSchmidtNorm_appendCol_zero_left, ← ipodResidual_def,
    ← ipodResidualNorm_def]

/-- Exact `p`-truncation Hilbert–Schmidt error formula (operator difference form). -/
theorem hilbertSchmidtNorm_weightedMatrixOp_sub_pTruncate (hM : M.PosDef)
    (U : Matrix (Fin m) (Fin j) ℝ) (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) :
    (weightedMatrixOp hM (appendCol U u) -
        weightedMatrixOp hM (appendCol U ((V * (Vᵀ * M)) *ᵥ u))).hilbertSchmidtNorm =
      ipodResidualNorm hM V u := by rw [← weightedMatrixOp_sub, hilbertSchmidtNorm_sub_pTruncate]

private theorem sq_hilbertSchmidtNorm_sub_svTruncateMatrix (hM : M.PosDef)
    {U : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin m) (Fin (l + 1)) ℝ}
    {σ : Fin (l + 1) → ℝ} {W : Matrix (Fin n) (Fin (l + 1)) ℝ}
    (hSVD : IsCoreWeightedSVD M U V σ W) :
    (weightedMatrixOp hM (U - svTruncateMatrix V σ W)).hilbertSchmidtNorm ^ 2 =
      σ (Fin.last l) ^ 2 := by
  obtain ⟨hU, hVMV, hWW, _, hpos⟩ := hSVD
  let V_last : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun a _ ↦ V a (Fin.last l)
  let σ_last : Fin 1 → ℝ := fun _ ↦ σ (Fin.last l)
  let W_last : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun b _ ↦ W b (Fin.last l)
  have hTail : IsCoreWeightedSVD M (U - svTruncateMatrix V σ W) V_last σ_last W_last := by
    refine ⟨?_, ?_, ?_, fun _ _ _ ↦ by simp [σ_last], fun _ ↦ hpos (Fin.last l)⟩
    · ext a b; rw [hU, svTruncateMatrix_def, Matrix.sub_apply]
      have hfull : (V * Matrix.diagonal σ * Wᵀ) a b =
          (∑ k : Fin l, V a k.castSucc * σ k.castSucc * W b k.castSucc) +
            V a (Fin.last l) * σ (Fin.last l) * W b (Fin.last l) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]; rw [Fin.sum_univ_castSucc]
      rw [hfull, show (svTruncateCols V * Matrix.diagonal (Fin.init σ) * (svTruncateCols W)ᵀ) a b =
          ∑ k : Fin l, V a k.castSucc * σ k.castSucc * W b k.castSucc by
            simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.init],
        show (V_last * Matrix.diagonal σ_last * W_lastᵀ) a b =
          V a (Fin.last l) * σ (Fin.last l) * W b (Fin.last l) by
            simp [V_last, σ_last, W_last, Matrix.mul_apply], add_sub_cancel_left]
    · ext i k; rw [Subsingleton.elim i 0, Subsingleton.elim k 0,
        show (V_lastᵀ * M * V_last) 0 0 = (Vᵀ * M * V) (Fin.last l) (Fin.last l) by
          simp [V_last, Matrix.mul_apply], hVMV]; simp
    · ext i k; rw [Subsingleton.elim i 0, Subsingleton.elim k 0,
        show (W_lastᵀ * W_last) 0 0 = (Wᵀ * W) (Fin.last l) (Fin.last l) by
          simp [W_last, Matrix.mul_apply], hWW]; simp
  rw [hTail.hilbertSchmidtNorm_sq_eq hM, Fin.sum_univ_one]

/-- Squared Hilbert–Schmidt error of `SV`-truncation on `appendCol U u` (operator form). -/
theorem sq_hilbertSchmidtNorm_sub_svTruncate (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {u : Fin m → ℝ} {V : Matrix (Fin m) (Fin (l + 1)) ℝ} {σ : Fin (l + 1) → ℝ}
    {W : Matrix (Fin (j + 1)) (Fin (l + 1)) ℝ} (hSVD : IsCoreWeightedSVD M (appendCol U u) V σ W) :
    (weightedMatrixOp hM (appendCol U u) -
        weightedMatrixOp hM (svTruncateMatrix V σ W)).hilbertSchmidtNorm ^ 2 =
      σ (Fin.last l) ^ 2 := by
  rw [← weightedMatrixOp_sub, sq_hilbertSchmidtNorm_sub_svTruncateMatrix hM hSVD]

/-- Unsquared Hilbert–Schmidt error of `SV`-truncation on `appendCol U u` (matrix form). -/
theorem hilbertSchmidtNorm_sub_svTruncate (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {u : Fin m → ℝ} {V : Matrix (Fin m) (Fin (l + 1)) ℝ} {σ : Fin (l + 1) → ℝ}
    {W : Matrix (Fin (j + 1)) (Fin (l + 1)) ℝ} (hSVD : IsCoreWeightedSVD M (appendCol U u) V σ W) :
    (weightedMatrixOp hM (appendCol U u - svTruncateMatrix V σ W)).hilbertSchmidtNorm =
      σ (Fin.last l) := (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (hSVD.2.2.2.2 (Fin.last l)).le).mp (sq_hilbertSchmidtNorm_sub_svTruncateMatrix hM hSVD)

/-- Unsquared Hilbert–Schmidt error of `SV`-truncation on `appendCol U u` (operator form). -/
theorem hilbertSchmidtNorm_weightedMatrixOp_sub_svTruncate (hM : M.PosDef)
    {U : Matrix (Fin m) (Fin j) ℝ} {u : Fin m → ℝ} {V : Matrix (Fin m) (Fin (l + 1)) ℝ}
    {σ : Fin (l + 1) → ℝ} {W : Matrix (Fin (j + 1)) (Fin (l + 1)) ℝ}
    (hSVD : IsCoreWeightedSVD M (appendCol U u) V σ W) :
    (weightedMatrixOp hM (appendCol U u) -
        weightedMatrixOp hM (svTruncateMatrix V σ W)).hilbertSchmidtNorm = σ (Fin.last l) := by
  rw [← weightedMatrixOp_sub, hilbertSchmidtNorm_sub_svTruncate hM hSVD]

/-- Complete `SV`-truncation iPOD update from `ipodQRMatrix` with exact error `σ_Q (Fin.last l)`. -/
theorem isCoreWeightedSVD_svTruncateUpdate (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {V : Matrix (Fin m) (Fin l) ℝ} {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ}
    {u : Fin m → ℝ} {V_Q W_Q : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ} {σ_Q : Fin (l + 1) → ℝ}
    (hU : U = V * Matrix.diagonal σ * Wᵀ) (hV : Vᵀ * M * V = 1) (hW : Wᵀ * W = 1)
    (hp : 0 < ipodResidualNorm hM V u)
    (hQ : IsCoreWeightedSVD 1 (ipodQRMatrix hM V σ u) V_Q σ_Q W_Q) :
    let V_next := appendCol V (ipodUnitResidual hM V u) * svTruncateCols V_Q
    let σ_next := Fin.init σ_Q; let W_next := appendDiagId W 1 * svTruncateCols W_Q
    let U_tilde := V_next * Matrix.diagonal σ_next * W_nextᵀ
    IsCoreWeightedSVD M U_tilde V_next σ_next W_next ∧
      (weightedMatrixOp hM (appendCol U u - U_tilde)).hilbertSchmidtNorm = σ_Q (Fin.last l) := by
  intro V_next σ_next W_next U_tilde
  have hexact := isCoreWeightedSVD_exactUpdate hM hU hV hW hp hQ
  have hV_eq : V_next = svTruncateCols (appendCol V (ipodUnitResidual hM V u) * V_Q) :=
    mul_svTruncateCols _ _
  have hW_eq : W_next = svTruncateCols (appendDiagId W 1 * W_Q) := mul_svTruncateCols _ _
  have hU_eq : U_tilde = svTruncateMatrix (appendCol V (ipodUnitResidual hM V u) * V_Q)
      σ_Q (appendDiagId W 1 * W_Q) := by dsimp [U_tilde]; rw [hV_eq, hW_eq, ← svTruncateMatrix_def]
  rw [hU_eq, hV_eq, hW_eq]
  exact ⟨isCoreWeightedSVD_svTruncate hexact, hilbertSchmidtNorm_sub_svTruncate hM hexact⟩

/-- Single-step iPOD compression transition covering exact, `p`-truncation, and `SV`-truncation. -/
inductive IPODStep (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef)
    (U_tilde_j : Matrix (Fin m) (Fin j) ℝ) (V_j : Matrix (Fin m) (Fin r) ℝ)
    (u : Fin m → ℝ) (U_tilde_next : Matrix (Fin m) (Fin (j + 1)) ℝ) (stepErr : ℝ) : Prop where
  /-- Exact update (`stepErr = 0`). -/
  | exact (hU : U_tilde_next = appendCol U_tilde_j u) (herr : stepErr = 0)
  /-- `p`-truncation update (`stepErr = ipodResidualNorm hM V_j u`). -/
  | pTruncate (hV : V_jᵀ * M * V_j = 1)
      (hU : U_tilde_next = appendCol U_tilde_j ((V_j * (V_jᵀ * M)) *ᵥ u))
      (herr : stepErr = ipodResidualNorm hM V_j u)
  /-- `SV`-truncation update (`stepErr = σ' (Fin.last l)`). -/
  | svTruncate {l : ℕ} (V' : Matrix (Fin m) (Fin (l + 1)) ℝ) (σ' : Fin (l + 1) → ℝ)
      (W' : Matrix (Fin (j + 1)) (Fin (l + 1)) ℝ)
      (hSVD : IsCoreWeightedSVD M (appendCol U_tilde_j u) V' σ' W')
      (hU : U_tilde_next = svTruncateMatrix V' σ' W') (herr : stepErr = σ' (Fin.last l))

/-- Incremental iPOD data compression error estimate `‖[U_j  u] - U_tilde_next‖_HS ≤ ε_j + stepErr`
when `‖U_j - U_tilde_j‖_HS ≤ ε_j`. -/
theorem hilbertSchmidtNorm_sub_ipodStep_le (hM : M.PosDef)
    {U_j U_tilde_j : Matrix (Fin m) (Fin j) ℝ} {V_j : Matrix (Fin m) (Fin r) ℝ} {u : Fin m → ℝ}
    {U_tilde_next : Matrix (Fin m) (Fin (j + 1)) ℝ} {ε_j stepErr : ℝ}
    (hε : (weightedMatrixOp hM (U_j - U_tilde_j)).hilbertSchmidtNorm ≤ ε_j)
    (hStep : IPODStep M hM U_tilde_j V_j u U_tilde_next stepErr) :
    (weightedMatrixOp hM (appendCol U_j u - U_tilde_next)).hilbertSchmidtNorm ≤ ε_j + stepErr := by
  have htri := hilbertSchmidtNorm_weightedMatrixOp_sub_triangle hM
    (appendCol U_j u) (appendCol U_tilde_j u) U_tilde_next
  have hleft : (weightedMatrixOp hM (appendCol U_j u - appendCol U_tilde_j u)).hilbertSchmidtNorm =
      (weightedMatrixOp hM (U_j - U_tilde_j)).hilbertSchmidtNorm := by
    rw [← appendCol_sub, sub_self, hilbertSchmidtNorm_appendCol_zero]
  have hright : (weightedMatrixOp hM (appendCol U_tilde_j u - U_tilde_next)).hilbertSchmidtNorm =
      stepErr := by
    rcases hStep with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨V', σ', W', hSVD, rfl, rfl⟩
    · simp
    · exact hilbertSchmidtNorm_sub_pTruncate hM U_tilde_j V_j u
    · exact hilbertSchmidtNorm_sub_svTruncate hM hSVD
  linarith

/-- Multi-step iPOD trajectory error bound `‖U - U_tilde n‖_HS ≤ ∑ j, stepErr j`. -/
theorem hilbertSchmidtNorm_sub_ipodChain_le (hM : M.PosDef) (U : Matrix (Fin m) (Fin n) ℝ)
    (U_tilde : (k : ℕ) → Matrix (Fin m) (Fin k) ℝ)
    {rk : ℕ → ℕ} (V : (k : ℕ) → Matrix (Fin m) (Fin (rk k)) ℝ) (stepErr : Fin n → ℝ)
    (hSteps : ∀ j : Fin n,
      IPODStep M hM (U_tilde j.1) (V j.1) (fun i ↦ U i j) (U_tilde (j.1 + 1)) (stepErr j)) :
    (weightedMatrixOp hM (U - U_tilde n)).hilbertSchmidtNorm ≤ ∑ j : Fin n, stepErr j := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      (weightedMatrixOp hM (takeCols U k hk - U_tilde k)).hilbertSchmidtNorm ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), stepErr j := by
    intro k hk; induction k with
    | zero =>
      rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < 0), stepErr j) = 0 by simp]
      exact (hilbertSchmidtNorm_weightedMatrixOp_fin_zero hM _).le
    | succ k ih =>
      let j : Fin n := ⟨k, hk⟩
      have hbound := hilbertSchmidtNorm_sub_ipodStep_le hM (ih (Nat.le_of_succ_le hk)) (hSteps j)
      rw [← takeCols_succ U hk] at hbound
      have hfilter : Finset.univ.filter (fun c : Fin n ↦ c.1 < k + 1) =
          insert j (Finset.univ.filter (fun c : Fin n ↦ c.1 < k)) := by
        ext c; simp [j, Fin.ext_iff]; omega
      rw [hfilter, Finset.sum_insert (by simp [j]), add_comm (stepErr j)]; exact hbound
  have hn := hpref n le_rfl
  rwa [takeCols_self, Finset.filter_true_of_mem fun j _ ↦ j.2] at hn

/-- Accumulated `e_p + e_sv` bound `‖U - U_tilde n‖_HS ≤ (∑ j, ep j) + (∑ j, esv j)`. -/
theorem hilbertSchmidtNorm_sub_ipodChain_split_le (hM : M.PosDef) (U : Matrix (Fin m) (Fin n) ℝ)
    (U_tilde : (k : ℕ) → Matrix (Fin m) (Fin k) ℝ)
    {rk : ℕ → ℕ} (V : (k : ℕ) → Matrix (Fin m) (Fin (rk k)) ℝ) (ep esv : Fin n → ℝ)
    (hSteps : ∀ j : Fin n, IPODStep M hM (U_tilde j.1) (V j.1) (fun i ↦ U i j)
      (U_tilde (j.1 + 1)) (ep j + esv j)) :
    (weightedMatrixOp hM (U - U_tilde n)).hilbertSchmidtNorm ≤
      (∑ j : Fin n, ep j) + ∑ j : Fin n, esv j := by
  rw [← Finset.sum_add_distrib]
  exact hilbertSchmidtNorm_sub_ipodChain_le hM U U_tilde V (fun j ↦ ep j + esv j) hSteps

/-- Energy capture ratio `√(‖U_tilde‖_HS^2 / ‖U‖_HS^2)` between compressed and exact data. -/
noncomputable def ipodEnergyRatio (hM : M.PosDef) (U U_tilde : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  √((weightedMatrixOp hM U_tilde).hilbertSchmidtNorm ^ 2 /
    (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2)

theorem ipodEnergyRatio_def (hM : M.PosDef) (U U_tilde : Matrix (Fin m) (Fin n) ℝ) :
    ipodEnergyRatio hM U U_tilde = √((weightedMatrixOp hM U_tilde).hilbertSchmidtNorm ^ 2 /
      (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2) := rfl

/-- Any nonzero matrix `U` has strictly positive `M`-weighted Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_weightedMatrixOp_pos_of_ne_zero (hM : M.PosDef)
    {U : Matrix (Fin m) (Fin n) ℝ} (hU : U ≠ 0) :
    0 < (weightedMatrixOp hM U).hilbertSchmidtNorm := by
  have hex : ∃ (i : Fin m) (k : Fin n), U i k ≠ 0 := by
    by_contra hall; push Not at hall; exact hU (Matrix.ext hall)
  obtain ⟨i, k, hik⟩ := hex
  have hcol_ne : (WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM) ≠ 0 := fun h0 ↦
    hik (congrFun (congrArg WeightedEuclidean.toVec h0) i)
  have hcol_pos : 0 < (Uᵀ k) ⬝ᵥ M *ᵥ (Uᵀ k) := by
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hcol_ne)
    rwa [WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec] at hp
  have hnn (c : Fin n) : 0 ≤ (Uᵀ c) ⬝ᵥ M *ᵥ (Uᵀ c) := by
    have h := sq_nonneg ‖(WeightedEuclidean.ofVec (Uᵀ c) : WeightedEuclidean M hM)‖
    rwa [WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec] at h
  have hsq_pos : 0 < (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 := by
    rw [sq_hilbertSchmidtNorm_weightedMatrixOp]
    exact hcol_pos.trans_le (Finset.single_le_sum (fun c _ ↦ hnn c) (Finset.mem_univ k))
  exact lt_of_le_of_ne (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) fun h0 ↦ by
    rw [← h0] at hsq_pos; norm_num at hsq_pos

/-- Incremental energy capture ratio identities when `U ≠ 0`. -/
theorem ipodEnergyRatio_eq (hM : M.PosDef) {U U_tilde : Matrix (Fin m) (Fin n) ℝ}
    {V_tilde : Matrix (Fin m) (Fin s) ℝ} {σ_tilde : Fin s → ℝ} {W_tilde : Matrix (Fin n) (Fin s) ℝ}
    (hU : U ≠ 0) (hSVD : IsCoreWeightedSVD M U_tilde V_tilde σ_tilde W_tilde) :
    0 < (∑ k : Fin n, ‖(WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM)‖ ^ 2) ∧
      ipodEnergyRatio hM U U_tilde = (weightedMatrixOp hM U_tilde).hilbertSchmidtNorm /
        (weightedMatrixOp hM U).hilbertSchmidtNorm ∧
      ipodEnergyRatio hM U U_tilde = √((weightedMatrixOp hM U_tilde).hilbertSchmidtNorm ^ 2 /
        ∑ k : Fin n, ‖(WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM)‖ ^ 2) ∧
      ipodEnergyRatio hM U U_tilde = √((∑ i : Fin s, σ_tilde i ^ 2) /
        ∑ k : Fin n, ‖(WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM)‖ ^ 2) := by
  have hpos := hilbertSchmidtNorm_weightedMatrixOp_pos_of_ne_zero hM hU
  have hdenom : (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 =
      ∑ k : Fin n, ‖(WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM)‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm_weightedMatrixOp]
    exact Finset.sum_congr rfl fun k _ ↦ (WeightedEuclidean.norm_sq_eq _).symm
  refine ⟨hdenom ▸ sq_pos_of_pos hpos, ?_, by rw [ipodEnergyRatio_def, hdenom],
    by rw [ipodEnergyRatio_def, hdenom, hSVD.hilbertSchmidtNorm_sq_eq hM]⟩
  rw [ipodEnergyRatio_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _), Real.sqrt_sq hpos.le]

/-- Threshold-filtered energy capture ratio after `SV`-truncation. -/
theorem ipodEnergyRatio_svTruncate_eq_filter (hM : M.PosDef) {U U_cand : Matrix (Fin m) (Fin n) ℝ}
    {V' : Matrix (Fin m) (Fin (l + 1)) ℝ} {σ' : Fin (l + 1) → ℝ}
    {W' : Matrix (Fin n) (Fin (l + 1)) ℝ} {tol_sv : ℝ} (hU : U ≠ 0)
    (hSVD : IsCoreWeightedSVD M U_cand V' σ' W')
    (hkeep : ∀ i : Fin l, tol_sv ≤ σ' i.castSucc) (hdrop : σ' (Fin.last l) < tol_sv) :
    ipodEnergyRatio hM U (svTruncateMatrix V' σ' W') =
      √((∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ tol_sv ≤ σ' i), σ' i ^ 2) /
        ∑ k : Fin n, ‖(WeightedEuclidean.ofVec (Uᵀ k) : WeightedEuclidean M hM)‖ ^ 2) := by
  rw [(ipodEnergyRatio_eq hM hU (isCoreWeightedSVD_svTruncate hSVD)).2.2.2]; congr 2
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.init, not_le.mpr hdrop, reduceIte, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hkeep i]
end ErrorEstimates

section Witness

/-- Non-identity `2 × 2` positive definite weight matrix `M = diag(4, 9)`. -/
def witnessWeightMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]

theorem witnessWeightMatrix_def : witnessWeightMatrix = Matrix.diagonal ![4, 9] := rfl

/-- `witnessWeightMatrix` is positive definite. -/
theorem posDef_witnessWeightMatrix : witnessWeightMatrix.PosDef := by
  rw [witnessWeightMatrix_def]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- `witnessWeightMatrix` is distinct from the identity matrix. -/
theorem witnessWeightMatrix_ne_one : witnessWeightMatrix ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
  norm_num [witnessWeightMatrix_def] at h00

/-- Non-degenerate `Fin 2 × Fin 3` multi-step iPOD witness with `M = diag(4, 9) ≠ 1` exercising
exact, `p`-truncation (`e_p = 1 > 0`), and `SV`-truncation (`e_sv = 2 > 0`) updates with
`0 < ‖U - U_tilde 3‖_HS ≤ e_p + e_sv`. -/
theorem exists_ipodChain_finTwo_witness :
    ∃ (U : Matrix (Fin 2) (Fin 3) ℝ) (U_tilde : (k : ℕ) → Matrix (Fin 2) (Fin k) ℝ)
      (rk : ℕ → ℕ) (V : (k : ℕ) → Matrix (Fin 2) (Fin (rk k)) ℝ) (ep esv : Fin 3 → ℝ),
      witnessWeightMatrix ≠ 1 ∧
      (∀ j : Fin 3, IPODStep witnessWeightMatrix posDef_witnessWeightMatrix
        (U_tilde j.1) (V j.1) (fun i ↦ U i j) (U_tilde (j.1 + 1)) (ep j + esv j)) ∧
      0 < (∑ j : Fin 3, ep j) ∧ 0 < (∑ j : Fin 3, esv j) ∧
      0 < (weightedMatrixOp posDef_witnessWeightMatrix (U - U_tilde 3)).hilbertSchmidtNorm ∧
      (weightedMatrixOp posDef_witnessWeightMatrix (U - U_tilde 3)).hilbertSchmidtNorm ≤
        (∑ j : Fin 3, ep j) + ∑ j : Fin 3, esv j := by
  let U : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 3 / 2 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 / 3
  let V1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with | 0 => 1 / 2 | 1 => 0
  let U1 : Matrix (Fin 2) (Fin 1) ℝ := appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) (fun i ↦ U i 0)
  let U2 := appendCol U1 ((V1 * (V1ᵀ * witnessWeightMatrix)) *ᵥ fun i ↦ U i 1)
  let V' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
  let σ' : Fin 2 → ℝ := ![5, 2]
  let W' : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 / 5 | 0, 1 => 0 | 1, 0 => 3 / 5 | 1, 1 => 0 | 2, 0 => 0 | 2, 1 => 1
  let U3 : Matrix (Fin 2) (Fin 3) ℝ := svTruncateMatrix V' σ' W'
  let U_tilde : (k : ℕ) → Matrix (Fin 2) (Fin k) ℝ := fun k ↦ match k with
    | 0 => 0 | 1 => U1 | 2 => U2 | 3 => U3 | _ => 0
  let ep : Fin 3 → ℝ := ![0, 1, 0]; let esv : Fin 3 → ℝ := ![0, 0, 2]
  have hV1_orth : V1ᵀ * witnessWeightMatrix * V1 = 1 := by
    ext i k; rw [Subsingleton.elim i 0, Subsingleton.elim k 0]
    simp [V1, witnessWeightMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hp1 : ipodResidualNorm posDef_witnessWeightMatrix V1 (fun i ↦ U i 1) = 1 := by
    refine (sq_eq_sq₀ (ipodResidualNorm_nonneg _ _ _) zero_le_one).mp ?_
    have hres : ipodResidual witnessWeightMatrix V1 (fun i ↦ U i 1) = ![0, 1 / 3] := by
      ext i; fin_cases i <;> simp [V1, U, witnessWeightMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [ipodResidualNorm_def, WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec, hres]
    simp [witnessWeightMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hSVD2 : IsCoreWeightedSVD witnessWeightMatrix (appendCol U2 (fun i ↦ U i 2)) V' σ' W' := by
    refine ⟨?_, ?_, ?_, fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [σ']; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [σ']⟩
    · ext i k; refine Fin.lastCases ?_ (fun c ↦ ?_) k
      · rw [appendCol_last]
        fin_cases i <;> simp [U, V', σ', W', Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      · rw [appendCol_castSucc]; refine Fin.lastCases ?_ (fun c₀ ↦ ?_) c
        · dsimp only [U2]; rw [appendCol_last]
          fin_cases i <;> simp [U, V1, witnessWeightMatrix_def, V', σ', W', Matrix.mulVec,
            dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
        · rw [Subsingleton.elim c₀ 0]; dsimp only [U2, U1]
          rw [appendCol_castSucc, show (0 : Fin 1) = Fin.last 0 from rfl, appendCol_last]
          fin_cases i <;> simp [U, V', σ', W', Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i k
      (fin_cases i <;> fin_cases k <;>
        simp [V', witnessWeightMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [W', Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hSteps : ∀ j : Fin 3, IPODStep witnessWeightMatrix posDef_witnessWeightMatrix
      (U_tilde j.1) V1 (fun i ↦ U i j) (U_tilde (j.1 + 1)) (ep j + esv j) := fun j ↦ by
    fin_cases j
    exacts [IPODStep.exact rfl (by simp [ep, esv]),
      IPODStep.pTruncate hV1_orth rfl (by simp [ep, esv, hp1]),
      IPODStep.svTruncate V' σ' W' hSVD2 rfl (by simp [ep, esv, σ'])]
  have hdiff_ne : U - U_tilde 3 ≠ 0 := fun h0 ↦ by
    have h12 := congrArg (fun A : Matrix (Fin 2) (Fin 3) ℝ ↦ A 1 2) h0
    simp [U, U_tilde, U3, svTruncateMatrix_def, svTruncateCols_def, V', σ', W',
      Matrix.mul_apply] at h12
  refine ⟨U, U_tilde, fun _ ↦ 1, fun _ ↦ V1, ep, esv, witnessWeightMatrix_ne_one, hSteps, ?_, ?_,
    hilbertSchmidtNorm_weightedMatrixOp_pos_of_ne_zero posDef_witnessWeightMatrix hdiff_ne,
    hilbertSchmidtNorm_sub_ipodChain_split_le posDef_witnessWeightMatrix U U_tilde
      (fun _ ↦ V1) ep esv hSteps⟩ <;> simp [ep, esv, Fin.sum_univ_three]
end Witness

end Papers.arxiv_2404_09323.IncrementalPOD
