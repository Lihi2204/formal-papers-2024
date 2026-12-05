module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmela Scalone, Lukas Einkemmer, Jonas
   Kusch, Ryan G. McClarren, "A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization
   Algorithm for Fission Criticality Problems", arXiv:2409.14938,
   https://arxiv.org/abs/2409.14938, DOI: https://doi.org/10.1007/s10915-025-02907-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14938.LowRankPower
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung

/-!
# Rank-Adaptive Dynamical Low-Rank Power Method (`CR` and `Algorithm 1`)

Formalization of Section 2 (*Rank adaptive low-rank power method*), `Algorithm 1`, the singular
value tail truncation criterion `\label{rt}`, Remarks 1–2, and Section 3.2 monotone rank control
of Scalone, Einkemmer, Kusch, and McClarren, *A multi-fidelity adaptive dynamical low-rank based
optimization algorithm for fission criticality problems*
(`template.tex`, lines 391–480 and 529–531).

## Main declarations

* **Column concatenation & range-preserving thin QR (`CR` Steps 1–2)**: `concatCols`,
  `leftColEmb`, `rightColEmb`, `concatCols_mul_left_basis`, `concatCols_mul_right_basis`,
  `crBasisX`, `crBasisW`, `isOrthonormalCols_crBasisX`, `isOrthonormalCols_crBasisW`,
  `crOverlapM`, `crOverlapN`, `crBasisX_mul_crOverlapM`, `crBasisW_mul_crOverlapN`,
  `lowRankEval_crBasis_lift`.
* **Augmented S-step (`CR` Step 3)**: `crAugSeed`, `IsCRSStepSol`, `isCRSStepSol_iff_expanded`,
  `existsUnique_crSStepSol`, `crSStepSol_ne_zero_of_rhs_ne_zero`.
* **SVD truncation, tail criterion `\label{rt}`, & normalization (`CR` Steps 4–5)**:
  `svdTruncLeftFactor`, `svdTruncRightFactor`, `svdTruncDiagCore`,
  `isOrthonormalCols_svdTruncLeftFactor`, `isOrthonormalCols_svdTruncRightFactor`,
  `isOrthonormalCols_mul_of_isOrthonormalCols`, `lowRankEval_crTrunc_eq_svdTrunc`,
  `rank_lowRankEval_crTrunc_le`, `SatisfiesSingularTailTol`,
  `frobeniusNorm_sq_sub_crTrunc_eq`, `frobeniusNorm_sq_sub_crTrunc_le_of_tailTol`,
  `frobeniusNorm_crTrunc_normalizeCore_eq_one`.
* **Outer iteration (`Algorithm 1`) & Remarks 1–2**: `adaptiveTol`, `adaptiveTol_nonneg`,
  `adaptiveTol_antitone`, `adaptiveTol_eq_pow_mul`, `exists_adaptiveTol_le_target`,
  `adaptiveTol_eq_of_le`, `fixedIncrementRank`, `fixedIncrementRank_monotone`,
  `fixedIncrementRank_strictMono`, `monotoneRankStep`, `MonotoneRankControl`,
  `monotoneRankControl_nat_rec`, `cr_augmented_sStep_dim_le`, `cr_augmented_sStep_dim_lt`.
* **Concrete `Fin 4 × Fin 4` execution witness**: `exists_fin_four_cr_step_witness`.

## Source correspondence

Corresponds to `template.tex`, Section 2 (`lines 391–480`,
including `Algorithm 1`, `CR` Steps 1–5, and Remarks 1–2) and Section 3.2
(`lines 529–531`, monotone rank enforcement).
-/

public section

namespace Papers.arxiv_2409_14938

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Column concatenation and range-preserving thin QR (`CR` Steps 1–2) -/

section ConcatAndQR

/-- Horizontal column concatenation `[A, B]` of `A ∈ ℝ^{m × r₁}` and `B ∈ ℝ^{m × r₂}`. -/
@[expose] def concatCols {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) : Matrix (Fin m) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j

/-- Definitional expansion of `Papers.arxiv_2409_14938.concatCols`. -/
theorem concatCols_def {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    concatCols A B =
      Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j := rfl
@[simp, grind =]
theorem concatCols_apply {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j : Fin (r₁ + r₂)) :
    concatCols A B i j = Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j := rfl
@[grind =]
theorem concatCols_apply_castAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j₁ : Fin r₁) :
    concatCols A B i (Fin.castAdd r₂ j₁) = A i j₁ := by
  rw [concatCols_apply, Fin.addCases_left]
@[grind =]
theorem concatCols_apply_natAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j₂ : Fin r₂) :
    concatCols A B i (Fin.natAdd r₁ j₂) = B i j₂ := by
  rw [concatCols_apply, Fin.addCases_right]

/-- Left canonical block selector `[I_{r₁}; 0] ∈ ℝ^{(r₁ + r₂) × r₁}`. -/
@[expose] def leftColEmb (r₁ r₂ : ℕ) : Matrix (Fin (r₁ + r₂)) (Fin r₁) ℝ :=
  Matrix.of fun j j₁ ↦ if j = Fin.castAdd r₂ j₁ then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2409_14938.leftColEmb`. -/
theorem leftColEmb_def (r₁ r₂ : ℕ) :
    leftColEmb r₁ r₂ = Matrix.of fun j j₁ ↦ if j = Fin.castAdd r₂ j₁ then 1 else 0 := rfl
@[simp, grind =]
theorem leftColEmb_apply (r₁ r₂ : ℕ) (j : Fin (r₁ + r₂)) (j₁ : Fin r₁) :
    leftColEmb r₁ r₂ j j₁ = if j = Fin.castAdd r₂ j₁ then 1 else 0 := rfl

/-- Right canonical block selector `[0; I_{r₂}] ∈ ℝ^{(r₁ + r₂) × r₂}`. -/
@[expose] def rightColEmb (r₁ r₂ : ℕ) : Matrix (Fin (r₁ + r₂)) (Fin r₂) ℝ :=
  Matrix.of fun j j₂ ↦ if j = Fin.natAdd r₁ j₂ then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2409_14938.rightColEmb`. -/
theorem rightColEmb_def (r₁ r₂ : ℕ) :
    rightColEmb r₁ r₂ = Matrix.of fun j j₂ ↦ if j = Fin.natAdd r₁ j₂ then 1 else 0 := rfl
@[simp, grind =]
theorem rightColEmb_apply (r₁ r₂ : ℕ) (j : Fin (r₁ + r₂)) (j₂ : Fin r₂) :
    rightColEmb r₁ r₂ j j₂ = if j = Fin.natAdd r₁ j₂ then 1 else 0 := rfl

/-- Extracting the left block of `[A, B]` recovers `A`: `concatCols A B * leftColEmb r₁ r₂ = A`. -/
theorem concatCols_mul_left_basis {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    concatCols A B * leftColEmb r₁ r₂ = A := by
  ext i j₁
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd r₂ j₁)
    (fun j _ hj ↦ by rw [leftColEmb_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    leftColEmb_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
    concatCols_apply_castAdd]

/-- Extracting the right block of `[A, B]` recovers `B`: `concatCols A B * rightColEmb r₁ r₂ = B`.
-/
theorem concatCols_mul_right_basis {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    concatCols A B * rightColEmb r₁ r₂ = B := by
  ext i j₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.natAdd r₁ j₂)
    (fun j _ hj ↦ by rw [rightColEmb_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    rightColEmb_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
    concatCols_apply_natAdd]

/-- Augmented spatial orthonormal basis `\widetilde{X}^{n+1} ∈ ℝ^{Nx × (r + r)}` from thin QR of
`[K^{n+1}, X^n]` (`CR` Step 1, `template.tex`, line 436). -/
@[expose] noncomputable def crBasisX {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) : Matrix (Fin Nx) (Fin (r + r)) ℝ :=
  thinQRQ (by omega : r + r ≤ Nx) (concatCols Knext Xcur)

/-- Definitional expansion of `Papers.arxiv_2409_14938.crBasisX`. -/
theorem crBasisX_def {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    crBasisX hrNx Knext Xcur = thinQRQ (by omega : r + r ≤ Nx) (concatCols Knext Xcur) := rfl
@[simp, grind =]
theorem crBasisX_apply {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    crBasisX hrNx Knext Xcur = thinQRQ (by omega : r + r ≤ Nx) (concatCols Knext Xcur) := rfl

/-- Augmented energy-group orthonormal basis `\widetilde{W}^{n+1} ∈ ℝ^{G × (r + r)}` from thin QR
of `[L^{n+1}, W^n]` (`CR` Step 2, `template.tex`, line 439). -/
@[expose] noncomputable def crBasisW {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) : Matrix (Fin G) (Fin (r + r)) ℝ :=
  thinQRQ (by omega : r + r ≤ G) (concatCols Lnext Wcur)

/-- Definitional expansion of `Papers.arxiv_2409_14938.crBasisW`. -/
theorem crBasisW_def {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    crBasisW hrG Lnext Wcur = thinQRQ (by omega : r + r ≤ G) (concatCols Lnext Wcur) := rfl
@[simp, grind =]
theorem crBasisW_apply {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    crBasisW hrG Lnext Wcur = thinQRQ (by omega : r + r ≤ G) (concatCols Lnext Wcur) := rfl

/-- The augmented spatial basis `crBasisX hrNx Knext Xcur` has orthonormal columns. -/
theorem isOrthonormalCols_crBasisX {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    (crBasisX hrNx Knext Xcur).IsOrthonormalCols :=
  (thinQR_spec (by omega : r + r ≤ Nx) (concatCols Knext Xcur)).1

/-- The augmented energy-group basis `crBasisW hrG Lnext Wcur` has orthonormal columns. -/
theorem isOrthonormalCols_crBasisW {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    (crBasisW hrG Lnext Wcur).IsOrthonormalCols :=
  (thinQR_spec (by omega : r + r ≤ G) (concatCols Lnext Wcur)).1

/-- Spatial overlap matrix `M = \widetilde{X}^{n+1, T} X^n ∈ ℝ^{(r + r) × r}` (`CR` Step 1). -/
@[expose] noncomputable def crOverlapM {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) : Matrix (Fin (r + r)) (Fin r) ℝ :=
  (crBasisX hrNx Knext Xcur)ᵀ * Xcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.crOverlapM`. -/
theorem crOverlapM_def {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    crOverlapM hrNx Knext Xcur = (crBasisX hrNx Knext Xcur)ᵀ * Xcur := rfl
@[simp, grind =]
theorem crOverlapM_apply {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    crOverlapM hrNx Knext Xcur = (crBasisX hrNx Knext Xcur)ᵀ * Xcur := rfl

/-- Energy-group overlap matrix `N = \widetilde{W}^{n+1, T} W^n ∈ ℝ^{(r + r) × r}` (`CR` Step 2). -/
@[expose] noncomputable def crOverlapN {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) : Matrix (Fin (r + r)) (Fin r) ℝ :=
  (crBasisW hrG Lnext Wcur)ᵀ * Wcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.crOverlapN`. -/
theorem crOverlapN_def {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    crOverlapN hrG Lnext Wcur = (crBasisW hrG Lnext Wcur)ᵀ * Wcur := rfl
@[simp, grind =]
theorem crOverlapN_apply {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    crOverlapN hrG Lnext Wcur = (crBasisW hrG Lnext Wcur)ᵀ * Wcur := rfl

/-- **Exact spatial basis lifting**: `\widetilde{X}^{n+1} M = X^n`. -/
theorem crBasisX_mul_crOverlapM {Nx r : ℕ} (hrNx : 2 * r ≤ Nx)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    crBasisX hrNx Knext Xcur * crOverlapM hrNx Knext Xcur = Xcur := by
  have hqr := (thinQR_spec (by omega : r + r ≤ Nx) (concatCols Knext Xcur)).2.2.2.1
  have horth := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_crBasisX hrNx Knext Xcur)
  set Xtilde := crBasisX hrNx Knext Xcur
  set R := thinQRR (by omega : r + r ≤ Nx) (concatCols Knext Xcur)
  have hX : Xcur = Xtilde * (R * rightColEmb r r) := by
    calc Xcur = concatCols Knext Xcur * rightColEmb r r := (concatCols_mul_right_basis _ _).symm
      _ = (Xtilde * R) * rightColEmb r r := congrArg (· * rightColEmb r r) hqr
      _ = Xtilde * (R * rightColEmb r r) := Matrix.mul_assoc _ _ _
  have hM : crOverlapM hrNx Knext Xcur = R * rightColEmb r r := by
    calc crOverlapM hrNx Knext Xcur = Xtildeᵀ * Xcur := rfl
      _ = Xtildeᵀ * (Xtilde * (R * rightColEmb r r)) := by rw [hX]
      _ = (Xtildeᵀ * Xtilde) * (R * rightColEmb r r) := (Matrix.mul_assoc _ _ _).symm
      _ = R * rightColEmb r r := by rw [horth, Matrix.one_mul]
  rw [hM, ← hX]

/-- **Exact energy-group basis lifting**: `\widetilde{W}^{n+1} N = W^n`. -/
theorem crBasisW_mul_crOverlapN {G r : ℕ} (hrG : 2 * r ≤ G)
    (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    crBasisW hrG Lnext Wcur * crOverlapN hrG Lnext Wcur = Wcur := by
  have hqr := (thinQR_spec (by omega : r + r ≤ G) (concatCols Lnext Wcur)).2.2.2.1
  have horth := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_crBasisW hrG Lnext Wcur)
  set Wtilde := crBasisW hrG Lnext Wcur
  set R := thinQRR (by omega : r + r ≤ G) (concatCols Lnext Wcur)
  have hW : Wcur = Wtilde * (R * rightColEmb r r) := by
    calc Wcur = concatCols Lnext Wcur * rightColEmb r r := (concatCols_mul_right_basis _ _).symm
      _ = (Wtilde * R) * rightColEmb r r := congrArg (· * rightColEmb r r) hqr
      _ = Wtilde * (R * rightColEmb r r) := Matrix.mul_assoc _ _ _
  have hN : crOverlapN hrG Lnext Wcur = R * rightColEmb r r := by
    calc crOverlapN hrG Lnext Wcur = Wtildeᵀ * Wcur := rfl
      _ = Wtildeᵀ * (Wtilde * (R * rightColEmb r r)) := by rw [hW]
      _ = (Wtildeᵀ * Wtilde) * (R * rightColEmb r r) := (Matrix.mul_assoc _ _ _).symm
      _ = R * rightColEmb r r := by rw [horth, Matrix.one_mul]
  rw [hN, ← hW]

/-- **Exact low-rank representation lifting** (`CR` Steps 1–3): representing `S = M S^n N^T` in
the augmented bases `(\widetilde{X}^{n+1}, \widetilde{W}^{n+1})` reproduces `X^n S^n W^{n,T}`
without truncation error. -/
theorem lowRankEval_crBasis_lift {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    lowRankEval (crBasisX hrNx Knext Xcur)
      (crOverlapM hrNx Knext Xcur * Scur * (crOverlapN hrG Lnext Wcur)ᵀ)
      (crBasisW hrG Lnext Wcur) = lowRankEval Xcur Scur Wcur := by
  calc lowRankEval (crBasisX hrNx Knext Xcur)
        (crOverlapM hrNx Knext Xcur * Scur * (crOverlapN hrG Lnext Wcur)ᵀ)
        (crBasisW hrG Lnext Wcur)
      = ((crBasisX hrNx Knext Xcur * crOverlapM hrNx Knext Xcur) * Scur) *
          ((crOverlapN hrG Lnext Wcur)ᵀ * (crBasisW hrG Lnext Wcur)ᵀ) := by
          rw [lowRankEval_apply]; simp only [Matrix.mul_assoc]
    _ = (Xcur * Scur) * (crBasisW hrG Lnext Wcur * crOverlapN hrG Lnext Wcur)ᵀ := by
          rw [crBasisX_mul_crOverlapM, ← Matrix.transpose_mul]
    _ = lowRankEval Xcur Scur Wcur := by
          rw [crBasisW_mul_crOverlapN, lowRankEval_apply]

end ConcatAndQR

/-! ### 2. Augmented S-step on the concatenated orthonormal bases (`CR` Step 3) -/

section AugmentedSStep

/-- Augmented S-step seed matrix `S = M S^n N^T ∈ ℝ^{(r + r) × (r + r)}` (`CR` Step 3,
`template.tex`, line 442). -/
@[expose] noncomputable def crAugSeed {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin (r + r)) (Fin (r + r)) ℝ :=
  crOverlapM hrNx Knext Xcur * Scur * (crOverlapN hrG Lnext Wcur)ᵀ

/-- Definitional expansion of `Papers.arxiv_2409_14938.crAugSeed`. -/
theorem crAugSeed_def {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur =
      crOverlapM hrNx Knext Xcur * Scur * (crOverlapN hrG Lnext Wcur)ᵀ := rfl
@[simp, grind =]
theorem crAugSeed_apply {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur =
      crOverlapM hrNx Knext Xcur * Scur * (crOverlapN hrG Lnext Wcur)ᵀ := rfl

/-- **Augmented S-step equation** (`CR` Step 3, `template.tex`, lines 440–442) on the
`(r + r) × (r + r)` concatenated orthonormal bases `(crBasisX, crBasisW)`. -/
@[expose] def IsCRSStepSol {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat] {Nx G r : ℕ}
    (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ)
    (Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) : Prop :=
  IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat
    (crBasisX hrNx Knext Xcur) (crBasisX hrNx Knext Xcur)
    (crBasisW hrG Lnext Wcur) (crBasisW hrG Lnext Wcur)
    (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur) Shat

/-- Definitional expansion of `Papers.arxiv_2409_14938.IsCRSStepSol`. -/
theorem isCRSStepSol_def {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat] {Nx G r : ℕ}
    (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ)
    (Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) :
    IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat Knext Xcur Lnext Wcur Scur Shat ↔
      IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat
        (crBasisX hrNx Knext Xcur) (crBasisX hrNx Knext Xcur)
        (crBasisW hrG Lnext Wcur) (crBasisW hrG Lnext Wcur)
        (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur) Shat := Iff.rfl
@[simp, grind =]
theorem isCRSStepSol_iff {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat] {Nx G r : ℕ}
    (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ)
    (Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) :
    IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat Knext Xcur Lnext Wcur Scur Shat ↔
      IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat
        (crBasisX hrNx Knext Xcur) (crBasisX hrNx Knext Xcur)
        (crBasisW hrG Lnext Wcur) (crBasisW hrG Lnext Wcur)
        (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur) Shat := Iff.rfl

/-- Explicit projected multiterm Sylvester equation characterizing `IsCRSStepSol`
(`template.tex`, lines 441–442). -/
theorem isCRSStepSol_iff_expanded {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat]
    {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ)
    (Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) :
    IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat Knext Xcur Lnext Wcur Scur Shat ↔
      lossSysOp (fun p ↦ projOp (crBasisX hrNx Knext Xcur) (Dmat p))
          (fun p ↦ projOp (crBasisW hrG Lnext Wcur) (Mmat p))
          (fun ℓ ↦ projOp (crBasisX hrNx Knext Xcur) (ρMat ℓ))
          (fun ℓ ↦ projOp (crBasisW hrG Lnext Wcur) (sigmaMat ℓ)) Shat =
        fissionSysOp (fun ℓ ↦ projOp (crBasisX hrNx Knext Xcur) (ρMat ℓ))
          (fun ℓ ↦ projOp (crBasisW hrG Lnext Wcur) (sigmaFMat ℓ))
          (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur) := by
  have hX := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_crBasisX hrNx Knext Xcur)
  have hW := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_crBasisW hrG Lnext Wcur)
  rw [isCRSStepSol_iff, isSStepSol_iff, sProj_apply, hX, hW, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Unique solvability of the augmented S-step** (`CR` Step 3): under strict Frobenius
positivity of `lossSysOp`, `IsCRSStepSol` admits a unique solution `\widehat{S}^{n+1}`. -/
theorem existsUnique_crSStepSol {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat]
    {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hPos : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    (Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Lnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    ∃! Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ,
      IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat Knext Xcur Lnext Wcur Scur Shat :=
  existsUnique_sStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos
    (isOrthonormalCols_crBasisX hrNx Knext Xcur) (crBasisX hrNx Knext Xcur)
    (isOrthonormalCols_crBasisW hrG Lnext Wcur) (crBasisW hrG Lnext Wcur)
    (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur)

/-- If the augmented S-step right-hand side is nonzero, then any solution `\widehat{S}^{n+1}` is
nonzero. -/
theorem crSStepSol_ne_zero_of_rhs_ne_zero {ιPair ιMat : Type*} [Fintype ιPair] [Fintype ιMat]
    {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {Knext Xcur : Matrix (Fin Nx) (Fin r) ℝ} {Lnext Wcur : Matrix (Fin G) (Fin r) ℝ}
    {Scur : Matrix (Fin r) (Fin r) ℝ} {Shat : Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    (hS : IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat Knext Xcur Lnext Wcur Scur Shat)
    (hrhs : fissionSysOp (fun ℓ ↦ projOp (crBasisX hrNx Knext Xcur) (ρMat ℓ))
      (fun ℓ ↦ projOp (crBasisW hrG Lnext Wcur) (sigmaFMat ℓ))
      (crAugSeed hrNx hrG Knext Xcur Lnext Wcur Scur) ≠ 0) : Shat ≠ 0 := by
  intro h0
  rw [isCRSStepSol_iff_expanded, h0, map_zero] at hS
  exact hrhs hS.symm

end AugmentedSStep

/-! ### 3. SVD truncation, singular-value tail criterion `\label{rt}`, and normalization -/

section SVDTruncation

/-- First `rNext` columns `P₁ ∈ ℝ^{m × rNext}` of left singular-vector matrix `P` (`CR` Step 4). -/
@[expose] def svdTruncLeftFactor {m rNext : ℕ} (hr : rNext ≤ m) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin rNext) ℝ :=
  Matrix.of fun i j ↦ P i (Fin.castLE hr j)

/-- Definitional expansion of `Papers.arxiv_2409_14938.svdTruncLeftFactor`. -/
theorem svdTruncLeftFactor_def {m rNext : ℕ} (hr : rNext ≤ m) (P : Matrix (Fin m) (Fin m) ℝ) :
    svdTruncLeftFactor hr P = Matrix.of fun i j ↦ P i (Fin.castLE hr j) := rfl
@[simp, grind =]
theorem svdTruncLeftFactor_apply {m rNext : ℕ} (hr : rNext ≤ m) (P : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (j : Fin rNext) :
    svdTruncLeftFactor hr P i j = P i (Fin.castLE hr j) := rfl

/-- First `rNext` columns `Q₁ ∈ ℝ^{m × rNext}` of right singular-vector matrix `Q` (`CR` Step 4). -/
@[expose] def svdTruncRightFactor {m rNext : ℕ} (hr : rNext ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin rNext) ℝ :=
  Matrix.of fun i j ↦ Q i (Fin.castLE hr j)

/-- Definitional expansion of `Papers.arxiv_2409_14938.svdTruncRightFactor`. -/
theorem svdTruncRightFactor_def {m rNext : ℕ} (hr : rNext ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ) :
    svdTruncRightFactor hr Q = Matrix.of fun i j ↦ Q i (Fin.castLE hr j) := rfl
@[simp, grind =]
theorem svdTruncRightFactor_apply {m rNext : ℕ} (hr : rNext ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (j : Fin rNext) :
    svdTruncRightFactor hr Q i j = Q i (Fin.castLE hr j) := rfl

/-- Diagonal core matrix `\widetilde{S}^{n+1} = \mathrm{diag}(\sigma_0, \dots, \sigma_{rNext-1})`
of top `rNext` singular values (`CR` Step 4, `template.tex`, line 447). -/
@[expose] def svdTruncDiagCore {m rNext : ℕ} (hr : rNext ≤ m) (σ : Fin m → ℝ) :
    Matrix (Fin rNext) (Fin rNext) ℝ :=
  Matrix.diagonal fun j : Fin rNext ↦ σ (Fin.castLE hr j)

/-- Definitional expansion of `Papers.arxiv_2409_14938.svdTruncDiagCore`. -/
theorem svdTruncDiagCore_def {m rNext : ℕ} (hr : rNext ≤ m) (σ : Fin m → ℝ) :
    svdTruncDiagCore hr σ = Matrix.diagonal fun j : Fin rNext ↦ σ (Fin.castLE hr j) := rfl
@[simp, grind =]
theorem svdTruncDiagCore_apply {m rNext : ℕ} (hr : rNext ≤ m) (σ : Fin m → ℝ)
    (i j : Fin rNext) :
    svdTruncDiagCore hr σ i j = if i = j then σ (Fin.castLE hr i) else 0 := by
  rw [svdTruncDiagCore_def, Matrix.diagonal_apply]

/-- Over `ℝ`, membership in `unitary (Matrix (Fin m) (Fin m) ℝ)` implies `IsOrthonormalCols`. -/
theorem isOrthonormalCols_of_mem_unitary {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℝ)) : U.IsOrthonormalCols := by
  rw [isOrthonormalCols_iff_isUnitaryCols, Matrix.isUnitaryCols_iff]
  exact Unitary.star_mul_self_of_mem hU

/-- Selecting the first `rNext` columns of an orthonormal matrix `P` preserves column
orthonormality. -/
theorem isOrthonormalCols_svdTruncLeftFactor {m rNext : ℕ} (hr : rNext ≤ m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.IsOrthonormalCols) :
    (svdTruncLeftFactor hr P).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hP ⊢
  ext j₁ j₂
  have hij := congr_fun₂ hP (Fin.castLE hr j₁) (Fin.castLE hr j₂)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdTruncLeftFactor_apply,
    Matrix.one_apply, Fin.castLE_inj] using hij

/-- Selecting the first `rNext` columns of an orthonormal matrix `Q` preserves column
orthonormality. -/
theorem isOrthonormalCols_svdTruncRightFactor {m rNext : ℕ} (hr : rNext ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsOrthonormalCols) :
    (svdTruncRightFactor hr Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext j₁ j₂
  have hij := congr_fun₂ hQ (Fin.castLE hr j₁) (Fin.castLE hr j₂)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdTruncRightFactor_apply,
    Matrix.one_apply, Fin.castLE_inj] using hij

/-- Multiplying two matrices with orthonormal columns preserves column orthonormality. -/
theorem isOrthonormalCols_mul_of_isOrthonormalCols {Nx m rNext : ℕ}
    {Xtilde : Matrix (Fin Nx) (Fin m) ℝ} {P₁ : Matrix (Fin m) (Fin rNext) ℝ}
    (hX : Xtilde.IsOrthonormalCols) (hP₁ : P₁.IsOrthonormalCols) :
    (Xtilde * P₁).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hX hP₁ ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xtildeᵀ Xtilde P₁, hX,
    Matrix.one_mul, hP₁]

/-- **Truncated CR factorization equals `Matrix.svdTrunc`**:
`lowRankEval (Xtilde * P₁) (svdTruncDiagCore hr σ) (Wtilde * Q₁) =
Xtilde * Matrix.svdTrunc P σ' Q rNext * Wtildeᵀ`. -/
theorem lowRankEval_crTrunc_eq_svdTrunc {Nx G m rNext : ℕ} (hr : rNext ≤ m)
    (Xtilde : Matrix (Fin Nx) (Fin m) ℝ) (Wtilde : Matrix (Fin G) (Fin m) ℝ)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) :
    lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
      (Wtilde * svdTruncRightFactor hr Q) =
      Xtilde * Matrix.svdTrunc P
        (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) Q rNext *
        Wtildeᵀ := by
  have hinner : svdTruncLeftFactor hr P * svdTruncDiagCore hr σ * (svdTruncRightFactor hr Q)ᵀ =
      Matrix.svdTrunc P
        (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) Q rNext := by
    ext a b
    have hlhs : (svdTruncLeftFactor hr P * svdTruncDiagCore hr σ *
        (svdTruncRightFactor hr Q)ᵀ) a b =
        ∑ j : Fin rNext, P a (Fin.castLE hr j) * σ (Fin.castLE hr j) * Q b (Fin.castLE hr j) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hk ↦ by
          rw [svdTruncDiagCore_apply, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        svdTruncLeftFactor_apply, svdTruncDiagCore_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Matrix.transpose_apply, svdTruncRightFactor_apply]
    have hrhs : Matrix.svdTrunc P
        (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) Q rNext a b =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < rNext), P a i * σ i * Q b i := by
      rw [Matrix.svdTrunc_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_rectDiagonal_apply, Matrix.transpose_apply]
      split_ifs with h₁ h₂
      · rfl
      · simp
      · exact (h₁ ⟨i.2, by omega⟩).elim
      · simp
    rw [hlhs, hrhs]
    exact Finset.sum_bij (fun j _ ↦ Fin.castLE hr j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  calc lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
        (Wtilde * svdTruncRightFactor hr Q)
      = ((Xtilde * svdTruncLeftFactor hr P) * svdTruncDiagCore hr σ) *
          ((svdTruncRightFactor hr Q)ᵀ * Wtildeᵀ) := by
          rw [lowRankEval_apply, Matrix.transpose_mul]
    _ = (Xtilde * (svdTruncLeftFactor hr P * svdTruncDiagCore hr σ *
          (svdTruncRightFactor hr Q)ᵀ)) * Wtildeᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Xtilde * Matrix.svdTrunc P
          (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) Q rNext *
          Wtildeᵀ := by
          rw [hinner]

/-- Rank upper bound for the SVD-truncated CR iterate: its matrix rank is at most `rNext`. -/
theorem rank_lowRankEval_crTrunc_le {Nx G m rNext : ℕ} (hr : rNext ≤ m)
    (Xtilde : Matrix (Fin Nx) (Fin m) ℝ) (Wtilde : Matrix (Fin G) (Fin m) ℝ)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) :
    (lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
      (Wtilde * svdTruncRightFactor hr Q)).rank ≤ rNext :=
  rank_lowRankEval_le _ _ _

/-- **Singular-value tail truncation criterion `\label{rt}`** (`template.tex`, line 467):
`\sum_{j = r_{n+1} + 1}^{2r} \sigma_j^2 \le \varepsilon` (with `\varepsilon = \beta \Delta_n`). -/
@[expose] def SatisfiesSingularTailTol {m : ℕ} (σ : Fin m → ℝ) (rNext : ℕ) (ε : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ rNext ≤ (i : ℕ)), (σ i) ^ 2 ≤ ε

/-- Definitional expansion of `Papers.arxiv_2409_14938.SatisfiesSingularTailTol`. -/
theorem satisfiesSingularTailTol_def {m : ℕ} (σ : Fin m → ℝ) (rNext : ℕ) (ε : ℝ) :
    SatisfiesSingularTailTol σ rNext ε ↔
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ rNext ≤ (i : ℕ)), (σ i) ^ 2 ≤ ε := Iff.rfl
@[simp, grind =]
theorem satisfiesSingularTailTol_iff {m : ℕ} (σ : Fin m → ℝ) (rNext : ℕ) (ε : ℝ) :
    SatisfiesSingularTailTol σ rNext ε ↔
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ rNext ≤ (i : ℕ)), (σ i) ^ 2 ≤ ε := Iff.rfl

/-- **Exact squared Frobenius truncation error** of `CR` Step 4 when `Xtilde, Wtilde` have
orthonormal columns and `Shat = P * rectDiagonal m m σ * Qᴴ`. -/
theorem frobeniusNorm_sq_sub_crTrunc_eq {Nx G m rNext : ℕ} (hr : rNext ≤ m)
    {Xtilde : Matrix (Fin Nx) (Fin m) ℝ} {Wtilde : Matrix (Fin G) (Fin m) ℝ}
    (hXtilde : Xtilde.IsOrthonormalCols) (hWtilde : Wtilde.IsOrthonormalCols)
    {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ unitary (Matrix (Fin m) (Fin m) ℝ)) (hQ : Q ∈ unitary (Matrix (Fin m) (Fin m) ℝ))
    {Shat : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ}
    (hShat : Shat = P * Matrix.rectDiagonal m m
      (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) * Qᴴ) :
    ‖lowRankEval Xtilde Shat Wtilde -
      lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
        (Wtilde * svdTruncRightFactor hr Q)‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ rNext ≤ (i : ℕ)), (σ i) ^ 2 := by
  have hdiff : lowRankEval Xtilde Shat Wtilde -
      lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
        (Wtilde * svdTruncRightFactor hr Q) =
      lowRankEval Xtilde (Shat - Matrix.svdTrunc P
        (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) Q rNext) Wtilde := by
    rw [lowRankEval_crTrunc_eq_svdTrunc hr, lowRankEval_apply, lowRankEval_apply,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hEY := Matrix.frobenius_norm_sq_sub_svdTrunc_eq hP hQ hShat rNext
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hEY
  rw [hdiff, frobeniusNorm_lowRankEval_eq hXtilde hWtilde, hEY]
  exact Finset.sum_bij
    (fun (i : Fin (min m m)) _ ↦ (⟨i, by omega⟩ : Fin m))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun (j : Fin m) hj ↦ ⟨(⟨j, by omega⟩ : Fin (min m m)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Eckart–Young Frobenius error bound under `\label{rt}`**: if
`SatisfiesSingularTailTol σ rNext ε` holds (e.g. `ε = β * |kCur - kPrev|`), then the squared
Frobenius truncation error is at most `ε`. -/
theorem frobeniusNorm_sq_sub_crTrunc_le_of_tailTol {Nx G m rNext : ℕ} (hr : rNext ≤ m)
    {Xtilde : Matrix (Fin Nx) (Fin m) ℝ} {Wtilde : Matrix (Fin G) (Fin m) ℝ}
    (hXtilde : Xtilde.IsOrthonormalCols) (hWtilde : Wtilde.IsOrthonormalCols)
    {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ unitary (Matrix (Fin m) (Fin m) ℝ)) (hQ : Q ∈ unitary (Matrix (Fin m) (Fin m) ℝ))
    {Shat : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ}
    (hShat : Shat = P * Matrix.rectDiagonal m m
      (fun i : Fin (min m m) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left m m)⟩) * Qᴴ)
    {ε : ℝ} (htail : SatisfiesSingularTailTol σ rNext ε) :
    ‖lowRankEval Xtilde Shat Wtilde -
      lowRankEval (Xtilde * svdTruncLeftFactor hr P) (svdTruncDiagCore hr σ)
        (Wtilde * svdTruncRightFactor hr Q)‖ ^ 2 ≤ ε :=
  (frobeniusNorm_sq_sub_crTrunc_eq hr hXtilde hWtilde hP hQ hShat).trans_le htail

/-- **Normalized CR output (`CR` Step 5, `template.tex`, lines 449–451)**: when `Stilde ≠ 0`,
`lowRankEval (Xtilde * P₁) (normalizeCore Stilde) (Wtilde * Q₁)` has unit Frobenius norm `1`. -/
theorem frobeniusNorm_crTrunc_normalizeCore_eq_one {Nx G m rNext : ℕ} (hr : rNext ≤ m)
    {Xtilde : Matrix (Fin Nx) (Fin m) ℝ} {Wtilde : Matrix (Fin G) (Fin m) ℝ}
    (hXtilde : Xtilde.IsOrthonormalCols) (hWtilde : Wtilde.IsOrthonormalCols)
    {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols)
    {σ : Fin m → ℝ} (hStilde : svdTruncDiagCore hr σ ≠ 0) :
    ‖lowRankEval (Xtilde * svdTruncLeftFactor hr P) (normalizeCore (svdTruncDiagCore hr σ))
      (Wtilde * svdTruncRightFactor hr Q)‖ = 1 :=
  frobeniusNorm_lowRankEval_normalizeCore
    (isOrthonormalCols_mul_of_isOrthonormalCols hXtilde
      (isOrthonormalCols_svdTruncLeftFactor hr hP))
    (isOrthonormalCols_mul_of_isOrthonormalCols hWtilde
      (isOrthonormalCols_svdTruncRightFactor hr hQ))
    hStilde

end SVDTruncation

/-! ### 4. Outer adaptive tolerance schedule (`Algorithm 1`) and monotone rank control -/

section OuterAlgorithm

/-- Outer tolerance sequence `\theta_n` of `Algorithm 1` (`\label{algorithm1}`,
`template.tex`, lines 397–409): `\theta_0` initially, multiplied by `\rho` while
`\theta_n > \theta`. -/
@[expose] noncomputable def adaptiveTol (θ₀ θ ρ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | n + 1 => if θ < adaptiveTol θ₀ θ ρ n then ρ * adaptiveTol θ₀ θ ρ n else adaptiveTol θ₀ θ ρ n

/-- Value of `adaptiveTol` at outer stage `0`. -/
@[simp, grind =]
theorem adaptiveTol_zero (θ₀ θ ρ : ℝ) : adaptiveTol θ₀ θ ρ 0 = θ₀ := rfl

/-- Step recurrence for `adaptiveTol` at outer stage `n + 1`. -/
@[simp, grind =]
theorem adaptiveTol_succ (θ₀ θ ρ : ℝ) (n : ℕ) :
    adaptiveTol θ₀ θ ρ (n + 1) =
      if θ < adaptiveTol θ₀ θ ρ n then ρ * adaptiveTol θ₀ θ ρ n else adaptiveTol θ₀ θ ρ n := rfl

/-- Nonnegativity of `adaptiveTol` whenever `0 ≤ θ₀` and `0 ≤ ρ`. -/
theorem adaptiveTol_nonneg {θ₀ θ ρ : ℝ} (hθ₀ : 0 ≤ θ₀) (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ adaptiveTol θ₀ θ ρ n := by
  induction n with
  | zero => exact hθ₀
  | succ n ih =>
    rw [adaptiveTol_succ]
    split_ifs
    · exact mul_nonneg hρ ih
    · exact ih

/-- Monotone non-increasing property of `adaptiveTol` when `0 ≤ θ₀` and `0 ≤ ρ ≤ 1`. -/
theorem adaptiveTol_antitone {θ₀ θ ρ : ℝ} (hθ₀ : 0 ≤ θ₀) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    Antitone (adaptiveTol θ₀ θ ρ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [adaptiveTol_succ]
  split_ifs
  · exact mul_le_of_le_one_left (adaptiveTol_nonneg hθ₀ hρ₀ n) hρ₁
  · exact le_rfl

/-- Exact geometric formula `\theta_n = \rho^n \theta_0` while `\theta_k > \theta` for all `k < n`
(`template.tex`, line 426). -/
theorem adaptiveTol_eq_pow_mul {θ₀ θ ρ : ℝ} {n : ℕ}
    (hgt : ∀ k < n, θ < adaptiveTol θ₀ θ ρ k) :
    adaptiveTol θ₀ θ ρ n = ρ ^ n * θ₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adaptiveTol_succ, ite_eq_left_iff.mpr (fun h ↦ (h (hgt n (Nat.lt_succ_self n))).elim),
      ih (fun k hk ↦ hgt k (Nat.lt_succ_of_lt hk)), pow_succ', mul_assoc]

/-- **Finite outer stage bound for `Algorithm 1`**: for any `0 < ρ < 1`, `0 < θ`, and `0 ≤ θ₀`,
there exists an outer stage `N : ℕ` with `adaptiveTol θ₀ θ ρ N ≤ θ`. -/
theorem exists_adaptiveTol_le_target {θ₀ θ ρ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ : 0 < θ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ N : ℕ, adaptiveTol θ₀ θ ρ N ≤ θ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hθ (add_pos_of_nonneg_of_pos hθ₀ zero_lt_one))
    hρ₁
  refine ⟨N, ?_⟩
  by_cases hle : adaptiveTol θ₀ θ ρ N ≤ θ
  · exact hle
  · exfalso
    have hgt : θ < adaptiveTol θ₀ θ ρ N := lt_of_not_ge hle
    have hall : ∀ k < N, θ < adaptiveTol θ₀ θ ρ k := fun k hk ↦
      hgt.trans_le (adaptiveTol_antitone hθ₀ hρ₀.le hρ₁.le hk.le)
    rw [adaptiveTol_eq_pow_mul hall] at hgt
    have hmul : ρ ^ N * θ₀ < θ := by
      have hpos : 0 < θ₀ + 1 := add_pos_of_nonneg_of_pos hθ₀ zero_lt_one
      have h1 : ρ ^ N * (θ₀ + 1) < θ := (lt_div_iff₀ hpos).mp hN
      have h2 : ρ ^ N * θ₀ ≤ ρ ^ N * (θ₀ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (pow_nonneg hρ₀.le N)
      exact h2.trans_lt h1
    exact not_lt_of_ge hmul.le hgt

/-- Once `adaptiveTol θ₀ θ ρ N ≤ θ`, all subsequent outer tolerances remain equal to
`adaptiveTol θ₀ θ ρ N`. -/
theorem adaptiveTol_eq_of_le {θ₀ θ ρ : ℝ} {N : ℕ} (hN : adaptiveTol θ₀ θ ρ N ≤ θ) :
    ∀ m ≥ N, adaptiveTol θ₀ θ ρ m = adaptiveTol θ₀ θ ρ N := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [adaptiveTol_succ, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (ih.le.trans hN) h).elim), ih]

/-- Fixed-increment rank schedule `r_n = r_0 + n \kappa` of `Algorithm 1` (`template.tex`,
line 403). -/
@[expose] def fixedIncrementRank (r₀ κ n : ℕ) : ℕ := r₀ + n * κ

/-- Definitional expansion of `Papers.arxiv_2409_14938.fixedIncrementRank`. -/
theorem fixedIncrementRank_def (r₀ κ n : ℕ) : fixedIncrementRank r₀ κ n = r₀ + n * κ := rfl
@[simp, grind =]
theorem fixedIncrementRank_apply (r₀ κ n : ℕ) : fixedIncrementRank r₀ κ n = r₀ + n * κ := rfl

/-- Initial rank at outer stage `0`. -/
@[grind =]
theorem fixedIncrementRank_zero (r₀ κ : ℕ) : fixedIncrementRank r₀ κ 0 = r₀ := by
  simp [fixedIncrementRank_apply]

/-- Rank update `r_{n+1} = r_n + \kappa` at outer stage `n + 1`. -/
@[grind =]
theorem fixedIncrementRank_succ (r₀ κ n : ℕ) :
    fixedIncrementRank r₀ κ (n + 1) = fixedIncrementRank r₀ κ n + κ := by
  simp [fixedIncrementRank_apply, Nat.succ_mul, Nat.add_assoc]

/-- The fixed-increment rank schedule is monotone for every `κ : ℕ`. -/
theorem fixedIncrementRank_monotone (r₀ κ : ℕ) : Monotone (fixedIncrementRank r₀ κ) :=
  monotone_nat_of_le_succ fun n ↦ by
    simp only [fixedIncrementRank_succ]
    exact Nat.le_add_right _ _

/-- For `0 < κ`, the fixed-increment rank schedule is strictly increasing. -/
theorem fixedIncrementRank_strictMono (r₀ : ℕ) {κ : ℕ} (hκ : 0 < κ) :
    StrictMono (fixedIncrementRank r₀ κ) :=
  strictMono_nat_of_lt_succ fun n ↦ by simp [hκ]

/-- Monotone rank clamping `r_{n+1} = \max(r_n, r_{\mathrm{raw}})` enforcing non-decreasing ranks
under singular-value tail selection `\label{rt}` (Remark 1 and `template.tex`, line 530). -/
@[expose] def monotoneRankStep (rCur rRaw : ℕ) : ℕ := max rCur rRaw

/-- Definitional expansion of `Papers.arxiv_2409_14938.monotoneRankStep`. -/
theorem monotoneRankStep_def (rCur rRaw : ℕ) : monotoneRankStep rCur rRaw = max rCur rRaw := rfl
@[simp, grind =]
theorem monotoneRankStep_apply (rCur rRaw : ℕ) : monotoneRankStep rCur rRaw = max rCur rRaw := rfl

/-- Monotone rank control predicate (`r_n \le r_{n+1}` for all outer stages `n`). -/
@[expose] def MonotoneRankControl (rSeq : ℕ → ℕ) : Prop := Monotone rSeq

/-- Definitional expansion of `Papers.arxiv_2409_14938.MonotoneRankControl`. -/
theorem monotoneRankControl_def (rSeq : ℕ → ℕ) : MonotoneRankControl rSeq ↔ Monotone rSeq := Iff.rfl
@[simp, grind =]
theorem monotoneRankControl_iff (rSeq : ℕ → ℕ) : MonotoneRankControl rSeq ↔ Monotone rSeq := Iff.rfl

/-- Any rank sequence generated by iterating `monotoneRankStep` satisfies `MonotoneRankControl`. -/
theorem monotoneRankControl_nat_rec (r₀ : ℕ) (rawStep : ℕ → ℕ → ℕ) :
    MonotoneRankControl (Nat.rec r₀ (fun n rCur ↦ monotoneRankStep rCur (rawStep n rCur))) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- **Remark 2 Kronecker dimension bound for the augmented CR S-step**: when `2 * r ≤ Nx` and
`2 * r ≤ G`, the augmented S-step matrix dimension `(2 * r) * (2 * r)` is at most `Nx * G`. -/
theorem cr_augmented_sStep_dim_le {Nx G r : ℕ} (hrNx : 2 * r ≤ Nx) (hrG : 2 * r ≤ G) :
    (2 * r) * (2 * r) ≤ Nx * G :=
  Nat.mul_le_mul hrNx hrG

/-- **Remark 2 strict Kronecker dimension bound for the augmented CR S-step**: when `2 * r < Nx`
and `2 * r < G`, `(2 * r) * (2 * r) < Nx * G`. -/
theorem cr_augmented_sStep_dim_lt {Nx G r : ℕ} (hrNx : 2 * r < Nx) (hrG : 2 * r < G) :
    (2 * r) * (2 * r) < Nx * G :=
  (dlrp_dim_lt hrNx hrG).2.2

end OuterAlgorithm

/-! ### 5. Concrete `Fin 4 × Fin 4` CR execution witness (`r₀ = 1 → 2 * r₀ = 2 → r₁ = 2`) -/

section ConcreteWitness

private lemma fin4_witness_spd :
    let Dmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ -(4 : ℝ) • 1
    let Mmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    let ρMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦
        if i = j then 1 else if j = 0 ∧ i = 1 then (6 : ℝ) / 5
        else if j = 0 ∧ i = 2 then (8 : ℝ) / 5 else 0
    let sigmaMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    ∀ U : Matrix (Fin 4) (Fin 4) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := by
  intro Dmat Mmat ρMat sigmaMat U hUne
  have hinner : ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ =
      ∑ j : Fin 4,
        (3 * U 0 j ^ 2 + 4 * U 1 j ^ 2 + 4 * U 2 j ^ 2 + 5 * U 3 j ^ 2 +
          (U 0 j + (3 / 5) * U 1 j) ^ 2 + (16 / 25) * U 1 j ^ 2 +
          (U 0 j + (4 / 5) * U 2 j) ^ 2 + (9 / 25) * U 2 j ^ 2) := by
    rw [lossSysOp_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.multitermSylvesterMap_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, true_and, false_and, Dmat, Mmat, ρMat, sigmaMat]
    ring
  have hne : ∃ i j : Fin 4, U i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hUne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  rw [hinner]
  refine Finset.sum_pos' (fun j _ ↦ by positivity) ⟨j₀, Finset.mem_univ _, ?_⟩
  have hsq : 0 < U i₀ j₀ ^ 2 := sq_pos_iff.mpr hij₀
  have hnn : 0 ≤ (U 0 j₀ + (3 / 5) * U 1 j₀) ^ 2 + (16 / 25) * U 1 j₀ ^ 2 +
      (U 0 j₀ + (4 / 5) * U 2 j₀) ^ 2 + (9 / 25) * U 2 j₀ ^ 2 := by positivity
  fin_cases i₀ <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsq;
     linarith [sq_nonneg (U 0 j₀), sq_nonneg (U 1 j₀), sq_nonneg (U 2 j₀), sq_nonneg (U 3 j₀)])

/-- **Concrete `Fin 4 × Fin 4` rank-adaptive CR step witness** (`Nx = 4, G = 4, r₀ = 1 → 2 * r₀ = 2
→ r₁ = 2`): exhibits explicit non-commuting operators, rank-1 orthonormal initial factors
`(X₀, W₀)`, unique rank-1 K-step and L-step updates `(K₁, L₁)`, orthonormal `4 × 2` concatenated
QR bases `(Xtilde, Wtilde)` with exact lifting `Xtilde * M = X₀` and `Wtilde * N = W₀`, unique
nonzero `2 × 2` augmented S-step solution `\widehat{S}^{n+1}`, SVD truncation to rank `r₁ = 2`
satisfying the singular-value tail criterion `\label{rt}`, and unit-norm `lowRankEval` output. -/
theorem exists_fin_four_cr_step_witness :
    let Dmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ -(4 : ℝ) • 1
    let Mmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    let ρMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦
        if i = j then 1 else if j = 0 ∧ i = 1 then (6 : ℝ) / 5
        else if j = 0 ∧ i = 2 then (8 : ℝ) / 5 else 0
    let sigmaMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    let sigmaFMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then (8 : ℝ) / 5
        else if i = 0 ∧ j = 2 then (6 : ℝ) / 5 else 0
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let W₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦
        if i = 0 then (1 : ℝ) / 5 else if i = 1 then (24 : ℝ) / 125
        else if i = 2 then (32 : ℝ) / 125 else 0
    let L₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦
        if i = 0 then (1 : ℝ) / 5 else if i = 1 then (8 : ℝ) / 25
        else if i = 2 then (6 : ℝ) / 25 else 0
    let hrNx : 2 * 1 ≤ 4 := by decide
    let hrG : 2 * 1 ≤ 4 := by decide
    let Xtilde := crBasisX hrNx K₁ X₀
    let Wtilde := crBasisW hrG L₁ W₀
    let Mcr := crOverlapM hrNx K₁ X₀
    let Ncr := crOverlapN hrG L₁ W₀
    X₀.IsOrthonormalCols ∧ W₀.IsOrthonormalCols ∧ ‖lowRankEval X₀ S₀ W₀‖ = 1 ∧
      (∀ U : Matrix (Fin 4) (Fin 4) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ) ∧
      (∃! Knext, IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) Knext) ∧
      IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) K₁ ∧ K₁ ≠ 0 ∧
      (∃! Lnext, IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) Lnext) ∧
      IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) L₁ ∧ L₁ ≠ 0 ∧
      Xtilde.IsOrthonormalCols ∧ Wtilde.IsOrthonormalCols ∧
      Xtilde * Mcr = X₀ ∧ Wtilde * Ncr = W₀ ∧
      lowRankEval Xtilde (crAugSeed hrNx hrG K₁ X₀ L₁ W₀ S₀) Wtilde = lowRankEval X₀ S₀ W₀ ∧
      (∃ Shat : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ,
        (∃! S', IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat K₁ X₀ L₁ W₀ S₀ S') ∧
        IsCRSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat K₁ X₀ L₁ W₀ S₀ Shat ∧
        Shat ≠ 0 ∧
        ∃ (P Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) (σ : Fin (1 + 1) → ℝ),
          P.IsOrthonormalCols ∧ Q.IsOrthonormalCols ∧
          let hr₁ : 2 ≤ 1 + 1 := by decide
          let X₁ := Xtilde * svdTruncLeftFactor hr₁ P
          let W₁ := Wtilde * svdTruncRightFactor hr₁ Q
          let Stilde := svdTruncDiagCore hr₁ σ
          X₁.IsOrthonormalCols ∧ W₁.IsOrthonormalCols ∧
          (∀ β Δ : ℝ, 0 ≤ β → 0 ≤ Δ →
            SatisfiesSingularTailTol σ 2 (β * Δ) ∧
            ‖lowRankEval Xtilde Shat Wtilde - lowRankEval X₁ Stilde W₁‖ ^ 2 ≤ β * Δ) ∧
          (lowRankEval X₁ (normalizeCore Stilde) W₁).rank ≤ 2 ∧
          ‖lowRankEval X₁ (normalizeCore Stilde) W₁‖ = 1) := by
  intro Dmat Mmat ρMat sigmaMat sigmaFMat X₀ W₀ S₀ K₁ L₁ hrNx hrG Xtilde Wtilde Mcr Ncr
  have hX₀ : X₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [X₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
      Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [W₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
      Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hnorm0 : ‖lowRankEval X₀ S₀ W₀‖ = 1 := by
    rw [frobeniusNorm_lowRankEval_eq hX₀ hW₀ S₀]
    have hsq : ‖S₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [S₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg S₀) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hPos : ∀ U : Matrix (Fin 4) (Fin 4) ℝ, U ≠ 0 →
      0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := fin4_witness_spd
  have hMW₀ : projOp W₀ (Mmat 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, Mmat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hSW₀ : projOp W₀ (sigmaMat 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, sigmaMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hSfW₀ : projOp W₀ (sigmaFMat 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, sigmaFMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hDX₀ : projOp X₀ (Dmat 0) = -(4 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, X₀, Dmat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]; norm_num
  have hRX₀ : projOp X₀ (ρMat 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, X₀, ρMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.one_apply_eq]; norm_num
  have hK₁ : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) K₁ := by
    rw [isKStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hMW₀, hSW₀, hSfW₀,
      basisK_apply, S₀, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [K₁, Dmat, ρMat, X₀, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, true_and, false_and]; norm_num)
  have hK₁_ne : K₁ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0
    simp only [K₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
    norm_num at h00
  have hL₁ : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) L₁ := by
    rw [isLStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hDX₀, hRX₀,
      basisL_apply, S₀, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [L₁, Mmat, sigmaMat, sigmaFMat, W₀, Matrix.add_apply, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, true_and, false_and]; norm_num)
  have hL₁_ne : L₁ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0
    simp only [L₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
    norm_num at h00
  have hXtilde : Xtilde.IsOrthonormalCols := isOrthonormalCols_crBasisX hrNx K₁ X₀
  have hWtilde : Wtilde.IsOrthonormalCols := isOrthonormalCols_crBasisW hrG L₁ W₀
  have hliftX : Xtilde * Mcr = X₀ := crBasisX_mul_crOverlapM hrNx K₁ X₀
  have hliftW : Wtilde * Ncr = W₀ := crBasisW_mul_crOverlapN hrG L₁ W₀
  have hliftPhi : lowRankEval Xtilde (crAugSeed hrNx hrG K₁ X₀ L₁ W₀ S₀) Wtilde =
      lowRankEval X₀ S₀ W₀ := lowRankEval_crBasis_lift hrNx hrG K₁ X₀ L₁ W₀ S₀
  obtain ⟨Shat, hShat_sol, hShat_uniq⟩ :=
    existsUnique_crSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat hPos K₁ X₀ L₁ W₀ S₀
  have hrhs_ne : fissionSysOp (fun ℓ ↦ projOp Xtilde (ρMat ℓ))
      (fun ℓ ↦ projOp Wtilde (sigmaFMat ℓ)) (crAugSeed hrNx hrG K₁ X₀ L₁ W₀ S₀) ≠ 0 := by
    intro hrhs0
    have hproj0 : X₀ᵀ * (ρMat 0 * X₀ * S₀ * W₀ᵀ * sigmaFMat 0) * W₀ = 0 := by
      have h1 := congrArg (fun Z ↦ Mcrᵀ * Z * Ncr) hrhs0
      simp only [fissionSysOp_apply, Matrix.multitermSylvesterMap_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, projOp_apply, crAugSeed_apply,
        Matrix.mul_zero, Matrix.zero_mul] at h1
      have hM_mul : Mcrᵀ * Xtildeᵀ = X₀ᵀ := by
        rw [← Matrix.transpose_mul, hliftX]
      have hW_mul : Wtilde * Ncr = W₀ := hliftW
      calc X₀ᵀ * (ρMat 0 * X₀ * S₀ * W₀ᵀ * sigmaFMat 0) * W₀
          = (Mcrᵀ * Xtildeᵀ) * (ρMat 0 * (Xtilde * Mcr) * S₀ * (Wtilde * Ncr)ᵀ * sigmaFMat 0) *
              (Wtilde * Ncr) := by rw [hM_mul, hliftX, hW_mul]
        _ = Mcrᵀ * (Xtildeᵀ * ρMat 0 * Xtilde * (Mcr * S₀ * Ncrᵀ) *
              (Wtildeᵀ * sigmaFMat 0 * Wtilde)) * Ncr := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := h1
    have h00 := congr_fun₂ hproj0 0 0
    have hstep : (X₀ᵀ * (ρMat 0 * X₀ * S₀ * W₀ᵀ * sigmaFMat 0) * W₀) 0 0 = 1 := by
      simp only [X₀, W₀, S₀, ρMat, sigmaFMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]; norm_num
    rw [hstep] at h00
    exact one_ne_zero h00
  have hShat_ne : Shat ≠ 0 :=
    crSStepSol_ne_zero_of_rhs_ne_zero hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat hShat_sol hrhs_ne
  obtain ⟨P, Q, hP_unit, hQ_unit, hShat_svd⟩ := Matrix.exists_ordered_svd_rclike Shat
  let σ : Fin (1 + 1) → ℝ := fun i ↦ (Matrix.toEuclideanLin Shat).singularValues i
  have hShat_svd' : Shat = P * Matrix.rectDiagonal (1 + 1) (1 + 1)
      (fun i : Fin (min (1 + 1) (1 + 1)) ↦ σ ⟨i, lt_of_lt_of_le i.2 (min_le_left _ _)⟩) * Qᴴ :=
    hShat_svd
  let hr₁ : 2 ≤ 1 + 1 := by decide
  let X₁ := Xtilde * svdTruncLeftFactor hr₁ P
  let W₁ := Wtilde * svdTruncRightFactor hr₁ Q
  let Stilde := svdTruncDiagCore hr₁ σ
  have hP_orth : P.IsOrthonormalCols := isOrthonormalCols_of_mem_unitary hP_unit
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_of_mem_unitary hQ_unit
  have hX₁ : X₁.IsOrthonormalCols :=
    isOrthonormalCols_mul_of_isOrthonormalCols hXtilde
      (isOrthonormalCols_svdTruncLeftFactor hr₁ hP_orth)
  have hW₁ : W₁.IsOrthonormalCols :=
    isOrthonormalCols_mul_of_isOrthonormalCols hWtilde
      (isOrthonormalCols_svdTruncRightFactor hr₁ hQ_orth)
  have htail_zero : ∀ β Δ : ℝ, 0 ≤ β → 0 ≤ Δ →
      SatisfiesSingularTailTol σ 2 (β * Δ) ∧
      ‖lowRankEval Xtilde Shat Wtilde - lowRankEval X₁ Stilde W₁‖ ^ 2 ≤ β * Δ := by
    intro β Δ hβ hΔ
    have hempty : Finset.univ.filter (fun i : Fin (1 + 1) ↦ 2 ≤ (i : ℕ)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact i.2
    have htail : SatisfiesSingularTailTol σ 2 (β * Δ) := by
      rw [satisfiesSingularTailTol_iff, hempty, Finset.sum_empty]
      exact mul_nonneg hβ hΔ
    exact ⟨htail, frobeniusNorm_sq_sub_crTrunc_le_of_tailTol hr₁ hXtilde hWtilde
      hP_unit hQ_unit hShat_svd' htail⟩
  have hStilde_ne : Stilde ≠ 0 := by
    intro h0
    have hdiff0 := (htail_zero 0 0 le_rfl le_rfl).2
    have hst0 : lowRankEval X₁ Stilde W₁ = 0 := by
      rw [h0, lowRankEval_apply, Matrix.mul_zero, Matrix.zero_mul]
    rw [hst0, sub_zero, mul_zero] at hdiff0
    have hsq0 : ‖lowRankEval Xtilde Shat Wtilde‖ ^ 2 = 0 := le_antisymm hdiff0 (sq_nonneg _)
    rw [sq_eq_zero_iff, norm_eq_zero, lowRankEval_apply] at hsq0
    have hShat0 : Shat = 0 := by
      have hmul := congrArg (fun Z ↦ Xtildeᵀ * Z * Wtilde) hsq0
      simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hWtilde, Matrix.mul_one,
        Matrix.mul_zero, Matrix.zero_mul] at hmul
      simpa only [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hXtilde,
        Matrix.one_mul] using hmul
    exact hShat_ne hShat0
  refine ⟨hX₀, hW₀, hnorm0, hPos,
    existsUnique_kStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hW₀ (basisK X₀ S₀),
    hK₁, hK₁_ne,
    existsUnique_lStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hX₀ (basisL W₀ S₀),
    hL₁, hL₁_ne, hXtilde, hWtilde, hliftX, hliftW, hliftPhi,
    ⟨Shat, existsUnique_crSStepSol hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat hPos K₁ X₀ L₁ W₀ S₀,
      hShat_sol, hShat_ne,
      ⟨P, Q, σ, hP_orth, hQ_orth, hX₁, hW₁, htail_zero,
        rank_lowRankEval_le _ _ _,
        frobeniusNorm_crTrunc_normalizeCore_eq_one hr₁ hXtilde hWtilde hP_orth hQ_orth hStilde_ne⟩⟩⟩

end ConcreteWitness

end Papers.arxiv_2409_14938
