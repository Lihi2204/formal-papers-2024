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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions and Structural Properties for Orthonormal Data Collaboration

This module defines the mathematical objects, protocol steps, assumptions, and concordance
notions for `arXiv:2403.02780v9` (*Data Collaboration Analysis with Orthonormal Basis Selection and
Alignment* by Keiyu Nosaka, Yamato Suetake, Yuichi Takano, and Akiko Yoshise), reusing canonical
carriers from `Mathlib` and `PaperLib`:
- Real matrices `Matrix` and the orthogonal group `Matrix.orthogonalGroup` from `Mathlib`.
- Invertible matrices characterized via `IsUnit` / `Matrix.GeneralLinearGroup`.
- Orthonormal-column bases via `Matrix.IsOrthonormalCols`
  (`PaperLib.LinearAlgebra.TensorProduct.ModeProduct`).
- Moore–Penrose pseudoinverse `Matrix.pinv` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`).

Throughout, the user index set `[c] = {1, …, c}` (`c ≥ 1`) is represented by `Fin c` with
`[NeZero c]`, where `0 : Fin c` denotes the reference user `1`.

## Main declarations

- `Papers.arxiv_2403_02780.isUnit_iff_rank_eq`,
  `Papers.arxiv_2403_02780.mem_orthogonalGroup_iff_isOrthonormalCols`: characterizations of
  `GL(ℓ)` (`eq: notation`) and `O(ℓ)`.
- `Papers.arxiv_2403_02780.intermediateRep`, `Papers.arxiv_2403_02780.anchorRep`,
  `Papers.arxiv_2403_02780.alignedData`, `Papers.arxiv_2403_02780.stackUserMatrices`,
  `Papers.arxiv_2403_02780.dcAlignedConcat`, `Papers.arxiv_2403_02780.dcTestPred`,
  `Papers.arxiv_2403_02780.runDCProtocol`:
  Data Collaboration intermediate representations, aligned representations, and Algorithm 1.
- `Papers.arxiv_2403_02780.typicalBasisSelection`,
  `Papers.arxiv_2403_02780.isOrthonormalCols_typicalBasisSelection`: typical SVD/random
  orthogonal basis construction (`eq:typicalbasisselection`) produces orthonormal columns.
- `Papers.arxiv_2403_02780.DCAssumption`, `Papers.arxiv_2403_02780.ODCAssumption`:
  Assumptions 1 (`assumptions: DC`) and 2 (`assumptions: ODC`), together with orthogonality of
  transition matrices `E_i ∈ O(ℓ)` under `ODCAssumption`.
- `Papers.arxiv_2403_02780.IsWeaklyConcordant`,
  `Papers.arxiv_2403_02780.IsOrthogonallyConcordant`: Definitions 1 (`def:weak_concordance`)
  and 2 (`def:orth_concordance`), right-action invariances, characterization of weak concordance
  existence (`eq: basis equation`), and Euclidean distance / inner-product invariance of aligned
  data under orthogonal concordance.
- `Papers.arxiv_2403_02780.exists_odcAssumption_witness`: concrete non-degenerate non-vacuity
  witness for `ODCAssumption` (with `c = 2`, `a = 4`, `m = 3`, `ℓ = 2` and non-trivial Givens
  rotation transition).

## Source correspondence

- `main.tex:248-275` (`sec:notation-organization`), `main.tex:292-392` (`subsection: DCalgorithm`,
  `eq:typicalbasisselection`, `eq: IR naive`, `alg: DCframework`): `intermediateRep`,
  `anchorRep`, `alignedData`, `stackUserMatrices`, `dcAlignedConcat`, `dcTestPred`,
  `runDCProtocol`, `typicalBasisSelection`, `isOrthonormalCols_typicalBasisSelection`.
- `main.tex:711-727` (`assumptions: DC`, `eq: basis equation`), `main.tex:782-787`
  (`def:weak_concordance`), `main.tex:825`: `DCAssumption`, `IsWeaklyConcordant`,
  `exists_isWeaklyConcordant_iff_sameSpan`, `IsWeaklyConcordant.mul_right`.
- `main.tex:1220-1244` (`assumptions: ODC`), `main.tex:1316-1323` (`def:orth_concordance`):
  `ODCAssumption`, `ODCAssumption.transition_mem_orthogonalGroup`, `IsOrthogonallyConcordant`,
  `IsOrthogonallyConcordant.mul_right`, `alignedRow_norm_sub_eq_of_orthogonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02780

open scoped ComplexOrder Matrix

/-! ### 1. Invertibility, rank, and orthogonality helpers -/

section MatrixHelpers

/-- A square real matrix `G` belongs to `GL(ℓ)` (`G.rank = ℓ`) if and only if `IsUnit G`. -/
theorem isUnit_iff_rank_eq {ℓ : ℕ} (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsUnit G ↔ G.rank = ℓ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.rank_eq_card_iff_mulVec_injective,
    Fintype.card_fin]

/-- A square real matrix `G` belongs to `Matrix.orthogonalGroup (Fin ℓ) ℝ` iff it has
orthonormal columns (`Gᵀ * G = 1`). -/
theorem mem_orthogonalGroup_iff_isOrthonormalCols {ℓ : ℕ} (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    G ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ ↔ G.IsOrthonormalCols := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.isOrthonormalCols_iff]

/-- Every orthogonal matrix in `Matrix.orthogonalGroup (Fin ℓ) ℝ` is invertible (`IsUnit G`). -/
theorem isUnit_of_mem_orthogonalGroup {ℓ : ℕ} {G : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) : IsUnit G :=
  ⟨⟨G, Gᵀ, (Matrix.mem_orthogonalGroup_iff _ _).mp hG,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hG⟩, rfl⟩

private lemma mulVec_injective_iff_rank_eq {a m : ℕ} (A : Matrix (Fin a) (Fin m) ℝ) :
    Function.Injective A.mulVec ↔ A.rank = m := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]

/-- Left-multiplying a full-column-rank matrix `F : Matrix (Fin m) (Fin ℓ) ℝ` (`F.rank = ℓ`) by
an injective-column matrix `A : Matrix (Fin a) (Fin m) ℝ` (`A.rank = m`) preserves rank `ℓ`. -/
theorem rank_mul_of_full_col_rank {a m ℓ : ℕ} {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Matrix (Fin m) (Fin ℓ) ℝ} (hA : A.rank = m) (hF : F.rank = ℓ) :
    (A * F).rank = ℓ := by
  have hAi : Function.Injective A.mulVec := (mulVec_injective_iff_rank_eq A).mpr hA
  have hFi : Function.Injective F.mulVec := (mulVec_injective_iff_rank_eq F).mpr hF
  refine (mulVec_injective_iff_rank_eq (A * F)).mp ?_
  intro x y hxy
  apply hFi
  apply hAi
  simpa only [Matrix.mulVec_mulVec] using hxy

/-- Right-multiplying a matrix `F` by an invertible matrix `E` preserves its rank. -/
theorem rank_mul_isUnit {m ℓ : ℕ} (F : Matrix (Fin m) (Fin ℓ) ℝ)
    {E : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hE : IsUnit E) : (F * E).rank = F.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left F E) ?_
  obtain ⟨u, rfl⟩ := hE
  let uInv : Matrix (Fin ℓ) (Fin ℓ) ℝ := ↑(u⁻¹)
  calc F.rank = (F * ((u : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uInv)).rank := by
        rw [show ((u : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uInv) = 1 from u.mul_inv, Matrix.mul_one]
    _ = ((F * (u : Matrix (Fin ℓ) (Fin ℓ) ℝ)) * uInv).rank := by
        rw [Matrix.mul_assoc]
    _ ≤ (F * (u : Matrix (Fin ℓ) (Fin ℓ) ℝ)).rank := Matrix.rank_mul_le_left _ _

/-- If `M : Matrix (Fin a) (Fin ℓ) ℝ` has full column rank `M.rank = ℓ`, then `M.pinv * M = 1`. -/
theorem pinv_mul_self_of_rank_eq {a ℓ : ℕ} {M : Matrix (Fin a) (Fin ℓ) ℝ} (hM : M.rank = ℓ) :
    M.pinv * M = 1 := by
  have hinj : Function.Injective M.mulVec := (mulVec_injective_iff_rank_eq M).mpr hM
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]
  have hu : IsUnit (Mᴴ * M) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hinj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.nonsing_inv_mul (Mᵀ * M) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Right-multiplying an orthonormal-column matrix `F` by an orthogonal matrix `O ∈ O(ℓ)`
preserves orthonormal columns. -/
theorem isOrthonormalCols_mul_orthogonal {m ℓ : ℕ} {F : Matrix (Fin m) (Fin ℓ) ℝ}
    {O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hF : F.IsOrthonormalCols)
    (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) : (F * O).IsOrthonormalCols :=
  hF.mul ((mem_orthogonalGroup_iff_isOrthonormalCols O).mp hO)

/-- If both `F` and `F * E` have orthonormal columns, then the transition matrix `E` belongs to
the orthogonal group `Matrix.orthogonalGroup (Fin ℓ) ℝ`. -/
theorem mem_orthogonalGroup_of_mul_right {m ℓ : ℕ} {F : Matrix (Fin m) (Fin ℓ) ℝ}
    {E : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hF : F.IsOrthonormalCols)
    (hFE : (F * E).IsOrthonormalCols) : E ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ := by
  rw [mem_orthogonalGroup_iff_isOrthonormalCols, Matrix.isOrthonormalCols_iff]
  rw [Matrix.isOrthonormalCols_iff] at hFE
  rwa [← hF.transpose_mul_self_mul E]

end MatrixHelpers

/-! ### 2. Data Collaboration representations, typical basis selection, and Algorithm 1 -/

section CoreDC

/-- User intermediate representation `X̃_i = X_i F_i` (`eq: IR naive`). -/
def intermediateRep {k m ℓ : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : Matrix (Fin k) (Fin ℓ) ℝ :=
  X * F

/-- Definitional expansion of `intermediateRep`. -/
theorem intermediateRep_def {k m ℓ : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : intermediateRep X F = X * F := by rfl

/-- Entrywise evaluation of `intermediateRep`. -/
@[simp, grind =]
theorem intermediateRep_apply {k m ℓ : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (r : Fin k) (j : Fin ℓ) :
    intermediateRep X F r j = (X * F) r j := by rfl

/-- Transformed anchor representation `A_i = A F_i` (`eq: IR naive`). -/
def anchorRep {a m ℓ : ℕ} (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : Matrix (Fin a) (Fin ℓ) ℝ :=
  A * F

/-- Definitional expansion of `anchorRep`. -/
theorem anchorRep_def {a m ℓ : ℕ} (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : anchorRep A F = A * F := by rfl

/-- Entrywise evaluation of `anchorRep`. -/
@[simp, grind =]
theorem anchorRep_apply {a m ℓ : ℕ} (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (r : Fin a) (j : Fin ℓ) :
    anchorRep A F r j = (A * F) r j := by rfl

/-- Analyst-aligned user dataset `X̂_i = X̃_i G_i` (`main.tex:272`, `alg: DCframework` L379). -/
def alignedData {k ℓ : ℕ} (Xtilde : Matrix (Fin k) (Fin ℓ) ℝ)
    (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) : Matrix (Fin k) (Fin ℓ) ℝ :=
  Xtilde * G

/-- Definitional expansion of `alignedData`. -/
theorem alignedData_def {k ℓ : ℕ} (Xtilde : Matrix (Fin k) (Fin ℓ) ℝ)
    (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) : alignedData Xtilde G = Xtilde * G := by rfl

/-- Entrywise evaluation of `alignedData`. -/
@[simp, grind =]
theorem alignedData_apply {k ℓ : ℕ} (Xtilde : Matrix (Fin k) (Fin ℓ) ℝ)
    (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) (r : Fin k) (j : Fin ℓ) :
    alignedData Xtilde G r j = (Xtilde * G) r j := by rfl

/-- Associativity identity `alignedData (intermediateRep X F) G = X * (F * G)`. -/
@[simp, grind =]
theorem alignedData_intermediateRep {k m ℓ : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (G : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    alignedData (intermediateRep X F) G = X * (F * G) := by
  rw [alignedData_def, intermediateRep_def, Matrix.mul_assoc]

/-- Row-wise vertical concatenation of horizontally partitioned user matrices
(`main.tex:297-306`, `main.tex:331-336`). -/
def stackUserMatrices {c : ℕ} {n : Fin c → ℕ} {q : ℕ}
    (M : (i : Fin c) → Matrix (Fin (n i)) (Fin q) ℝ) :
    Matrix (Σ i : Fin c, Fin (n i)) (Fin q) ℝ :=
  Matrix.of fun ⟨i, r⟩ j ↦ M i r j

/-- Definitional expansion of `stackUserMatrices`. -/
theorem stackUserMatrices_def {c : ℕ} {n : Fin c → ℕ} {q : ℕ}
    (M : (i : Fin c) → Matrix (Fin (n i)) (Fin q) ℝ) :
    stackUserMatrices M = Matrix.of fun ⟨i, r⟩ j ↦ M i r j := by rfl

/-- Entrywise evaluation of `stackUserMatrices`. -/
@[simp, grind =]
theorem stackUserMatrices_apply {c : ℕ} {n : Fin c → ℕ} {q : ℕ}
    (M : (i : Fin c) → Matrix (Fin (n i)) (Fin q) ℝ) (i : Fin c) (r : Fin (n i)) (j : Fin q) :
    stackUserMatrices M ⟨i, r⟩ j = M i r j := by rfl

/-- Typical SVD + random orthogonal basis construction `F_i = V_i E_i`
(`eq:typicalbasisselection`, `main.tex:316-320`). -/
def typicalBasisSelection {m ℓ : ℕ} (V : Matrix (Fin m) (Fin ℓ) ℝ)
    (E : Matrix (Fin ℓ) (Fin ℓ) ℝ) : Matrix (Fin m) (Fin ℓ) ℝ :=
  V * E

/-- Definitional expansion of `typicalBasisSelection`. -/
theorem typicalBasisSelection_def {m ℓ : ℕ} (V : Matrix (Fin m) (Fin ℓ) ℝ)
    (E : Matrix (Fin ℓ) (Fin ℓ) ℝ) : typicalBasisSelection V E = V * E := by rfl

/-- Entrywise evaluation of `typicalBasisSelection`. -/
@[simp, grind =]
theorem typicalBasisSelection_apply {m ℓ : ℕ} (V : Matrix (Fin m) (Fin ℓ) ℝ)
    (E : Matrix (Fin ℓ) (Fin ℓ) ℝ) (r : Fin m) (j : Fin ℓ) :
    typicalBasisSelection V E r j = (V * E) r j := by rfl

/-- Typical basis selection (`eq:typicalbasisselection`) produces an orthonormal-column secret
basis whenever `V` has orthonormal columns (e.g., top `ℓ` right singular vectors) and
`E ∈ O(ℓ)` (`main.tex:320`). -/
theorem isOrthonormalCols_typicalBasisSelection {m ℓ : ℕ} {V : Matrix (Fin m) (Fin ℓ) ℝ}
    {E : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hV : V.IsOrthonormalCols)
    (hE : E ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    (typicalBasisSelection V E).IsOrthonormalCols :=
  isOrthonormalCols_mul_orthogonal hV hE

/-- Aggregated aligned feature matrix `X̂` constructed by the analyst in Algorithm 1
(`alg: DCframework`, `main.tex:331-336`, `main.tex:379-381`). -/
def dcAlignedConcat {c m ℓ : ℕ} {n : Fin c → ℕ}
    (X : (i : Fin c) → Matrix (Fin (n i)) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Σ i : Fin c, Fin (n i)) (Fin ℓ) ℝ :=
  stackUserMatrices fun i ↦ alignedData (intermediateRep (X i) (F i)) (G i)

/-- Definitional expansion of `dcAlignedConcat`. -/
theorem dcAlignedConcat_def {c m ℓ : ℕ} {n : Fin c → ℕ}
    (X : (i : Fin c) → Matrix (Fin (n i)) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    dcAlignedConcat X F G =
      stackUserMatrices fun i ↦ alignedData (intermediateRep (X i) (F i)) (G i) := by rfl

/-- Entrywise evaluation of `dcAlignedConcat`. -/
@[simp, grind =]
theorem dcAlignedConcat_apply {c m ℓ : ℕ} {n : Fin c → ℕ}
    (X : (i : Fin c) → Matrix (Fin (n i)) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin c) (r : Fin (n i)) (j : Fin ℓ) :
    dcAlignedConcat X F G ⟨i, r⟩ j = (X i * (F i * G i)) r j := by
  rw [dcAlignedConcat_def, stackUserMatrices_apply, alignedData_intermediateRep]

/-- User-side test-set prediction `L_{Y_i} = h(Y_i F_i G_i)` in Algorithm 1 (`alg: DCframework`,
`main.tex:345`, `main.tex:390`) using row-wise model evaluation `h : (Fin ℓ → ℝ) → (Fin p → ℝ)`. -/
def dcTestPred {s m ℓ p : ℕ} (Y : Matrix (Fin s) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (G : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (h : (Fin ℓ → ℝ) → (Fin p → ℝ)) : Matrix (Fin s) (Fin p) ℝ :=
  Matrix.of fun r ↦ h (alignedData (intermediateRep Y F) G r)

/-- Definitional expansion of `dcTestPred`. -/
theorem dcTestPred_def {s m ℓ p : ℕ} (Y : Matrix (Fin s) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (G : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (h : (Fin ℓ → ℝ) → (Fin p → ℝ)) :
    dcTestPred Y F G h = Matrix.of fun r ↦ h (alignedData (intermediateRep Y F) G r) := by rfl

/-- Row evaluation of `dcTestPred`. -/
@[simp, grind =]
theorem dcTestPred_apply {s m ℓ p : ℕ} (Y : Matrix (Fin s) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (G : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (h : (Fin ℓ → ℝ) → (Fin p → ℝ)) (r : Fin s) (j : Fin p) :
    dcTestPred Y F G h r j = h ((Y * (F * G)) r) j := by
  rw [dcTestPred_def, Matrix.of_apply, alignedData_intermediateRep]

/-- Full end-to-end execution of Algorithm 1 (`alg: DCframework`, `main.tex:349-392`): users
compute intermediate representations `tildeX i = X i * F i` and `A_i = A * F i`, the analyst
produces `G = align A_rep`, trains a row-wise collaborative predictor `h` on `dcAlignedConcat`,
and each user `i` predicts `dcTestPred (Y i) (F i) (G i) h`. -/
def runDCProtocol {c a m ℓ p : ℕ} {n s : Fin c → ℕ}
    (X : (i : Fin c) → Matrix (Fin (n i)) (Fin m) ℝ)
    (L : (i : Fin c) → Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : (i : Fin c) → Matrix (Fin (s i)) (Fin m) ℝ)
    (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (align : (Fin c → Matrix (Fin a) (Fin ℓ) ℝ) → (Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ))
    (train : Matrix (Σ i : Fin c, Fin (n i)) (Fin ℓ) ℝ →
      Matrix (Σ i : Fin c, Fin (n i)) (Fin p) ℝ → ((Fin ℓ → ℝ) → (Fin p → ℝ))) :
    (i : Fin c) → Matrix (Fin (s i)) (Fin p) ℝ :=
  let G := align fun i ↦ anchorRep A (F i)
  let h := train (dcAlignedConcat X F G) (stackUserMatrices L)
  fun i ↦ dcTestPred (Y i) (F i) (G i) h

/-- Definitional expansion of `runDCProtocol`. -/
theorem runDCProtocol_def {c a m ℓ p : ℕ} {n s : Fin c → ℕ}
    (X : (i : Fin c) → Matrix (Fin (n i)) (Fin m) ℝ)
    (L : (i : Fin c) → Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : (i : Fin c) → Matrix (Fin (s i)) (Fin m) ℝ)
    (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (align : (Fin c → Matrix (Fin a) (Fin ℓ) ℝ) → (Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ))
    (train : Matrix (Σ i : Fin c, Fin (n i)) (Fin ℓ) ℝ →
      Matrix (Σ i : Fin c, Fin (n i)) (Fin p) ℝ → ((Fin ℓ → ℝ) → (Fin p → ℝ))) :
    runDCProtocol X L Y A F align train =
      let G := align fun i ↦ anchorRep A (F i)
      let h := train (dcAlignedConcat X F G) (stackUserMatrices L)
      fun i ↦ dcTestPred (Y i) (F i) (G i) h := by rfl

end CoreDC

/-! ### 3. Concordance definitions and structural invariances -/

section Concordance

/-- **Weak Concordance** (`def:weak_concordance`, `main.tex:782-787`): invertible
change-of-basis matrices `G_i ∈ GL(ℓ)` satisfy weak concordance if `F_i G_i` coincides across all
users `i ∈ [c]`. -/
def IsWeaklyConcordant {c m ℓ : ℕ} (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : Prop :=
  (∀ i : Fin c, IsUnit (G i)) ∧ ∀ i j : Fin c, F i * G i = F j * G j

/-- Definitional expansion of `IsWeaklyConcordant`. -/
theorem isWeaklyConcordant_def {c m ℓ : ℕ} (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsWeaklyConcordant F G ↔
      (∀ i : Fin c, IsUnit (G i)) ∧ ∀ i j : Fin c, F i * G i = F j * G j := by rfl

/-- Characterization of `IsWeaklyConcordant` using `rank (G i) = ℓ` (`G_i ∈ GL(ℓ)`). -/
theorem isWeaklyConcordant_iff_rank {c m ℓ : ℕ} (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsWeaklyConcordant F G ↔
      (∀ i : Fin c, (G i).rank = ℓ) ∧ ∀ i j : Fin c, F i * G i = F j * G j := by
  simp only [isWeaklyConcordant_def, isUnit_iff_rank_eq]

/-- **Orthogonal Concordance** (`def:orth_concordance`, `main.tex:1316-1321`): orthogonal
change-of-basis matrices `G_i ∈ O(ℓ)` satisfy orthogonal concordance if `F_i G_i` coincides across
all users `i ∈ [c]`. -/
def IsOrthogonallyConcordant {c m ℓ : ℕ} (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) : Prop :=
  (∀ i : Fin c, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) ∧
    ∀ i j : Fin c, F i * G i = F j * G j

/-- Definitional expansion of `IsOrthogonallyConcordant`. -/
theorem isOrthogonallyConcordant_def {c m ℓ : ℕ} (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsOrthogonallyConcordant F G ↔
      (∀ i : Fin c, G i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) ∧
        ∀ i j : Fin c, F i * G i = F j * G j := by rfl

/-- Every orthogonally concordant family is also weakly concordant. -/
theorem IsOrthogonallyConcordant.toWeak {c m ℓ : ℕ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ} (h : IsOrthogonallyConcordant F G) :
    IsWeaklyConcordant F G :=
  ⟨fun i ↦ isUnit_of_mem_orthogonalGroup (h.1 i), h.2⟩

/-- Weak concordance is invariant under common right multiplication by any invertible matrix
`R ∈ GL(ℓ)` (`main.tex:825`, `main.tex:1314`). -/
theorem IsWeaklyConcordant.mul_right {c m ℓ : ℕ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ} (h : IsWeaklyConcordant F G)
    {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hR : IsUnit R) :
    IsWeaklyConcordant F (fun i ↦ G i * R) := by
  refine ⟨fun i ↦ (h.1 i).mul hR, fun i j ↦ ?_⟩
  calc F i * (G i * R) = (F i * G i) * R := (Matrix.mul_assoc _ _ _).symm
    _ = (F j * G j) * R := by rw [h.2 i j]
    _ = F j * (G j * R) := Matrix.mul_assoc _ _ _

/-- Orthogonal concordance is invariant under common right multiplication by any orthogonal
matrix `O ∈ O(ℓ)` (`main.tex:1323`, `main.tex:1380`). -/
theorem IsOrthogonallyConcordant.mul_right {c m ℓ : ℕ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    {G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ} (h : IsOrthogonallyConcordant F G)
    {O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) :
    IsOrthogonallyConcordant F (fun i ↦ G i * O) := by
  refine ⟨fun i ↦ (Matrix.orthogonalGroup (Fin ℓ) ℝ).mul_mem (h.1 i) hO, fun i j ↦ ?_⟩
  calc F i * (G i * O) = (F i * G i) * O := (Matrix.mul_assoc _ _ _).symm
    _ = (F j * G j) * O := by rw [h.2 i j]
    _ = F j * (G j * O) := Matrix.mul_assoc _ _ _

/-- Existence of a weakly concordant alignment `G` holds if and only if all secret bases span the
same column space (`eq: basis equation`, `main.tex:727`). -/
theorem exists_isWeaklyConcordant_iff_sameSpan {c m ℓ : ℕ} [NeZero c]
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) :
    (∃ G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ, IsWeaklyConcordant F G) ↔
      ∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F 0 * E := by
  constructor
  · rintro ⟨G, hGunit, hGeq⟩ i
    obtain ⟨u0, hu0⟩ := hGunit 0
    obtain ⟨ui, hui⟩ := hGunit i
    let uiInv : Matrix (Fin ℓ) (Fin ℓ) ℝ := ↑(ui⁻¹)
    refine ⟨(u0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uiInv, u0.isUnit.mul ui⁻¹.isUnit, ?_⟩
    calc F i = F i * ((ui : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uiInv) := by
          rw [show (ui : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uiInv = 1 from ui.mul_inv, Matrix.mul_one]
      _ = (F i * G i) * uiInv := by rw [← hui, Matrix.mul_assoc]
      _ = (F 0 * G 0) * uiInv := by rw [hGeq i 0]
      _ = F 0 * ((u0 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * uiInv) := by
          rw [← hu0, Matrix.mul_assoc]
  · intro hspan
    choose E hEunit hFeq using hspan
    refine ⟨fun i ↦ ↑((hEunit i).unit⁻¹),
      fun i ↦ (hEunit i).unit⁻¹.isUnit, fun i j ↦ ?_⟩
    have hconst : ∀ k : Fin c, F k * (↑((hEunit k).unit⁻¹) : Matrix (Fin ℓ) (Fin ℓ) ℝ) = F 0 :=
      fun k ↦ by
        rw [hFeq k, Matrix.mul_assoc]
        have hmul : (E k * (↑((hEunit k).unit⁻¹) : Matrix (Fin ℓ) (Fin ℓ) ℝ)) = 1 := by
          simpa only [IsUnit.unit_spec] using (hEunit k).unit.mul_inv
        rw [hmul, Matrix.mul_one]
    rw [hconst i, hconst j]

/-- Applying a common orthogonal change of target basis `O ∈ O(ℓ)` to aligned representations
acts by the Euclidean isometry `v ↦ Oᵀ *ᵥ v` on each sample row, preserving Euclidean inner
products (`main.tex:1323`). -/
theorem alignedRow_inner_eq_of_orthogonal {k₁ k₂ ℓ : ℕ}
    (X₁ : Matrix (Fin k₁) (Fin ℓ) ℝ) (X₂ : Matrix (Fin k₂) (Fin ℓ) ℝ)
    {O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (r₁ : Fin k₁) (r₂ : Fin k₂) :
    @inner ℝ (EuclideanSpace ℝ (Fin ℓ)) _
        (WithLp.toLp 2 ((alignedData X₁ O) r₁)) (WithLp.toLp 2 ((alignedData X₂ O) r₂)) =
      @inner ℝ (EuclideanSpace ℝ (Fin ℓ)) _
        (WithLp.toLp 2 (X₁ r₁)) (WithLp.toLp 2 (X₂ r₂)) := by
  have hOOt : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO
  have hrow : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin ℓ) ℝ) (r : Fin k),
      (alignedData M O) r = Oᵀ *ᵥ (M r) := fun M r ↦ by
    ext j
    simp only [alignedData_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hrow]
  change (Oᵀ *ᵥ (X₂ r₂)) ⬝ᵥ (Oᵀ *ᵥ (X₁ r₁)) = (X₂ r₂) ⬝ᵥ (X₁ r₁)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    hOOt, Matrix.one_mulVec]

/-- Applying a common orthogonal change of target basis `O ∈ O(ℓ)` preserves squared Euclidean
norms of aligned sample rows (`main.tex:1323`). -/
theorem alignedRow_norm_sq_eq_of_orthogonal {k ℓ : ℕ} (X : Matrix (Fin k) (Fin ℓ) ℝ)
    {O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ) (r : Fin k) :
    ‖WithLp.toLp 2 ((alignedData X O) r)‖ ^ 2 = ‖WithLp.toLp 2 (X r)‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using alignedRow_inner_eq_of_orthogonal X X hO r r

/-- Applying a common orthogonal change of target basis `O ∈ O(ℓ)` preserves pairwise Euclidean
distances between aligned sample rows, including across two different users `i` and `j`
(`main.tex:1323`). -/
theorem alignedRow_norm_sub_eq_of_orthogonal {k₁ k₂ ℓ : ℕ}
    (X₁ : Matrix (Fin k₁) (Fin ℓ) ℝ) (X₂ : Matrix (Fin k₂) (Fin ℓ) ℝ)
    {O : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (r₁ : Fin k₁) (r₂ : Fin k₂) :
    ‖WithLp.toLp 2 ((alignedData X₁ O) r₁) - WithLp.toLp 2 ((alignedData X₂ O) r₂)‖ =
      ‖WithLp.toLp 2 (X₁ r₁) - WithLp.toLp 2 (X₂ r₂)‖ := by
  have hsub : ∀ v w : EuclideanSpace ℝ (Fin ℓ),
      ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * @inner ℝ _ _ v w := fun v w ↦ by
    rw [norm_sub_sq_real]; ring
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsub, hsub, alignedRow_norm_sq_eq_of_orthogonal X₁ hO r₁,
    alignedRow_norm_sq_eq_of_orthogonal X₂ hO r₂,
    alignedRow_inner_eq_of_orthogonal X₁ X₂ hO r₁ r₂]

end Concordance

/-! ### 4. DC and ODC assumptions and transition-matrix structure -/

section Assumptions

/-- **Assumption 1 (DC assumptions)** (`assumptions: DC`, `main.tex:711-720`, `main.tex:805`):
1. `rank(A) = m`;
2. Every secret basis satisfies `F_i = F_1 E_i` for some `E_i ∈ GL(ℓ)`;
3. The reference secret basis spans an `ℓ`-dimensional subspace (`rank(F_1) = ℓ`, which together
with `ℓ ≤ m` makes all `F_i` and `A_i = A F_i` full column rank, as stated at `main.tex:720`
and `main.tex:805`). -/
structure DCAssumption {c a m ℓ : ℕ} [NeZero c] (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) : Prop where
  /-- Full column rank of the shared anchor dataset: `rank(A) = m`. -/
  anchor_fullRank : A.rank = m
  /-- All secret bases span the same subspace: `F_i = F_1 E_i` for some `E_i ∈ GL(ℓ)`. -/
  sameSpan : ∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F 0 * E
  /-- Secret bases span an `ℓ`-dimensional subspace (`rank(F_1) = ℓ`). -/
  basis_fullRank : (F 0).rank = ℓ

/-- **Assumption 2 (ODC assumptions)** (`assumptions: ODC`, `main.tex:1220-1228`):
`DCAssumption` strengthened with column-orthonormality `F_iᵀ F_i = I_ℓ` for every user `i ∈ [c]`.
Note that `(F 0).rank = ℓ` and `ℓ ≤ m` follow automatically from column orthonormality. -/
structure ODCAssumption {c a m ℓ : ℕ} [NeZero c] (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) : Prop where
  /-- Full column rank of the shared anchor dataset: `rank(A) = m`. -/
  anchor_fullRank : A.rank = m
  /-- All secret bases span the same subspace: `F_i = F_1 E_i` for some `E_i ∈ GL(ℓ)`. -/
  sameSpan : ∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F 0 * E
  /-- Every secret basis has orthonormal columns: `F_iᵀ F_i = I_ℓ`. -/
  orthonormalCols : ∀ i : Fin c, (F i).IsOrthonormalCols

/-- Every `ODCAssumption` satisfies `DCAssumption` (`main.tex:1230`). -/
theorem ODCAssumption.toDCAssumption {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : ODCAssumption A F) : DCAssumption A F :=
  ⟨h.anchor_fullRank, h.sameSpan, (h.orthonormalCols 0).rank_eq⟩

/-- Under `DCAssumption`, `ℓ ≤ m` (`main.tex:713`). -/
theorem DCAssumption.le_height {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) : ℓ ≤ m := by
  simpa only [h.basis_fullRank, Fintype.card_fin] using (F 0).rank_le_card_height

/-- Under `DCAssumption`, `m ≤ a` (`rank(A) = m ≤ a`). -/
theorem DCAssumption.anchor_le_height {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) : m ≤ a := by
  simpa only [h.anchor_fullRank, Fintype.card_fin] using A.rank_le_card_height

/-- Under `DCAssumption`, `ℓ ≤ a`. -/
theorem DCAssumption.le_anchor_height {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) : ℓ ≤ a :=
  h.le_height.trans h.anchor_le_height

/-- Under `DCAssumption`, every user's secret basis `F_i` has full column rank `ℓ`. -/
theorem DCAssumption.rank_basis {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) (i : Fin c) :
    (F i).rank = ℓ := by
  obtain ⟨E, hE, hFi⟩ := h.sameSpan i
  rw [hFi, rank_mul_isUnit _ hE, h.basis_fullRank]

/-- Under `DCAssumption`, `A.mulVec` is injective. -/
theorem DCAssumption.anchor_mulVec_injective {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : DCAssumption A F) : Function.Injective A.mulVec :=
  (mulVec_injective_iff_rank_eq A).mpr h.anchor_fullRank

/-- Under `DCAssumption`, `(F i).mulVec` is injective for every `i : Fin c`. -/
theorem DCAssumption.basis_mulVec_injective {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : DCAssumption A F) (i : Fin c) : Function.Injective (F i).mulVec :=
  (mulVec_injective_iff_rank_eq (F i)).mpr (h.rank_basis i)

/-- Under `DCAssumption`, every transformed anchor `A_i = A * F_i` has full column rank `ℓ`. -/
theorem DCAssumption.rank_anchorRep {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) (i : Fin c) :
    (anchorRep A (F i)).rank = ℓ :=
  rank_mul_of_full_col_rank h.anchor_fullRank (h.rank_basis i)

/-- Under `DCAssumption`, `(anchorRep A (F i)).mulVec` is injective for every `i : Fin c`. -/
theorem DCAssumption.anchorRep_mulVec_injective {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : DCAssumption A F) (i : Fin c) : Function.Injective (anchorRep A (F i)).mulVec :=
  (mulVec_injective_iff_rank_eq _).mpr (h.rank_anchorRep i)

/-- Under `DCAssumption`, `A_i.pinv * A_i = I_ℓ` for every `i : Fin c` (`main.tex:815`). -/
theorem DCAssumption.pinv_mul_anchorRep {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) (i : Fin c) :
    (anchorRep A (F i)).pinv * anchorRep A (F i) = 1 :=
  pinv_mul_self_of_rank_eq (h.rank_anchorRep i)

/-- Pairwise transition matrices under `DCAssumption`: for every `i, j : Fin c`, there exists
`E ∈ GL(ℓ)` such that `F i = F j * E`. -/
theorem DCAssumption.sameSpan_pair {c a m ℓ : ℕ} [NeZero c] {A : Matrix (Fin a) (Fin m) ℝ}
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (h : DCAssumption A F) (i j : Fin c) :
    ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F j * E := by
  obtain ⟨Ei, hEi, hFi⟩ := h.sameSpan i
  obtain ⟨Ej, hEj, hFj⟩ := h.sameSpan j
  obtain ⟨uj, rfl⟩ := hEj
  refine ⟨((uj⁻¹ : _ˣ) : Matrix (Fin ℓ) (Fin ℓ) ℝ) * Ei, uj⁻¹.isUnit.mul hEi, ?_⟩
  rw [hFi, hFj, Matrix.mul_assoc, ← Matrix.mul_assoc (uj : Matrix (Fin ℓ) (Fin ℓ) ℝ),
    Units.mul_inv, Matrix.one_mul]

/-- Under `ODCAssumption`, any transition matrix `E` satisfying `F_i = F_1 * E` is automatically
orthogonal: `E ∈ O(ℓ)` (`main.tex:1236-1242`). -/
theorem ODCAssumption.transition_mem_orthogonalGroup {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {i : Fin c} {E : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hFE : F i = F 0 * E) :
    E ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
  mem_orthogonalGroup_of_mul_right (h.orthonormalCols 0) (hFE ▸ h.orthonormalCols i)

/-- Under `ODCAssumption`, the transition matrix `E_i` in `F_i = F_1 * E_i` is uniquely given by
`E_i = F_1ᵀ * F_i`. -/
theorem ODCAssumption.transition_eq_transpose_mul {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) {i : Fin c} {E : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hFE : F i = F 0 * E) :
    E = (F 0)ᵀ * F i :=
  (h.orthonormalCols 0).eq_transpose_mul_of_eq_mul hFE

/-- Under `ODCAssumption`, `F_1ᵀ * F_i` belongs to `O(ℓ)` and satisfies
`F_i = F_1 * (F_1ᵀ * F_i)` for every `i : Fin c`. -/
theorem ODCAssumption.transpose_mul_self_mem_orthogonalGroup {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (h : ODCAssumption A F) (i : Fin c) :
    (F 0)ᵀ * F i ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ ∧ F i = F 0 * ((F 0)ᵀ * F i) := by
  obtain ⟨E, _, hFE⟩ := h.sameSpan i
  have hEq : E = (F 0)ᵀ * F i := h.transition_eq_transpose_mul hFE
  exact ⟨hEq ▸ h.transition_mem_orthogonalGroup hFE, hEq ▸ hFE⟩

/-- Under column-orthonormal secret bases, orthogonally concordant matrices `G_i ∈ O(ℓ)` exist if
and only if all `F_i` span the same subspace (`main.tex:1244`). -/
theorem exists_isOrthogonallyConcordant_iff_sameSpan {c m ℓ : ℕ} [NeZero c]
    {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ} (hF : ∀ i : Fin c, (F i).IsOrthonormalCols) :
    (∃ G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ, IsOrthogonallyConcordant F G) ↔
      ∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F 0 * E := by
  constructor
  · rintro ⟨G, hG⟩
    exact (exists_isWeaklyConcordant_iff_sameSpan F).mp ⟨G, hG.toWeak⟩
  · intro hspan
    refine ⟨fun i ↦ ((F 0)ᵀ * F i)ᵀ, fun i ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨E, _, hFE⟩ := hspan i
      have hEq : E = (F 0)ᵀ * F i := (hF 0).eq_transpose_mul_of_eq_mul hFE
      have hEorth : E ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
        mem_orthogonalGroup_of_mul_right (hF 0) (hFE ▸ hF i)
      dsimp only
      rw [← hEq, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hEorth
    · have hconst : ∀ k : Fin c, F k * ((F 0)ᵀ * F k)ᵀ = F 0 := fun k ↦ by
        obtain ⟨E, _, hFk⟩ := hspan k
        have hEq : E = (F 0)ᵀ * F k := (hF 0).eq_transpose_mul_of_eq_mul hFk
        have hEorth : E ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ :=
          mem_orthogonalGroup_of_mul_right (hF 0) (hFk ▸ hF k)
        rw [← hEq, hFk, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).mp hEorth,
          Matrix.mul_one]
      rw [hconst i, hconst j]

end Assumptions

/-! ### 5. Concrete non-degenerate non-vacuity witness -/

section Witness

private noncomputable def witnessA : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private noncomputable def witnessF0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private lemma witnessA_transpose_mul_self : witnessAᵀ * witnessA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, Matrix.mul_apply, Fin.sum_univ_four]

private lemma witnessF0_isOrthonormalCols : witnessF0.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessF0, Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete non-degenerate non-vacuity witness for `ODCAssumption` (and `DCAssumption`) with
`c = 2`, `a = 4`, `m = 3`, `ℓ = 2` and distinct secret bases related by the non-trivial Givens
rotation `Matrix.givensFinTwo`. -/
theorem exists_odcAssumption_witness :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ),
      ODCAssumption A F ∧ DCAssumption A F ∧ F 0 ≠ F 1 := by
  let F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun i ↦
    if i = 0 then witnessF0 else witnessF0 * Matrix.givensFinTwo
  have hArank : witnessA.rank = 3 := by
    simpa only [Fintype.card_fin] using
      (Matrix.isOrthonormalCols_iff.mpr witnessA_transpose_mul_self).rank_eq
  have hGorth : Matrix.givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (mem_orthogonalGroup_iff_isOrthonormalCols _).mpr Matrix.isOrthonormalCols_givensFinTwo
  have hGunit : IsUnit Matrix.givensFinTwo := isUnit_of_mem_orthogonalGroup hGorth
  have hODC : ODCAssumption witnessA F := by
    refine ⟨hArank, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨1, isUnit_one, by simp [F]⟩
      · exact ⟨Matrix.givensFinTwo, hGunit, by simp [F]⟩
    · fin_cases i
      · simpa [F] using witnessF0_isOrthonormalCols
      · simpa [F] using isOrthonormalCols_mul_orthogonal witnessF0_isOrthonormalCols hGorth
  have hne : F 0 ≠ F 1 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [F, ↓reduceIte, one_ne_zero] at h01
    rw [Matrix.givensFinTwo_def] at h01
    simp [witnessF0, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨witnessA, F, hODC, hODC.toDCAssumption, hne⟩

end Witness

end Papers.arxiv_2403_02780
