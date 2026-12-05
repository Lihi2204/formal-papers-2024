module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v1),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2410_18234.Defs

import PaperLib.Combinatorics.Network.BipartiteCoupling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polyhedral Cone Representation and Three-Draft Flow Intuition (`arXiv:2410.18234v1`, Appendix D)

This module formalizes Appendix D (`appendix/polyhedral.tex`, `\label{sec:poly}`) of Ashish
Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, and Christos Louizos,
*Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits*
(`arXiv:2410.18234v1`):

1. **Matrix and polyhedral cone formulation on `Ω = Fin 3`** (Appendix D,
   Eqs. `\eqref{eq:A-eq}`--`\eqref{eq:R-mat}`): explicit `5 × 6` equality constraint matrix
   `polyhedralConstraintMatrix`, right-hand side vector `polyhedralRhs p q`, automatic recovery of
   the third-token marginal equation `x 4 + x 5 = q 2 - p 2 ^ 2`, and `9 × 5` dual cone generator
   transpose `polyhedralGeneratorMatrixT`.
2. **Exact generator multiplication, Minkowski--Weyl cone equality, and Farkas equivalence**:
   algebraic evaluation of `R^T b`, both inclusions establishing the Minkowski--Weyl cone identity
   `{y | 0 ≤ A^T y} = {R λ | 0 ≤ λ}`, full four-way equivalence between primal feasibility
   `∃ x ≥ 0, A x = b`, Farkas dual feasibility `∀ y, 0 ≤ A^T y → 0 ≤ y ⬝ᵥ b`, generator
   nonnegativity `0 ≤ R^T b`, and the subset square inequalities
   `∀ S ⊆ Fin 3, (∑ s ∈ S, p s)^2 ≤ ∑ s ∈ S, q s`, together with a concrete nontrivial feasible
   witness `p ≠ q` on `Fin 3`.
3. **Three-draft ternary flow augmentation and unit acceptance** (Appendix D.1,
   `\label{subsec:intuition}`, Eqs. `\eqref{eq:p3-1}`--`\eqref{eq:p3-23}`): verification that
   adding pairwise relaxed marginal inequalities for `K = 3` on `Fin 3` cancels all quadratic and
   linear cross-terms to yield pure cubic bounds `(p_i + p_j)^3`, plus the unit-acceptance
   characterization `optimalSelectionAcceptProb (iidDraftDist 3 p) q = 1` on `Fin 3`.

## Main declarations

* `Papers.«arxiv-2410.18234».polyhedralConstraintMatrix`,
  `Papers.«arxiv-2410.18234».polyhedralRhs`,
  `Papers.«arxiv-2410.18234».polyhedralGeneratorMatrixT`,
  `Papers.«arxiv-2410.18234».polyhedralConstraintMatrix_mulVec_third_marginal`.
* `Papers.«arxiv-2410.18234».polyhedralGeneratorMatrixT_mulVec_rhs`,
  `Papers.«arxiv-2410.18234».exists_conic_generators_of_transpose_nonneg`,
  `Papers.«arxiv-2410.18234».transpose_nonneg_of_conic_generators`,
  `Papers.«arxiv-2410.18234».polyhedralDualCone_eq_generatorCone`,
  `Papers.«arxiv-2410.18234».exists_nonneg_mulVec_eq_polyhedralRhs_iff`,
  `Papers.«arxiv-2410.18234».polyhedralCone_nontrivial_witness`.
* `Papers.«arxiv-2410.18234».ternaryThreeDraftAugmented_of_relaxed`,
  `Papers.«arxiv-2410.18234».ternaryThreeDraft_unitAccept_iff`.

## Source correspondence

* `appendix/polyhedral.tex` (`\label{sec:poly}`,
  Eqs. `\eqref{eq:A-eq}`--`\eqref{eq:R-mat}`, and `\label{subsec:intuition}`,
  Eqs. `\eqref{eq:p3-1}`--`\eqref{eq:p3-23}`, lines 1--122); see
  `README.md#formalization-notes` for display-formula notes on lines 85, 94, and 108.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Polyhedral cone and Farkas / Minkowski--Weyl duality on `Fin 3` -/

section PolyhedralConeFin3

/-- Row `i` of the `5 × 6` two-draft pair-flow equality constraint matrix on `Fin 3`. -/
def polyhedralRow (i : Fin 5) : Fin 6 → ℝ :=
  match i with
  | ⟨0, _⟩ => ![1, 1, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 1, 1, 0, 0]
  | ⟨2, _⟩ => ![1, 0, 1, 0, 0, 0]
  | ⟨3, _⟩ => ![0, 1, 0, 0, 1, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 1, 0, 1]

/-- The `5 × 6` equality constraint matrix relating the six off-diagonal pair-allocation variables
`[α_{0,1}, α_{0,2}, α_{1,0}, α_{1,2}, α_{2,0}, α_{2,1}]^T` on `Fin 3` to the marginal excess and
pair-mass vector `polyhedralRhs p q`. -/
def polyhedralConstraintMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of polyhedralRow

/-- Right-hand side vector `[q_0 - p_0^2, q_1 - p_1^2, 2 p_0 p_1, 2 p_0 p_2, 2 p_1 p_2]^T` for the
two-draft pair-allocation linear system on `Fin 3`. -/
def polyhedralRhs (p q : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![q 0 - p 0 ^ 2, q 1 - p 1 ^ 2, 2 * p 0 * p 1, 2 * p 0 * p 2, 2 * p 1 * p 2]

/-- Row `r` of the `9 × 5` dual-cone extreme-ray generator matrix `polyhedralGeneratorMatrixT`. -/
def polyhedralGenRow (r : Fin 9) : Fin 5 → ℝ :=
  match r with
  | ⟨0, _⟩ => ![1, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 1, 0, 0]
  | ⟨3, _⟩ => ![0, 0, 0, 1, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 1]
  | ⟨5, _⟩ => ![1, 1, -1, 0, 0]
  | ⟨6, _⟩ => ![-1, 0, 1, 1, 0]
  | ⟨7, _⟩ => ![0, -1, 1, 0, 1]
  | ⟨8, _⟩ => ![-1, -1, 1, 1, 1]

/-- The `9 × 5` matrix whose rows are the nine extreme-ray generators of the dual polyhedral cone
`{y : Fin 5 → ℝ | 0 ≤ polyhedralConstraintMatrixᵀ *ᵥ y}`. -/
def polyhedralGeneratorMatrixT : Matrix (Fin 9) (Fin 5) ℝ :=
  Matrix.of polyhedralGenRow

/-- Any solution `x : Fin 6 → ℝ` to `polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q` for
unit-sum vectors `p` and `q` on `Fin 3` automatically satisfies the third-coordinate marginal
equation `x 4 + x 5 = q 2 - p 2 ^ 2`. -/
theorem polyhedralConstraintMatrix_mulVec_third_marginal
    {p q : Fin 3 → ℝ} (hp : ∑ i : Fin 3, p i = 1) (hq : ∑ i : Fin 3, q i = 1)
    {x : Fin 6 → ℝ} (hx : polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q) :
    x 4 + x 5 = q 2 - p 2 ^ 2 := by
  rw [Fin.sum_univ_three] at hp hq
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 2 * p 0 * p 1 + 2 * p 0 * p 2 + 2 * p 1 * p 2 = 1 :=
    (show _ = (p 0 + p 1 + p 2) ^ 2 by ring).trans (by rw [hp]; norm_num)
  have h0 := congr_fun hx ⟨0, by decide⟩; have h1 := congr_fun hx ⟨1, by decide⟩
  have h2 := congr_fun hx ⟨2, by decide⟩; have h3 := congr_fun hx ⟨3, by decide⟩
  have h4 := congr_fun hx ⟨4, by decide⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2 h3 h4
  dsimp [polyhedralConstraintMatrix, polyhedralRow, polyhedralRhs] at h0 h1 h2 h3 h4
  linarith

private lemma polyhedralConstraintMatrix_transpose_mulVec_eq (y : Fin 5 → ℝ) :
    polyhedralConstraintMatrixᵀ *ᵥ y =
      ![y 0 + y 2, y 0 + y 3, y 1 + y 2, y 1 + y 4, y 3, y 4] := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases j <;> dsimp [polyhedralConstraintMatrix, polyhedralRow] <;> ring

/-- Every row `r` of `polyhedralGeneratorMatrixT` belongs to the dual polyhedral cone
`{y : Fin 5 → ℝ | 0 ≤ polyhedralConstraintMatrixᵀ *ᵥ y}`. -/
lemma polyhedralConstraintMatrix_transpose_mulVec_generator (r : Fin 9) (j : Fin 6) :
    0 ≤ (polyhedralConstraintMatrixᵀ *ᵥ polyhedralGeneratorMatrixT r) j := by
  rw [polyhedralConstraintMatrix_transpose_mulVec_eq]
  fin_cases r <;> fin_cases j <;> dsimp [polyhedralGeneratorMatrixT, polyhedralGenRow] <;> norm_num

/-- Multiplying `polyhedralGeneratorMatrixTᵀ` by `c : Fin 9 → ℝ` forms the linear combination
`∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r` of generator rows. -/
lemma polyhedralGeneratorMatrixT_transpose_mulVec (c : Fin 9 → ℝ) :
    polyhedralGeneratorMatrixTᵀ *ᵥ c = ∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Every nonnegative conic combination `polyhedralGeneratorMatrixTᵀ *ᵥ c` (`0 ≤ c`) of the rows of
`polyhedralGeneratorMatrixT` satisfies
`0 ≤ polyhedralConstraintMatrixᵀ *ᵥ (polyhedralGeneratorMatrixTᵀ *ᵥ c)`. -/
theorem transpose_nonneg_of_conic_generators {c : Fin 9 → ℝ} (hc : 0 ≤ c) :
    0 ≤ polyhedralConstraintMatrixᵀ *ᵥ (polyhedralGeneratorMatrixTᵀ *ᵥ c) := by
  intro j
  rw [polyhedralGeneratorMatrixT_transpose_mulVec, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (hc r) (polyhedralConstraintMatrix_transpose_mulVec_generator r j)

/-- Exact product of `polyhedralGeneratorMatrixT` with `polyhedralRhs p q` whenever `p` and `q` sum
to `1` on `Fin 3`. -/
theorem polyhedralGeneratorMatrixT_mulVec_rhs
    {p q : Fin 3 → ℝ} (hp : ∑ i : Fin 3, p i = 1) (hq : ∑ i : Fin 3, q i = 1) :
    polyhedralGeneratorMatrixT *ᵥ polyhedralRhs p q =
      ![q 0 - p 0 ^ 2, q 1 - p 1 ^ 2, 2 * p 0 * p 1, 2 * p 0 * p 2, 2 * p 1 * p 2,
        q 0 + q 1 - (p 0 + p 1) ^ 2, q 1 + q 2 - (p 1 + p 2) ^ 2,
        q 0 + q 2 - (p 0 + p 2) ^ 2, q 2 - p 2 ^ 2] := by
  rw [Fin.sum_univ_three] at hp hq
  have hp2 : p 2 = 1 - p 0 - p 1 := by linarith
  have hq2 : q 2 = 1 - q 0 - q 1 := by linarith
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;>
    dsimp [polyhedralGeneratorMatrixT, polyhedralGenRow, polyhedralRhs] <;>
    simp only [hp2, hq2] <;> ring

private lemma sum_smul_polyhedralGeneratorMatrixT (c : Fin 9 → ℝ) :
    ∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r =
      ![c 0 + c 5 - c 6 - c 8, c 1 + c 5 - c 7 - c 8,
        c 2 - c 5 + c 6 + c 7 + c 8, c 3 + c 6 + c 8, c 4 + c 7 + c 8] := by
  ext k
  rw [Finset.sum_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> dsimp [polyhedralGeneratorMatrixT, polyhedralGenRow] <;> ring

/-- Every vector `y : Fin 5 → ℝ` satisfying `0 ≤ polyhedralConstraintMatrixᵀ *ᵥ y` decomposes as an
explicit nonnegative conic combination `y = ∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r` of the
rows of `polyhedralGeneratorMatrixT`. -/
theorem exists_conic_generators_of_transpose_nonneg {y : Fin 5 → ℝ}
    (hy : ∀ j : Fin 6, 0 ≤ (polyhedralConstraintMatrixᵀ *ᵥ y) j) :
    ∃ c : Fin 9 → ℝ, (∀ r : Fin 9, 0 ≤ c r) ∧
      y = ∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r := by
  rw [polyhedralConstraintMatrix_transpose_mulVec_eq] at hy
  simp_rw [sum_smul_polyhedralGeneratorMatrixT]
  have h02 := hy 0; have h03 := hy 1; have h12 := hy 2
  have h14 := hy 3; have h3 := hy 4; have h4 := hy 5
  dsimp at h02 h03 h12 h14 h3 h4
  by_cases hy0 : 0 ≤ y 0 <;> by_cases hy1 : 0 ≤ y 1
  · by_cases hy2 : 0 ≤ y 2
    · exact ⟨![y 0, y 1, y 2, y 3, y 4, 0, 0, 0, 0],
        fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩
    · exact ⟨![y 0 + y 2, y 1 + y 2, 0, y 3, y 4, -y 2, 0, 0, 0],
        fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩
  · exact ⟨![y 0, 0, y 2 + y 1, y 3, y 4 + y 1, 0, 0, -y 1, 0],
      fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩
  · exact ⟨![0, y 1, y 2 + y 0, y 3 + y 0, y 4, 0, -y 0, 0, 0],
      fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩
  · by_cases hy01 : y 0 ≤ y 1
    · exact ⟨![0, 0, y 2 + y 0, y 3 + y 0, y 4 + y 1, 0, y 1 - y 0, 0, -y 1],
        fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩
    · exact ⟨![0, 0, y 2 + y 1, y 3 + y 0, y 4 + y 1, 0, 0, y 0 - y 1, -y 0],
        fun r ↦ by fin_cases r <;> dsimp <;> linarith, by ext k; fin_cases k <;> dsimp <;> ring⟩

/-- Minkowski--Weyl cone equality identifying the hyperplane cone
`{y : Fin 5 → ℝ | 0 ≤ polyhedralConstraintMatrixᵀ *ᵥ y}` with the finitely generated cone
`{y : Fin 5 → ℝ | ∃ c : Fin 9 → ℝ, 0 ≤ c ∧ polyhedralGeneratorMatrixTᵀ *ᵥ c = y}`. -/
theorem polyhedralDualCone_eq_generatorCone :
    {y : Fin 5 → ℝ | 0 ≤ polyhedralConstraintMatrixᵀ *ᵥ y} =
      {y : Fin 5 → ℝ | ∃ c : Fin 9 → ℝ, 0 ≤ c ∧ polyhedralGeneratorMatrixTᵀ *ᵥ c = y} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨c, hc, hcy⟩ ↦ hcy ▸ transpose_nonneg_of_conic_generators hc⟩
  obtain ⟨c, hc, hyc⟩ := exists_conic_generators_of_transpose_nonneg hy
  exact ⟨c, hc, (polyhedralGeneratorMatrixT_transpose_mulVec c).trans hyc.symm⟩

private lemma finset_fin3_cases_poly (S : Finset (Fin 3)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = Finset.univ := by
  fin_cases S <;> decide

private lemma exists_nonneg_mulVec_of_generator_nonneg
    {p q : Fin 3 → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hr : ∀ r : Fin 9, 0 ≤ (polyhedralGeneratorMatrixT *ᵥ polyhedralRhs p q) r) :
    ∃ x : Fin 6 → ℝ, (∀ j : Fin 6, 0 ≤ x j) ∧
      polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q := by
  rw [polyhedralGeneratorMatrixT_mulVec_rhs hp.sum_eq_one hq.sum_eq_one] at hr
  have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hp.sum_eq_one
  have hq_sum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hq.sum_eq_one
  have hpoly : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 2 * p 0 * p 1 + 2 * p 0 * p 2 + 2 * p 1 * p 2 = 1 :=
    (show _ = (p 0 + p 1 + p 2) ^ 2 by ring).trans (by rw [hp_sum]; norm_num)
  have h01 : (p 0 + p 1) ^ 2 = p 0 ^ 2 + 2 * p 0 * p 1 + p 1 ^ 2 := by ring
  have h02 : (p 0 + p 2) ^ 2 = p 0 ^ 2 + 2 * p 0 * p 2 + p 2 ^ 2 := by ring
  have h12 : (p 1 + p 2) ^ 2 = p 1 ^ 2 + 2 * p 1 * p 2 + p 2 ^ 2 := by ring
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3; have hr4 := hr 4
  have hr5 := hr 5; have hr6 := hr 6; have hr7 := hr 7; have hr8 := hr 8
  dsimp at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
  let L₁ : ℝ := p 1 ^ 2 + 2 * p 0 * p 1 - q 1
  let L₂ : ℝ := q 0 - p 0 ^ 2 - 2 * p 0 * p 2
  let U₁ : ℝ := q 0 - p 0 ^ 2
  let U₂ : ℝ := 2 * p 0 * p 1
  let U₃ : ℝ := 2 * p 1 * p 2 - q 1 + p 1 ^ 2 + 2 * p 0 * p 1
  let t : ℝ := max 0 (max L₁ L₂)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htL₁ : L₁ ≤ t := le_max_of_le_right (le_max_left _ _)
  have htL₂ : L₂ ≤ t := le_max_of_le_right (le_max_right _ _)
  have htU₁ : t ≤ U₁ := max_le hr0
    (max_le (by dsimp [L₁, U₁]; linarith) (by dsimp [L₂, U₁]; linarith))
  have htU₂ : t ≤ U₂ := max_le hr2
    (max_le (by dsimp [L₁, U₂]; linarith) (by dsimp [L₂, U₂]; linarith))
  have htU₃ : t ≤ U₃ := max_le (by dsimp [U₃]; linarith)
    (max_le (by dsimp [L₁, U₃]; linarith) (by dsimp [L₂, U₃]; linarith))
  refine ⟨![t, U₁ - t, U₂ - t, t - L₁, t - L₂, U₃ - t],
    fun j ↦ by fin_cases j <;> dsimp <;> linarith, ?_⟩
  ext k
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases k <;>
    dsimp [polyhedralConstraintMatrix, polyhedralRow, polyhedralRhs, L₁, L₂, U₁, U₂, U₃] <;> ring

/-- Four-way polyhedral cone and Farkas duality equivalence on `Fin 3`: for probability
distributions `p` and `q` on `Fin 3`, primal feasibility `∃ x ≥ 0, A x = b`, Farkas dual
feasibility `∀ y, 0 ≤ A^T y → 0 ≤ y ⬝ᵥ b`, extreme-ray generator nonnegativity `0 ≤ R^T b`, and
the subset square inequalities `∀ S ⊆ Fin 3, (∑ s ∈ S, p s)^2 ≤ ∑ s ∈ S, q s` are all mutually
equivalent. -/
theorem exists_nonneg_mulVec_eq_polyhedralRhs_iff
    {p q : Fin 3 → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ((∃ x : Fin 6 → ℝ, (∀ j : Fin 6, 0 ≤ x j) ∧
        polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q) ↔
      (∀ y : Fin 5 → ℝ,
        (∀ j : Fin 6, 0 ≤ (polyhedralConstraintMatrixᵀ *ᵥ y) j) →
          0 ≤ y ⬝ᵥ polyhedralRhs p q)) ∧
    ((∀ y : Fin 5 → ℝ,
        (∀ j : Fin 6, 0 ≤ (polyhedralConstraintMatrixᵀ *ᵥ y) j) →
          0 ≤ y ⬝ᵥ polyhedralRhs p q) ↔
      (∀ r : Fin 9, 0 ≤ (polyhedralGeneratorMatrixT *ᵥ polyhedralRhs p q) r)) ∧
    ((∀ r : Fin 9, 0 ≤ (polyhedralGeneratorMatrixT *ᵥ polyhedralRhs p q) r) ↔
      (∀ S : Finset (Fin 3), (∑ s ∈ S, p s) ^ 2 ≤ ∑ s ∈ S, q s)) ∧
    ((∃ x : Fin 6 → ℝ, (∀ j : Fin 6, 0 ≤ x j) ∧
        polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q) ↔
      (∀ S : Finset (Fin 3), (∑ s ∈ S, p s) ^ 2 ≤ ∑ s ∈ S, q s)) := by
  let P₁ : Prop := ∃ x : Fin 6 → ℝ, (∀ j : Fin 6, 0 ≤ x j) ∧
    polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q
  let P₂ : Prop := ∀ y : Fin 5 → ℝ,
    (∀ j : Fin 6, 0 ≤ (polyhedralConstraintMatrixᵀ *ᵥ y) j) → 0 ≤ y ⬝ᵥ polyhedralRhs p q
  let P₃ : Prop := ∀ r : Fin 9, 0 ≤ (polyhedralGeneratorMatrixT *ᵥ polyhedralRhs p q) r
  let P₄ : Prop := ∀ S : Finset (Fin 3), (∑ s ∈ S, p s) ^ 2 ≤ ∑ s ∈ S, q s
  have h12 : P₁ → P₂ := by
    rintro ⟨x, hx, hAx⟩ y hy
    rw [← hAx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hx j)
  have h23 : P₂ → P₃ := fun hy r ↦ by
    simpa [Matrix.mulVec] using
      hy (polyhedralGeneratorMatrixT r) (polyhedralConstraintMatrix_transpose_mulVec_generator r)
  have h32 : P₃ → P₂ := by
    intro hr y hy
    obtain ⟨c, hc, rfl⟩ := exists_conic_generators_of_transpose_nonneg hy
    have hdot : (∑ r : Fin 9, c r • polyhedralGeneratorMatrixT r) ⬝ᵥ polyhedralRhs p q =
        ∑ r : Fin 9, c r * (polyhedralGeneratorMatrixT r ⬝ᵥ polyhedralRhs p q) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hdot]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc r) (hr r)
  have h34 : P₃ ↔ P₄ := by
    dsimp only [P₃, P₄]
    rw [polyhedralGeneratorMatrixT_mulVec_rhs hp.sum_eq_one hq.sum_eq_one]
    constructor
    · intro hr S
      rcases finset_fin3_cases_poly S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simpa using hr 0
      · simpa using hr 1
      · simpa using hr 8
      · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hr 5
      · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hr 7
      · simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hr 6
      · rw [hp.sum_eq_one, hq.sum_eq_one, one_pow]
    · intro hS r
      fin_cases r
      · exact sub_nonneg.2 (by simpa using hS {0})
      · exact sub_nonneg.2 (by simpa using hS {1})
      · exact mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg 0)) (hp.nonneg 1)
      · exact mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg 0)) (hp.nonneg 2)
      · exact mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg 1)) (hp.nonneg 2)
      · exact sub_nonneg.2
          (by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hS {0, 1})
      · exact sub_nonneg.2
          (by simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hS {1, 2})
      · exact sub_nonneg.2
          (by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hS {0, 2})
      · exact sub_nonneg.2 (by simpa using hS {2})
  have h31 := exists_nonneg_mulVec_of_generator_nonneg hp hq
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, h32⟩, h34,
    ⟨fun h1 ↦ h34.1 (h23 (h12 h1)), fun h4 ↦ h31 (h34.2 h4)⟩⟩

/-- Concrete nontrivial witness on `Fin 3`: distinct strictly positive probability distributions
`p = ![1/2, 1/3, 1/6]` and `q = ![5/12, 7/18, 7/36]` satisfy `p ≠ q` and admit a nonnegative
solution `x ≥ 0` to `polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q`. -/
theorem polyhedralCone_nontrivial_witness :
    ∃ p q : Fin 3 → ℝ, IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      ∃ x : Fin 6 → ℝ, 0 ≤ x ∧ polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let q : Fin 3 → ℝ := ![5 / 12, 7 / 18, 7 / 36]
  let x : Fin 6 → ℝ := ![1 / 9, 1 / 18, 2 / 9, 1 / 18, 1 / 9, 1 / 18]
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num,
      by rw [Fin.sum_univ_three]; dsimp [p]; norm_num⟩
  have hq : IsProbDist q := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num,
      by rw [Fin.sum_univ_three]; dsimp [q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by
    have h0 := congr_fun h 0; dsimp [p, q] at h0; norm_num at h0
  have hx : 0 ≤ x := fun j ↦ by fin_cases j <;> dsimp [x] <;> norm_num
  have hAx : polyhedralConstraintMatrix *ᵥ x = polyhedralRhs p q := by
    ext k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    fin_cases k <;>
      dsimp [polyhedralConstraintMatrix, polyhedralRow, polyhedralRhs, p, q, x] <;> norm_num
  exact ⟨p, q, hp, hq, hpq, x, hx, hAx⟩

end PolyhedralConeFin3

/-! ### Appendix D.1: Three-draft ternary flow augmentation (`\label{subsec:intuition}`) -/

section ThreeDraftTernaryIntuition

/-- For three drafts on a three-element alphabet, summing any pair of single-token relaxed marginal
inequalities `p_i^3 + ... ≤ q_i` and substituting the multiset conservation identities
`α_{i,i,j}(i) + α_{i,i,j}(j) = 3 p_i^2 p_j` cancels all quadratic and linear cross-terms, yielding
pure cubic pairwise bounds `(p_i + p_j)^3 + ... ≤ q_i + q_j`. -/
theorem ternaryThreeDraftAugmented_of_relaxed
    (p q : Fin 3 → ℝ)
    (a112_1 a112_2 a122_1 a122_2 a113_1 a113_3 a133_1 a133_3
     a223_2 a223_3 a233_2 a233_3 a123_1 a123_2 a123_3 : ℝ)
    (h112 : a112_1 + a112_2 = 3 * p 0 ^ 2 * p 1)
    (h122 : a122_1 + a122_2 = 3 * p 0 * p 1 ^ 2)
    (h113 : a113_1 + a113_3 = 3 * p 0 ^ 2 * p 2)
    (h133 : a133_1 + a133_3 = 3 * p 0 * p 2 ^ 2)
    (h223 : a223_2 + a223_3 = 3 * p 1 ^ 2 * p 2)
    (h233 : a233_2 + a233_3 = 3 * p 1 * p 2 ^ 2)
    (hq0 : p 0 ^ 3 + a112_1 + a122_1 + a113_1 + a133_1 + a123_1 ≤ q 0)
    (hq1 : p 1 ^ 3 + a112_2 + a122_2 + a223_2 + a233_2 + a123_2 ≤ q 1)
    (hq2 : p 2 ^ 3 + a113_3 + a133_3 + a223_3 + a233_3 + a123_3 ≤ q 2) :
    (p 0 + p 1) ^ 3 + a113_1 + a133_1 + a123_1 + a223_2 + a233_2 + a123_2 ≤ q 0 + q 1 ∧
    (p 0 + p 2) ^ 3 + a112_1 + a122_1 + a123_1 + a223_3 + a233_3 + a123_3 ≤ q 0 + q 2 ∧
    (p 1 + p 2) ^ 3 + a112_2 + a122_2 + a123_2 + a113_3 + a133_3 + a123_3 ≤ q 1 + q 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith [
    show (p 0 + p 1) ^ 3 = p 0 ^ 3 + 3 * p 0 ^ 2 * p 1 + 3 * p 0 * p 1 ^ 2 + p 1 ^ 3 by ring,
    show (p 0 + p 2) ^ 3 = p 0 ^ 3 + 3 * p 0 ^ 2 * p 2 + 3 * p 0 * p 2 ^ 2 + p 2 ^ 3 by ring,
    show (p 1 + p 2) ^ 3 = p 1 ^ 3 + 3 * p 1 ^ 2 * p 2 + 3 * p 1 * p 2 ^ 2 + p 2 ^ 3 by ring]

private lemma iidDraft_unitAccept_iff_forall_subset {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : ℕ} [NeZero K] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist K p) q = 1 ↔
      ∀ S : Finset Ω, (∑ s ∈ S, p s) ^ K ≤ ∑ s ∈ S, q s := by
  let pJ : (Fin K → Ω) → ℝ := iidDraftDist K p
  have hpJ : IsProbDist pJ := isProbDist_iidDraftDist K hp
  have hrow_le : ∀ {P : (Fin K → Ω) → Ω → ℝ}, IsSelectionKernel P → ∀ x,
      ∑ y ∈ Finset.univ.image x, pJ x * P x y ≤ pJ x := fun {P} hP x ↦ by
    calc
      ∑ y ∈ Finset.univ.image x, pJ x * P x y
        ≤ ∑ y : Ω, pJ x * P x y :=
          Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (hpJ.nonneg x) ((hP x).nonneg y)
      _ = pJ x * ∑ y : Ω, P x y := (Finset.mul_sum _ _ _).symm
      _ = pJ x := by rw [(hP x).sum_eq_one, mul_one]
  have hacc_le_one : ∀ P, IsSelectionKernel P → selectionAcceptProb pJ P ≤ 1 := fun P hP ↦
    (Finset.sum_le_sum fun x _ ↦ hrow_le hP x).trans_eq hpJ.sum_eq_one
  have hP₀ : IsTargetPreservingKernel pJ q (fun _ z ↦ q z) :=
    ⟨fun _ ↦ hq, fun z ↦ by rw [← Finset.sum_mul, hpJ.sum_eq_one, one_mul]⟩
  have hne_set : (selectionAcceptProb pJ '' {P | IsTargetPreservingKernel pJ q P}).Nonempty :=
    ⟨_, ⟨fun _ z ↦ q z, hP₀, rfl⟩⟩
  have hbdd : BddAbove (selectionAcceptProb pJ '' {P | IsTargetPreservingKernel pJ q P}) :=
    ⟨1, by rintro _ ⟨P, hP, rfl⟩; exact hacc_le_one P hP.1⟩
  constructor
  · intro hopt S
    let A : Finset (Fin K → Ω) := Finset.univ.filter fun x : Fin K → Ω ↦ ∀ i, x i ∈ S
    have hcut : optimalSelectionAcceptProb pJ q ≤
        (∑ y ∈ S, q y) + (1 - (∑ s ∈ S, p s) ^ K) := by
      refine csSup_le hne_set ?_
      rintro _ ⟨P, hP, rfl⟩
      have hsplit : selectionAcceptProb pJ P =
          (∑ x ∈ A, ∑ y ∈ Finset.univ.image x, pJ x * P x y) +
            ∑ x ∈ Aᶜ, ∑ y ∈ Finset.univ.image x, pJ x * P x y := by
        rw [selectionAcceptProb_apply, ← Finset.sum_add_sum_compl A]
      have hA_le : (∑ x ∈ A, ∑ y ∈ Finset.univ.image x, pJ x * P x y) ≤ ∑ y ∈ S, q y := by
        calc
          (∑ x ∈ A, ∑ y ∈ Finset.univ.image x, pJ x * P x y)
            ≤ ∑ x ∈ A, ∑ y ∈ S, pJ x * P x y := by
              refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun y _ _ ↦ mul_nonneg (hpJ.nonneg x) ((hP.1 x).nonneg y)
              intro y hy
              rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
              exact (Finset.mem_filter.1 hx).2 i
          _ ≤ ∑ x : Fin K → Ω, ∑ y ∈ S, pJ x * P x y :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦
                Finset.sum_nonneg fun y _ ↦ mul_nonneg (hpJ.nonneg x) ((hP.1 x).nonneg y)
          _ = ∑ y ∈ S, ∑ x : Fin K → Ω, pJ x * P x y := Finset.sum_comm
          _ = ∑ y ∈ S, q y := Finset.sum_congr rfl fun y _ ↦ hP.2 y
      have hcompl : (∑ x ∈ A, pJ x) + ∑ x ∈ Aᶜ, pJ x = 1 := by
        rw [Finset.sum_add_sum_compl, hpJ.sum_eq_one]
      have hpow : ∑ x ∈ A, pJ x = (∑ s ∈ S, p s) ^ K := sum_iidDraftDist_filter_eq_pow K p S
      linarith [Finset.sum_le_sum fun x (_ : x ∈ Aᶜ) ↦ hrow_le hP.1 x]
    linarith
  · intro hS
    have hcoup : ∃ f : (Fin K → Ω) → Ω → ℝ,
        TauCeti.IsEdgeSupportedCoupling (fun x y ↦ y ∈ Finset.univ.image x) pJ q f := by
      rw [TauCeti.exists_isEdgeSupportedCoupling_iff hpJ.nonneg hq.nonneg]
      refine ⟨hpJ.sum_eq_one.trans hq.sum_eq_one.symm, fun A B hAB ↦ ?_⟩
      calc
        ∑ x ∈ A, pJ x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ B), pJ x :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_filter.2
              ⟨Finset.mem_univ x, fun i ↦ hAB x hx (x i)
                (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩) fun x _ _ ↦ hpJ.nonneg x
        _ = (∑ s ∈ B, p s) ^ K := sum_iidDraftDist_filter_eq_pow K p B
        _ ≤ ∑ s ∈ B, q s := hS B
    obtain ⟨f, hf⟩ := hcoup
    let i₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
    let P : (Fin K → Ω) → Ω → ℝ := fun x y ↦
      if pJ x = 0 then (if y = x i₀ then 1 else 0) else f x y / pJ x
    have hmul : ∀ x y, pJ x * P x y = f x y := fun x y ↦ by
      dsimp only [P]
      by_cases h0 : pJ x = 0
      · rw [ite_eq_left h0, h0, zero_mul]
        linarith [hf.nonneg x y, show f x y ≤ pJ x by
          rw [← hf.sum_right x]
          exact Finset.single_le_sum (fun z _ ↦ hf.nonneg x z) (Finset.mem_univ y)]
      · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]
    have hP_sel : IsSelectionKernel P := fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ by
      dsimp only [P]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (hf.nonneg x y) (hpJ.nonneg x), by
      dsimp only [P]
      by_cases h0 : pJ x = 0
      · simp_rw [ite_eq_left h0]; simp
      · simp_rw [ite_eq_right h0]; rw [← Finset.sum_div, hf.sum_right x, div_self h0]⟩
    have hP_tp : IsTargetPreservingKernel pJ q P :=
      ⟨hP_sel, fun z ↦ by simp_rw [hmul]; exact hf.sum_left z⟩
    have hP_acc : selectionAcceptProb pJ P = 1 := by
      rw [selectionAcceptProb_apply]
      have hrow : ∀ x : Fin K → Ω, ∑ y ∈ Finset.univ.image x, pJ x * P x y = pJ x := fun x ↦ by
        simp_rw [hmul]
        rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hf.eq_zero_of_not_rel hy]
        exact hf.sum_right x
      simp_rw [hrow, hpJ.sum_eq_one]
    exact le_antisymm
      (csSup_le hne_set (by rintro _ ⟨Q, hQ, rfl⟩; exact hacc_le_one Q hQ.1))
      (le_csSup hbdd ⟨P, hP_tp, hP_acc⟩)

/-- For `3` independent identically distributed drafts on `Fin 3`, the optimal token-selection
acceptance probability `optimalSelectionAcceptProb (iidDraftDist 3 p) q` equals `1` if and only if
`p i ^ 3 ≤ q i` for all `i : Fin 3` and `(p i + p j) ^ 3 ≤ q i + q j` for all `i ≠ j`. -/
theorem ternaryThreeDraft_unitAccept_iff
    {p q : Fin 3 → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist 3 p) q = 1 ↔
      (∀ i : Fin 3, p i ^ 3 ≤ q i) ∧ (∀ i j : Fin 3, i ≠ j → (p i + p j) ^ 3 ≤ q i + q j) := by
  rw [iidDraft_unitAccept_iff_forall_subset hp hq]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h {i},
      fun i j hij ↦ by simpa [Finset.sum_pair hij] using h {i, j}⟩
  · rintro ⟨h1, h2⟩ S
    rcases finset_fin3_cases_poly S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simpa using h1 0
    · simpa using h1 1
    · simpa using h1 2
    · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using h2 0 1 (by decide)
    · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using h2 0 2 (by decide)
    · simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using h2 1 2 (by decide)
    · rw [hp.sum_eq_one, hq.sum_eq_one, one_pow]

end ThreeDraftTernaryIntuition

end Papers.arxiv_2410_18234
