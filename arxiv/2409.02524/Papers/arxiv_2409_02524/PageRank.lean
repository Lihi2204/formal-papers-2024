module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import Papers.arxiv_2409_02524.Defs
public import PaperLib.LinearAlgebra.Matrix.MMatrix

import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Enforcing PageRank Centrality

Formalization of Section 4 (`\label{sec:pagerank}`) of Cipolla–Durastante–Meini
(`arXiv:2409.02524v2`):

1. **PageRank perturbation objective and feasibility**: `pageRankObjective`,
   `IsPageRankFeasible`, degree/transition invariance under `Δ *ᵥ 1 = 0`, and the fixed-degree
   stationary linear-system equivalence `googleRowMatrix_transpose_mulVec_eq_iff_fixed_D`.
2. **Singular M-matrix structure and constructive feasibility**:
   `isSingularMMatrix_one_sub_transitionMatrix`, `stationaryTransitionVec`,
   `isUnit_one_sub_transitionMatrix_add_vecMulVec`, `pageRankSigmaStar`, `pageRankDeltaFamily`,
   `eq_sigmahatpi`, `pageRank_feasibility_of_pattern`, and `pageRank_feasibility`.
3. **Stochastic interpretability and spectral-shift bound**: `diagRatioMin`,
   `transitionMatrix_add_mem_rowStochastic_of_diagRatioMin_nonneg`, `rHat`, `alphaHat`, `pHat`,
   `gHat`, `pageRank_interpretability_neg`, and `abs_diagRatioMin_le_of_diag_zero`.
4. **Perturbation lower bounds**: `pageRank_diff_identity`, `pageRank_entryL1_bound`, and
   `pageRank_l1OpNorm_bound`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`),
Section 4 (`\label{sec:pagerank}`): Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`),
Remark 3, Proposition 4.2 (`\label{pro:interpretability}`), Remark 4 (`\label{rema:r_hat}`), and
Proposition 4.3.

## Formalization notes

* Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`) assumes `∀ i, 0 < πHat i`, which
  `pageRank_feasibility` formalizes directly (`pageRank_feasibility_zero_piHat_counterexample` in
  `ExamplesAndErrata.lean` demonstrates sharpness of strict positivity).
* For general patterns `M ≠ A` (Section 4, Remark 3), off-diagonal nonnegativity of
  `A + D_σ (M - D)` requires `σ ≥ 0` rather than `σ ≥ -1`; `pageRank_feasibility_of_pattern`
  chooses `γ > γ₀` yielding `∀ i, 0 ≤ σ i`.
* The proof of Proposition 4.3 writes `(I - α D⁻¹ A)ᵀ (π - πHat) = α Δᵀ D⁻¹ πHat`; the exact
  left-hand difference is `πHat - π` (`pageRank_diff_identity`).
* Proposition 4.3 states the lower bound with `‖Δ‖₁`, which holds as stated for the entrywise `ℓ¹`
  norm `Matrix.entryL1Norm Δ` (`pageRank_entryL1_bound`); for the induced `ℓ¹` operator norm
  `Matrix.l1OpNorm`, it requires a `(Fintype.card ι : ℝ)` factor (`pageRank_l1OpNorm_bound`; see
  `pageRank_prop_L756_l1OpNorm_counterexample` in `ExamplesAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix

section FeasibilityDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PageRank perturbation objective `J(Δ) = β ‖Δ‖_F² + (1 - β) ‖off-diag(Δ)‖₁`. -/
noncomputable def pageRankObjective (β : ℝ) (Δ : Matrix ι ι ℝ) : ℝ :=
  β * frobeniusNorm Δ ^ 2 + (1 - β) * Matrix.entryL1Norm (offDiagMatrix Δ)

/-- Definitional expansion of `pageRankObjective`. -/
theorem pageRankObjective_def (β : ℝ) (Δ : Matrix ι ι ℝ) :
    pageRankObjective β Δ =
      β * frobeniusNorm Δ ^ 2 + (1 - β) * Matrix.entryL1Norm (offDiagMatrix Δ) := by rfl

theorem pageRankObjective_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (Δ : Matrix ι ι ℝ) :
    0 ≤ pageRankObjective β Δ := by
  rw [pageRankObjective_def]
  exact add_nonneg (mul_nonneg hβ0 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hβ1) (Matrix.entryL1Norm_nonneg _))

/-- Feasibility predicate for enforcing PageRank vector `πHat` under sparsity pattern `M + 1`,
degree preservation `Δ *ᵥ 1 = 0`, and off-diagonal nonnegativity of `A + Δ`. -/
def IsPageRankFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (Δ : Matrix ι ι ℝ) : Prop :=
  InPattern (M + 1) Δ ∧ Δ *ᵥ (fun _ ↦ 1) = 0 ∧
    (∀ i j, i ≠ j → 0 ≤ (A + Δ) i j) ∧ (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat

/-- Definitional expansion of `IsPageRankFeasible`. -/
theorem isPageRankFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (Δ : Matrix ι ι ℝ) :
    IsPageRankFeasible M A α v πHat Δ ↔
      InPattern (M + 1) Δ ∧ Δ *ᵥ (fun _ ↦ 1) = 0 ∧
        (∀ i j, i ≠ j → 0 ≤ (A + Δ) i j) ∧ (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
  rfl

@[simp]
theorem isPageRankFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {v πHat : ι → ℝ}
    {Δ : Matrix ι ι ℝ} :
    IsPageRankFeasible M A α v πHat Δ ↔
      InPattern (M + 1) Δ ∧ Δ *ᵥ (fun _ ↦ 1) = 0 ∧
        (∀ i j, i ≠ j → 0 ≤ (A + Δ) i j) ∧ (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
  rfl

omit [DecidableEq ι] in
/-- Degree preservation `Δ *ᵥ 1 = 0` leaves the out-degree vector unchanged. -/
theorem degreeVec_add_of_mulVec_ones_eq_zero {A Δ : Matrix ι ι ℝ}
    (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) : degreeVec (A + Δ) = degreeVec A := by
  rw [degreeVec_def, degreeVec_def, Matrix.add_mulVec, hΔ, add_zero]

/-- Degree preservation `Δ *ᵥ 1 = 0` leaves the degree matrix unchanged. -/
theorem degreeMatrix_add_of_mulVec_ones_eq_zero {A Δ : Matrix ι ι ℝ}
    (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) : degreeMatrix (A + Δ) = degreeMatrix A := by
  rw [degreeMatrix_def, degreeMatrix_def, degreeVec_add_of_mulVec_ones_eq_zero hΔ]

/-- Degree preservation `Δ *ᵥ 1 = 0` fixes `D` in `transitionMatrix (A + Δ) = D⁻¹ (A + Δ)`. -/
theorem transitionMatrix_add_of_mulVec_ones_eq_zero {A Δ : Matrix ι ι ℝ}
    (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) :
    transitionMatrix (A + Δ) = (degreeMatrix A)⁻¹ * (A + Δ) := by
  rw [transitionMatrix_def, degreeMatrix_add_of_mulVec_ones_eq_zero hΔ]

/-- Under `Δ *ᵥ 1 = 0`, `googleRowMatrix α (A + Δ) v` coincides with `tildeG` using fixed `D`. -/
theorem googleRowMatrix_add_eq_of_mulVec_ones_eq_zero {A Δ : Matrix ι ι ℝ}
    (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) (α : ℝ) (v : ι → ℝ) :
    googleRowMatrix α (A + Δ) v =
      α • ((degreeMatrix A)⁻¹ * (A + Δ)) + (1 - α) • Matrix.vecMulVec (fun _ ↦ 1) v := by
  rw [googleRowMatrix_def, transitionMatrix_add_of_mulVec_ones_eq_zero hΔ]

/-- Under `Δ *ᵥ 1 = 0` and `∑ i, πHat i = 1`, stationarity `(googleRowMatrix α (A + Δ) v)ᵀ *ᵥ
πHat = πHat` is equivalent to `(1 - α • (D⁻¹ (A + Δ))ᵀ) *ᵥ πHat = (1 - α) • v`. -/
theorem googleRowMatrix_transpose_mulVec_eq_iff_fixed_D {A Δ : Matrix ι ι ℝ}
    (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) (α : ℝ) (v : ι → ℝ) {πHat : ι → ℝ}
    (hπ_sum : ∑ i : ι, πHat i = 1) :
    (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat ↔
      ((1 : Matrix ι ι ℝ) - α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ) *ᵥ πHat = (1 - α) • v := by
  have hvec : (Matrix.vecMulVec v (fun _ : ι ↦ (1 : ℝ))) *ᵥ πHat = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hπ_sum]
  have hG : (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat =
      α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ *ᵥ πHat + (1 - α) • v := by
    rw [googleRowMatrix_add_eq_of_mulVec_ones_eq_zero hΔ, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvec]
  rw [hG, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith

private lemma inv_degreeMatrix_eq_diagonal {A : Matrix ι ι ℝ}
    (hrow : ∀ i, degreeVec A i ≠ 0) :
    (degreeMatrix A)⁻¹ = Matrix.diagonal (fun i ↦ (degreeVec A i)⁻¹) := by
  let u : (ι → ℝ)ˣ :=
    ⟨degreeVec A, fun k ↦ (degreeVec A k)⁻¹,
      funext fun k ↦ mul_inv_cancel₀ (hrow k),
      funext fun k ↦ inv_mul_cancel₀ (hrow k)⟩
  rw [degreeMatrix_def, Matrix.inv_diagonal, Ring.inverse_unit u]
  rfl

private lemma inv_degreeMatrix_mul_degreeMatrix {A : Matrix ι ι ℝ}
    (hrow : ∀ i, degreeVec A i ≠ 0) :
    (degreeMatrix A)⁻¹ * degreeMatrix A = 1 := by
  rw [inv_degreeMatrix_eq_diagonal hrow, degreeMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (hrow i)

omit [DecidableEq ι] in
private lemma degreeVec_eq_of_mulVec_ones_eq {M A : Matrix ι ι ℝ}
    (hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) : degreeVec M = degreeVec A := by
  rw [degreeVec_def, degreeVec_def, hMA]

private lemma inv_degreeMatrix_mul_eq_transitionMatrix {M A : Matrix ι ι ℝ}
    (hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) :
    (degreeMatrix A)⁻¹ * M = transitionMatrix M := by
  rw [transitionMatrix_def, degreeMatrix_def, degreeMatrix_def,
    degreeVec_eq_of_mulVec_ones_eq hMA]

end FeasibilityDefs

section MMatrixAndFeasibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an irreducible matrix `M` with strictly positive out-degrees on a nonempty index set,
`1 - transitionMatrix M` is a singular M-matrix. -/
theorem isSingularMMatrix_one_sub_transitionMatrix [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) (hrow : ∀ i, 0 < degreeVec M i) :
    ((1 : Matrix ι ι ℝ) - transitionMatrix M).IsSingularMMatrix := by
  have hZ : ((1 : Matrix ι ι ℝ) - transitionMatrix M).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    change (1 : Matrix ι ι ℝ) i j - transitionMatrix M i j ≤ 0
    rw [Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
    exact transitionMatrix_nonneg hM.nonneg i j
  have hsto := transitionMatrix_mem_rowStochastic hM.nonneg hrow
  have hP1 : transitionMatrix M *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    Matrix.one_vecMul_of_mem_rowStochastic hsto
  refine hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP1, sub_self]

/-- Canonical stationary left eigenvector of `transitionMatrix M` when it exists (`0` otherwise).
-/
noncomputable def stationaryTransitionVec (M : Matrix ι ι ℝ) : ι → ℝ := by
  classical
  exact if h : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* transitionMatrix M = w
    then h.choose else 0

/-- Definitional expansion of `stationaryTransitionVec`. -/
theorem stationaryTransitionVec_def (M : Matrix ι ι ℝ) :
    stationaryTransitionVec M = by
      classical
      exact if h : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* transitionMatrix M = w
        then h.choose else 0 := by rfl

/-- When `M` is irreducible with positive degrees on a nonempty index set,
`stationaryTransitionVec M` is the unique strictly positive probability vector satisfying
`w ᵥ* transitionMatrix M = w`. -/
theorem stationaryTransitionVec_spec [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) (hrow : ∀ i, 0 < degreeVec M i) :
    ((∀ i, 0 < stationaryTransitionVec M i) ∧
        ∑ i, stationaryTransitionVec M i = 1 ∧
        stationaryTransitionVec M ᵥ* transitionMatrix M = stationaryTransitionVec M) ∧
      ∀ w' : ι → ℝ, (∀ i, 0 < w' i) → ∑ i, w' i = 1 → w' ᵥ* transitionMatrix M = w' →
        w' = stationaryTransitionVec M := by
  have hsto := transitionMatrix_mem_rowStochastic hM.nonneg hrow
  have hirr := transitionMatrix_isIrreducible hM hrow
  obtain ⟨w₀, hw₀, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr
  have hex : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* transitionMatrix M = w :=
    ⟨w₀, hw₀⟩
  have hdef : stationaryTransitionVec M = hex.choose := by
    classical simp [stationaryTransitionVec_def, hex]
  have hw : (∀ i, 0 < stationaryTransitionVec M i) ∧
      ∑ i, stationaryTransitionVec M i = 1 ∧
      stationaryTransitionVec M ᵥ* transitionMatrix M = stationaryTransitionVec M := by
    rw [hdef]
    exact hex.choose_spec
  refine ⟨hw, fun w' hw'_pos hw'_sum hw'_stat ↦ ?_⟩
  exact (huniq w' ⟨hw'_pos, hw'_sum, hw'_stat⟩).trans (huniq _ hw).symm

/-- For irreducible `M` with positive degrees on a nonempty index set, the rank-one shifted
matrix `1 - transitionMatrix M + 1 ⬝ wᵀ` is a unit. -/
theorem isUnit_one_sub_transitionMatrix_add_vecMulVec [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) (hrow : ∀ i, 0 < degreeVec M i) :
    IsUnit ((1 : Matrix ι ι ℝ) - transitionMatrix M +
      Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M)) := by
  set P : Matrix ι ι ℝ := transitionMatrix M
  set w : ι → ℝ := stationaryTransitionVec M
  set E : Matrix ι ι ℝ := Matrix.vecMulVec (fun _ ↦ 1) w
  set Q : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - P + E
  have hw := (stationaryTransitionVec_spec hM hrow).1
  have hsto := transitionMatrix_mem_rowStochastic hM.nonneg hrow
  have hirr := transitionMatrix_isIrreducible hM hrow
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set z : ι → ℝ := x - y
  have hQz : Q *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hwE : w ᵥ* E = w := by
    ext j
    simp only [E, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul]
    rw [show ∑ i : ι, w i = 1 from hw.2.1, one_mul]
  have hwQ : w ᵥ* Q = w := by
    have hw1P : w ᵥ* ((1 : Matrix ι ι ℝ) - P) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, hw.2.2, sub_self]
    rw [Matrix.vecMul_add, hw1P, zero_add, hwE]
  have hwz : w ⬝ᵥ z = 0 := by
    calc w ⬝ᵥ z = (w ᵥ* Q) ⬝ᵥ z := by rw [hwQ]
      _ = w ⬝ᵥ (Q *ᵥ z) := (Matrix.dotProduct_mulVec w Q z).symm
      _ = 0 := by rw [hQz, dotProduct_zero]
  have hEz : E *ᵥ z = 0 := by
    ext i
    simpa [E, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] using hwz
  have hPz : P *ᵥ z = (1 : ℝ) • z := by
    have h1Pz : ((1 : Matrix ι ι ℝ) - P) *ᵥ z = 0 := by
      have hsum : ((1 : Matrix ι ι ℝ) - P) *ᵥ z + E *ᵥ z = Q *ᵥ z :=
        (Matrix.add_mulVec ((1 : Matrix ι ι ℝ) - P) E z).symm
      rwa [hQz, hEz, add_zero] at hsum
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1Pz
    rw [one_smul]
    exact h1Pz.symm
  have hP1 : P *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    rw [one_smul]
    exact Matrix.one_vecMul_of_mem_rowStochastic hsto
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hP1 hPz
  have hc0 : c = 0 := by
    rw [hc, dotProduct_smul, smul_eq_mul] at hwz
    have hw1 : w ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) = 1 := by simpa [dotProduct] using hw.2.1
    rw [hw1, mul_one] at hwz
    exact hwz
  rw [hc, hc0, zero_smul]

/-- Transpose version of `isUnit_one_sub_transitionMatrix_add_vecMulVec`. -/
theorem isUnit_one_sub_transitionMatrix_add_vecMulVec_transpose [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) (hrow : ∀ i, 0 < degreeVec M i) :
    IsUnit (((1 : Matrix ι ι ℝ) - transitionMatrix M +
      Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M))ᵀ) := by
  have hu := isUnit_one_sub_transitionMatrix_add_vecMulVec hM hrow
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - transitionMatrix M +
      Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M))ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

/-- Particular solution vector `σ_*` from the proof of Proposition 4.1
(`\label{pro:feasibility-conditions-PR}`). -/
noncomputable def pageRankSigmaStar (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) :
    ι → ℝ :=
  let Q : Matrix ι ι ℝ :=
    (1 : Matrix ι ι ℝ) - transitionMatrix M +
      Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M)
  let rhs : ι → ℝ :=
    α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat)
  fun i ↦ (πHat i)⁻¹ * (Qᵀ⁻¹ *ᵥ rhs) i

/-- Definitional expansion of `pageRankSigmaStar`. -/
theorem pageRankSigmaStar_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) :
    pageRankSigmaStar M A α v πHat =
      fun i ↦ (πHat i)⁻¹ *
        ((((1 : Matrix ι ι ℝ) - transitionMatrix M +
          Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M))ᵀ⁻¹ *ᵥ
          (α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat)))
          i) := by
  rfl

@[simp]
theorem pageRankSigmaStar_apply (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) (i : ι) :
    pageRankSigmaStar M A α v πHat i =
      (πHat i)⁻¹ *
        ((((1 : Matrix ι ι ℝ) - transitionMatrix M +
          Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec M))ᵀ⁻¹ *ᵥ
          (α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat)))
          i) := by
  rfl

/-- One-parameter family of pattern-preserving perturbations `D_σ (M - D)` with
`σ = σ_* + γ D_{πHat}⁻¹ w`. -/
noncomputable def pageRankDeltaFamily (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (γ : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal
    (pageRankSigmaStar M A α v πHat + γ • (fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec M i)) *
    (M - degreeMatrix A)

/-- Definitional expansion of `pageRankDeltaFamily`. -/
theorem pageRankDeltaFamily_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) (γ : ℝ) :
    pageRankDeltaFamily M A α v πHat γ =
      Matrix.diagonal
        (pageRankSigmaStar M A α v πHat +
          γ • (fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec M i)) *
        (M - degreeMatrix A) := by
  rfl

@[simp]
theorem pageRankDeltaFamily_apply (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (γ : ℝ) (i j : ι) :
    pageRankDeltaFamily M A α v πHat γ i j =
      (pageRankSigmaStar M A α v πHat i +
        γ * ((πHat i)⁻¹ * stationaryTransitionVec M i)) * (M i j - degreeMatrix A i j) := by
  simp [pageRankDeltaFamily_def, Matrix.diagonal_mul]

/-- Exact equivalence (`eq:sigmahatpi` in the proof of Proposition 4.1) reducing PageRank
stationarity of `A + D_σ (M - D)` to
`(1 - P_M)ᵀ *ᵥ (πHat * σ) = α⁻¹ • ((1 - α) v - (1 - α P_Aᵀ) πHat)`. -/
theorem eq_sigmahatpi {M A : Matrix ι ι ℝ}
    (hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) (hrowA : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα : α ≠ 0) (v : ι → ℝ) {πHat : ι → ℝ} (hπ_sum : ∑ i : ι, πHat i = 1)
    (σ : ι → ℝ) :
    (googleRowMatrix α (A + Matrix.diagonal σ * (M - degreeMatrix A)) v)ᵀ *ᵥ πHat = πHat ↔
      ((1 : Matrix ι ι ℝ) - transitionMatrix M)ᵀ *ᵥ (fun i ↦ πHat i * σ i) =
        α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat) := by
  have hrow_ne : ∀ i, degreeVec A i ≠ 0 := fun i ↦ (hrowA i).ne'
  have hMD : (M - degreeMatrix A) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [Matrix.sub_mulVec, hMA, degreeMatrix_def, degreeVec_def]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hΔ : (Matrix.diagonal σ * (M - degreeMatrix A)) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [← Matrix.mulVec_mulVec, hMD, Matrix.mulVec_zero]
  rw [googleRowMatrix_transpose_mulVec_eq_iff_fixed_D hΔ α v hπ_sum]
  have hinv_Δ : (degreeMatrix A)⁻¹ * (A + Matrix.diagonal σ * (M - degreeMatrix A)) =
      transitionMatrix A - Matrix.diagonal σ * ((1 : Matrix ι ι ℝ) - transitionMatrix M) := by
    have hcomm : (degreeMatrix A)⁻¹ * Matrix.diagonal σ =
        Matrix.diagonal σ * (degreeMatrix A)⁻¹ := by
      rw [inv_degreeMatrix_eq_diagonal hrow_ne, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact mul_comm _ _
    rw [Matrix.mul_add, ← transitionMatrix_def, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
      Matrix.mul_sub, inv_degreeMatrix_mul_eq_transitionMatrix hMA,
      inv_degreeMatrix_mul_degreeMatrix hrow_ne]
    simp only [Matrix.mul_sub, Matrix.mul_one]
    abel
  have hT : ((1 : Matrix ι ι ℝ) -
      α • ((degreeMatrix A)⁻¹ * (A + Matrix.diagonal σ * (M - degreeMatrix A)))ᵀ) *ᵥ πHat =
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat +
        α • (((1 : Matrix ι ι ℝ) - transitionMatrix M)ᵀ *ᵥ (fun i ↦ πHat i * σ i)) := by
    have hdiag_mul : Matrix.diagonal σ *ᵥ πHat = fun i ↦ πHat i * σ i := by
      ext i
      rw [Matrix.mulVec_diagonal, mul_comm]
    rw [hinv_Δ, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, Matrix.add_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hdiag_mul]
  rw [hT]
  constructor
  · intro h
    have hsub : α • (((1 : Matrix ι ι ℝ) - transitionMatrix M)ᵀ *ᵥ (fun i ↦ πHat i * σ i)) =
        (1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat := by
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [← hsub, smul_smul, inv_mul_cancel₀ hα, one_smul]
  · intro h
    have hmul := congrArg (α • ·) h
    rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at hmul
    rw [hmul]
    ext i
    simp

/-- Complete characterization of all solutions of `eq:sigmahatpi` (proof of Proposition 4.1) as
the affine family `pageRankSigmaStar M A α v πHat + γ • D_{πHat}⁻¹ w`. -/
theorem eq_sigmahatpi_iff_exists_gamma [Nonempty ι] {M A : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) (hA : ∀ i j, 0 ≤ A i j)
    (hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) (hrowA : ∀ i, 0 < degreeVec A i)
    (α : ℝ) {v : ι → ℝ} (hv_sum : ∑ i : ι, v i = 1)
    {πHat : ι → ℝ} (hπ_ne : ∀ i, πHat i ≠ 0) (hπ_sum : ∑ i : ι, πHat i = 1)
    (σ : ι → ℝ) :
    ((1 : Matrix ι ι ℝ) - transitionMatrix M)ᵀ *ᵥ (fun i ↦ πHat i * σ i) =
        α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat) ↔
      ∃ γ : ℝ, σ = pageRankSigmaStar M A α v πHat +
        γ • (fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec M i) := by
  have hrowM : ∀ i, 0 < degreeVec M i := by
    intro i
    rw [degreeVec_eq_of_mulVec_ones_eq hMA]
    exact hrowA i
  set P : Matrix ι ι ℝ := transitionMatrix M
  set w : ι → ℝ := stationaryTransitionVec M
  set E : Matrix ι ι ℝ := Matrix.vecMulVec (fun _ ↦ 1) w
  set Q : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - P + E
  set rhs : ι → ℝ :=
    α⁻¹ • ((1 - α) • v - ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat)
  have hw := (stationaryTransitionVec_spec hM hrowM).1
  have huQ := isUnit_one_sub_transitionMatrix_add_vecMulVec hM hrowM
  have huQT := isUnit_one_sub_transitionMatrix_add_vecMulVec_transpose hM hrowM
  have hQT_mul : Qᵀ * Qᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huQT)
  have hQT_inv_mul : Qᵀ⁻¹ * Qᵀ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huQT)
  have hstoA := transitionMatrix_mem_rowStochastic hA hrowA
  have hstoM := transitionMatrix_mem_rowStochastic hM.nonneg hrowM
  have hsum_rhs : ∑ i : ι, rhs i = 0 := by
    have hsum_P : ∑ i : ι, ((transitionMatrix A)ᵀ *ᵥ πHat) i = ∑ j : ι, πHat j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_mul,
        (Matrix.mem_rowStochastic_iff_sum.mp hstoA).2 j, one_mul]
    simp only [rhs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hsum_P, hv_sum, hπ_sum]
    ring
  have hQ_one : Q *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    have hP1 : P *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := Matrix.one_vecMul_of_mem_rowStochastic hstoM
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hP1, sub_self, zero_add]
    ext i
    simp only [E, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, one_mul, mul_one]
    exact hw.2.1
  have hone_QT_inv : (fun _ ↦ (1 : ℝ)) ᵥ* Qᵀ⁻¹ = (fun _ ↦ 1) := by
    have h1QT : (fun _ ↦ (1 : ℝ)) ᵥ* Qᵀ = (fun _ ↦ 1) := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      exact hQ_one
    calc (fun _ ↦ (1 : ℝ)) ᵥ* Qᵀ⁻¹ = ((fun _ ↦ (1 : ℝ)) ᵥ* Qᵀ) ᵥ* Qᵀ⁻¹ := by rw [h1QT]
      _ = (fun _ ↦ (1 : ℝ)) ᵥ* (Qᵀ * Qᵀ⁻¹) := Matrix.vecMul_vecMul _ _ _
      _ = (fun _ ↦ 1) := by rw [hQT_mul, Matrix.vecMul_one]
  have hsum_Qinv_rhs : ∑ i : ι, (Qᵀ⁻¹ *ᵥ rhs) i = 0 := by
    calc ∑ i : ι, (Qᵀ⁻¹ *ᵥ rhs) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (Qᵀ⁻¹ *ᵥ rhs) := by simp [dotProduct]
      _ = ((fun _ ↦ (1 : ℝ)) ᵥ* Qᵀ⁻¹) ⬝ᵥ rhs := Matrix.dotProduct_mulVec _ _ _
      _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ rhs := by rw [hone_QT_inv]
      _ = ∑ i : ι, rhs i := by simp [dotProduct]
      _ = 0 := hsum_rhs
  have h1PT_w : ((1 : Matrix ι ι ℝ) - P)ᵀ *ᵥ w = 0 := by
    rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_one, hw.2.2, sub_self]
  have h1PT_star : ((1 : Matrix ι ι ℝ) - P)ᵀ *ᵥ (Qᵀ⁻¹ *ᵥ rhs) = rhs := by
    have hE_eq : Eᵀ *ᵥ (Qᵀ⁻¹ *ᵥ rhs) = 0 := by
      ext i
      calc (Eᵀ *ᵥ (Qᵀ⁻¹ *ᵥ rhs)) i
          = ∑ j : ι, (1 * w i) * (Qᵀ⁻¹ *ᵥ rhs) j := by
              simp [E, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        _ = w i * ∑ j : ι, (Qᵀ⁻¹ *ᵥ rhs) j := by simp [one_mul, ← Finset.mul_sum]
        _ = 0 := by rw [hsum_Qinv_rhs, mul_zero]
    have hsplit : ((1 : Matrix ι ι ℝ) - P)ᵀ = Qᵀ - Eᵀ := by
      simp [Q]
    rw [hsplit, Matrix.sub_mulVec, Matrix.mulVec_mulVec, hQT_mul, Matrix.one_mulVec, hE_eq,
      sub_zero]
  have hmul_star : (fun i ↦ πHat i * pageRankSigmaStar M A α v πHat i) = Qᵀ⁻¹ *ᵥ rhs := by
    ext i
    rw [pageRankSigmaStar_apply, mul_inv_cancel_left₀ (hπ_ne i)]
  constructor
  · intro hsol
    refine ⟨∑ i, πHat i * σ i, ?_⟩
    have hmul_vec : Qᵀ⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - P)ᵀ *ᵥ (fun i ↦ πHat i * σ i)) =
        Qᵀ⁻¹ *ᵥ rhs := congrArg (Qᵀ⁻¹ *ᵥ ·) hsol
    have hleft : (1 - E) * Q = (1 - P) := by
      have hEw : E * (1 - P) = 0 := by
        ext i j
        have hrow0 : w ᵥ* ((1 : Matrix ι ι ℝ) - P) = 0 := by
          rw [Matrix.vecMul_sub, Matrix.vecMul_one, hw.2.2, sub_self]
        have hrowj := congrFun hrow0 j
        simpa [E, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct] using hrowj
      have hEE : E * E = E := by
        ext i j
        simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul]
        rw [show ∑ k : ι, w k = 1 from hw.2.1, one_mul]
      calc (1 - E) * Q = Q - E * ((1 - P) + E) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = ((1 - P) + E) - (E * (1 - P) + E * E) := by rw [Matrix.mul_add]
        _ = 1 - P := by rw [hEw, hEE, zero_add, add_sub_cancel_right]
    have hQT_left : Qᵀ⁻¹ * ((1 : Matrix ι ι ℝ) - P)ᵀ =
        1 - Matrix.vecMulVec w (fun _ ↦ 1) := by
      have hT := congrArg Matrix.transpose hleft
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] at hT
      have hET : Eᵀ = Matrix.vecMulVec w (fun _ ↦ 1) := by
        rw [Matrix.transpose_vecMulVec]
      rw [hET] at hT
      calc Qᵀ⁻¹ * ((1 : Matrix ι ι ℝ) - P)ᵀ
          = Qᵀ⁻¹ * (Qᵀ * (1 - Matrix.vecMulVec w (fun _ ↦ 1))) := by rw [hT]
        _ = (Qᵀ⁻¹ * Qᵀ) * (1 - Matrix.vecMulVec w (fun _ ↦ 1)) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 - Matrix.vecMulVec w (fun _ ↦ 1) := by rw [hQT_inv_mul, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hQT_left, Matrix.sub_mulVec, Matrix.one_mulVec] at hmul_vec
    ext i
    have hi := congrFun hmul_vec i
    have hEi : (Matrix.vecMulVec w (fun _ : ι ↦ (1 : ℝ)) *ᵥ (fun j ↦ πHat j * σ j)) i =
        w i * ∑ j, πHat j * σ j := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum]
    have hstar_i : (Qᵀ⁻¹ *ᵥ rhs) i = πHat i * pageRankSigmaStar M A α v πHat i :=
      (congrFun hmul_star i).symm
    simp only [Pi.sub_apply, hEi, hstar_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hmul_pi : πHat i * σ i =
        πHat i * pageRankSigmaStar M A α v πHat i + (∑ j, πHat j * σ j) * w i := by
      linarith
    have := congrArg ((πHat i)⁻¹ * ·) hmul_pi
    rw [inv_mul_cancel_left₀ (hπ_ne i)] at this
    rw [this, mul_add, inv_mul_cancel_left₀ (hπ_ne i)]
    ring
  · rintro ⟨γ, rfl⟩
    have hmul_vec : (fun i ↦ πHat i * (pageRankSigmaStar M A α v πHat +
        γ • (fun j ↦ (πHat j)⁻¹ * w j)) i) = Qᵀ⁻¹ *ᵥ rhs + γ • w := by
      ext i
      have hstar_i := congrFun hmul_star i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hstar_i ⊢
      calc πHat i * (pageRankSigmaStar M A α v πHat i + γ * ((πHat i)⁻¹ * w i))
          = πHat i * pageRankSigmaStar M A α v πHat i + γ * (πHat i * (πHat i)⁻¹ * w i) := by
              ring
        _ = (Qᵀ⁻¹ *ᵥ rhs) i + γ * w i := by rw [hstar_i, mul_inv_cancel₀ (hπ_ne i), one_mul]
    rw [hmul_vec, Matrix.mulVec_add, h1PT_star, Matrix.mulVec_smul, h1PT_w, smul_zero, add_zero]

/-- Generalized pattern feasibility (Section 4, Remark 3): for any
nonnegative irreducible pattern `M` satisfying `M *ᵥ 1 = A *ᵥ 1` and strictly positive `πHat`,
every sufficiently large `γ > γ₀` produces `σ ≥ 0` and `IsPageRankFeasible M A α v πHat Δ`. -/
theorem pageRank_feasibility_of_pattern {M A : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) (hA : ∀ i j, 0 ≤ A i j)
    (hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) (hrowA : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v πHat : ι → ℝ}
    (hv_sum : ∑ i : ι, v i = 1) (hπ_pos : ∀ i, 0 < πHat i) (hπ_sum : ∑ i : ι, πHat i = 1) :
    ∃ γ₀ : ℝ, ∀ γ : ℝ, γ₀ < γ →
      (∀ i, 0 ≤ (pageRankSigmaStar M A α v πHat +
        γ • (fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec M i)) i) ∧
      IsPageRankFeasible M A α v πHat (pageRankDeltaFamily M A α v πHat γ) := by
  have hne : Nonempty ι := by
    by_contra hEmpty
    have hE : IsEmpty ι := not_nonempty_iff.mp hEmpty
    simp [Finset.univ_eq_empty] at hπ_sum
  have hrowM : ∀ i, 0 < degreeVec M i := fun i ↦ by
    rw [degreeVec_eq_of_mulVec_ones_eq hMA]
    exact hrowA i
  have hw := (stationaryTransitionVec_spec hM hrowM).1
  let σstar : ι → ℝ := pageRankSigmaStar M A α v πHat
  let g : ι → ℝ := fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec M i
  have hg_pos : ∀ i, 0 < g i := fun i ↦ mul_pos (inv_pos.mpr (hπ_pos i)) (hw.1 i)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -σstar i / g i), fun γ hγ ↦ ?_⟩
  have hσ_nonneg : ∀ i, 0 ≤ (σstar + γ • g) i := fun i ↦ by
    have hle : -σstar i / g i < γ :=
      lt_of_le_of_lt (Finset.le_sup' (fun j ↦ -σstar j / g j) (Finset.mem_univ i)) hγ
    have hmul : -σstar i < γ * g i := (div_lt_iff₀ (hg_pos i)).mp hle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨hσ_nonneg, ?_⟩
  rw [isPageRankFeasible_iff, pageRankDeltaFamily_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inPattern_iff]
    intro i j hij
    by_cases heq : i = j
    · subst heq
      have hge1 : 1 ≤ (M + (1 : Matrix ι ι ℝ)) i i := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq]
        linarith [hM.nonneg i i]
      linarith
    · have hMij : M i j = 0 := by
        simpa [Matrix.add_apply, Matrix.one_apply_ne heq] using hij
      simp [Matrix.diagonal_mul, hMij, heq]
  · have hMD : (M - degreeMatrix A) *ᵥ (fun _ ↦ 1) = 0 := by
      rw [Matrix.sub_mulVec, hMA, degreeMatrix_def, degreeVec_def]
      ext i
      simp [Matrix.mulVec_diagonal]
    rw [← Matrix.mulVec_mulVec, hMD, Matrix.mulVec_zero]
  · intro i j hij
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.sub_apply, degreeMatrix_apply_ne A hij,
      sub_zero]
    exact add_nonneg (hA i j) (mul_nonneg (hσ_nonneg i) (hM.nonneg i j))
  · exact (eq_sigmahatpi hMA hrowA hα0.ne' v hπ_sum (σstar + γ • g)).mpr
      ((eq_sigmahatpi_iff_exists_gamma hM hA hMA hrowA α hv_sum
        (fun i ↦ (hπ_pos i).ne') hπ_sum (σstar + γ • g)).mpr ⟨γ, rfl⟩)

/-- Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`): for irreducible `A`, `0 < α < 1`,
`∑ v = 1`, and strictly positive `πHat` with `∑ πHat = 1`, there exists a PageRank-feasible
perturbation `Δ`. -/
theorem pageRank_feasibility {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v πHat : ι → ℝ}
    (hv_sum : ∑ i : ι, v i = 1) (hπ_pos : ∀ i, 0 < πHat i) (hπ_sum : ∑ i : ι, πHat i = 1) :
    ∃ Δ : Matrix ι ι ℝ, IsPageRankFeasible A A α v πHat Δ := by
  have hrowA : ∀ i, 0 < degreeVec A i := fun i ↦ by
    obtain ⟨j, hj⟩ :=
      ((Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hA.nonneg).mp hA).2 i
    rw [degreeVec_apply]
    exact Finset.sum_pos' (fun k _ ↦ hA.nonneg i k) ⟨j, Finset.mem_univ j, hj⟩
  obtain ⟨γ₀, hγ⟩ :=
    pageRank_feasibility_of_pattern hA hA.nonneg rfl hrowA hα0 hα1 hv_sum hπ_pos hπ_sum
  exact ⟨pageRankDeltaFamily A A α v πHat (γ₀ + 1), (hγ (γ₀ + 1) (by linarith)).2⟩

end MMatrixAndFeasibility

section Interpretability

variable {ι : Type*} [Fintype ι]

/-- Minimum diagonal ratio `θ = min_i ([D⁻¹ (A + Δ)]_{i,i})`. -/
noncomputable def diagRatioMin [Nonempty ι] (A Δ : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ (degreeVec A i)⁻¹ * (A + Δ) i i

/-- Definitional expansion of `diagRatioMin`. -/
theorem diagRatioMin_def [Nonempty ι] (A Δ : Matrix ι ι ℝ) :
    diagRatioMin A Δ =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ (degreeVec A i)⁻¹ * (A + Δ) i i := by
  rfl

theorem diagRatioMin_le [Nonempty ι] (A Δ : Matrix ι ι ℝ) (i : ι) :
    diagRatioMin A Δ ≤ (degreeVec A i)⁻¹ * (A + Δ) i i := by
  rw [diagRatioMin_def]
  exact Finset.inf'_le (fun k ↦ (degreeVec A k)⁻¹ * (A + Δ) k k) (Finset.mem_univ i)

theorem le_diagRatioMin_iff [Nonempty ι] {A Δ : Matrix ι ι ℝ} {c : ℝ} :
    c ≤ diagRatioMin A Δ ↔ ∀ i, c ≤ (degreeVec A i)⁻¹ * (A + Δ) i i := by
  rw [diagRatioMin_def, Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Critical shifting threshold `r̂ = 1 - α θ` from Proposition `pro:interpretability`. -/
noncomputable def rHat [Nonempty ι] (A Δ : Matrix ι ι ℝ) (α : ℝ) : ℝ :=
  1 - α * diagRatioMin A Δ

/-- Definitional expansion of `rHat`. -/
theorem rHat_def [Nonempty ι] (A Δ : Matrix ι ι ℝ) (α : ℝ) :
    rHat A Δ α = 1 - α * diagRatioMin A Δ := by rfl

/-- Rescaled teleportation parameter `α̂ = 1 - (1 - α) / r`. -/
noncomputable def alphaHat (α r : ℝ) : ℝ := 1 - (1 - α) / r

/-- Definitional expansion of `alphaHat`. -/
theorem alphaHat_def (α r : ℝ) : alphaHat α r = 1 - (1 - α) / r := by rfl

variable [DecidableEq ι]

/-- First case of Proposition `pro:interpretability`: when `θ = diagRatioMin A Δ ≥ 0`,
`transitionMatrix (A + Δ)` is already row-stochastic. -/
theorem transitionMatrix_add_mem_rowStochastic_of_diagRatioMin_nonneg [Nonempty ι]
    {A Δ : Matrix ι ι ℝ} (hrow : ∀ i, 0 < degreeVec A i) (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (A + Δ) i j) (hθ : 0 ≤ diagRatioMin A Δ) :
    transitionMatrix (A + Δ) ∈ Matrix.rowStochastic ℝ ι := by
  have hnn : ∀ i j, 0 ≤ (A + Δ) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hle : 0 ≤ (degreeVec A i)⁻¹ * (A + Δ) i i :=
        hθ.trans (diagRatioMin_le A Δ i)
      exact nonneg_of_mul_nonneg_right hle (inv_pos.mpr (hrow i))
    · exact hoff i j hij
  have hrow' : ∀ i, 0 < degreeVec (A + Δ) i := fun i ↦ by
    rw [degreeVec_add_of_mulVec_ones_eq_zero hΔ]
    exact hrow i
  exact transitionMatrix_mem_rowStochastic hnn hrow'

/-- Shifted transition matrix `P̂ = (r - 1 + α)⁻¹ • (α • D⁻¹ (A + Δ) + (r - 1) • 1)`. -/
noncomputable def pHat (A Δ : Matrix ι ι ℝ) (α r : ℝ) : Matrix ι ι ℝ :=
  (r - 1 + α)⁻¹ • (α • ((degreeMatrix A)⁻¹ * (A + Δ)) + (r - 1) • 1)

/-- Definitional expansion of `pHat`. -/
theorem pHat_def (A Δ : Matrix ι ι ℝ) (α r : ℝ) :
    pHat A Δ α r = (r - 1 + α)⁻¹ • (α • ((degreeMatrix A)⁻¹ * (A + Δ)) + (r - 1) • 1) := by rfl

@[simp]
theorem pHat_apply (A Δ : Matrix ι ι ℝ) (α r : ℝ) (i j : ι) :
    pHat A Δ α r i j =
      (r - 1 + α)⁻¹ * (α * ((degreeMatrix A)⁻¹ * (A + Δ)) i j +
        (r - 1) * (1 : Matrix ι ι ℝ) i j) := by
  simp [pHat_def]

/-- Shifted Google row matrix `Ĝ = α̂ P̂ + (1 - α̂) 1 vᵀ`. -/
noncomputable def gHat (A Δ : Matrix ι ι ℝ) (α : ℝ) (v : ι → ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  alphaHat α r • pHat A Δ α r + (1 - alphaHat α r) • Matrix.vecMulVec (fun _ ↦ 1) v

/-- Definitional expansion of `gHat`. -/
theorem gHat_def (A Δ : Matrix ι ι ℝ) (α : ℝ) (v : ι → ℝ) (r : ℝ) :
    gHat A Δ α v r =
      alphaHat α r • pHat A Δ α r + (1 - alphaHat α r) • Matrix.vecMulVec (fun _ ↦ 1) v := by
  rfl

@[simp]
theorem gHat_apply (A Δ : Matrix ι ι ℝ) (α : ℝ) (v : ι → ℝ) (r : ℝ) (i j : ι) :
    gHat A Δ α v r i j = alphaHat α r * pHat A Δ α r i j + (1 - alphaHat α r) * v j := by
  simp [gHat_def, Matrix.vecMulVec_apply]

/-- Proposition 4.2 (`\label{pro:interpretability}`, `θ < 0` case):
for all `r ≥ rHat A Δ α`, `1 < rHat`, `0 < alphaHat α r < 1`, `pHat A Δ α r` is row-stochastic
and lies in `InPattern (A + 1)`, and `(gHat A Δ α v r)ᵀ *ᵥ πHat = πHat`. -/
theorem pageRank_interpretability_neg [Nonempty ι] {A Δ : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v πHat : ι → ℝ}
    (hfeas : IsPageRankFeasible A A α v πHat Δ) (hθ : diagRatioMin A Δ < 0)
    {r : ℝ} (hr : rHat A Δ α ≤ r) :
    1 < rHat A Δ α ∧ 0 < alphaHat α r ∧ alphaHat α r < 1 ∧
      pHat A Δ α r ∈ Matrix.rowStochastic ℝ ι ∧ InPattern (A + 1) (pHat A Δ α r) ∧
      (gHat A Δ α v r)ᵀ *ᵥ πHat = πHat := by
  rcases (isPageRankFeasible_iff.mp hfeas) with ⟨hpat, hΔ, hoff, hG⟩
  have hrHat_gt : 1 < rHat A Δ α := by
    rw [rHat_def]
    linarith [mul_neg_of_pos_of_neg hα0 hθ]
  have hr_gt1 : 1 < r := lt_of_lt_of_le hrHat_gt hr
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hden_pos : 0 < r - 1 + α := by linarith
  have hden' : 0 < r - (1 - α) := by linarith
  have hαHat_pos : 0 < alphaHat α r := by
    rw [alphaHat_def, one_sub_div hr_pos.ne']
    exact div_pos hden' hr_pos
  have hαHat_lt : alphaHat α r < 1 := by
    rw [alphaHat_def]
    linarith [div_pos (sub_pos.mpr hα1) hr_pos]
  have hrow_ne : ∀ k, degreeVec A k ≠ 0 := fun k ↦ (hrow k).ne'
  have hDinv_mul : ∀ i j, ((degreeMatrix A)⁻¹ * (A + Δ)) i j =
      (degreeVec A i)⁻¹ * (A + Δ) i j := fun i j ↦ by
    rw [inv_degreeMatrix_eq_diagonal hrow_ne, Matrix.diagonal_mul]
  have hpHat_sto : pHat A Δ α r ∈ Matrix.rowStochastic ℝ ι := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [pHat_apply, hDinv_mul]
      refine mul_nonneg (inv_nonneg.mpr hden_pos.le) ?_
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, mul_one]
        have hr_ge : rHat A Δ α ≤ r := hr
        rw [rHat_def] at hr_ge
        have hmin := mul_le_mul_of_nonneg_left (diagRatioMin_le A Δ i) hα0.le
        linarith
      · rw [Matrix.one_apply_ne hij, mul_zero, add_zero]
        exact mul_nonneg hα0.le (mul_nonneg (inv_nonneg.mpr (hrow i).le) (hoff i j hij))
    · have hrow_Dinv : ∑ j : ι, ((degreeMatrix A)⁻¹ * (A + Δ)) i j = 1 := by
        simp_rw [hDinv_mul, ← Finset.mul_sum]
        have hsum : ∑ j : ι, (A + Δ) i j = degreeVec A i := by
          rw [← degreeVec_apply, degreeVec_add_of_mulVec_ones_eq_zero hΔ]
        rw [hsum, inv_mul_cancel₀ (hrow i).ne']
      have hrow_one : ∑ j : ι, (1 : Matrix ι ι ℝ) i j = 1 := by simp [Matrix.one_apply]
      simp_rw [pHat_apply, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hrow_Dinv, hrow_one]
      field_simp [hden_pos.ne']
      ring
  have hpHat_pat : InPattern (A + 1) (pHat A Δ α r) := by
    rw [inPattern_iff]
    intro i j hij
    rw [pHat_apply, hDinv_mul]
    by_cases heq : i = j
    · subst heq
      have hge1 : 1 ≤ (A + (1 : Matrix ι ι ℝ)) i i := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq]
        linarith [hA i i]
      linarith
    · have hAij : A i j = 0 := by simpa [Matrix.add_apply, Matrix.one_apply_ne heq] using hij
      have hΔij : Δ i j = 0 := hpat.eq_zero hij
      simp [Matrix.add_apply, hAij, hΔij, Matrix.one_apply_ne heq]
  have hgHat_stat : (gHat A Δ α v r)ᵀ *ᵥ πHat = πHat := by
    have hαHat_eq : alphaHat α r = (r - 1 + α) / r := by
      rw [alphaHat_def, one_sub_div hr_pos.ne']
      ring
    have h1αHat_eq : 1 - alphaHat α r = (1 - α) / r := by
      rw [alphaHat_def]
      ring
    have hg_eq : gHat A Δ α v r = r⁻¹ • (googleRowMatrix α (A + Δ) v - 1) + 1 := by
      ext i j
      rw [gHat_apply, pHat_apply, h1αHat_eq, hαHat_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, googleRowMatrix_add_eq_of_mulVec_ones_eq_zero hΔ,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.vecMulVec_apply, one_mul]
      field_simp [hr_pos.ne', hden_pos.ne']
      ring
    rw [hg_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, hG, sub_self, smul_zero, zero_add]
  exact ⟨hrHat_gt, hαHat_pos, hαHat_lt, hpHat_sto, hpHat_pat, hgHat_stat⟩

/-- Remark 4 (`\label{rema:r_hat}`): when `A` has zero diagonal,
`Δ *ᵥ 1 = 0`, and `θ = diagRatioMin A Δ < 0`, `|θ| = -θ` equals the maximal off-diagonal
row-sum ratio and is bounded by `‖offDiagMatrix Δ‖_∞ / min_i d_i`. -/
theorem abs_diagRatioMin_le_of_diag_zero [Nonempty ι] {A Δ : Matrix ι ι ℝ}
    (hdiag0 : ∀ i, A i i = 0) (hΔ : Δ *ᵥ (fun _ ↦ 1) = 0) (hrow : ∀ i, 0 < degreeVec A i)
    (hθ : diagRatioMin A Δ < 0) :
    |diagRatioMin A Δ| = -diagRatioMin A Δ ∧
      -diagRatioMin A Δ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (∑ j ∈ Finset.univ.erase i, Δ i j) / degreeVec A i) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (∑ j ∈ Finset.univ.erase i, Δ i j) / degreeVec A i) ≤
        Matrix.linftyOpNorm (offDiagMatrix Δ) /
          Finset.univ.inf' Finset.univ_nonempty (degreeVec A) := by
  have hrow_sum : ∀ i, -((degreeVec A i)⁻¹ * (A + Δ) i i) =
      (∑ j ∈ Finset.univ.erase i, Δ i j) / degreeVec A i := fun i ↦ by
    have h0 : Δ i i + ∑ j ∈ Finset.univ.erase i, Δ i j = 0 := by
      have hi := congrFun hΔ i
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hi
      rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ Δ i j) (Finset.mem_univ i)] at hi
    have hmul : (degreeVec A i)⁻¹ * (Δ i i + ∑ j ∈ Finset.univ.erase i, Δ i j) = 0 := by
      rw [h0, mul_zero]
    rw [Matrix.add_apply, hdiag0 i, zero_add, div_eq_inv_mul]
    linarith
  have hneg_inf : -diagRatioMin A Δ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (∑ j ∈ Finset.univ.erase i, Δ i j) / degreeVec A i) := by
    rw [diagRatioMin_def]
    refine le_antisymm ?_ ?_
    · rw [neg_le, Finset.le_inf'_iff]
      intro i _
      rw [neg_le, hrow_sum i]
      exact Finset.le_sup' (fun k ↦ (∑ j ∈ Finset.univ.erase k, Δ k j) / degreeVec A k)
        (Finset.mem_univ i)
    · rw [Finset.sup'_le_iff]
      intro i _
      rw [← hrow_sum i, neg_le_neg_iff]
      exact Finset.inf'_le (fun k ↦ (degreeVec A k)⁻¹ * (A + Δ) k k) (Finset.mem_univ i)
  have hdmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (degreeVec A) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow i
  have hle_norm : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (∑ j ∈ Finset.univ.erase i, Δ i j) / degreeVec A i) ≤
      Matrix.linftyOpNorm (offDiagMatrix Δ) /
        Finset.univ.inf' Finset.univ_nonempty (degreeVec A) := by
    rw [Finset.sup'_le_iff]
    intro i _
    have hsum_le : ∑ j ∈ Finset.univ.erase i, Δ i j ≤ Matrix.linftyOpNorm (offDiagMatrix Δ) := by
      calc ∑ j ∈ Finset.univ.erase i, Δ i j
          ≤ ∑ j ∈ Finset.univ.erase i, |Δ i j| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ = ∑ j ∈ Finset.univ.erase i, |offDiagMatrix Δ i j| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [offDiagMatrix_apply_ne Δ (Finset.ne_of_mem_erase hj).symm]
        _ = ∑ j : ι, |offDiagMatrix Δ i j| := by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |offDiagMatrix Δ i j|)
              (Finset.mem_univ i), offDiagMatrix_apply_eq, abs_zero, zero_add]
        _ ≤ Matrix.linftyOpNorm (offDiagMatrix Δ) := by
            rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
            exact Finset.le_sup' (fun k ↦ ∑ j : ι, |offDiagMatrix Δ k j|) (Finset.mem_univ i)
    exact div_le_div₀ (Matrix.linftyOpNorm_nonneg _) hsum_le hdmin_pos
      (Finset.inf'_le (degreeVec A) (Finset.mem_univ i))
  exact ⟨abs_of_neg hθ, hneg_inf, hle_norm⟩

end Interpretability

section PerturbationBounds

variable {ι : Type*} [Fintype ι]

/-- Entrywise `ℓ¹` matrix norm is bounded by `card ι` times the induced `ℓ¹` operator norm. -/
theorem entryL1Norm_le_card_mul_l1OpNorm (Δ : Matrix ι ι ℝ) :
    Matrix.entryL1Norm Δ ≤ (Fintype.card ι : ℝ) * Matrix.l1OpNorm Δ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.entryL1Norm_def, Matrix.l1OpNorm_def, Matrix.linftyOpNorm_def]
  · rw [Matrix.entryL1Norm_def, Finset.sum_comm, Matrix.l1OpNorm_eq_sup'_colSum]
    calc ∑ j : ι, ∑ i : ι, |Δ i j|
        ≤ ∑ _j : ι, Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ ∑ i : ι, |Δ i k|) :=
          Finset.sum_le_sum fun j _ ↦
            Finset.le_sup' (fun k : ι ↦ ∑ i : ι, |Δ i k|) (Finset.mem_univ j)
      _ = (Fintype.card ι : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma maxRatio_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hrow : ∀ i, 0 < degreeVec A i)
    {πHat : ι → ℝ} (hπHat_nn : ∀ i, 0 ≤ πHat i) (hπHat_sum : ∑ i : ι, πHat i = 1) :
    0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ πHat i / degreeVec A i := by
  have hne0 : ∃ i : ι, πHat i ≠ 0 := by
    by_contra h
    push Not at h
    simp [Finset.sum_eq_zero fun i _ ↦ h i] at hπHat_sum
  obtain ⟨i₀, hi₀⟩ := hne0
  have hpos : 0 < πHat i₀ := lt_of_le_of_ne (hπHat_nn i₀) hi₀.symm
  exact lt_of_lt_of_le (div_pos hpos (hrow i₀))
    (Finset.le_sup' (fun i ↦ πHat i / degreeVec A i) (Finset.mem_univ i₀))

private lemma l1VecNorm_smul_eq {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) :
    Matrix.l1VecNorm (c • u) = c * Matrix.l1VecNorm u := by
  simp only [Matrix.l1VecNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    ← Finset.mul_sum]

private lemma linftyVecNorm_smul_eq [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) :
    Matrix.linftyVecNorm (c • u) = c * Matrix.linftyVecNorm u := by
  rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_univ i)) hc
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |u k|)
    rw [hi₀]
    have hle := Finset.le_sup' (fun k ↦ |(c • u) k|) (Finset.mem_univ i₀)
    exact le_trans (le_of_eq (by simp [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc])) hle

variable [DecidableEq ι]

private lemma linftyOpNorm_inv_one_sub_smul_transitionMatrix_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹ ≤ (1 - α)⁻¹ := by
  have hsto := transitionMatrix_mem_rowStochastic hA hrow
  have hnorm_P : Matrix.linftyOpNorm (α • transitionMatrix A) = α := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    have hrow_eq : ∀ i, ∑ j : ι, |(α • transitionMatrix A) i j| = α := fun i ↦ by
      have hnn : ∀ j, 0 ≤ α * transitionMatrix A i j :=
        fun j ↦ mul_nonneg hα0 (transitionMatrix_nonneg hA i j)
      simp_rw [Matrix.smul_apply, smul_eq_mul, abs_of_nonneg (hnn _), ← Finset.mul_sum,
        (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i, mul_one]
    simp_rw [hrow_eq]
    exact Finset.sup'_const Finset.univ_nonempty α
  have hbound := linftyOpNorm_inv_one_sub_le (Q := α • transitionMatrix A) (by rwa [hnorm_P])
  simpa [hnorm_P] using hbound.2

/-- Perturbation difference identity in the proof of Proposition 4.3, with the corrected sign
`πHat - π` on the left-hand side. -/
theorem pageRank_diff_identity [Nonempty ι] {A Δ : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {v π πHat : ι → ℝ}
    (hπ : googleMatrix α A v *ᵥ π = π) (hπ_sum : ∑ i : ι, π i = 1)
    (hπHat : (α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ +
      (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)) *ᵥ πHat = πHat)
    (hπHat_sum : ∑ i : ι, πHat i = 1) :
    ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ (πHat - π) =
        α • (Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i)) ∧
      πHat - π = α • (((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *ᵥ
        (Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i))) := by
  have hvec_π : Matrix.vecMulVec v (fun _ : ι ↦ (1 : ℝ)) *ᵥ π = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hπ_sum]
  have hlinπ : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ π = (1 - α) • v := by
    rw [googleMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvec_π] at hπ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    have hi := congrFun hπ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    linarith
  have hvec_πHat : Matrix.vecMulVec v (fun _ : ι ↦ (1 : ℝ)) *ᵥ πHat = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, hπHat_sum]
  have hadd_split : (degreeMatrix A)⁻¹ * (A + Δ) =
      transitionMatrix A + (degreeMatrix A)⁻¹ * Δ := by
    rw [Matrix.mul_add, ← transitionMatrix_def]
  have hΔ_vec : ((degreeMatrix A)⁻¹ * Δ)ᵀ *ᵥ πHat =
      Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i) := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    rw [inv_degreeMatrix_eq_diagonal (fun k ↦ (hrow k).ne'), Matrix.diagonal_transpose,
      Matrix.mulVec_diagonal]
  have hlinπHat : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ πHat -
      α • (Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i)) = (1 - α) • v := by
    rw [hadd_split, Matrix.transpose_add, smul_add, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvec_πHat, hΔ_vec] at hπHat
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    have hi := congrFun hπHat i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hdiff : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) *ᵥ (πHat - π) =
      α • (Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i)) := by
    rw [Matrix.mulVec_sub]
    ext i
    have h1 := congrFun hlinπ i
    have h2 := congrFun hlinπHat i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have hu := isUnit_one_sub_smul_transitionMatrix_transpose hα0 hα1 hA hrow
  have hinv_mul : ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *
      ((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hsol : πHat - π = α • (((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *ᵥ
      (Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i))) := by
    have := congrArg (((1 : Matrix ι ι ℝ) - α • (transitionMatrix A)ᵀ)⁻¹ *ᵥ ·) hdiff
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    exact this
  exact ⟨hdiff, hsol⟩

/-- Entrywise `ℓ¹` perturbation lower bound corresponding to Proposition 4.3. -/
theorem pageRank_entryL1_bound [Nonempty ι] {A Δ : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v π πHat : ι → ℝ}
    (hπ : googleMatrix α A v *ᵥ π = π) (hπ_sum : ∑ i : ι, π i = 1)
    (hπHat : (α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ +
      (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)) *ᵥ πHat = πHat)
    (hπHat_nn : ∀ i, 0 ≤ πHat i) (hπHat_sum : ∑ i : ι, πHat i = 1) :
    let maxRatio := Finset.univ.sup' Finset.univ_nonempty fun i ↦ πHat i / degreeVec A i
    0 < maxRatio ∧
      ((1 - α) / α) * (Matrix.linftyVecNorm (πHat - π) / maxRatio) ≤
        α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
          Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹) / maxRatio ∧
      α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
          Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹) / maxRatio ≤
        Matrix.entryL1Norm Δ := by
  set maxRatio : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ πHat i / degreeVec A i
  have hmax_pos : 0 < maxRatio := maxRatio_pos hrow hπHat_nn hπHat_sum
  set R : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α • transitionMatrix A
  have huR : IsUnit R := isUnit_one_sub_smul_transitionMatrix hα0.le hα1 hA hrow
  have hR_pos : 0 < Matrix.linftyOpNorm R⁻¹ :=
    linftyOpNorm_pos_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr huR)
  have hR_le : Matrix.linftyOpNorm R⁻¹ ≤ (1 - α)⁻¹ :=
    linftyOpNorm_inv_one_sub_smul_transitionMatrix_le hA hrow hα0.le hα1
  have h1_le : ((1 - α) / α) * (Matrix.linftyVecNorm (πHat - π) / maxRatio) ≤
      α⁻¹ * (Matrix.l1VecNorm (πHat - π) / Matrix.linftyOpNorm R⁻¹) / maxRatio := by
    have hnorm_le : (1 - α) * Matrix.linftyVecNorm (πHat - π) ≤
        Matrix.l1VecNorm (πHat - π) / Matrix.linftyOpNorm R⁻¹ := by
      have hrec : 1 - α ≤ (Matrix.linftyOpNorm R⁻¹)⁻¹ := by
        simpa [inv_inv] using inv_anti₀ hR_pos hR_le
      calc (1 - α) * Matrix.linftyVecNorm (πHat - π)
          ≤ (Matrix.linftyOpNorm R⁻¹)⁻¹ * Matrix.l1VecNorm (πHat - π) :=
            mul_le_mul hrec (Matrix.linftyVecNorm_le_l1VecNorm _)
              (Matrix.linftyVecNorm_nonneg _) (inv_nonneg.mpr hR_pos.le)
        _ = Matrix.l1VecNorm (πHat - π) / Matrix.linftyOpNorm R⁻¹ := by
            rw [div_eq_mul_inv, mul_comm]
    have hdiv := div_le_div_of_nonneg_right hnorm_le hmax_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hα0.le)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hdiff := (pageRank_diff_identity hA hrow hα0.le hα1 hπ hπ_sum hπHat hπHat_sum).2
  set z : ι → ℝ := Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i)
  have hz_bound : Matrix.l1VecNorm z ≤ maxRatio * Matrix.entryL1Norm Δ := by
    rw [Matrix.l1VecNorm_def, Matrix.entryL1Norm_def, Finset.mul_sum]
    calc ∑ j : ι, |z j|
        = ∑ j : ι, |∑ i : ι, Δ i j * ((degreeVec A i)⁻¹ * πHat i)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [z, Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : ι, ∑ i : ι, |Δ i j * ((degreeVec A i)⁻¹ * πHat i)| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, ∑ j : ι, |Δ i j| * (πHat i / degreeVec A i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hnn : 0 ≤ (degreeVec A i)⁻¹ * πHat i :=
            mul_nonneg (inv_nonneg.mpr (hrow i).le) (hπHat_nn i)
          rw [abs_mul, abs_of_nonneg hnn, mul_comm (degreeVec A i)⁻¹, ← div_eq_mul_inv]
      _ ≤ ∑ i : ι, maxRatio * ∑ j : ι, |Δ i j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_mul, mul_comm maxRatio]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ πHat k / degreeVec A k) (Finset.mem_univ i))
            (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have h2_le : α⁻¹ * (Matrix.l1VecNorm (πHat - π) / Matrix.linftyOpNorm R⁻¹) / maxRatio ≤
      Matrix.entryL1Norm Δ := by
    have hdiff' : πHat - π = α • (R⁻¹ᵀ *ᵥ z) := by
      simpa [R, z, Matrix.transpose_nonsing_inv] using hdiff
    have hnorm : Matrix.l1VecNorm (πHat - π) ≤
        α * Matrix.linftyOpNorm R⁻¹ * (maxRatio * Matrix.entryL1Norm Δ) := by
      calc Matrix.l1VecNorm (πHat - π)
          = α * Matrix.l1VecNorm (R⁻¹ᵀ *ᵥ z) := by
            rw [hdiff', l1VecNorm_smul_eq hα0.le]
        _ ≤ α * (Matrix.l1OpNorm R⁻¹ᵀ * Matrix.l1VecNorm z) :=
            mul_le_mul_of_nonneg_left (l1VecNorm_mulVec_le _ _) hα0.le
        _ = α * (Matrix.linftyOpNorm R⁻¹ * Matrix.l1VecNorm z) := by
            rw [Matrix.l1OpNorm_transpose]
        _ ≤ α * (Matrix.linftyOpNorm R⁻¹ * (maxRatio * Matrix.entryL1Norm Δ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_bound (Matrix.linftyOpNorm_nonneg _)) hα0.le
        _ = α * Matrix.linftyOpNorm R⁻¹ * (maxRatio * Matrix.entryL1Norm Δ) := by ring
    rw [div_le_iff₀ hmax_pos, mul_comm (α⁻¹), div_mul_eq_mul_div, div_le_iff₀ hR_pos,
      ← div_eq_mul_inv, div_le_iff₀ hα0]
    exact hnorm.trans_eq (by ring)
  exact ⟨hmax_pos, h1_le, h2_le⟩

/-- Valid induced `ℓ¹` operator-norm bounds: (1) repairing the missing `(Fintype.card ι : ℝ)`
factor when replacing `Matrix.entryL1Norm Δ` by `Matrix.l1OpNorm Δ`, and (2) the unscaled `ℓ_∞ / ℓ¹`
bound without `(Fintype.card ι : ℝ)`. -/
theorem pageRank_l1OpNorm_bound [Nonempty ι] {A Δ : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < degreeVec A i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v π πHat : ι → ℝ}
    (hπ : googleMatrix α A v *ᵥ π = π) (hπ_sum : ∑ i : ι, π i = 1)
    (hπHat : (α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ +
      (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)) *ᵥ πHat = πHat)
    (hπHat_nn : ∀ i, 0 ≤ πHat i) (hπHat_sum : ∑ i : ι, πHat i = 1) :
    let maxRatio := Finset.univ.sup' Finset.univ_nonempty fun i ↦ πHat i / degreeVec A i
    α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
        Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹) / maxRatio ≤
        (Fintype.card ι : ℝ) * Matrix.l1OpNorm Δ ∧
      α⁻¹ * (Matrix.linftyVecNorm (πHat - π) /
        Matrix.l1OpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹) / maxRatio ≤
        Matrix.l1OpNorm Δ := by
  set maxRatio : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ πHat i / degreeVec A i
  have h1 := pageRank_entryL1_bound hA hrow hα0 hα1 hπ hπ_sum hπHat hπHat_nn hπHat_sum
  have hb1 : α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
      Matrix.linftyOpNorm ((1 : Matrix ι ι ℝ) - α • transitionMatrix A)⁻¹) / maxRatio ≤
      (Fintype.card ι : ℝ) * Matrix.l1OpNorm Δ :=
    h1.2.2.trans (entryL1Norm_le_card_mul_l1OpNorm Δ)
  set R : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α • transitionMatrix A
  have huR : IsUnit R := isUnit_one_sub_smul_transitionMatrix hα0.le hα1 hA hrow
  have hR1_pos : 0 < Matrix.l1OpNorm R⁻¹ :=
    l1OpNorm_pos_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr huR)
  have hdiff := (pageRank_diff_identity hA hrow hα0.le hα1 hπ hπ_sum hπHat hπHat_sum).2
  set z : ι → ℝ := Δᵀ *ᵥ (fun i ↦ (degreeVec A i)⁻¹ * πHat i)
  have hmax_pos : 0 < maxRatio := h1.1
  have hz_inf : Matrix.linftyVecNorm z ≤ maxRatio * Matrix.l1OpNorm Δ := by
    rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, Finset.sup'_le_iff]
    intro j _
    calc |z j| = |∑ i : ι, Δ i j * ((degreeVec A i)⁻¹ * πHat i)| := by
          simp [z, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : ι, |Δ i j * ((degreeVec A i)⁻¹ * πHat i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |Δ i j| * (πHat i / degreeVec A i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnn : 0 ≤ (degreeVec A i)⁻¹ * πHat i :=
            mul_nonneg (inv_nonneg.mpr (hrow i).le) (hπHat_nn i)
          rw [abs_mul, abs_of_nonneg hnn, mul_comm (degreeVec A i)⁻¹, ← div_eq_mul_inv]
      _ ≤ ∑ i : ι, |Δ i j| * maxRatio :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ πHat k / degreeVec A k) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = maxRatio * ∑ i : ι, |Δ i j| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ maxRatio * Matrix.l1OpNorm Δ := by
          refine mul_le_mul_of_nonneg_left ?_ hmax_pos.le
          rw [Matrix.l1OpNorm_eq_sup'_colSum]
          exact Finset.le_sup' (fun k : ι ↦ ∑ i : ι, |Δ i k|) (Finset.mem_univ j)
  have hdiff' : πHat - π = α • (R⁻¹ᵀ *ᵥ z) := by
    simpa [R, z, Matrix.transpose_nonsing_inv] using hdiff
  have hnorm_inf : Matrix.linftyVecNorm (πHat - π) ≤
      α * Matrix.l1OpNorm R⁻¹ * (maxRatio * Matrix.l1OpNorm Δ) := by
    calc Matrix.linftyVecNorm (πHat - π)
        = α * Matrix.linftyVecNorm (R⁻¹ᵀ *ᵥ z) := by
          rw [hdiff', linftyVecNorm_smul_eq hα0.le]
      _ ≤ α * (Matrix.linftyOpNorm R⁻¹ᵀ * Matrix.linftyVecNorm z) :=
          mul_le_mul_of_nonneg_left (linftyVecNorm_mulVec_le _ _) hα0.le
      _ = α * (Matrix.l1OpNorm R⁻¹ * Matrix.linftyVecNorm z) := by
          rw [Matrix.linftyOpNorm_transpose]
      _ ≤ α * (Matrix.l1OpNorm R⁻¹ * (maxRatio * Matrix.l1OpNorm Δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz_inf (Matrix.l1OpNorm_nonneg _)) hα0.le
      _ = α * Matrix.l1OpNorm R⁻¹ * (maxRatio * Matrix.l1OpNorm Δ) := by ring
  have hb2 : α⁻¹ * (Matrix.linftyVecNorm (πHat - π) / Matrix.l1OpNorm R⁻¹) / maxRatio ≤
      Matrix.l1OpNorm Δ := by
    rw [div_le_iff₀ hmax_pos, mul_comm (α⁻¹), div_mul_eq_mul_div, div_le_iff₀ hR1_pos,
      ← div_eq_mul_inv, div_le_iff₀ hα0]
    exact hnorm_inf.trans_eq (by ring)
  exact ⟨hb1, hb2⟩

end PerturbationBounds

end Papers.arxiv_2409_02524
