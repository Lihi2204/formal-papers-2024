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

public import Papers.arxiv_2409_02524.PageRank
public import Papers.arxiv_2409_02524.KatzQP
public import Papers.arxiv_2409_02524.PageRankQP
public import Papers.arxiv_2409_02524.KendallAndIPM

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Tactic.FinCases

/-!
# Section 4 Example, Discrepancy Counterexamples, and Joint Non-Vacuity Witnesses

Formalization of Section 4 Example 1 (`\label{example:negative}`), sharpness and counterexample
witnesses for Sections 3–4.1, and concrete joint witnesses for the main Katz and PageRank
theorems of Cipolla–Durastante–Meini (`arXiv:2409.02524v2`).

## Main declarations

* `Papers.arxiv_2409_02524.exampleL614A`, `Papers.arxiv_2409_02524.exampleL614v`,
  `Papers.arxiv_2409_02524.exampleL614Alpha`, `Papers.arxiv_2409_02524.exampleL614PiHat`.
* `Papers.arxiv_2409_02524.exampleL614A_isIrreducible`,
  `Papers.arxiv_2409_02524.exampleL614_transition_and_w`,
  `Papers.arxiv_2409_02524.exampleL614_sigmaStar_eq`,
  `Papers.arxiv_2409_02524.exampleL614_printed_sigma_disproof`,
  `Papers.arxiv_2409_02524.exampleL614_true_nonneg_iff`,
  `Papers.arxiv_2409_02524.exampleL614_nonneg_conclusion_disproof`,
  `Papers.arxiv_2409_02524.exampleL614_interpretability_witness`.
* `Papers.arxiv_2409_02524.pageRank_feasibility_zero_piHat_counterexample`,
  `Papers.arxiv_2409_02524.pageRank_remark_L558_sigma_neg_one_counterexample`,
  `Papers.arxiv_2409_02524.pageRank_prop_L756_l1OpNorm_counterexample`,
  `Papers.arxiv_2409_02524.pageRankQP_ref_diag_one_counterexample`.
* `Papers.arxiv_2409_02524.katz_main_results_joint_witness`,
  `Papers.arxiv_2409_02524.pageRank_feasibility_joint_witness`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`), Sections 3–4.1:
* Section 4, Example 1 (`\label{example:negative}`): `exampleL614A` through
  `exampleL614_interpretability_witness`.
* Section 4, Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`):
  `pageRank_feasibility_zero_piHat_counterexample` (sharpness of strict positivity `πHat > 0`).
* Section 4, Remark 3 (generalized PageRank patterns):
  `pageRank_remark_L558_sigma_neg_one_counterexample`.
* Section 4, Proposition 4.3 (PageRank perturbation lower bound):
  `pageRank_prop_L756_l1OpNorm_counterexample`.
* Section 4.1, `eq:pagerank_ref` (diagonal pattern selector):
  `pageRankQP_ref_diag_one_counterexample`.

## Formalization notes

* In Example 1 (`\label{example:negative}`), the printed vector `σPaper = ![5/6, 1/3, 5/6]` does
  not satisfy `eq:sigmahatpi` (true `σ_* = ![-1/4, 1/2, -1/4]`), and consequently fails
  `G̃ᵀ πHat = πHat`. The true range for entrywise nonnegativity of `A + Δ_γ` is `γ ∈ [-1, -1/3]`
  (not `γ ≤ -10/9` vs `γ ≥ -8/9`), so `γ = -1/2` yields an entrywise nonnegative feasible
  perturbation.
* Proposition 4.1 (`\label{pro:feasibility-conditions-PR}`) assumes `πHat > 0`;
  `pageRank_feasibility_zero_piHat_counterexample` confirms strict positivity is sharp by showing
  that relaxing to `πHat ≥ 0` fails for `πHat = ![1, 0]` on the 2-cycle.
* Remark 3's proof argument with `σ ≥ -1` fails off-diagonal nonnegativity when `M ≠ A`.
* Proposition 4.3 fails for the induced `ℓ¹` operator norm `Matrix.l1OpNorm Δ` (holding instead
  for the entrywise norm `Matrix.entryL1Norm Δ` or with a `Fintype.card ι` factor).
* Section 4.1 `eq:pagerank_ref` fails equivalence with `IsPageRankFeasible` when
  `M ∈ {0, 1}^{n × n}` has a diagonal entry `M i i = 1` (`pageRankQP_ref_diag_one_counterexample`).
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix

section Section4Example

/-- Adjacency matrix of the 3-node undirected path graph in the Section 4 PageRank example. -/
def exampleL614A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- Definitional expansion of `exampleL614A`. -/
theorem exampleL614A_def :
    exampleL614A = Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 1], ![0, 1, 0]] := by rfl

/-- Preference vector `v = (1/3, 1/3, 1/3)` in the Section 4 PageRank example. -/
noncomputable def exampleL614v : Fin 3 → ℝ := ![(1 / 3 : ℝ), 1 / 3, 1 / 3]

/-- Definitional expansion of `exampleL614v`. -/
theorem exampleL614v_def : exampleL614v = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by rfl

/-- Teleportation parameter `α = 3/4` in the Section 4 PageRank example. -/
noncomputable def exampleL614Alpha : ℝ := 3 / 4

/-- Definitional expansion of `exampleL614Alpha`. -/
theorem exampleL614Alpha_def : exampleL614Alpha = (3 / 4 : ℝ) := by rfl

/-- Target PageRank distribution `πHat = (1/3, 1/3, 1/3)` in the Section 4 PageRank example. -/
noncomputable def exampleL614PiHat : Fin 3 → ℝ := ![(1 / 3 : ℝ), 1 / 3, 1 / 3]

/-- Definitional expansion of `exampleL614PiHat`. -/
theorem exampleL614PiHat_def : exampleL614PiHat = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by rfl

private lemma exampleL614A_nonneg (i j : Fin 3) : 0 ≤ exampleL614A i j := by
  fin_cases i <;> fin_cases j <;> norm_num [exampleL614A_def]

private lemma inPattern_add_one_exampleL614_delta (α : ℝ) (v πHat : Fin 3 → ℝ) (γ : ℝ) :
    InPattern (exampleL614A + 1)
      (pageRankDeltaFamily exampleL614A exampleL614A α v πHat γ) := by
  rw [inPattern_iff]
  intro i j hij
  rw [pageRankDeltaFamily_apply]
  by_cases heq : i = j
  · subst heq
    have hge1 : 1 ≤ (exampleL614A + (1 : Matrix (Fin 3) (Fin 3) ℝ)) i i := by
      simp only [Matrix.add_apply, Matrix.one_apply_eq]
      linarith [exampleL614A_nonneg i i]
    linarith
  · have hAij : exampleL614A i j = 0 := by
      simpa [Matrix.add_apply, Matrix.one_apply_ne heq] using hij
    simp [hAij, degreeMatrix_apply_ne exampleL614A heq]

private lemma exampleL614_delta_mulVec_ones (α : ℝ) (v πHat : Fin 3 → ℝ) (γ : ℝ) :
    pageRankDeltaFamily exampleL614A exampleL614A α v πHat γ *ᵥ (fun _ ↦ 1) = 0 := by
  have hMD : (exampleL614A - degreeMatrix exampleL614A) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [Matrix.sub_mulVec, degreeMatrix_def, degreeVec_def]
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [pageRankDeltaFamily_def, ← Matrix.mulVec_mulVec, hMD, Matrix.mulVec_zero]

/-- Irreducibility of the 3-node path adjacency matrix `exampleL614A`. -/
theorem exampleL614A_isIrreducible : exampleL614A.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess exampleL614A_nonneg]
  have h01 : Matrix.HasAccess exampleL614A 0 1 :=
    Matrix.hasAccess_of_pos (by norm_num [exampleL614A_def])
  have h10 : Matrix.HasAccess exampleL614A 1 0 :=
    Matrix.hasAccess_of_pos (by norm_num [exampleL614A_def])
  have h12 : Matrix.HasAccess exampleL614A 1 2 :=
    Matrix.hasAccess_of_pos (by norm_num [exampleL614A_def])
  have h21 : Matrix.HasAccess exampleL614A 2 1 :=
    Matrix.hasAccess_of_pos (by norm_num [exampleL614A_def])
  intro i j
  fin_cases i <;> fin_cases j
  · exact h01.trans exampleL614A_nonneg h10
  · exact h01
  · exact h01.trans exampleL614A_nonneg h12
  · exact h10
  · exact h10.trans exampleL614A_nonneg h01
  · exact h12
  · exact h21.trans exampleL614A_nonneg h10
  · exact h21
  · exact h21.trans exampleL614A_nonneg h12

/-- Exact degree vector, transition matrix, stationary vector `w`, and rank-one shifted inverse
`(I - D⁻¹ A + 1 wᵀ)⁻¹` for the Section 4 path-graph example. -/
theorem exampleL614_transition_and_w :
    (∀ i, 0 < degreeVec exampleL614A i) ∧
      degreeVec exampleL614A = ![(1 : ℝ), 2, 1] ∧
      transitionMatrix exampleL614A =
        Matrix.of ![![(0 : ℝ), 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]] ∧
      stationaryTransitionVec exampleL614A = ![(1 / 4 : ℝ), 1 / 2, 1 / 4] ∧
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transitionMatrix exampleL614A +
        Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec exampleL614A))⁻¹ =
        (1 / 8 : ℝ) • Matrix.of ![![(7 : ℝ), 2, -1], ![1, 6, 1], ![-1, 2, 7]] := by
  have hdeg : degreeVec exampleL614A = ![(1 : ℝ), 2, 1] := by
    ext i
    fin_cases i <;> norm_num [degreeVec_apply, Fin.sum_univ_three, exampleL614A_def]
  have hrow : ∀ i, 0 < degreeVec exampleL614A i := fun i ↦ by
    rw [hdeg]
    fin_cases i <;> norm_num
  have hP : transitionMatrix exampleL614A =
      Matrix.of ![![(0 : ℝ), 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]] := by
    ext i j
    rw [transitionMatrix_apply (fun k ↦ (hrow k).ne'), hdeg]
    fin_cases i <;> fin_cases j <;> norm_num [exampleL614A_def]
  have hw_eq : stationaryTransitionVec exampleL614A = ![(1 / 4 : ℝ), 1 / 2, 1 / 4] := by
    let w : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1 / 2, 1 / 4]
    have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by norm_num [Fin.sum_univ_three, w]
    have hw_stat : w ᵥ* transitionMatrix exampleL614A = w := by
      rw [hP]
      ext j
      fin_cases j <;>
        norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, w]
    exact ((stationaryTransitionVec_spec exampleL614A_isIrreducible hrow).2 w hw_pos hw_sum
      hw_stat).symm
  have hQinv :
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transitionMatrix exampleL614A +
        Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec exampleL614A))⁻¹ =
        (1 / 8 : ℝ) • Matrix.of ![![(7 : ℝ), 2, -1], ![1, 6, 1], ![-1, 2, 7]] := by
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 8 : ℝ) • Matrix.of ![![(7 : ℝ), 2, -1], ![1, 6, 1], ![-1, 2, 7]]
    refine Matrix.inv_eq_right_inv ?_
    rw [hP, hw_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three, R]
  exact ⟨hrow, hdeg, hP, hw_eq, hQinv⟩

/-- Exact value of the particular solution `σ_* = (-1/4, 1/2, -1/4)` for the Section 4 example.
-/
theorem exampleL614_sigmaStar_eq :
    pageRankSigmaStar exampleL614A exampleL614A exampleL614Alpha exampleL614v exampleL614PiHat =
      ![(-1 / 4 : ℝ), 1 / 2, -1 / 4] := by
  obtain ⟨_, _, hP, hw, hQinv⟩ := exampleL614_transition_and_w
  ext i
  rw [pageRankSigmaStar_apply, ← Matrix.transpose_nonsing_inv]
  have hQinv' :
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transitionMatrix exampleL614A +
        Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec exampleL614A))⁻¹ =
        (1 / 8 : ℝ) • Matrix.of ![![(7 : ℝ), 2, -1], ![1, 6, 1], ![-1, 2, 7]] := hQinv
  rw [hQinv', hP]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;>
    norm_num [exampleL614Alpha_def, exampleL614v_def, exampleL614PiHat_def]

/-- Refutation of the printed vector `σPaper = (5/6, 1/3, 5/6)` in the Section 4 example: it
differs from `pageRankSigmaStar`, violates the linear system `eq:sigmahatpi`, and fails the
stationarity equation `G̃ᵀ πHat = πHat`. -/
theorem exampleL614_printed_sigma_disproof :
    let σPaper : Fin 3 → ℝ := ![(5 / 6 : ℝ), 1 / 3, 5 / 6]
    let lhs := ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transitionMatrix exampleL614A)ᵀ *ᵥ
      (fun i ↦ exampleL614PiHat i * σPaper i)
    let rhs := exampleL614Alpha⁻¹ • ((1 - exampleL614Alpha) • exampleL614v -
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
        exampleL614Alpha • (transitionMatrix exampleL614A)ᵀ) *ᵥ exampleL614PiHat)
    σPaper ≠ pageRankSigmaStar exampleL614A exampleL614A exampleL614Alpha
        exampleL614v exampleL614PiHat ∧
      lhs = ![(2 / 9 : ℝ), -4 / 9, 2 / 9] ∧
      rhs = ![(-1 / 6 : ℝ), 1 / 3, -1 / 6] ∧
      lhs ≠ rhs ∧
      (googleRowMatrix exampleL614Alpha
        (exampleL614A + Matrix.diagonal σPaper * (exampleL614A - degreeMatrix exampleL614A))
        exampleL614v)ᵀ *ᵥ exampleL614PiHat ≠ exampleL614PiHat := by
  intro σPaper lhs rhs
  obtain ⟨hrow, hdeg, hP, _, _⟩ := exampleL614_transition_and_w
  have hne_star : σPaper ≠ pageRankSigmaStar exampleL614A exampleL614A exampleL614Alpha
      exampleL614v exampleL614PiHat := by
    rw [exampleL614_sigmaStar_eq]
    intro h
    have h0 := congrFun h 0
    norm_num [σPaper] at h0
  have hlhs : lhs = ![(2 / 9 : ℝ), -4 / 9, 2 / 9] := by
    dsimp only [lhs]
    rw [hP]
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleL614PiHat_def, σPaper]
  have hrhs : rhs = ![(-1 / 6 : ℝ), 1 / 3, -1 / 6] := by
    dsimp only [rhs]
    rw [hP]
    ext i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    fin_cases i <;>
      norm_num [exampleL614Alpha_def, exampleL614v_def, exampleL614PiHat_def]
  have hlhs_ne_rhs : lhs ≠ rhs := by
    rw [hlhs, hrhs]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hpi_sum : ∑ i : Fin 3, exampleL614PiHat i = 1 := by
    norm_num [Fin.sum_univ_three, exampleL614PiHat_def]
  have hG_ne : (googleRowMatrix exampleL614Alpha
      (exampleL614A + Matrix.diagonal σPaper * (exampleL614A - degreeMatrix exampleL614A))
      exampleL614v)ᵀ *ᵥ exampleL614PiHat ≠ exampleL614PiHat := by
    rw [ne_eq, eq_sigmahatpi rfl hrow (by norm_num [exampleL614Alpha_def]) exampleL614v hpi_sum
      σPaper]
    exact hlhs_ne_rhs
  exact ⟨hne_star, hlhs, hrhs, hlhs_ne_rhs, hG_ne⟩

/-- Exact characterization of the parameter interval `γ ∈ [-1, -1/3]` for which the Section 4
perturbation family produces entrywise nonnegative `A + Δ_γ`. -/
theorem exampleL614_true_nonneg_iff (γ : ℝ) :
    (∀ i j, 0 ≤ (exampleL614A +
      pageRankDeltaFamily exampleL614A exampleL614A exampleL614Alpha
        exampleL614v exampleL614PiHat γ) i j) ↔ γ ∈ Set.Icc (-1 : ℝ) (-1 / 3) := by
  obtain ⟨_, hdeg, _, hw, _⟩ := exampleL614_transition_and_w
  have hsig := exampleL614_sigmaStar_eq
  have hentry : ∀ i j : Fin 3,
      (exampleL614A + pageRankDeltaFamily exampleL614A exampleL614A exampleL614Alpha
        exampleL614v exampleL614PiHat γ) i j =
      if i = 0 ∧ j = 0 then 1 / 4 - 3 / 4 * γ
      else if i = 0 ∧ j = 1 then 3 / 4 + 3 / 4 * γ
      else if i = 1 ∧ j = 0 then 3 / 2 + 3 / 2 * γ
      else if i = 1 ∧ j = 1 then -1 - 3 * γ
      else if i = 1 ∧ j = 2 then 3 / 2 + 3 / 2 * γ
      else if i = 2 ∧ j = 1 then 3 / 4 + 3 / 4 * γ
      else if i = 2 ∧ j = 2 then 1 / 4 - 3 / 4 * γ
      else 0 := by
    intro i j
    rw [Matrix.add_apply, pageRankDeltaFamily_apply, hsig, hw, degreeMatrix_def, hdeg]
    fin_cases i <;> fin_cases j <;>
      simp [exampleL614A_def, exampleL614PiHat_def] <;> ring
  constructor
  · intro hnn
    have h01 := hnn 0 1
    have h11 := hnn 1 1
    rw [hentry] at h01 h11
    norm_num at h01 h11
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hge, hle⟩ i j
    rw [hentry]
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Disproof of the Section 4 example's conclusion that every feasible `σ` making off-diagonal
entries nonnegative forces a negative diagonal entry: `γ = -1/2` gives an entrywise nonnegative,
row-stochastic, PageRank-feasible perturbation. -/
theorem exampleL614_nonneg_conclusion_disproof :
    let γ : ℝ := -1 / 2
    let Δ := pageRankDeltaFamily exampleL614A exampleL614A exampleL614Alpha
      exampleL614v exampleL614PiHat γ
    (∀ i j, 0 ≤ (exampleL614A + Δ) i j) ∧
      transitionMatrix (exampleL614A + Δ) ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      IsPageRankFeasible exampleL614A exampleL614A exampleL614Alpha
        exampleL614v exampleL614PiHat Δ ∧
      ∃ σ : Fin 3 → ℝ,
        let Δσ := Matrix.diagonal σ * (exampleL614A - degreeMatrix exampleL614A)
        (googleRowMatrix exampleL614Alpha (exampleL614A + Δσ) exampleL614v)ᵀ *ᵥ
            exampleL614PiHat = exampleL614PiHat ∧
          (∀ i j, i ≠ j → 0 ≤ (exampleL614A + Δσ) i j) ∧
          (∀ i, 0 ≤ (exampleL614A + Δσ) i i) := by
  intro γ Δ
  obtain ⟨hrow, hdeg, _, hw, _⟩ := exampleL614_transition_and_w
  have hnn : ∀ i j, 0 ≤ (exampleL614A + Δ) i j :=
    (exampleL614_true_nonneg_iff γ).mpr (by norm_num [γ])
  have hΔ1 : Δ *ᵥ (fun _ ↦ 1) = 0 :=
    exampleL614_delta_mulVec_ones exampleL614Alpha exampleL614v exampleL614PiHat γ
  have hrow' : ∀ i, 0 < degreeVec (exampleL614A + Δ) i := fun i ↦ by
    rw [degreeVec_add_of_mulVec_ones_eq_zero hΔ1]
    exact hrow i
  have hsto : transitionMatrix (exampleL614A + Δ) ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    transitionMatrix_mem_rowStochastic hnn hrow'
  have hpi_sum : ∑ i : Fin 3, exampleL614PiHat i = 1 := by
    norm_num [Fin.sum_univ_three, exampleL614PiHat_def]
  have hv_sum : ∑ i : Fin 3, exampleL614v i = 1 := by
    norm_num [Fin.sum_univ_three, exampleL614v_def]
  have hpi_ne : ∀ i, exampleL614PiHat i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [exampleL614PiHat_def]
  let σ : Fin 3 → ℝ := pageRankSigmaStar exampleL614A exampleL614A exampleL614Alpha
    exampleL614v exampleL614PiHat +
    γ • (fun i ↦ (exampleL614PiHat i)⁻¹ * stationaryTransitionVec exampleL614A i)
  have hG : (googleRowMatrix exampleL614Alpha (exampleL614A + Δ) exampleL614v)ᵀ *ᵥ
      exampleL614PiHat = exampleL614PiHat := by
    have hsol := (eq_sigmahatpi_iff_exists_gamma exampleL614A_isIrreducible exampleL614A_nonneg
      rfl hrow exampleL614Alpha hv_sum hpi_ne hpi_sum σ).mpr ⟨γ, rfl⟩
    have heq := (eq_sigmahatpi rfl hrow (by norm_num [exampleL614Alpha_def]) exampleL614v hpi_sum
      σ).mpr hsol
    simpa only [Δ, pageRankDeltaFamily_def, σ] using heq
  have hpat : InPattern (exampleL614A + 1) Δ :=
    inPattern_add_one_exampleL614_delta exampleL614Alpha exampleL614v exampleL614PiHat γ
  have hfeas : IsPageRankFeasible exampleL614A exampleL614A exampleL614Alpha
      exampleL614v exampleL614PiHat Δ :=
    (isPageRankFeasible_iff).mpr ⟨hpat, hΔ1, fun i j _ ↦ hnn i j, hG⟩
  have hΔ_eq : Δ = Matrix.diagonal σ * (exampleL614A - degreeMatrix exampleL614A) := by
    dsimp only [Δ, σ]
    rw [pageRankDeltaFamily_def]
  refine ⟨hnn, hsto, hfeas, σ, ?_, fun i j _ ↦ hΔ_eq ▸ hnn i j, fun i ↦ hΔ_eq ▸ hnn i i⟩
  simpa only [← hΔ_eq] using hG

/-- Stochastic interpretability witness for the Section 4 example at `γ = 0`, where
`diagRatioMin = -1/2 < 0` and `rHat = 11/8`. -/
theorem exampleL614_interpretability_witness :
    let Δ := pageRankDeltaFamily exampleL614A exampleL614A exampleL614Alpha
      exampleL614v exampleL614PiHat 0
    IsPageRankFeasible exampleL614A exampleL614A exampleL614Alpha
        exampleL614v exampleL614PiHat Δ ∧
      diagRatioMin exampleL614A Δ = -1 / 2 ∧
      rHat exampleL614A Δ exampleL614Alpha = 11 / 8 ∧
      0 < alphaHat exampleL614Alpha (11 / 8) ∧
      alphaHat exampleL614Alpha (11 / 8) < 1 ∧
      pHat exampleL614A Δ exampleL614Alpha (11 / 8) ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      InPattern (exampleL614A + 1) (pHat exampleL614A Δ exampleL614Alpha (11 / 8)) ∧
      (gHat exampleL614A Δ exampleL614Alpha exampleL614v (11 / 8))ᵀ *ᵥ exampleL614PiHat =
        exampleL614PiHat := by
  intro Δ
  obtain ⟨hrow, hdeg, _, hw, _⟩ := exampleL614_transition_and_w
  have hsig := exampleL614_sigmaStar_eq
  have hpi_sum : ∑ i : Fin 3, exampleL614PiHat i = 1 := by
    norm_num [Fin.sum_univ_three, exampleL614PiHat_def]
  have hv_sum : ∑ i : Fin 3, exampleL614v i = 1 := by
    norm_num [Fin.sum_univ_three, exampleL614v_def]
  have hpi_ne : ∀ i, exampleL614PiHat i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [exampleL614PiHat_def]
  let σ := pageRankSigmaStar exampleL614A exampleL614A exampleL614Alpha
    exampleL614v exampleL614PiHat
  have hΔ1 : Δ *ᵥ (fun _ ↦ 1) = 0 :=
    exampleL614_delta_mulVec_ones exampleL614Alpha exampleL614v exampleL614PiHat 0
  have hpat : InPattern (exampleL614A + 1) Δ :=
    inPattern_add_one_exampleL614_delta exampleL614Alpha exampleL614v exampleL614PiHat 0
  have hoff : ∀ i j, i ≠ j → 0 ≤ (exampleL614A + Δ) i j := by
    intro i j hij
    dsimp only [Δ]
    rw [Matrix.add_apply, pageRankDeltaFamily_apply, hsig, degreeMatrix_apply_ne exampleL614A hij]
    fin_cases i <;> fin_cases j <;> simp [exampleL614A_def] at hij ⊢ <;> norm_num
  have hG : (googleRowMatrix exampleL614Alpha (exampleL614A + Δ) exampleL614v)ᵀ *ᵥ
      exampleL614PiHat = exampleL614PiHat := by
    have hsol := (eq_sigmahatpi_iff_exists_gamma exampleL614A_isIrreducible exampleL614A_nonneg
      rfl hrow exampleL614Alpha hv_sum hpi_ne hpi_sum σ).mpr ⟨0, by simp [σ]⟩
    have heq := (eq_sigmahatpi rfl hrow (by norm_num [exampleL614Alpha_def]) exampleL614v hpi_sum
      σ).mpr hsol
    simpa only [Δ, pageRankDeltaFamily_def, zero_smul, add_zero, σ] using heq
  have hfeas : IsPageRankFeasible exampleL614A exampleL614A exampleL614Alpha
      exampleL614v exampleL614PiHat Δ :=
    (isPageRankFeasible_iff).mpr ⟨hpat, hΔ1, hoff, hG⟩
  have hdiag : ∀ i : Fin 3, (degreeVec exampleL614A i)⁻¹ * (exampleL614A + Δ) i i =
      ![(1 / 4 : ℝ), -1 / 2, 1 / 4] i := by
    intro i
    dsimp only [Δ]
    rw [Matrix.add_apply, pageRankDeltaFamily_apply, hsig, degreeMatrix_def, hdeg]
    fin_cases i <;> norm_num [exampleL614A_def]
  have hθ : diagRatioMin exampleL614A Δ = -1 / 2 := by
    refine le_antisymm ?_ ?_
    · exact (diagRatioMin_le exampleL614A Δ 1).trans_eq (by rw [hdiag 1]; norm_num)
    · rw [le_diagRatioMin_iff]
      intro i
      rw [hdiag i]
      fin_cases i <;> norm_num
  have hrHat : rHat exampleL614A Δ exampleL614Alpha = 11 / 8 := by
    rw [rHat_def, hθ, exampleL614Alpha_def]
    norm_num
  obtain ⟨_, hα0, hα1, hp_sto, hp_pat, hg_stat⟩ :=
    pageRank_interpretability_neg exampleL614A_nonneg hrow (by norm_num [exampleL614Alpha_def])
      (by norm_num [exampleL614Alpha_def]) hfeas (by rw [hθ]; norm_num) hrHat.le
  exact ⟨hfeas, hθ, hrHat, hα0, hα1, hp_sto, hp_pat, hg_stat⟩

end Section4Example

section ErrataCounterexamples

/-- Sharpness witness for the strict positivity hypothesis `πHat > 0` in Proposition 4.1
(`\label{pro:feasibility-conditions-PR}`): relaxing strict positivity to `πHat ≥ 0` fails on the
2-cycle with `v = (1/2, 1/2)`, `α = 1/2`, and `πHat = (1, 0)`, where no PageRank-feasible
perturbation exists. -/
theorem pageRank_feasibility_zero_piHat_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let α : ℝ := 1 / 2
    let πHat : Fin 2 → ℝ := ![1, 0]
    A.IsIrreducible ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      0 < α ∧ α < 1 ∧ (∀ i, 0 ≤ πHat i) ∧ (∑ i, πHat i = 1) ∧
      ¬ ∃ Δ : Matrix (Fin 2) (Fin 2) ℝ, IsPageRankFeasible A A α v πHat Δ := by
  intro A v α πHat
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hAnn]
    have h01 : Matrix.HasAccess A 0 1 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h10 : Matrix.HasAccess A 1 0 := Matrix.hasAccess_of_pos (by norm_num [A])
    intro i j
    fin_cases i <;> fin_cases j
    · exact h01.trans hAnn h10
    · exact h01
    · exact h10
    · exact h10.trans hAnn h01
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_sum : ∑ i, v i = 1 := by norm_num [Fin.sum_univ_two, v]
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hpi_nn : ∀ i, 0 ≤ πHat i := fun i ↦ by fin_cases i <;> norm_num [πHat]
  have hpi_sum : ∑ i, πHat i = 1 := by norm_num [Fin.sum_univ_two, πHat]
  have hnofeas : ¬ ∃ Δ : Matrix (Fin 2) (Fin 2) ℝ, IsPageRankFeasible A A α v πHat Δ := by
    rintro ⟨Δ, hfeas⟩
    obtain ⟨_, hΔ1, hoff, hG⟩ := (isPageRankFeasible_iff).mp hfeas
    have hdegA : degreeVec A = ![(1 : ℝ), 1] := by
      ext i
      fin_cases i <;> norm_num [degreeVec_apply, Fin.sum_univ_two, A]
    have hdegΔ : degreeVec (A + Δ) = ![(1 : ℝ), 1] := by
      rw [degreeVec_add_of_mulVec_ones_eq_zero hΔ1, hdegA]
    have hrow_ne : ∀ k, degreeVec (A + Δ) k ≠ 0 := fun k ↦ by
      rw [hdegΔ]
      fin_cases k <;> norm_num
    have hG1 := congrFun hG 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, googleRowMatrix_apply,
      transitionMatrix_apply hrow_ne, hdegΔ, Fin.sum_univ_two] at hG1
    have hA01 : 0 ≤ (A + Δ) 0 1 := hoff 0 1 (by decide)
    norm_num [A, α, v, πHat] at hG1 hA01
    linarith
  exact ⟨hirr, hAnn, hv_nn, hv_sum, hα0, hα1, hpi_nn, hpi_sum, hnofeas⟩

/-- Counterexample to the generalized-pattern remark showing that `σ ≥ -1` does not suffice for
off-diagonal nonnegativity of `A + D_σ (M - D)` when `M ≠ A`. -/
theorem pageRank_remark_L558_sigma_neg_one_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 2, 0], ![0, 0, 2], ![2, 0, 0]]
    let σ : Fin 3 → ℝ := ![-3 / 4, -3 / 4, -3 / 4]
    A.IsIrreducible ∧ M.IsIrreducible ∧ (∀ i j, 0 ≤ M i j) ∧
      M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1) ∧ (∀ i, -1 ≤ σ i) ∧
      (A + Matrix.diagonal σ * (M - degreeMatrix A)) 0 1 < 0 := by
  intro A M σ
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    dsimp only [A]
    rw [Matrix.of_apply]
    split_ifs <;> norm_num
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hAirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hAnn]
    have h01 : Matrix.HasAccess A 0 1 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h10 : Matrix.HasAccess A 1 0 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h02 : Matrix.HasAccess A 0 2 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h20 : Matrix.HasAccess A 2 0 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h12 : Matrix.HasAccess A 1 2 := Matrix.hasAccess_of_pos (by norm_num [A])
    have h21 : Matrix.HasAccess A 2 1 := Matrix.hasAccess_of_pos (by norm_num [A])
    intro i j
    fin_cases i <;> fin_cases j
    · exact h01.trans hAnn h10
    · exact h01
    · exact h02
    · exact h10
    · exact h10.trans hAnn h01
    · exact h12
    · exact h20
    · exact h21
    · exact h20.trans hAnn h02
  have hMirr : M.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hMnn]
    have h01 : Matrix.HasAccess M 0 1 := Matrix.hasAccess_of_pos (by norm_num [M])
    have h12 : Matrix.HasAccess M 1 2 := Matrix.hasAccess_of_pos (by norm_num [M])
    have h20 : Matrix.HasAccess M 2 0 := Matrix.hasAccess_of_pos (by norm_num [M])
    have h02 : Matrix.HasAccess M 0 2 := h01.trans hMnn h12
    have h10 : Matrix.HasAccess M 1 0 := h12.trans hMnn h20
    have h21 : Matrix.HasAccess M 2 1 := h20.trans hMnn h01
    intro i j
    fin_cases i <;> fin_cases j
    · exact h02.trans hMnn h20
    · exact h01
    · exact h02
    · exact h10
    · exact h10.trans hMnn h01
    · exact h12
    · exact h20
    · exact h21
    · exact h21.trans hMnn h12
  have hMA : M *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1) := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, M]
  have hσ : ∀ i, -1 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hneg : (A + Matrix.diagonal σ * (M - degreeMatrix A)) 0 1 < 0 := by
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.sub_apply,
      degreeMatrix_apply_ne A (by decide)]
    norm_num [A, M, σ]
  exact ⟨hAirr, hMirr, hMnn, hMA, hσ, hneg⟩

/-- Counterexample showing that the PageRank perturbation lower bound fails for the induced `ℓ¹`
operator norm `Matrix.l1OpNorm Δ` (where `‖Δ‖₁ = 1 < 101/52`), while holding for
`Matrix.entryL1Norm Δ = 2` and with the `Fintype.card (Fin 2)` factor. -/
theorem pageRank_prop_L756_l1OpNorm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![100, 1], ![1, 100]]
    let α : ℝ := 1 / 2
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![1 / 2, -1 / 2]]
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let πHat : Fin 2 → ℝ := ![52 / 103, 51 / 103]
    let maxRatio : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ πHat i / degreeVec A i)
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < degreeVec A i) ∧ 0 < α ∧ α < 1 ∧
      googleMatrix α A v *ᵥ π = π ∧ (∑ i, π i = 1) ∧
      (α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ +
        (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)) *ᵥ πHat = πHat ∧
      (∀ i, 0 < πHat i) ∧ (∑ i, πHat i = 1) ∧
      IsPageRankFeasible A A α v πHat Δ ∧ (∀ i j, 0 ≤ (A + Δ) i j) ∧
      Matrix.l1OpNorm Δ = 1 ∧ Matrix.entryL1Norm Δ = 2 ∧
      Matrix.linftyOpNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) - α • transitionMatrix A)⁻¹ = 2 ∧
      α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
        Matrix.linftyOpNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) - α • transitionMatrix A)⁻¹) /
        maxRatio = 101 / 52 ∧
      Matrix.l1OpNorm Δ < 101 / 52 := by
  intro A α v Δ π πHat maxRatio
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdeg : degreeVec A = ![(101 : ℝ), 101] := by
    ext i
    fin_cases i <;> norm_num [degreeVec_apply, Fin.sum_univ_two, A]
  have hrow : ∀ i, 0 < degreeVec A i := fun i ↦ by rw [hdeg]; fin_cases i <;> norm_num
  have hrow_ne : ∀ i, degreeVec A i ≠ 0 := fun i ↦ (hrow i).ne'
  have hP : transitionMatrix A =
      Matrix.of ![![(100 / 101 : ℝ), 1 / 101], ![1 / 101, 100 / 101]] := by
    ext i j
    rw [transitionMatrix_apply hrow_ne, hdeg]
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hDinv : (degreeMatrix A)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 101 : ℝ)) := by
    let u : (Fin 2 → ℝ)ˣ :=
      ⟨degreeVec A, fun _ ↦ (1 / 101 : ℝ),
        funext fun k ↦ by rw [hdeg]; fin_cases k <;> norm_num,
        funext fun k ↦ by rw [hdeg]; fin_cases k <;> norm_num⟩
    rw [degreeMatrix_def, Matrix.inv_diagonal, Ring.inverse_unit u]
    rfl
  have hGpi : googleMatrix α A v *ᵥ π = π := by
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, googleMatrix_apply, hP, α, v, π]
  have hpi_sum : ∑ i, π i = 1 := by norm_num [Fin.sum_univ_two, π]
  have hGpiHat : (α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ +
      (1 - α) • Matrix.vecMulVec v (fun _ ↦ 1)) *ᵥ πHat = πHat := by
    rw [hDinv]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> norm_num [A, Δ, α, v, πHat]
  have hpiHat_pos : ∀ i, 0 < πHat i := fun i ↦ by fin_cases i <;> norm_num [πHat]
  have hpiHat_sum : ∑ i, πHat i = 1 := by norm_num [Fin.sum_univ_two, πHat]
  have hΔ1 : Δ *ᵥ (fun _ ↦ 1) = 0 := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Δ]
  have hpat : InPattern (A + 1) Δ := by
    rw [inPattern_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [A] at hij
  have hAD_nn : ∀ i j, 0 ≤ (A + Δ) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, Δ]
  have hG_row : (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
    rw [googleRowMatrix_add_eq_of_mulVec_ones_eq_zero hΔ1, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    exact hGpiHat
  have hfeas : IsPageRankFeasible A A α v πHat Δ :=
    (isPageRankFeasible_iff).mpr ⟨hpat, hΔ1, fun i j _ ↦ hAD_nn i j, hG_row⟩
  have hl1Op : Matrix.l1OpNorm Δ = 1 := by
    rw [Matrix.l1OpNorm_eq_sup'_colSum]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [Fin.sum_univ_two, Δ]
    · refine le_trans (by norm_num [Fin.sum_univ_two, Δ])
        (Finset.le_sup' (fun j : Fin 2 ↦ ∑ i : Fin 2, |Δ i j|) (Finset.mem_univ 0))
  have hentryL1 : Matrix.entryL1Norm Δ = 2 := by
    norm_num [Matrix.entryL1Norm_def, Fin.sum_univ_two, Δ]
  have hRinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - α • transitionMatrix A)⁻¹ =
      Matrix.of ![![(204 / 103 : ℝ), 2 / 103], ![2 / 103, 204 / 103]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, α]
  have hRinv_norm :
      Matrix.linftyOpNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) - α • transitionMatrix A)⁻¹ = 2 := by
    rw [hRinv, Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [Fin.sum_univ_two]
    · refine le_trans (by norm_num [Fin.sum_univ_two])
        (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2,
          |(Matrix.of ![![(204 / 103 : ℝ), 2 / 103], ![2 / 103, 204 / 103]]) i j|)
          (Finset.mem_univ 0))
  have hmax : maxRatio = 52 / (103 * 101) := by
    dsimp only [maxRatio]
    rw [hdeg]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [πHat]
    · refine le_trans (by norm_num [πHat])
        (Finset.le_sup' (fun i : Fin 2 ↦ πHat i / (![(101 : ℝ), 101] i)) (Finset.mem_univ 0))
  have hl1Diff : Matrix.l1VecNorm (πHat - π) = 1 / 103 := by
    norm_num [Matrix.l1VecNorm_def, Fin.sum_univ_two, πHat, π]
  have hbound_val : α⁻¹ * (Matrix.l1VecNorm (πHat - π) /
      Matrix.linftyOpNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) - α • transitionMatrix A)⁻¹) /
      maxRatio = 101 / 52 := by
    rw [hl1Diff, hRinv_norm, hmax]
    norm_num [α]
  have hlt : Matrix.l1OpNorm Δ < 101 / 52 := by
    rw [hl1Op]
    norm_num
  exact ⟨hAnn, hrow, by norm_num [α], by norm_num [α], hGpi, hpi_sum, hGpiHat, hpiHat_pos,
    hpiHat_sum, hfeas, hAD_nn, hl1Op, hentryL1, hRinv_norm, hbound_val, hlt⟩

/-- Counterexample to `eq:pagerank_ref` (Section 4.1) when `M ∈ {0, 1}^{n × n}` has a nonzero
diagonal entry `M i i = 1`: all Section 4.1 pattern hypotheses hold and `Δ` is PageRank-feasible
(`IsPageRankFeasible`), yet `¬ IsPRQPRefFeasible` because
`(1 - (M + 1)_{0,0}) * Δ_{0,0} = -1 ≠ 0`. -/
theorem pageRankQP_ref_diag_one_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let α : ℝ := 1 / 2
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let πHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    A.IsIrreducible ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < degreeVec A i) ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ supportPairs (M + 1) ⊆ supportPairs (A + 1) ∧
      0 < α ∧ α < 1 ∧ (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧
      (∀ i, 0 < πHat i) ∧ (∑ i, πHat i = 1) ∧ (∀ i j, 0 ≤ (A + Δ) i j) ∧
      IsPageRankFeasible M A α v πHat Δ ∧ ¬ IsPRQPRefFeasible M A α v πHat Δ := by
  intro A M α v πHat Δ
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hAnn]
    intro i j
    exact Matrix.hasAccess_of_pos (by fin_cases i <;> fin_cases j <;> norm_num [A])
  have hdeg : degreeVec A = ![(2 : ℝ), 2] := by
    ext i
    fin_cases i <;> norm_num [degreeVec_apply, Fin.sum_univ_two, A]
  have hrow : ∀ i, 0 < degreeVec A i := fun i ↦ by rw [hdeg]; fin_cases i <;> norm_num
  have hM01 : ∀ i j, M i j = 0 ∨ M i j = 1 := fun i j ↦
    Or.inr (by fin_cases i <;> fin_cases j <;> norm_num [M])
  have hsub : supportPairs (M + 1) ⊆ supportPairs (A + 1) := by intro p hp; exact hp
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_sum : ∑ i, v i = 1 := by norm_num [Fin.sum_univ_two, v]
  have hpi_pos : ∀ i, 0 < πHat i := fun i ↦ by fin_cases i <;> norm_num [πHat]
  have hpi_sum : ∑ i, πHat i = 1 := by norm_num [Fin.sum_univ_two, πHat]
  have hAD_nn : ∀ i j, 0 ≤ (A + Δ) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, Δ]
  have hpat : InPattern (M + 1) Δ := by
    rw [inPattern_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [M] at hij
  have hΔ1 : Δ *ᵥ (fun _ ↦ 1) = 0 := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Δ]
  have hrow' : ∀ i, 0 < degreeVec (A + Δ) i := fun i ↦ by
    rw [degreeVec_add_of_mulVec_ones_eq_zero hΔ1]
    exact hrow i
  have hrow'_ne : ∀ i, degreeVec (A + Δ) i ≠ 0 := fun i ↦ (hrow' i).ne'
  have hG : (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, googleRowMatrix_apply,
      transitionMatrix_apply hrow'_ne, degreeVec_add_of_mulVec_ones_eq_zero hΔ1, hdeg,
      Fin.sum_univ_two]
    fin_cases i <;> norm_num [A, Δ, α, v, πHat]
  have hfeas : IsPageRankFeasible M A α v πHat Δ :=
    isPageRankFeasible_iff.mpr ⟨hpat, hΔ1, fun i j _ ↦ hAD_nn i j, hG⟩
  have hnot : ¬ IsPRQPRefFeasible M A α v πHat Δ := by
    intro h
    obtain ⟨_, _, hdiag0, _⟩ := isPRQPRefFeasible_iff.mp h
    have h00 := congrFun hdiag0 ((0 : Fin 2), (0 : Fin 2))
    simp only [Matrix.mulVec_diagonal, Matrix.vec, Matrix.sub_apply, Matrix.hadamard_apply,
      allOnesMatrix_apply, Matrix.add_apply, Matrix.one_apply_eq, mul_one, Pi.zero_apply] at h00
    norm_num [M, Δ] at h00
  exact ⟨hAirr, hAnn, hrow, hM01, hsub, by norm_num [α], by norm_num [α], hv_pos, hv_sum,
    hpi_pos, hpi_sum, hAD_nn, hfeas, hnot⟩

end ErrataCounterexamples

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness for the main Katz results (`katz_feasibility_with_orig`,
`katz_frobenius_bound`, `katz_l1_bound`, and `IsKatzStandardQPFeasible`) on the 3-node path graph
with `α = 1/4`, `μHat = (2, 3, 4)`, and `β = 1/2`. -/
theorem katz_main_results_joint_witness :
    let A := exampleL614A
    let α : ℝ := 1 / 4
    let μHat : Fin 3 → ℝ := ![2, 3, 4]
    let β : ℝ := 1 / 2
    let Δ := katzFeasibleWitness A A α μHat
    let μ := katzCentrality α A
    let xBar := patternProj A *ᵥ (A + Δ).vec
    let a := patternProj A *ᵥ A.vec
    let lPos := fun q ↦ max (xBar q - a q) 0
    let lNeg := fun q ↦ max (-(xBar q - a q)) 0
    A.IsIrreducible ∧ Matrix.perronRoot A < α⁻¹ ∧ (∀ i, 1 ≤ μHat i) ∧ 0 < β ∧ β ≤ 1 ∧
      IsUnit ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • A) ∧ (∀ i, 1 ≤ μ i) ∧
      IsKatzFeasible A α μHat Δ ∧ Matrix.perronRoot (A + Δ) < α⁻¹ ∧
      α⁻¹ * (Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
          (frobeniusNorm (((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • A)⁻¹) *
            Real.sqrt (Fintype.card (Fin 3)))) *
        (Finset.univ.inf' Finset.univ_nonempty μHat /
          Finset.univ.sup' Finset.univ_nonempty μHat) ≤ frobeniusNorm Δ ∧
      α⁻¹ * (Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
          (Matrix.l1OpNorm (((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • A)⁻¹) *
            (Fintype.card (Fin 3) : ℝ))) *
        (Finset.univ.inf' Finset.univ_nonempty μHat /
          Finset.univ.sup' Finset.univ_nonempty μHat) ≤ Matrix.l1OpNorm Δ ∧
      IsKatzStandardQPFeasible A A α μHat (Matrix.vec3 xBar lPos lNeg) := by
  intro A α μHat β Δ μ xBar a lPos lNeg
  obtain ⟨hrow, hdeg, _, _, _⟩ := exampleL614_transition_and_w
  have hα : 0 < α := by norm_num [α]
  have hρ : Matrix.perronRoot A < α⁻¹ := by
    have hnorm : Matrix.linftyOpNorm A ≤ 2 := by
      rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [Fin.sum_univ_three, A, exampleL614A_def]
    calc Matrix.perronRoot A ≤ Matrix.linftyOpNorm A := Matrix.perronRoot_le_linftyOpNorm A
      _ ≤ 2 := hnorm
      _ < α⁻¹ := by norm_num [α]
  have hμHat_ge : ∀ i, 1 ≤ μHat i := fun i ↦ by fin_cases i <;> norm_num [μHat]
  have hμHat_pos : ∀ i, 0 < μHat i := fun i ↦ lt_of_lt_of_le zero_lt_one (hμHat_ge i)
  have hβ0 : 0 < β := by norm_num [β]
  have hβ1 : β ≤ 1 := by norm_num [β]
  obtain ⟨hunit, hμ_ge, hfeas, hρ'⟩ :=
    katz_feasibility_with_orig hα exampleL614A_nonneg hrow hρ hμHat_ge
  obtain ⟨hlin, _, _, _⟩ := katz_feasibility hα exampleL614A_nonneg hrow hμHat_ge
  have hlin_eq : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) :=
    ((isKatzLinearFeasible_def A A α μHat Δ).mp hlin).2.1
  have hFrob := katz_frobenius_bound hα hunit rfl hμHat_pos hlin_eq
  have hL1 := katz_l1_bound hα hunit rfl hμHat_pos hlin_eq
  have hred : IsKatzReducedFeasible A A α μHat (patternProj A *ᵥ Δ.vec) :=
    (isKatzLinearFeasible_iff_katzReducedFeasible hα.ne' exampleL614A_nonneg μHat
      ((isKatzLinearFeasible_def A A α μHat Δ).mp hlin).1).mp hlin
  have hshift : IsKatzShiftedFeasible A A α μHat xBar := by
    have hxBar : xBar = patternProj A *ᵥ Δ.vec + a := by
      dsimp only [xBar, a]
      rw [← Matrix.mulVec_add]
      congr 1
      ext p
      simp [Matrix.vec, add_comm]
    rw [hxBar]
    exact (isKatzReducedFeasible_iff_katzShiftedFeasible A A α μHat _).mp hred
  have hQP : IsKatzStandardQPFeasible A A α μHat (Matrix.vec3 xBar lPos lNeg) := by
    obtain ⟨hL, hx⟩ := (isKatzShiftedFeasible_def A A α μHat xBar).mp hshift
    rw [isKatzStandardQPFeasible_iff]
    refine ⟨(katzQPL_mulVec_vec3_eq_katzQPb_iff A A α μHat xBar lPos lNeg).mpr ⟨hL, ?_⟩, ?_⟩
    · ext q
      dsimp only [lPos, lNeg, Pi.sub_apply]
      rcases le_total (xBar q - a q) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rintro ((q | q) | q)
      · rw [Pi.zero_apply, Matrix.vec3_inl_inl]
        exact hx q
      · rw [Pi.zero_apply, Matrix.vec3_inl_inr]
        exact le_max_right _ _
      · rw [Pi.zero_apply, Matrix.vec3_inr]
        exact le_max_right _ _
  exact ⟨exampleL614A_isIrreducible, hρ, hμHat_ge, hβ0, hβ1, hunit, hμ_ge, hfeas, hρ',
    hFrob, hL1, hQP⟩

/-- Joint non-vacuity witness for `pageRank_feasibility` on the 3-node path graph with
non-uniform target `πHat = (1/6, 1/2, 1/3)`, together with an explicit feasible perturbation
yielding entrywise nonnegativity, stochasticity, exact `pageRankVector`, and `kendallTauB = 1`. -/
theorem pageRank_feasibility_joint_witness :
    let A := exampleL614A
    let α := exampleL614Alpha
    let v := exampleL614v
    let πHat : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 3]
    let Δ := pageRankDeltaFamily A A α v πHat (-1 / 2)
    A.IsIrreducible ∧ 0 < α ∧ α < 1 ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      (∀ i, 0 < πHat i) ∧ (∑ i, πHat i = 1) ∧
      (∃ Δ' : Matrix (Fin 3) (Fin 3) ℝ, IsPageRankFeasible A A α v πHat Δ') ∧
      IsPageRankFeasible A A α v πHat Δ ∧ (∀ i j, 0 ≤ (A + Δ) i j) ∧
      transitionMatrix (A + Δ) ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      pageRankVector α (A + Δ) v = πHat ∧
      kendallTauB (pageRankVector α (A + Δ) v) πHat = 1 := by
  intro A α v πHat Δ
  obtain ⟨hrow, hdeg, hP, hw, hQinv⟩ := exampleL614_transition_and_w
  have hα0 : 0 < α := by norm_num [α, exampleL614Alpha_def]
  have hα1 : α < 1 := by norm_num [α, exampleL614Alpha_def]
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> norm_num [v, exampleL614v_def]
  have hv_sum : ∑ i, v i = 1 := by norm_num [Fin.sum_univ_three, v, exampleL614v_def]
  have hpi_pos : ∀ i, 0 < πHat i := fun i ↦ by fin_cases i <;> norm_num [πHat]
  have hpi_ne : ∀ i, πHat i ≠ 0 := fun i ↦ (hpi_pos i).ne'
  have hpi_sum : ∑ i, πHat i = 1 := by norm_num [Fin.sum_univ_three, πHat]
  have hex := pageRank_feasibility exampleL614A_isIrreducible hα0 hα1 hv_sum hpi_pos hpi_sum
  have hsig : pageRankSigmaStar A A α v πHat = ![(3 / 4 : ℝ), -1 / 18, -7 / 24] := by
    ext i
    rw [pageRankSigmaStar_apply, ← Matrix.transpose_nonsing_inv]
    have hQinv' :
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - transitionMatrix exampleL614A +
          Matrix.vecMulVec (fun _ ↦ 1) (stationaryTransitionVec exampleL614A))⁻¹ =
          (1 / 8 : ℝ) • Matrix.of ![![(7 : ℝ), 2, -1], ![1, 6, 1], ![-1, 2, 7]] := hQinv
    rw [show A = exampleL614A from rfl, hQinv', hP]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;>
      norm_num [α, exampleL614Alpha_def, v, exampleL614v_def, πHat]
  let σ : Fin 3 → ℝ := pageRankSigmaStar A A α v πHat +
    (-1 / 2 : ℝ) • (fun i ↦ (πHat i)⁻¹ * stationaryTransitionVec A i)
  have hΔ1 : Δ *ᵥ (fun _ ↦ 1) = 0 := exampleL614_delta_mulVec_ones α v πHat (-1 / 2)
  have hAD_nn : ∀ i j, 0 ≤ (A + Δ) i j := by
    intro i j
    dsimp only [Δ]
    rw [Matrix.add_apply, pageRankDeltaFamily_apply, hsig, hw, degreeMatrix_def, hdeg]
    fin_cases i <;> fin_cases j <;> norm_num [A, exampleL614A_def, πHat]
  have hpat : InPattern (A + 1) Δ := inPattern_add_one_exampleL614_delta α v πHat (-1 / 2)
  have hG : (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
    have hsol := (eq_sigmahatpi_iff_exists_gamma exampleL614A_isIrreducible exampleL614A_nonneg
      rfl hrow α hv_sum hpi_ne hpi_sum σ).mpr ⟨-1 / 2, rfl⟩
    have heq := (eq_sigmahatpi rfl hrow hα0.ne' v hpi_sum σ).mpr hsol
    simpa only [Δ, pageRankDeltaFamily_def, σ] using heq
  have hfeas : IsPageRankFeasible A A α v πHat Δ :=
    (isPageRankFeasible_iff).mpr ⟨hpat, hΔ1, fun i j _ ↦ hAD_nn i j, hG⟩
  have hrow' : ∀ i, 0 < degreeVec (A + Δ) i := fun i ↦ by
    rw [degreeVec_add_of_mulVec_ones_eq_zero hΔ1]
    exact hrow i
  have hsto : transitionMatrix (A + Δ) ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    transitionMatrix_mem_rowStochastic hAD_nn hrow'
  have huniq := existsUnique_pageRankVector hα0.le hα1 hAD_nn hrow' hv_sum
  have hpr : pageRankVector α (A + Δ) v = πHat := by
    rw [googleRowMatrix_transpose] at hG
    exact (huniq.unique ⟨hG, hpi_sum⟩
      ⟨((googleMatrix_mulVec_eq_iff hα1.ne (A + Δ) hv_sum hrow' (A_nn := hAD_nn) _).mpr
        (by
          have hu := isUnit_one_sub_smul_transitionMatrix_transpose hα0.le hα1 hAD_nn hrow'
          have hmul : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • (transitionMatrix (A + Δ))ᵀ) *
              ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • (transitionMatrix (A + Δ))ᵀ)⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
          rw [pageRankVector_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])).1,
        ((googleMatrix_mulVec_eq_iff hα1.ne (A + Δ) hv_sum hrow' (A_nn := hAD_nn) _).mpr
        (by
          have hu := isUnit_one_sub_smul_transitionMatrix_transpose hα0.le hα1 hAD_nn hrow'
          have hmul : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • (transitionMatrix (A + Δ))ᵀ) *
              ((1 : Matrix (Fin 3) (Fin 3) ℝ) - α • (transitionMatrix (A + Δ))ᵀ)⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
          rw [pageRankVector_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])).2⟩).symm
  have hnt : 0 < kendallPairNonTies πHat := by
    rw [kendallPairNonTies_eq_of_pairwise_ne (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [πHat]), Fintype.card_fin]
    norm_num
  have hken := kendallTauB_pageRankVector_eq_one hpr hnt
  exact ⟨exampleL614A_isIrreducible, hα0, hα1, hv_nn, hv_sum, hpi_pos, hpi_sum, hex, hfeas,
    hAD_nn, hsto, hpr, hken⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2409_02524
