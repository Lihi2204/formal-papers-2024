module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Johnson-Vázquez, Alexander W.
   Hsu, Peng Zheng, Aleksandr Aravkin, "Corrected Correlation Estimates for Meta-Analysis",
   arXiv:2404.11678 (v1), https://arxiv.org/abs/2404.11678v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11678.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solvability and Equivariant Closed Form of the Hamling Odds-Ratio System

This module formalizes the Hamling odds-ratio (OR) pseudo-count analysis from `arXiv:2404.11678v1`
under standard Lean axioms: system equivalence with `IsHamlingORSolution` on `hamlingORDomain`,
zero `hamlingRelSqError`, simplified `orPairwiseCorr`, denominator positivity at
$(10/V_{\min}, 10/V_{\min})$, closed-form existence and uniqueness for equal variances $V_i = v$,
inductive `Fin.snoc` inequalities, four-quadrant residual sign witnesses, and general positive
solvability via implicit continuation along $f_1 = 0$.

## Main declarations

* `Papers.arxiv_2404_11678.hamlingORDomain`, `Papers.arxiv_2404_11678.hamlingORSystem_iff`,
  `Papers.arxiv_2404_11678.hamlingRelSqError_eq_zero_of_isHamlingORSolution`,
  `Papers.arxiv_2404_11678.orPairwiseCorr_hamlingOR`,
  `Papers.arxiv_2404_11678.hamlingORInit_mem_domain`.
* `Papers.arxiv_2404_11678.hamlingORDiscriminant_eq_sq_add`,
  `Papers.arxiv_2404_11678.hamlingORDiscriminant_pos`,
  `Papers.arxiv_2404_11678.hamlingORRatioSol_bounds`,
  `Papers.arxiv_2404_11678.isHamlingORSolution_const_sol`,
  `Papers.arxiv_2404_11678.isHamlingORSolution_const_iff`,
  `Papers.arxiv_2404_11678.existsUnique_pos_isHamlingORSolution_const`.
* `Papers.arxiv_2404_11678.hamlingORResidual_snoc_neg`,
  `Papers.arxiv_2404_11678.exists_hamlingORDomain_pos_neg`,
  `Papers.arxiv_2404_11678.exists_hamlingORDomain_pos_pos`,
  `Papers.arxiv_2404_11678.exists_hamlingORDomain_neg_pos`,
  `Papers.arxiv_2404_11678.exists_hamlingORDomain_neg_neg`,
  `Papers.arxiv_2404_11678.exists_pos_isHamlingORSolution`,
  `Papers.arxiv_2404_11678.exists_pos_hamlingOR_pseudoCounts`.

## Source correspondence

From `main.tex` (`arXiv:2404.11678v1`):

* `\label{sec:cor_cov}`, `\label{fig:cov_matrix_OR}`:
  `orPairwiseCorr_of_hamlingORVar`, `orPairwiseCorr_hamlingOR`,
  `correctedCovMatrix_orCorrMatrix_hamlingOR`.
* `\label{sec:hamling}`,
  `\label{table:HamlingBreak}`:
  `hamlingORDomain`, `hamlingORCases_and_controls_neg_of_denom_neg`,
  `hamlingExposureRatio_and_orVar_iff`, `hamlingORSystem_iff`,
  `isHamlingORSolution_iff_residuals_eq_zero`,
  `hamlingRelSqError_eq_zero_of_isHamlingORSolution`, `hamlingORInit_mem_domain`.
* `\label{thm:equivariant}`, `\label{pf:equivariant}`: `hamlingORDiscriminant_eq_sq_add`,
  `hamlingORDiscriminant_pos`, `hamlingORRatioSol_bounds`, `isHamlingORSolution_const_sol`,
  `isHamlingORSolution_const_iff`, `existsUnique_pos_isHamlingORSolution_const`.
* `\label{thm:solution}`, `\label{fig:cont_deform2}`:
  `hamlingORResidual_snoc_neg`, `exists_hamlingORDomain_pos_neg`,
  `exists_hamlingORDomain_pos_pos`, `exists_hamlingORDomain_neg_pos`,
  `exists_hamlingORDomain_neg_neg`, `exists_pos_isHamlingORSolution`,
  `exists_pos_hamlingOR_pseudoCounts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11678

/-! ### Part 1: Hamling OR System Equivalence, Correlation Identity, and Initialization -/

section SystemEquivalence

variable {n : ℕ}

/-- Positive variance-denominator domain
$\Omega(V) = \{(a_0, b_0) \in \mathbb{R}^2 \mid a_0 > 0,\, b_0 > 0,\, \forall i,\,
V_i - 1/a_0 - 1/b_0 > 0\}$ on which reconstructed Hamling OR pseudo-counts are positive. -/
def hamlingORDomain (V : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {ab | 0 < ab.1 ∧ 0 < ab.2 ∧ ∀ i, 0 < V i - 1 / ab.1 - 1 / ab.2}

theorem hamlingORDomain_def (V : Fin n → ℝ) :
    hamlingORDomain V = {ab | 0 < ab.1 ∧ 0 < ab.2 ∧ ∀ i, 0 < V i - 1 / ab.1 - 1 / ab.2} := by rfl

@[simp]
theorem mem_hamlingORDomain_iff {V : Fin n → ℝ} {ab : ℝ × ℝ} :
    ab ∈ hamlingORDomain V ↔ 0 < ab.1 ∧ 0 < ab.2 ∧ ∀ i, 0 < V i - 1 / ab.1 - 1 / ab.2 := by rfl

/-- Reconstructed Hamling OR exposure cases $A_i(a_0, b_0)$ are strictly positive whenever
$a_0 > 0$, $b_0 > 0$, $R_i > 0$, and $V_i - 1/a_0 - 1/b_0 > 0$. -/
theorem hamlingORCases_pos {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) (hd : 0 < V i - 1 / a₀ - 1 / b₀) :
    0 < hamlingORCases R V a₀ b₀ i := by rw [hamlingORCases_apply]; positivity

/-- Reconstructed Hamling OR exposure controls $B_i(a_0, b_0)$ are strictly positive whenever
$a_0 > 0$, $b_0 > 0$, $R_i > 0$, and $V_i - 1/a_0 - 1/b_0 > 0$. -/
theorem hamlingORControls_pos {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) (hd : 0 < V i - 1 / a₀ - 1 / b₀) :
    0 < hamlingORControls R V a₀ b₀ i := by rw [hamlingORControls_apply]; positivity

/-- For a single exposure group $i$ and positive reference counts $a_0, b_0 > 0$ with $R_i > 0$,
the pseudo-counts $A_i, B_i$ are strictly positive and match $(R_i, V_i)$ if and only if
$V_i - 1/a_0 - 1/b_0 > 0$ and $(A_i, B_i)$ equal `hamlingORCases` and `hamlingORControls`. -/
theorem hamlingExposureRatio_and_orVar_iff {R V A B : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) :
    (0 < A i ∧ 0 < B i ∧ hamlingExposureRatio a₀ b₀ A B i = R i ∧
        hamlingORVar a₀ b₀ A B i = V i) ↔
      (0 < V i - 1 / a₀ - 1 / b₀ ∧ A i = hamlingORCases R V a₀ b₀ i ∧
        B i = hamlingORControls R V a₀ b₀ i) := by
  rw [hamlingExposureRatio_apply, hamlingORVar_apply, hamlingORCases_apply, hamlingORControls_apply]
  constructor
  · rintro ⟨hAi, hBi, hRi, hVi⟩
    have hd_eq : V i - 1 / a₀ - 1 / b₀ = 1 / A i + 1 / B i := by linarith
    have hd : 0 < V i - 1 / a₀ - 1 / b₀ := by rw [hd_eq]; positivity
    have hAB := (div_eq_iff (mul_ne_zero ha₀.ne' hBi.ne')).mp hRi
    have hAB_div : A i / B i = a₀ * R i / b₀ := by rw [div_eq_div_iff hBi.ne' hb₀.ne']; linarith
    have hBA_div : B i / A i = b₀ / (a₀ * R i) := by
      rw [div_eq_div_iff hAi.ne' (mul_ne_zero ha₀.ne' hR.ne')]; linarith
    refine ⟨hd, (eq_div_iff hd.ne').mpr ?_, (eq_div_iff hd.ne').mpr ?_⟩
    · rw [hd_eq, mul_add, mul_one_div_cancel hAi.ne', mul_one_div, hAB_div]
    · rw [hd_eq, mul_add, mul_one_div_cancel hBi.ne', mul_one_div, hBA_div, add_comm]
  · rintro ⟨hd, hAi_eq, hBi_eq⟩
    rw [hAi_eq, hBi_eq]
    let d := V i - 1 / a₀ - 1 / b₀
    change 0 < (1 + a₀ * R i / b₀) / d ∧ 0 < (1 + b₀ / (a₀ * R i)) / d ∧
      (1 + a₀ * R i / b₀) / d * b₀ / (a₀ * ((1 + b₀ / (a₀ * R i)) / d)) = R i ∧
      1 / a₀ + 1 / b₀ + 1 / ((1 + a₀ * R i / b₀) / d) + 1 / ((1 + b₀ / (a₀ * R i)) / d) = V i
    have hd_pos : 0 < d := hd
    have := hd_pos.ne'; have := ha₀.ne'; have := hb₀.ne'; have := hR.ne'
    have : b₀ + a₀ * R i ≠ 0 := (by positivity : 0 < b₀ + a₀ * R i).ne'
    refine ⟨by positivity, by positivity, by field_simp; ring, ?_⟩
    have hinv_ab : 1 / ((1 + a₀ * R i / b₀) / d) + 1 / ((1 + b₀ / (a₀ * R i)) / d) = d := by
      field_simp; ring
    dsimp only [d] at hinv_ab; linarith

/-- Equivalence between the full positive pseudo-count matching system for $(R, V, p, z)$ and
the two-equation Hamling odds-ratio nonlinear system `IsHamlingORSolution` with positive
variance denominators and reconstructed exposure counts. -/
theorem hamlingORSystem_iff {R V A B : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hR : ∀ i, 0 < R i) (hp₀ : 0 < p) (hz : 0 < z) :
    ((∀ i, hamlingExposureRatio a₀ b₀ A B i = R i) ∧ (∀ i, hamlingORVar a₀ b₀ A B i = V i) ∧
        hamlingControlProp b₀ B = p ∧ hamlingControlCaseRatio a₀ b₀ A B = z) ↔
      ((∀ i, 0 < V i - 1 / a₀ - 1 / b₀) ∧ A = hamlingORCases R V a₀ b₀ ∧
        B = hamlingORControls R V a₀ b₀ ∧ IsHamlingORSolution R V p z a₀ b₀) := by
  have ha_tot : 0 < a₀ + ∑ i, A i := by linarith [Finset.univ.sum_nonneg fun i _ ↦ (hA i).le]
  have hb_tot : 0 < b₀ + ∑ i, B i := by linarith [Finset.univ.sum_nonneg fun i _ ↦ (hB i).le]
  constructor
  · rintro ⟨hR_eq, hV_eq, hp_eq, hz_eq⟩
    have hpt := fun i ↦ (hamlingExposureRatio_and_orVar_iff ha₀ hb₀ (hR i)).mp
      ⟨hA i, hB i, hR_eq i, hV_eq i⟩
    have hA_eq : A = hamlingORCases R V a₀ b₀ := funext fun i ↦ (hpt i).2.1
    have hB_eq : B = hamlingORControls R V a₀ b₀ := funext fun i ↦ (hpt i).2.2
    rw [hamlingControlProp_apply, div_eq_iff hb_tot.ne'] at hp_eq
    rw [hamlingControlCaseRatio_apply, div_eq_iff ha_tot.ne'] at hz_eq
    refine ⟨fun i ↦ (hpt i).1, hA_eq, hB_eq, ?_⟩
    rw [isHamlingORSolution_iff, ← hA_eq, ← hB_eq]
    refine ⟨fun i ↦ ((hpt i).1).ne', by rw [div_mul_eq_mul_div, div_eq_iff hp₀.ne']; linarith, ?_⟩
    rw [one_div_mul_eq_div, sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero hz.ne' hp₀.ne')]
    linear_combination hp_eq + p * hz_eq
  · rintro ⟨hd, hA_eq, hB_eq, hsol⟩
    rw [isHamlingORSolution_iff, ← hA_eq, ← hB_eq] at hsol
    rcases hsol with ⟨_, heq₁, heq₂⟩
    have hpt := fun i ↦ (hamlingExposureRatio_and_orVar_iff ha₀ hb₀ (hR i)).mpr
      ⟨hd i, congr_fun hA_eq i, congr_fun hB_eq i⟩
    have hb_tot_eq : b₀ + ∑ i, B i = b₀ / p := by rw [← heq₁]; have := hp₀.ne'; field_simp; ring
    refine ⟨fun i ↦ (hpt i).2.2.1, fun i ↦ (hpt i).2.2.2, ?_, ?_⟩
    · rw [hamlingControlProp_apply, div_eq_iff hb_tot.ne', hb_tot_eq, mul_div_cancel₀ _ hp₀.ne']
    · have ha_tot_eq : a₀ + ∑ i, A i = b₀ / (z * p) := by
        linarith [heq₂, one_div_mul_eq_div (z * p) b₀]
      rw [hamlingControlCaseRatio_apply, hb_tot_eq, ha_tot_eq]
      have := hp₀.ne'; have := hz.ne'; have := hb₀.ne'; field_simp

/-- A pair $(a_0, b_0)$ satisfies `IsHamlingORSolution` if and only if all variance denominators
$V_i - 1/a_0 - 1/b_0$ are nonzero and both residuals `hamlingORResidual₁` and
`hamlingORResidual₂` vanish. -/
theorem isHamlingORSolution_iff_residuals_eq_zero {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ} :
    IsHamlingORSolution R V p z a₀ b₀ ↔
      (∀ i, V i - 1 / a₀ - 1 / b₀ ≠ 0) ∧
        hamlingORResidual₁ R V p a₀ b₀ = 0 ∧ hamlingORResidual₂ R V p z a₀ b₀ = 0 := by
  rw [isHamlingORSolution_iff, hamlingORResidual₁_def, hamlingORResidual₂_def, sub_eq_zero,
    sub_eq_zero]

/-- At any positive solution $(a_0, b_0) \in \Omega(V)$ of `IsHamlingORSolution`, the
reconstructed pseudo-counts match $p$ and $z$ and achieve zero `hamlingRelSqError`. -/
theorem hamlingRelSqError_eq_zero_of_isHamlingORSolution {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : ∀ i, 0 < R i)
    (hd : ∀ i, 0 < V i - 1 / a₀ - 1 / b₀) (hp₀ : 0 < p) (hz : 0 < z)
    (hsol : IsHamlingORSolution R V p z a₀ b₀) :
    let A := hamlingORCases R V a₀ b₀
    let B := hamlingORControls R V a₀ b₀
    hamlingControlProp b₀ B = p ∧ hamlingControlCaseRatio a₀ b₀ A B = z ∧
      hamlingRelSqError p z (hamlingControlProp b₀ B) (hamlingControlCaseRatio a₀ b₀ A B) = 0 := by
  intro A B
  have hA := fun i ↦ hamlingORCases_pos ha₀ hb₀ (hR i) (hd i)
  have hB := fun i ↦ hamlingORControls_pos ha₀ hb₀ (hR i) (hd i)
  rcases (hamlingORSystem_iff ha₀ hb₀ hA hB hR hp₀ hz).mpr ⟨hd, rfl, rfl, hsol⟩ with
    ⟨_, _, hp_eq, hz_eq⟩
  exact ⟨hp_eq, hz_eq, by rw [hamlingRelSqError_def, hp_eq, hz_eq]; simp⟩

/-- Whenever pseudo-counts $(a_0, b_0, A, B)$ match reported log-OR variances $V_i$ and $V_j$,
`orPairwiseCorr` simplifies to $(1/a_0 + 1/b_0) / (\sqrt{V_i}\sqrt{V_j})$. -/
theorem orPairwiseCorr_of_hamlingORVar {A B V : Fin n → ℝ} {a₀ b₀ : ℝ} {i j : Fin n}
    (hVi : hamlingORVar a₀ b₀ A B i = V i) (hVj : hamlingORVar a₀ b₀ A B j = V j) :
    orPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) =
      (1 / a₀ + 1 / b₀) / (Real.sqrt (V i) * Real.sqrt (V j)) := by
  rw [hamlingORVar_apply] at hVi hVj; rw [orPairwiseCorr_def, hVi, hVj]

/-- For reconstructed Hamling OR pseudo-counts at $(a_0, b_0) \in \Omega(V)$, the pairwise
log-OR correlation equals $(1/a_0 + 1/b_0) / (\sqrt{V_i}\sqrt{V_j})$ for all $i, j$. -/
theorem orPairwiseCorr_hamlingOR {R V : Fin n → ℝ} {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : ∀ i, 0 < R i)
    (hd : ∀ i, 0 < V i - 1 / a₀ - 1 / b₀) (i j : Fin n) :
    orPairwiseCorr a₀ b₀ (hamlingORCases R V a₀ b₀ i) (hamlingORControls R V a₀ b₀ i)
        (hamlingORCases R V a₀ b₀ j) (hamlingORControls R V a₀ b₀ j) =
      (1 / a₀ + 1 / b₀) / (Real.sqrt (V i) * Real.sqrt (V j)) :=
  orPairwiseCorr_of_hamlingORVar
    (((hamlingExposureRatio_and_orVar_iff ha₀ hb₀ (hR i)).mpr ⟨hd i, rfl, rfl⟩).2.2.2)
    (((hamlingExposureRatio_and_orVar_iff ha₀ hb₀ (hR j)).mpr ⟨hd j, rfl, rfl⟩).2.2.2)

/-- For reconstructed Hamling OR pseudo-counts at $(a_0, b_0) \in \Omega(V)$, every off-diagonal
entry of `correctedCovMatrix (orCorrMatrix ...)` equals the constant $1/a_0 + 1/b_0$. -/
theorem correctedCovMatrix_orCorrMatrix_hamlingOR {R V : Fin n → ℝ} {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : ∀ i, 0 < R i)
    (hd : ∀ i, 0 < V i - 1 / a₀ - 1 / b₀) {i j : Fin n} (hij : i ≠ j) :
    correctedCovMatrix
        (orCorrMatrix a₀ b₀ (hamlingORCases R V a₀ b₀) (hamlingORControls R V a₀ b₀)) V i j =
      1 / a₀ + 1 / b₀ := by
  have hVi : 0 < V i := by linarith [hd i, one_div_pos.mpr ha₀, one_div_pos.mpr hb₀]
  have hVj : 0 < V j := by linarith [hd j, one_div_pos.mpr ha₀, one_div_pos.mpr hb₀]
  rw [correctedCovMatrix_apply, orCorrMatrix_offDiag _ _ _ _ hij,
    orPairwiseCorr_hamlingOR ha₀ hb₀ hR hd i j, Real.sqrt_mul hVi.le]
  exact div_mul_cancel₀ _
    (mul_ne_zero (Real.sqrt_pos.mpr hVi).ne' (Real.sqrt_pos.mpr hVj).ne')

/-- When $a_0 > 0$, $b_0 > 0$, $R_i > 0$, and a small reported variance violates
$V_i - 1/a_0 - 1/b_0 > 0$ strictly ($V_i < 1/a_0 + 1/b_0$), both reconstructed exposure counts
`hamlingORCases` and `hamlingORControls` at group $i$ are strictly negative. -/
theorem hamlingORCases_and_controls_neg_of_denom_neg {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) (hd : V i - 1 / a₀ - 1 / b₀ < 0) :
    hamlingORCases R V a₀ b₀ i < 0 ∧ hamlingORControls R V a₀ b₀ i < 0 := by
  rw [hamlingORCases_apply, hamlingORControls_apply]
  exact ⟨div_neg_of_pos_of_neg (by positivity) hd, div_neg_of_pos_of_neg (by positivity) hd⟩

/-- Minimum-variance initialization $(a_0, b_0) = (10 / V_{\min}, 10 / V_{\min})$ satisfies
$a_0 = b_0 > 0$ and $V_i - 1/a_0 - 1/b_0 \ge \frac{4}{5} V_{\min} > 0$ for every group $i$,
hence lies strictly inside `hamlingORDomain`. -/
theorem hamlingORInit_mem_domain [NeZero n] {V : Fin n → ℝ} (hV : ∀ i, 0 < V i) :
    let vmin := Finset.univ.inf' Finset.univ_nonempty V
    0 < 10 / vmin ∧ (∀ i, 4 / 5 * vmin ≤ V i - 1 / (10 / vmin) - 1 / (10 / vmin)) ∧
      (10 / vmin, 10 / vmin) ∈ hamlingORDomain V := by
  intro vmin
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hV i
  have ha₀ : 0 < 10 / vmin := by positivity
  have hbound : ∀ i, 4 / 5 * vmin ≤ V i - 1 / (10 / vmin) - 1 / (10 / vmin) := fun i ↦ by
    rw [one_div_div]; linarith [Finset.inf'_le V (Finset.mem_univ i)]
  exact ⟨ha₀, hbound, ⟨ha₀, ha₀, fun i ↦ by dsimp only; linarith [hbound i]⟩⟩

end SystemEquivalence

/-! ### Part 2: Closed-Form Unique Positive Solution in the Equal-Variance Case -/

section EqualVariance

private lemma hamlingInvSum_pos {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) :
    0 < hamlingInvSum R := by
  rw [hamlingInvSum_def]
  exact Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hR i))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))

private lemma hamlingSum_pos {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) :
    0 < hamlingSum R := by
  rw [hamlingSum_def]
  exact Finset.sum_pos (fun i _ ↦ hR i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))

/-- Sum-of-squares decomposition of `hamlingORDiscriminant` showing that $D = B_q^2 + 4 A_q r_1$
for $B_q = npz - nz + n - p r_1 z$ and $A_q = z (np + (1 - p) r_2)$. -/
theorem hamlingORDiscriminant_eq_sq_add (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingORDiscriminant n R p z =
      ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) ^ 2 +
        4 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * hamlingInvSum R := by
  rw [hamlingORDiscriminant_def]; ring

/-- For $n > 0$, $p \in (0, 1)$, $z > 0$, and positive odds ratios $R_i > 0$, the equal-variance
Hamling OR discriminant strictly exceeds $(npz - nz + n - p r_1 z)^2$ and is positive. -/
theorem hamlingORDiscriminant_pos {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) :
    ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) ^ 2 <
        hamlingORDiscriminant n R p z ∧ 0 < hamlingORDiscriminant n R p z := by
  have hm : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr₁ := hamlingInvSum_pos hn hR; have hr₂ := hamlingSum_pos hn hR
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁
  have hterm : 0 < 4 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * hamlingInvSum R := by
    positivity
  rw [hamlingORDiscriminant_eq_sq_add]
  have hsq := sq_nonneg ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z)
  exact ⟨by linarith, by linarith⟩

private lemma quad_or_eq_cross {n : ℕ} (R : Fin n → ℝ) (p z c : ℝ) :
    z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * c ^ 2 -
        ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) * c -
        hamlingInvSum R =
      (1 - p) * z * c * ((n : ℝ) + hamlingSum R * c) -
        (hamlingInvSum R + (n : ℝ) * c) * (1 - p * z * c) := by ring

private lemma quad_or_factor {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (c : ℝ) :
    z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * c ^ 2 -
        ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) * c -
        hamlingInvSum R =
      z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * (c - hamlingORRatioSol n R p z) *
        (c - ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z -
          Real.sqrt (hamlingORDiscriminant n R p z)) /
            (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R))) := by
  let A_q := z * ((n : ℝ) * p + (1 - p) * hamlingSum R)
  let B_q := (n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z
  let s := Real.sqrt (hamlingORDiscriminant n R p z)
  have hm : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr₂ := hamlingSum_pos hn hR; have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁
  have hAq_ne : A_q ≠ 0 := (by positivity : 0 < A_q).ne'
  have hsq : s ^ 2 = B_q ^ 2 + 4 * A_q * hamlingInvSum R := by
    dsimp only [A_q, B_q, s]
    rw [Real.sq_sqrt (hamlingORDiscriminant_pos hn hR hp₀ hp₁ hz).2.le,
      hamlingORDiscriminant_eq_sq_add]; ring
  rw [hamlingORRatioSol_def]
  change A_q * c ^ 2 - B_q * c - hamlingInvSum R =
    A_q * (c - (B_q + s) / (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R))) *
      (c - (B_q - s) / (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)))
  rw [show 2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) = 2 * A_q by ring]
  calc A_q * c ^ 2 - B_q * c - hamlingInvSum R
      = ((2 * A_q * c - B_q) ^ 2 - (B_q ^ 2 + 4 * A_q * hamlingInvSum R)) / (4 * A_q) := by
        field_simp; ring
    _ = ((2 * A_q * c - B_q) ^ 2 - s ^ 2) / (4 * A_q) := by rw [hsq]
    _ = A_q * (c - (B_q + s) / (2 * A_q)) * (c - (B_q - s) / (2 * A_q)) := by field_simp; ring

/-- The quadratic ratio equation for the equal-variance Hamling OR system has one strictly
negative root $c_2 < 0$ and one strictly positive root `hamlingORRatioSol` satisfying
$0 < c < 1/(pz)$. -/
theorem hamlingORRatioSol_bounds {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) :
    ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z -
          Real.sqrt (hamlingORDiscriminant n R p z)) /
        (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) < 0 ∧
      0 < hamlingORRatioSol n R p z ∧ hamlingORRatioSol n R p z < 1 / (p * z) := by
  let B_q := (n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z
  let D := hamlingORDiscriminant n R p z
  have hm : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr₁ := hamlingInvSum_pos hn hR; have hr₂ := hamlingSum_pos hn hR
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁
  have hden : 0 < 2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) := by positivity
  have habs_lt : |B_q| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (hamlingORDiscriminant_pos hn hR hp₀ hp₁ hz).1
  obtain ⟨hneg_B, hB_lt⟩ := abs_lt.mp habs_lt
  have hc₂_neg := div_neg_of_neg_of_pos (by linarith : B_q - Real.sqrt D < 0) hden
  have hc₁_pos : 0 < hamlingORRatioSol n R p z := by
    rw [hamlingORRatioSol_def]; exact div_pos (by linarith) hden
  refine ⟨hc₂_neg, hc₁_pos, ?_⟩
  let c₁ := hamlingORRatioSol n R p z
  have hquad_zero : z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * c₁ ^ 2 - B_q * c₁ -
      hamlingInvSum R = 0 := by rw [quad_or_factor hn hR hp₀ hp₁ hz c₁]; ring
  have hcross : (hamlingInvSum R + (n : ℝ) * c₁) * (1 - p * z * c₁) =
      (1 - p) * z * c₁ * ((n : ℝ) + hamlingSum R * c₁) := by linarith [quad_or_eq_cross R p z c₁]
  have hrhs_pos : 0 < (1 - p) * z * c₁ * ((n : ℝ) + hamlingSum R * c₁) := by positivity
  have h1_pos := pos_of_mul_pos_right (hcross ▸ hrhs_pos) (by positivity : 0 ≤ _ + (n : ℝ) * c₁)
  rw [lt_div_iff₀' (mul_pos hp₀ hz)]; linarith

private lemma sum_hamlingORControls_const {n : ℕ} (R : Fin n → ℝ) {v a₀ b₀ c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc : c ≠ 0) (ha₀ : a₀ = c * b₀) :
    (∑ i, hamlingORControls R (fun _ ↦ v) a₀ b₀ i) =
      ((n : ℝ) + hamlingInvSum R / c) / (v - 1 / a₀ - 1 / b₀) := by
  simp only [hamlingORControls_apply, ← Finset.sum_div]; congr 1
  have hba : ∀ i, b₀ / (a₀ * R i) = (1 / c) * (1 / R i) := fun i ↦ by rw [ha₀]; field_simp
  simp_rw [hba, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← hamlingInvSum_def]; ring

private lemma sum_hamlingORCases_const {n : ℕ} (R : Fin n → ℝ) {v a₀ b₀ c : ℝ}
    (hb₀ : b₀ ≠ 0) (ha₀ : a₀ = c * b₀) :
    (∑ i, hamlingORCases R (fun _ ↦ v) a₀ b₀ i) =
      ((n : ℝ) + c * hamlingSum R) / (v - 1 / a₀ - 1 / b₀) := by
  simp only [hamlingORCases_apply, ← Finset.sum_div]; congr 1
  have hab : ∀ i, a₀ * R i / b₀ = c * R i := fun i ↦ by rw [ha₀]; field_simp
  simp_rw [hab, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← hamlingSum_def]

/-- Closed-form existence for the equal-variance Hamling OR system: when $V_i = v > 0$ for all
$i$, `(hamlingORRefCasesSol, hamlingORRefControlsSol)` is strictly positive, has ratio
`hamlingORRatioSol`, has positive denominator $v - 1/a_0 - 1/b_0 > 0$, and solves
`IsHamlingORSolution`. -/
theorem isHamlingORSolution_const_sol {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) {v p z : ℝ} (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) :
    let a₀ := hamlingORRefCasesSol n R v p z
    let b₀ := hamlingORRefControlsSol n R v p z
    0 < a₀ ∧ 0 < b₀ ∧ a₀ / b₀ = hamlingORRatioSol n R p z ∧
      0 < v - 1 / a₀ - 1 / b₀ ∧ IsHamlingORSolution R (fun _ ↦ v) p z a₀ b₀ := by
  intro a₀ b₀
  let c := hamlingORRatioSol n R p z
  have hm : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr₁ := hamlingInvSum_pos hn hR; have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁
  have hc_pos : 0 < c := (hamlingORRatioSol_bounds hn hR hp₀ hp₁ hz).2.1
  have hb₀_def : b₀ = (1 / v) * (p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c) + 1 + 1 / c) :=
    hamlingORRefControlsSol_def n R v p z
  have ha₀_def : a₀ = c * b₀ := hamlingORRefCasesSol_def n R v p z
  have hb₀_pos : 0 < b₀ := by rw [hb₀_def]; positivity
  have ha₀_pos : 0 < a₀ := by rw [ha₀_def]; positivity
  have hratio : a₀ / b₀ = c := by rw [ha₀_def, mul_div_cancel_right₀ _ hb₀_pos.ne']
  have hvb : p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c) = v * b₀ - 1 - 1 / c := by
    rw [hb₀_def]; have := hv.ne'; field_simp; ring
  have hd_eq : v - 1 / a₀ - 1 / b₀ = (p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c)) / b₀ := by
    rw [hvb, ha₀_def]; have := hb₀_pos.ne'; have := hc_pos.ne'; field_simp; ring
  have hd_pos : 0 < v - 1 / a₀ - 1 / b₀ := by rw [hd_eq]; positivity
  refine ⟨ha₀_pos, hb₀_pos, hratio, hd_pos, ?_⟩
  rw [isHamlingORSolution_iff]
  have hd_ne := hd_pos.ne'
  have hquad_zero : z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * c ^ 2 -
      ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) * c -
      hamlingInvSum R = 0 := by rw [quad_or_factor hn hR hp₀ hp₁ hz c]; ring
  have hcross : (hamlingInvSum R + (n : ℝ) * c) * (1 - p * z * c) =
      (1 - p) * z * c * ((n : ℝ) + hamlingSum R * c) := by linarith [quad_or_eq_cross R p z c]
  refine ⟨fun _ ↦ hd_ne, ?_, ?_⟩
  · rw [sum_hamlingORControls_const R hb₀_pos.ne' hc_pos.ne' ha₀_def, eq_div_iff hd_ne, hd_eq]
    have := hb₀_pos.ne'; have := hp₀.ne'; have := hp_sub.ne'; field_simp
  · rw [sum_hamlingORCases_const R hb₀_pos.ne' ha₀_def, eq_div_iff hd_ne, hd_eq, ha₀_def]
    have := hb₀_pos.ne'; have := hp₀.ne'; have := hp_sub.ne'; have := hz.ne'; have := hc_pos.ne'
    field_simp; linear_combination hcross

/-- Uniqueness characterization for the equal-variance Hamling OR system: among all strictly
positive pairs $(a_0, b_0)$ with $a_0 > 0$ and $b_0 > 0$, `IsHamlingORSolution` holds if and
only if $a_0 = \text{hamlingORRefCasesSol}$ and $b_0 = \text{hamlingORRefControlsSol}$. -/
theorem isHamlingORSolution_const_iff {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) {v p z a₀ b₀ : ℝ} (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    IsHamlingORSolution R (fun _ ↦ v) p z a₀ b₀ ↔
      a₀ = hamlingORRefCasesSol n R v p z ∧ b₀ = hamlingORRefControlsSol n R v p z := by
  constructor
  · intro hsol
    rw [isHamlingORSolution_iff] at hsol
    rcases hsol with ⟨hd_all, heq₁, heq₂⟩
    have hd_ne : v - 1 / a₀ - 1 / b₀ ≠ 0 := hd_all ⟨0, hn⟩
    let c := a₀ / b₀
    have hc_pos : 0 < c := div_pos ha₀ hb₀
    have ha₀_eq : a₀ = c * b₀ := (div_mul_cancel₀ a₀ hb₀.ne').symm
    have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁
    rw [sum_hamlingORControls_const R hb₀.ne' hc_pos.ne' ha₀_eq, eq_div_iff hd_ne] at heq₁
    rw [sum_hamlingORCases_const R hb₀.ne' ha₀_eq, eq_div_iff hd_ne] at heq₂
    have hbd : b₀ * (v - 1 / a₀ - 1 / b₀) = v * b₀ - 1 / c - 1 := by
      rw [ha₀_eq]; have := hb₀.ne'; have := hc_pos.ne'; field_simp
    have heq₁_s : (1 - p) / p * (v * b₀ - 1 / c - 1) = (n : ℝ) + hamlingInvSum R / c := by
      rw [← hbd, ← mul_assoc, heq₁]
    have heq₂_s : (1 / (z * p) - c) * (v * b₀ - 1 / c - 1) = (n : ℝ) + c * hamlingSum R := by
      rw [← hbd, ← mul_assoc, sub_mul, ← ha₀_eq, heq₂]
    have hcross : (hamlingInvSum R + (n : ℝ) * c) * (1 - p * z * c) =
        (1 - p) * z * c * ((n : ℝ) + hamlingSum R * c) := by
      have := hp₀.ne'; have := hz.ne'; have := hc_pos.ne'
      have h₁ : (1 - p) * (v * b₀ - 1 / c - 1) * c = p * (hamlingInvSum R + (n : ℝ) * c) := by
        field_simp at heq₁_s ⊢; linarith
      have h₂ : (1 - p * z * c) * (v * b₀ - 1 / c - 1) =
          z * p * ((n : ℝ) + c * hamlingSum R) := by field_simp at heq₂_s ⊢; linarith
      apply mul_left_cancel₀ hp₀.ne'
      linear_combination -(1 - p * z * c) * h₁ + (1 - p) * c * h₂
    have hquad : z * ((n : ℝ) * p + (1 - p) * hamlingSum R) * c ^ 2 -
        ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z) * c -
        hamlingInvSum R = 0 := by linarith [quad_or_eq_cross R p z c]
    rw [quad_or_factor hn hR hp₀ hp₁ hz c] at hquad
    have hc₂_neg := (hamlingORRatioSol_bounds hn hR hp₀ hp₁ hz).1
    have hm : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; have hr₂ := hamlingSum_pos hn hR
    have hAq_ne : z * ((n : ℝ) * p + (1 - p) * hamlingSum R) ≠ 0 :=
      (by positivity : 0 < z * ((n : ℝ) * p + (1 - p) * hamlingSum R)).ne'
    have hc_eq : c = hamlingORRatioSol n R p z := by
      rcases mul_eq_zero.mp hquad with hmul₁ | h_abs
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hmul₁).resolve_left hAq_ne)
      · linarith
    have hb₀_eq : b₀ = hamlingORRefControlsSol n R v p z := by
      rw [hamlingORRefControlsSol_def, ← hc_eq]
      have h : v * b₀ - 1 / c - 1 = p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c) := by
        rw [← heq₁_s]; have := hp₀.ne'; have := hp_sub.ne'; field_simp
      have hvb : v * b₀ = p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c) + 1 + 1 / c := by linarith
      rw [← hvb]; have := hv.ne'; field_simp
    exact ⟨by rw [hamlingORRefCasesSol_def, ha₀_eq, hc_eq, hb₀_eq], hb₀_eq⟩
  · rintro ⟨rfl, rfl⟩; exact (isHamlingORSolution_const_sol hn hR hv hp₀ hp₁ hz).2.2.2.2

/-- For $n > 0$, equal positive variances $V_i = v > 0$, $p \in (0, 1)$, $z > 0$, and positive
odds ratios $R_i > 0$, there exists a unique strictly positive pair $(a_0, b_0)$ solving
`IsHamlingORSolution`. -/
theorem existsUnique_pos_isHamlingORSolution_const {n : ℕ} (hn : 0 < n) {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) {v p z : ℝ} (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) :
    ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ 0 < ab.2 ∧ IsHamlingORSolution R (fun _ ↦ v) p z ab.1 ab.2 := by
  have hsol := isHamlingORSolution_const_sol hn hR hv hp₀ hp₁ hz
  refine ⟨(hamlingORRefCasesSol n R v p z, hamlingORRefControlsSol n R v p z),
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.2⟩, fun ⟨a₀, b₀⟩ ⟨ha₀, hb₀, hab_sol⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (isHamlingORSolution_const_iff hn hR hv hp₀ hp₁ hz ha₀ hb₀).mp hab_sol; rfl

end EqualVariance

/-! ### Part 3: General Positive Solvability of the Hamling OR System -/

section GeneralSolvability

/-- Adjoining an $(n + 1)$-st exposure group $(R_n, V_n)$ with $R_n > 0$ and
$V_n - 1/a_0 - 1/b_0 > 0$ via `Fin.snoc` at a positive $n$-group solution $(a_0, b_0)$ makes
both $(n + 1)$-group Hamling OR residuals strictly negative. -/
theorem hamlingORResidual_snoc_neg {n : ℕ} {R V : Fin n → ℝ} {p z a₀ b₀ Rₙ Vₙ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hsol : IsHamlingORSolution R V p z a₀ b₀)
    (hRₙ : 0 < Rₙ) (hdₙ : 0 < Vₙ - 1 / a₀ - 1 / b₀) :
    hamlingORResidual₁ (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) p a₀ b₀ < 0 ∧
      hamlingORResidual₂ (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) p z a₀ b₀ < 0 := by
  rw [isHamlingORSolution_iff] at hsol; rcases hsol with ⟨_, heq₁, heq₂⟩
  constructor
  · rw [hamlingORResidual₁_def, Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin n,
          hamlingORControls (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) a₀ b₀ i.castSucc) =
        ∑ i : Fin n, hamlingORControls R V a₀ b₀ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hamlingORControls_apply]
    have hlast : 0 < hamlingORControls (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) a₀ b₀ (Fin.last n) := by
      rw [hamlingORControls_apply, Fin.snoc_last, Fin.snoc_last]; positivity
    linarith
  · rw [hamlingORResidual₂_def, Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin n,
          hamlingORCases (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) a₀ b₀ i.castSucc) =
        ∑ i : Fin n, hamlingORCases R V a₀ b₀ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hamlingORCases_apply]
    have hlast : 0 < hamlingORCases (Fin.snoc R Rₙ) (Fin.snoc V Vₙ) a₀ b₀ (Fin.last n) := by
      rw [hamlingORCases_apply, Fin.snoc_last, Fin.snoc_last]; positivity
    linarith

private noncomputable def minVar {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) V

private lemma minVar_pos {n : ℕ} (hn : 0 < n) {V : Fin n → ℝ} (hV : ∀ i, 0 < V i) :
    0 < minVar hn V := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hV i

private lemma minVar_le {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ) (i : Fin n) :
    minVar hn V ≤ V i := Finset.inf'_le V (Finset.mem_univ i)

private lemma exists_eq_minVar {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ) :
    ∃ i : Fin n, V i = minVar hn V := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) V
  exact ⟨i, hi.symm⟩

private noncomputable def phi₁ {n : ℕ} (R V : Fin n → ℝ) (c w : ℝ) : ℝ :=
  ∑ i, w * (c + 1 / R i) / (V i - w)

private noncomputable def phi₂ {n : ℕ} (R V : Fin n → ℝ) (c w : ℝ) : ℝ :=
  ∑ i, w * (1 + c * R i) / (V i - w)

private noncomputable def target₁ (p c : ℝ) : ℝ := (1 - p) / p * (1 + c)

private lemma target₁_pos {p c : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hc : 0 < c) :
    0 < target₁ p c := by dsimp only [target₁]; have := sub_pos.mpr hp₁; positivity

private lemma cw_mem_domain {n : ℕ} (hn : 0 < n) {V : Fin n → ℝ} {c w : ℝ}
    (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < minVar hn V) :
    ((1 + c) / w, (1 + c) / (c * w)) ∈ hamlingORDomain V ∧
      ∀ i, V i - 1 / ((1 + c) / w) - 1 / ((1 + c) / (c * w)) = V i - w := by
  have hinv : 1 / ((1 + c) / w) + 1 / ((1 + c) / (c * w)) = w := by
    have := hc.ne'; have := hw₀.ne'; have : 1 + c ≠ 0 := (by positivity : 0 < 1 + c).ne'; field_simp
  have hd : ∀ i, V i - 1 / ((1 + c) / w) - 1 / ((1 + c) / (c * w)) = V i - w := fun i ↦ by
    linarith [hinv]
  exact ⟨⟨by positivity, by positivity, fun i ↦ by
    dsimp only; rw [hd i]; linarith [minVar_le hn V i]⟩, hd⟩

private lemma residual₁_cw {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {p c w : ℝ} (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < minVar hn V) :
    hamlingORResidual₁ R V p ((1 + c) / w) ((1 + c) / (c * w)) =
      (target₁ p c - phi₁ R V c w) / (c * w) := by
  rw [hamlingORResidual₁_def]
  have hsum : (∑ i, hamlingORControls R V ((1 + c) / w) ((1 + c) / (c * w)) i) =
      phi₁ R V c w / (c * w) := by
    rw [phi₁, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hamlingORControls_apply, (cw_mem_domain hn hc hw₀ hw₁).2 i]
    have := hc.ne'; have := hw₀.ne'; have := (hR i).ne'
    have : 1 + c ≠ 0 := (by positivity : 0 < 1 + c).ne'; field_simp
  rw [hsum]; dsimp only [target₁]; ring

private lemma residual₂_cw {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    {p z c w : ℝ} (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < minVar hn V) :
    hamlingORResidual₂ R V p z ((1 + c) / w) ((1 + c) / (c * w)) =
      ((1 / (z * p) - c) * (1 + c) / c - phi₂ R V c w) / w := by
  rw [hamlingORResidual₂_def]
  have hsum : (∑ i, hamlingORCases R V ((1 + c) / w) ((1 + c) / (c * w)) i) =
      phi₂ R V c w / w := by
    rw [phi₂, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hamlingORCases_apply, (cw_mem_domain hn hc hw₀ hw₁).2 i]
    have := hc.ne'; have := hw₀.ne'; have : 1 + c ≠ 0 := (by positivity : 0 < 1 + c).ne'; field_simp
  rw [hsum]; have := hc.ne'; have := hw₀.ne'; field_simp

private lemma phi₂_pos {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {c w : ℝ} (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < minVar hn V) : 0 < phi₂ R V c w := by
  refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  have hd : 0 < V i - w := by linarith [minVar_le hn V i]
  have hRi := hR i; positivity

private lemma phi₂_le {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {c w : ℝ} (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < minVar hn V) :
    phi₂ R V c w ≤ hamlingSum R * phi₁ R V c w := by
  rw [phi₂, phi₁, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hRi := hR i; have hd : 0 < V i - w := by linarith [minVar_le hn V i]
  have hle : R i ≤ hamlingSum R := by
    rw [hamlingSum_def]; exact Finset.single_le_sum (fun j _ ↦ (hR j).le) (Finset.mem_univ i)
  have hid : w * (1 + c * R i) / (V i - w) = R i * (w * (c + 1 / R i) / (V i - w)) := by
    have := hRi.ne'; field_simp; ring
  rw [hid]; exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma lead_gt_phi₂ {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {p z k α w : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hk : 2 ≤ k)
    (hαk : α ≤ k / 2) (hw₀ : 0 < w) (hw₁ : w < minVar hn V)
    (hw_eq : phi₁ R V (1 / (k * z * p * (1 + hamlingSum R * ((1 - p) / p)))) w =
      α * target₁ p (1 / (k * z * p * (1 + hamlingSum R * ((1 - p) / p))))) :
    let c := 1 / (k * z * p * (1 + hamlingSum R * ((1 - p) / p)))
    0 < c ∧ 0 < (1 / (z * p) - c) * (1 + c) / c - phi₂ R V c w := by
  intro c
  let M := 1 + hamlingSum R * ((1 - p) / p)
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁; have hr₂ := hamlingSum_pos hn hR
  have hM_gt : 1 < M := by
    dsimp only [M]; linarith [show 0 < hamlingSum R * ((1 - p) / p) by positivity]
  have hM_pos : 0 < M := by linarith
  have hk_pos : 0 < k := by linarith
  have hc : 0 < c := by dsimp only [c]; positivity
  have hphi₂ := phi₂_le hn hR hc hw₀ hw₁
  change phi₁ R V c w = α * target₁ p c at hw_eq; rw [hw_eq] at hphi₂
  have hlead : (1 / (z * p) - c) * (1 + c) / c = (k * M - 1) * (1 + c) := by
    dsimp only [c, M]; have := hk_pos.ne'; have := hz.ne'; have := hp₀.ne'; have := hM_pos.ne'
    field_simp
  have hrhs : hamlingSum R * (α * target₁ p c) = α * (M - 1) * (1 + c) := by
    dsimp only [target₁, M]; ring
  have hcoef : α * (M - 1) < k * M - 1 := by nlinarith
  have hmul : α * (M - 1) * (1 + c) < (k * M - 1) * (1 + c) :=
    mul_lt_mul_of_pos_right hcoef (by positivity)
  exact ⟨hc, by linarith⟩

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma phi₁_strict_lt {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hV : ∀ i, 0 < V i) {c w₁ w₂ : ℝ} (hc : 0 < c) (hw : w₁ < w₂) (hw₂ : w₂ < minVar hn V) :
    phi₁ R V c w₁ < phi₁ R V c w₂ := by
  refine Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i _ ↦ ?_
  have hv_le := minVar_le hn V i
  have hd₂ : 0 < V i - w₂ := by linarith
  have hd₁ : 0 < V i - w₁ := by linarith
  have hVi := hV i; have hRi := hR i; have hw_sub : 0 < w₂ - w₁ := sub_pos.mpr hw
  have hdiff : w₂ * (c + 1 / R i) / (V i - w₂) - w₁ * (c + 1 / R i) / (V i - w₁) =
      V i * (w₂ - w₁) * (c + 1 / R i) / ((V i - w₂) * (V i - w₁)) := by
    have := hd₁.ne'; have := hd₂.ne'; field_simp; ring
  linarith [show 0 < V i * (w₂ - w₁) * (c + 1 / R i) / ((V i - w₂) * (V i - w₁)) by positivity]

private lemma exists_phi₁_eq {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hV : ∀ i, 0 < V i) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ w, (0 < w ∧ w < minVar hn V) ∧ phi₁ R V c w = T := by
  let vmin := minVar hn V; have hvmin : 0 < vmin := minVar_pos hn hV
  obtain ⟨i₀, hi₀⟩ := exists_eq_minVar hn V; have hRi₀ := hR i₀
  let α := c + 1 / R i₀; have hα_pos : 0 < α := by positivity
  let w_hi := vmin * T / (α + T); have hwhi_pos : 0 < w_hi := by positivity
  have hwhi_lt : w_hi < vmin := by
    calc vmin * T / (α + T) < vmin * (α + T) / (α + T) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hvmin) (by positivity)
      _ = vmin := mul_div_cancel_right₀ vmin (by positivity)
  have hcont : ContinuousOn (fun w ↦ phi₁ R V c w) (Set.Icc 0 w_hi) := fun w hw ↦
    (continuousAt_sum Finset.univ fun i _ ↦ (continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.sub continuousAt_id)
      (by simp only [Pi.sub_apply, id_eq]; linarith [minVar_le hn V i, hw.2])).continuousWithinAt
  have h0 : phi₁ R V c 0 = 0 := by simp [phi₁]
  have hsingle : w_hi * α / (V i₀ - w_hi) ≤ phi₁ R V c w_hi := by
    rw [phi₁]; refine Finset.single_le_sum (f := fun i ↦ w_hi * (c + 1 / R i) / (V i - w_hi))
      (fun i _ ↦ ?_) (Finset.mem_univ i₀)
    have hd_pos : 0 < V i - w_hi := by linarith [minVar_le hn V i]
    have hRi := hR i; positivity
  have heq : w_hi * α / (V i₀ - w_hi) = T := by
    rw [hi₀]; dsimp only [w_hi, vmin]
    have : minVar hn V ≠ 0 := hvmin.ne'; have := hα_pos.ne'
    have : α + T ≠ 0 := (by positivity : 0 < α + T).ne'
    field_simp; rw [add_sub_cancel_right, div_self hα_pos.ne']
  have hT_mem : T ∈ Set.Icc (phi₁ R V c 0) (phi₁ R V c w_hi) := ⟨by linarith, by linarith⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hwhi_pos.le hcont hT_mem
  have hw_pos : 0 < w := (eq_or_lt_of_le hw_mem.1).resolve_left fun h ↦ by subst h; linarith
  exact ⟨w, ⟨hw_pos, lt_of_le_of_lt hw_mem.2 hwhi_lt⟩, hw_eq⟩

/-- Lower-right residual quadrant witness: for any $n > 0$, positive variances $V_i > 0$,
positive odds ratios $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there exists
$(a_0, b_0) \in \Omega(V)$ with $f_1(a_0, b_0) > 0$ and $f_2(a_0, b_0) < 0$. -/
theorem exists_hamlingORDomain_pos_neg {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ ab ∈ hamlingORDomain V,
      0 < hamlingORResidual₁ R V p ab.1 ab.2 ∧ hamlingORResidual₂ R V p z ab.1 ab.2 < 0 := by
  let c := 1 / (z * p); have hc : 0 < c := by positivity
  have hT := target₁_pos hp₀ hp₁ hc
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw_eq⟩ := exists_phi₁_eq hn hR hV hc (half_pos hT)
  refine ⟨((1 + c) / w, (1 + c) / (c * w)), (cw_mem_domain hn hc hw₀ hw₁).1, ?_, ?_⟩
  · dsimp only; rw [residual₁_cw hn hR hc hw₀ hw₁, hw_eq]
    exact div_pos (by linarith) (mul_pos hc hw₀)
  · dsimp only; rw [residual₂_cw hn hc hw₀ hw₁, show (1 / (z * p) - c) * (1 + c) / c = 0 by
      dsimp only [c]; ring, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (phi₂_pos hn hR hc hw₀ hw₁)) hw₀

/-- Upper-right residual quadrant witness: for any $n > 0$, positive variances $V_i > 0$,
positive odds ratios $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there exists
$(a_0, b_0) \in \Omega(V)$ with $f_1(a_0, b_0) > 0$ and $f_2(a_0, b_0) > 0$. -/
theorem exists_hamlingORDomain_pos_pos {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ ab ∈ hamlingORDomain V,
      0 < hamlingORResidual₁ R V p ab.1 ab.2 ∧ 0 < hamlingORResidual₂ R V p z ab.1 ab.2 := by
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁; have hr₂ := hamlingSum_pos hn hR
  let c := 1 / ((2 : ℝ) * z * p * (1 + hamlingSum R * ((1 - p) / p)))
  have hc : 0 < c := by positivity
  have hT := target₁_pos hp₀ hp₁ hc
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw_eq⟩ := exists_phi₁_eq hn hR hV hc (show 0 < (1 / 2) * target₁ p c by
    linarith)
  have hgt := (lead_gt_phi₂ hn hR hp₀ hp₁ hz (by norm_num) (by norm_num) hw₀ hw₁ hw_eq).2
  refine ⟨((1 + c) / w, (1 + c) / (c * w)), (cw_mem_domain hn hc hw₀ hw₁).1, ?_, ?_⟩
  · dsimp only; rw [residual₁_cw hn hR hc hw₀ hw₁, hw_eq]
    exact div_pos (by linarith) (mul_pos hc hw₀)
  · dsimp only; rw [residual₂_cw hn hc hw₀ hw₁]; exact div_pos hgt hw₀

/-- Upper-left residual quadrant witness: for any $n > 0$, positive variances $V_i > 0$,
positive odds ratios $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there exists
$(a_0, b_0) \in \Omega(V)$ with $f_1(a_0, b_0) < 0$ and $f_2(a_0, b_0) > 0$. -/
theorem exists_hamlingORDomain_neg_pos {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ ab ∈ hamlingORDomain V,
      hamlingORResidual₁ R V p ab.1 ab.2 < 0 ∧ 0 < hamlingORResidual₂ R V p z ab.1 ab.2 := by
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁; have hr₂ := hamlingSum_pos hn hR
  let c := 1 / ((4 : ℝ) * z * p * (1 + hamlingSum R * ((1 - p) / p)))
  have hc : 0 < c := by positivity
  have hT := target₁_pos hp₀ hp₁ hc
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw_eq⟩ := exists_phi₁_eq hn hR hV hc
    (show 0 < (2 : ℝ) * target₁ p c by linarith)
  have hgt := (lead_gt_phi₂ hn hR hp₀ hp₁ hz (by norm_num) (by norm_num) hw₀ hw₁ hw_eq).2
  refine ⟨((1 + c) / w, (1 + c) / (c * w)), (cw_mem_domain hn hc hw₀ hw₁).1, ?_, ?_⟩
  · dsimp only; rw [residual₁_cw hn hR hc hw₀ hw₁, hw_eq]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hc hw₀)
  · dsimp only; rw [residual₂_cw hn hc hw₀ hw₁]; exact div_pos hgt hw₀

/-- Lower-left residual quadrant witness: for any $n > 0$, positive variances $V_i > 0$,
positive odds ratios $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there exists
$(a_0, b_0) \in \Omega(V)$ with $f_1(a_0, b_0) < 0$ and $f_2(a_0, b_0) < 0$. -/
theorem exists_hamlingORDomain_neg_neg {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ ab ∈ hamlingORDomain V,
      hamlingORResidual₁ R V p ab.1 ab.2 < 0 ∧ hamlingORResidual₂ R V p z ab.1 ab.2 < 0 := by
  let c := 1 / (z * p); have hc : 0 < c := by positivity
  have hT := target₁_pos hp₀ hp₁ hc
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw_eq⟩ := exists_phi₁_eq hn hR hV hc
    (show 0 < 2 * target₁ p c by linarith)
  refine ⟨((1 + c) / w, (1 + c) / (c * w)), (cw_mem_domain hn hc hw₀ hw₁).1, ?_, ?_⟩
  · dsimp only; rw [residual₁_cw hn hR hc hw₀ hw₁, hw_eq]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hc hw₀)
  · dsimp only; rw [residual₂_cw hn hc hw₀ hw₁, show (1 / (z * p) - c) * (1 + c) / c = 0 by
      dsimp only [c]; ring, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (phi₂_pos hn hR hc hw₀ hw₁)) hw₀

private noncomputable def wSol {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hV : ∀ i, 0 < V i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (c : ℝ) : ℝ :=
  if hc : 0 < c then (exists_phi₁_eq hn hR hV hc (target₁_pos hp₀ hp₁ hc)).choose else 0

private lemma wSol_spec {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hV : ∀ i, 0 < V i) {p c : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hc : 0 < c) :
    (0 < wSol hn hR hV hp₀ hp₁ c ∧ wSol hn hR hV hp₀ hp₁ c < minVar hn V) ∧
      phi₁ R V c (wSol hn hR hV hp₀ hp₁ c) = target₁ p c := by
  simp only [wSol, hc, ↓reduceDIte]
  exact (exists_phi₁_eq hn hR hV hc (target₁_pos hp₀ hp₁ hc)).choose_spec

private lemma continuousAt_wSol {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hV : ∀ i, 0 < V i) {p c₀ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hc₀ : 0 < c₀) :
    ContinuousAt (wSol hn hR hV hp₀ hp₁) c₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let w₀ := wSol hn hR hV hp₀ hp₁ c₀
  obtain ⟨⟨hw₀_pos, hw₀_lt⟩, hw₀_eq⟩ := wSol_spec hn hR hV hp₀ hp₁ hc₀
  let η := min (ε / 2) (min (w₀ / 2) ((minVar hn V - w₀) / 2))
  have hη_pos : 0 < η := by have := sub_pos.mpr hw₀_lt; positivity
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hη_le_v : η ≤ (minVar hn V - w₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let w_lo := w₀ - η; let w_up := w₀ + η
  have hw_lo_lt : w_lo < w₀ := by dsimp only [w_lo]; linarith
  have hw_up_gt : w₀ < w_up := by dsimp only [w_up]; linarith
  have hw_up_lt : w_up < minVar hn V := by dsimp only [w_up]; linarith
  have hg_lo : 0 < target₁ p c₀ - phi₁ R V c₀ w_lo := by
    linarith [phi₁_strict_lt hn hR hV hc₀ hw_lo_lt hw₀_lt]
  have hg_up : 0 < phi₁ R V c₀ w_up - target₁ p c₀ := by
    linarith [phi₁_strict_lt hn hR hV hc₀ hw_up_gt hw_up_lt]
  have hcont_lo : Continuous fun c ↦ target₁ p c - phi₁ R V c w_lo := by
    simp only [target₁, phi₁]; fun_prop
  have hcont_up : Continuous fun c ↦ phi₁ R V c w_up - target₁ p c := by
    simp only [target₁, phi₁]; fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_lo.continuousAt _ (half_pos hg_lo)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_up.continuousAt _ (half_pos hg_up)
  refine ⟨min (c₀ / 2) (min δ₁ δ₂), by positivity, fun {c} hc_dist ↦ ?_⟩
  have hc_pos : 0 < c := by
    have h0 := lt_of_lt_of_le hc_dist (min_le_left _ _); rw [Real.dist_eq, abs_lt] at h0; linarith
  obtain ⟨⟨_, hwc_lt⟩, hwc_eq⟩ := wSol_spec hn hR hV hp₀ hp₁ hc_pos
  have hlo_c : phi₁ R V c w_lo < phi₁ R V c (wSol hn hR hV hp₀ hp₁ c) := by
    have hd := hδ₁ (lt_of_lt_of_le hc_dist ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hup_c : phi₁ R V c (wSol hn hR hV hp₀ hp₁ c) < phi₁ R V c w_up := by
    have hd := hδ₂ (lt_of_lt_of_le hc_dist ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hwc_gt_lo : w_lo < wSol hn hR hV hp₀ hp₁ c := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hlo_c; exact lt_irrefl _ hlo_c
    · linarith [phi₁_strict_lt hn hR hV hc_pos hlt (lt_trans hw_lo_lt hw₀_lt)]
  have hwc_lt_up : wSol hn hR hV hp₀ hp₁ c < w_up := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hup_c; exact lt_irrefl _ hup_c
    · linarith [phi₁_strict_lt hn hR hV hc_pos hlt hwc_lt]
  rw [Real.dist_eq, abs_lt]; dsimp only [w_lo, w_up] at hwc_gt_lo hwc_lt_up
  exact ⟨by linarith, by linarith⟩

/-- General positive solvability of the Hamling OR nonlinear system: for any $n > 0$, positive
variances $V_i > 0$, positive odds ratios $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there exist
$a_0 > 0$ and $b_0 > 0$ with $V_i - 1/a_0 - 1/b_0 > 0$ for all $i$ solving
`IsHamlingORSolution`, and all reconstructed exposure counts are strictly positive. -/
theorem exists_pos_isHamlingORSolution {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ (∀ i, 0 < V i - 1 / a₀ - 1 / b₀) ∧
      IsHamlingORSolution R V p z a₀ b₀ ∧
      ∀ i, 0 < hamlingORCases R V a₀ b₀ i ∧ 0 < hamlingORControls R V a₀ b₀ i := by
  let wFn := wSol hn hR hV hp₀ hp₁
  let psi : ℝ → ℝ := fun c ↦ (1 / (z * p) - c) * (1 + c) / c - phi₂ R V c (wFn c)
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp₁; have hrmax_pos := hamlingSum_pos hn hR
  let M := 1 + hamlingSum R * ((1 - p) / p)
  have hM_gt_one : 1 < M := by
    dsimp only [M]; linarith [show 0 < hamlingSum R * ((1 - p) / p) by positivity]
  let c_low := 1 / ((2 : ℝ) * z * p * M); let c_high := 1 / (z * p)
  have hclow_pos : 0 < c_low := by positivity
  have hchigh_pos : 0 < c_high := by positivity
  have hclow_lt_high : c_low < c_high :=
    one_div_lt_one_div_of_lt (mul_pos hz hp₀) (by nlinarith [mul_pos hz hp₀])
  have hcont_psi : ContinuousOn psi (Set.Icc c_low c_high) := fun c hc ↦ by
    have hc_pos : 0 < c := lt_of_lt_of_le hclow_pos hc.1
    have hcw : ContinuousAt wFn c := continuousAt_wSol hn hR hV hp₀ hp₁ hc_pos
    have hterm1 : ContinuousAt (fun x ↦ (1 / (z * p) - x) * (1 + x) / x) c :=
      ContinuousAt.div (by fun_prop) continuousAt_id hc_pos.ne'
    have hterm2 := continuousAt_sum Finset.univ
      (f := fun i x ↦ wFn x * (1 + x * R i) / (V i - wFn x)) fun i _ ↦ by
      have hw_lt := (wSol_spec hn hR hV hp₀ hp₁ hc_pos).1.2
      refine ContinuousAt.div ?_ (continuousAt_const.sub hcw) (by linarith [minVar_le hn V i])
      exact hcw.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    exact (hterm1.sub hterm2).continuousWithinAt
  have hpsi_high : psi c_high < 0 := by
    obtain ⟨⟨hw_pos, hw_lt⟩, _⟩ := wSol_spec hn hR hV hp₀ hp₁ hchigh_pos
    dsimp only [psi, c_high]; rw [sub_self, zero_mul, zero_div, zero_sub, neg_lt_zero]
    exact phi₂_pos hn hR hchigh_pos hw_pos hw_lt
  have hpsi_low : 0 < psi c_low := by
    obtain ⟨⟨hw_pos, hw_lt⟩, hw_eq⟩ := wSol_spec hn hR hV hp₀ hp₁ hclow_pos
    have hw_eq1 : phi₁ R V c_low (wFn c_low) = (1 : ℝ) * target₁ p c_low := by
      rw [one_mul]; exact hw_eq
    exact (lead_gt_phi₂ hn hR hp₀ hp₁ hz (by norm_num) (by norm_num) hw_pos hw_lt hw_eq1).2
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hclow_lt_high.le hcont_psi
    ⟨hpsi_high.le, hpsi_low.le⟩
  have hc_pos : 0 < c := lt_of_lt_of_le hclow_pos hc_mem.1
  obtain ⟨⟨hw_pos, hw_lt⟩, hw_eq⟩ := wSol_spec hn hR hV hp₀ hp₁ hc_pos
  let w := wFn c
  obtain ⟨⟨ha_pos, hb_pos, hd_pos⟩, _⟩ := cw_mem_domain hn (V := V) hc_pos hw_pos hw_lt
  have hsol : IsHamlingORSolution R V p z ((1 + c) / w) ((1 + c) / (c * w)) := by
    rw [isHamlingORSolution_iff_residuals_eq_zero]
    refine ⟨fun i ↦ (hd_pos i).ne', ?_, ?_⟩
    · rw [residual₁_cw hn hR hc_pos hw_pos hw_lt]
      have hw_eq' : phi₁ R V c w = target₁ p c := hw_eq
      rw [hw_eq', sub_self, zero_div]
    · rw [residual₂_cw hn hc_pos hw_pos hw_lt]
      have h0 : (1 / (z * p) - c) * (1 + c) / c - phi₂ R V c w = 0 := hc_zero
      rw [h0, zero_div]
  exact ⟨(1 + c) / w, (1 + c) / (c * w), ha_pos, hb_pos, hd_pos, hsol, fun i ↦
    ⟨hamlingORCases_pos ha_pos hb_pos (hR i) (hd_pos i),
     hamlingORControls_pos ha_pos hb_pos (hR i) (hd_pos i)⟩⟩

/-- For any feasible inputs $n > 0$, $V_i > 0$, $R_i > 0$, $p \in (0, 1)$, and $z > 0$, there
exist strictly positive pseudo-counts $(a_0, b_0, A, B)$ matching all reported odds ratios
$R_i$, log-OR variances $V_i$, control proportion $p$, and control-to-case ratio $z$, bringing
`hamlingRelSqError` identically to zero. -/
theorem exists_pos_hamlingOR_pseudoCounts {n : ℕ} (hn : 0 < n) {R V : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hV : ∀ i, 0 < V i) {p z : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hz : 0 < z) :
    ∃ (a₀ b₀ : ℝ) (A B : Fin n → ℝ),
      0 < a₀ ∧ 0 < b₀ ∧ (∀ i, 0 < A i) ∧ (∀ i, 0 < B i) ∧
        (∀ i, hamlingExposureRatio a₀ b₀ A B i = R i) ∧
        (∀ i, hamlingORVar a₀ b₀ A B i = V i) ∧ hamlingControlProp b₀ B = p ∧
        hamlingControlCaseRatio a₀ b₀ A B = z ∧
        hamlingRelSqError p z (hamlingControlProp b₀ B)
          (hamlingControlCaseRatio a₀ b₀ A B) = 0 := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hd, hsol, hAB_pos⟩ :=
    exists_pos_isHamlingORSolution hn hR hV hp₀ hp₁ hz
  let A := hamlingORCases R V a₀ b₀; let B := hamlingORControls R V a₀ b₀
  have hA := fun i ↦ (hAB_pos i).1; have hB := fun i ↦ (hAB_pos i).2
  obtain ⟨hR_eq, hV_eq, hp_eq, hz_eq⟩ :=
    (hamlingORSystem_iff ha₀ hb₀ hA hB hR hp₀ hz).mpr ⟨hd, rfl, rfl, hsol⟩
  have herr := (hamlingRelSqError_eq_zero_of_isHamlingORSolution ha₀ hb₀ hR hd hp₀ hz hsol).2.2
  exact ⟨a₀, b₀, A, B, ha₀, hb₀, hA, hB, hR_eq, hV_eq, hp_eq, hz_eq, herr⟩

end GeneralSolvability

end Papers.arxiv_2404_11678
