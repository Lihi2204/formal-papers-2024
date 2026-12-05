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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2404_11678.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamling Relative-Risk System, Equal-Variance Characterization, and Non-Existence Theory

Formalization of the Hamling log relative-risk (RR) nonlinear pseudo-count equations, the
equal-variance quadratic ratio reduction and sharp solvability criteria, the benchmark RR
non-existence examples, and statement-discrepancy counterexamples and cohort witnesses for
`arXiv:2404.11678v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11678.hamlingRR_system_iff`,
  `Papers.arxiv_2404_11678.hamlingRR_reconstruct_of_feasible`,
  `Papers.arxiv_2404_11678.hamlingRRCases_lt_hamlingRRTotals_iff_inv_sum`,
  `Papers.arxiv_2404_11678.hamlingRRCases_lt_hamlingRRTotals_of_cases_pos`,
  `Papers.arxiv_2404_11678.one_lt_hamlingControlCaseRatio`,
  `Papers.arxiv_2404_11678.rrPairwiseCorr_at_feasibleHamlingRR`.
* `Papers.arxiv_2404_11678.IsValidHamlingRRRatio`,
  `Papers.arxiv_2404_11678.IsFeasibleHamlingRRRatio`,
  `Papers.arxiv_2404_11678.hamlingRRDiscriminant_ge_and_pos`,
  `Papers.arxiv_2404_11678.isHamlingRRSolution_const_iff`,
  `Papers.arxiv_2404_11678.exists_pos_isHamlingRRSolution_const_iff`,
  `Papers.arxiv_2404_11678.existsUnique_pos_isHamlingRRSolution_const_iff`,
  `Papers.arxiv_2404_11678.isFeasibleHamlingRRSolution_const_iff`,
  `Papers.arxiv_2404_11678.exists_isFeasibleHamlingRRSolution_const_iff`,
  `Papers.arxiv_2404_11678.existsUnique_isFeasibleHamlingRRSolution_const_iff`.
* `Papers.arxiv_2404_11678.hamlingRR_main_text_nonexistence`,
  `Papers.arxiv_2404_11678.hamlingRR_appendix_nonexistence`,
  `Papers.arxiv_2404_11678.hamlingRR_errata_sufficiency_counterexample`,
  `Papers.arxiv_2404_11678.hamlingRR_errata_necessity_counterexample`,
  `Papers.arxiv_2404_11678.hamlingRR_errata_branch_sign_counterexample`,
  `Papers.arxiv_2404_11678.hamlingRR_errata_uniqueness_counterexample`,
  `Papers.arxiv_2404_11678.hamlingRR_joint_cohort_nonvacuity`.

## Source correspondence

* `\label{sec:hamlingRR}`, `\label{eq:corrRR}`:
  `hamlingRR_system_iff`, `hamlingRR_reconstruct_of_feasible`,
  `hamlingRRCases_lt_hamlingRRTotals_iff_inv_sum`, `one_lt_hamlingControlCaseRatio`,
  `hamlingRRCases_lt_hamlingRRTotals_of_cases_pos`, `rrPairwiseCorr_at_feasibleHamlingRR`.
* `\label{thm:equivariantRR}`, `\label{pf:equivariantRR}`: `IsValidHamlingRRRatio`,
  `IsFeasibleHamlingRRRatio`, `hamlingRRDiscriminant_ge_and_pos`, `isHamlingRRSolution_const_iff`,
  `exists_pos_isHamlingRRSolution_const_iff`, `existsUnique_pos_isHamlingRRSolution_const_iff`,
  `isFeasibleHamlingRRSolution_const_iff`, `exists_isFeasibleHamlingRRSolution_const_iff`,
  `existsUnique_isFeasibleHamlingRRSolution_const_iff`.
* `\label{sec:ORfail}`, `\label{table:RRfail}`: `hamlingRR_main_text_nonexistence`,
  `hamlingRR_appendix_nonexistence`.

## Formalization Notes

In `\label{thm:equivariantRR}` and `\label{pf:equivariantRR}` (`arXiv:2404.11678v1`), isolating
$(1 - p) z$ from $r_1^2 z^2 p^2 + 4 r_1 r_2 z (p - 1)$ omits a factor of $r_1$ (repaired in
`hamlingRRDiscriminant_ge_and_pos`; see `hamlingRR_errata_sufficiency_counterexample`), the
coefficient sign conditions on $D$ are sufficient rather than necessary
(`hamlingRR_errata_necessity_counterexample`), the $+\sqrt{D}$ root can yield $b_0 < 0$ while
$-\sqrt{D}$ yields the unique positive solution (`hamlingRR_errata_branch_sign_counterexample`),
and both roots $c_\pm$ can simultaneously yield distinct feasible solutions
(`hamlingRR_errata_uniqueness_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_11678

section GeneralHamlingRR

variable {n : ℕ}

private lemma two_le_inv_add {x : ℝ} (hx : 0 < x) : 2 ≤ 1 / x + x := by
  have heq : 1 / x + x - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
  linarith [div_nonneg (sq_nonneg (x - 1)) hx.le]

private lemma two_lt_inv_add_iff {x : ℝ} (hx : 0 < x) : 2 < 1 / x + x ↔ x ≠ 1 := by
  have heq : 1 / x + x - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
  exact ⟨fun hlt h1 ↦ by subst h1; norm_num at hlt,
    fun hne ↦ by linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hx]⟩

/-- When $V_i - 1/a_0 + 1/b_0 > 0$, $A_i(a_0, b_0) < B_i(a_0, b_0)$ is equivalent to
$\frac{b_0}{a_0 R_i} + \frac{a_0 R_i}{b_0} > 2$. -/
theorem hamlingRRCases_lt_hamlingRRTotals_iff_inv_sum {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (hd : 0 < V i - 1 / a₀ + 1 / b₀) : hamlingRRCases R V a₀ b₀ i < hamlingRRTotals R V a₀ b₀ i ↔
      2 < b₀ / (a₀ * R i) + a₀ * R i / b₀ := by
  rw [hamlingRRCases_apply, hamlingRRTotals_apply, div_lt_div_iff_of_pos_right hd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under $a_0, b_0, R_i > 0$ and $V_i - 1/a_0 + 1/b_0 > 0$, reconstructed RR cases never exceed
totals, with strict inequality $A_i(a_0, b_0) < B_i(a_0, b_0)$ iff $a_0 R_i / b_0 \neq 1$. -/
theorem hamlingRRCases_le_and_lt_iff_ne {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) (hd : 0 < V i - 1 / a₀ + 1 / b₀) :
    hamlingRRCases R V a₀ b₀ i ≤ hamlingRRTotals R V a₀ b₀ i ∧
      (hamlingRRCases R V a₀ b₀ i < hamlingRRTotals R V a₀ b₀ i ↔ a₀ * R i / b₀ ≠ 1) := by
  set x := a₀ * R i / b₀; have hx : 0 < x := div_pos (mul_pos ha₀ hR) hb₀
  have hrec : b₀ / (a₀ * R i) = 1 / x := by simp only [x]; field_simp [ha₀.ne', hb₀.ne', hR.ne']
  exact ⟨by rw [hamlingRRCases_apply, hamlingRRTotals_apply, div_le_div_iff_of_pos_right hd]
            linarith [two_le_inv_add hx, hrec],
    by rw [hamlingRRCases_lt_hamlingRRTotals_iff_inv_sum hd, hrec]; exact two_lt_inv_add_iff hx⟩

/-- Whenever $a_0, b_0, R_i > 0$, $V_i - 1/a_0 + 1/b_0 > 0$, and $0 < A_i(a_0, b_0)$, the upper
bound $A_i(a_0, b_0) < B_i(a_0, b_0)$ holds automatically. -/
theorem hamlingRRCases_lt_hamlingRRTotals_of_cases_pos {R V : Fin n → ℝ} {a₀ b₀ : ℝ} {i : Fin n}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR : 0 < R i) (hd : 0 < V i - 1 / a₀ + 1 / b₀)
    (hA : 0 < hamlingRRCases R V a₀ b₀ i) :
    hamlingRRCases R V a₀ b₀ i < hamlingRRTotals R V a₀ b₀ i := by
  rw [(hamlingRRCases_le_and_lt_iff_ne ha₀ hb₀ hR hd).2]
  rw [hamlingRRCases_apply, div_pos_iff_of_pos_right hd] at hA; linarith

/-- For any relative-risk cohort table with $0 < a_0 < b_0$ and $0 \le A_i \le B_i$, the
total-subjects-to-cases ratio satisfies $z > 1$. -/
theorem one_lt_hamlingControlCaseRatio {a₀ b₀ : ℝ} {A B : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hA : ∀ i, 0 ≤ A i) (hAB : ∀ i, A i ≤ B i) :
    1 < hamlingControlCaseRatio a₀ b₀ A B := by
  rw [hamlingControlCaseRatio_apply]
  have hsumA : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ ↦ hA i
  have hsumAB : ∑ i, A i ≤ ∑ i, B i := Finset.sum_le_sum fun i _ ↦ hAB i
  rw [one_lt_div (by linarith)]; linarith

/-- Every feasible solution $(a_0, b_0)$ of `IsFeasibleHamlingRRSolution` reconstructs exposure
cases $A(a_0, b_0)$ and totals $B(a_0, b_0)$ reproducing $(R, V, p, z)$. -/
theorem hamlingRR_reconstruct_of_feasible {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (hfeas : IsFeasibleHamlingRRSolution R V p z a₀ b₀) :
    (∀ i, hamlingExposureRatio a₀ b₀ (hamlingRRCases R V a₀ b₀)
        (hamlingRRTotals R V a₀ b₀) i = R i) ∧
      (∀ i, hamlingRRVar a₀ b₀ (hamlingRRCases R V a₀ b₀) (hamlingRRTotals R V a₀ b₀) i = V i) ∧
      hamlingControlProp b₀ (hamlingRRTotals R V a₀ b₀) = p ∧
      hamlingControlCaseRatio a₀ b₀ (hamlingRRCases R V a₀ b₀)
        (hamlingRRTotals R V a₀ b₀) = z := by
  rw [isFeasibleHamlingRRSolution_iff] at hfeas; rcases hfeas with ⟨ha₀, hab₀, hd, hAB, hsol⟩
  rw [isHamlingRRSolution_iff] at hsol; rcases hsol with ⟨_, hp_eq, hz_eq⟩
  have hb₀ : 0 < b₀ := ha₀.trans hab₀
  set A := hamlingRRCases R V a₀ b₀; set B := hamlingRRTotals R V a₀ b₀
  have hAi : ∀ i, 0 < A i := fun i ↦ (hAB i).1
  have hBi : ∀ i, 0 < B i := fun i ↦ (hAB i).1.trans (hAB i).2
  have hRi_ne : ∀ i, R i ≠ 0 := fun i hR0 ↦ by
    have hB0 : 0 < hamlingRRTotals R V a₀ b₀ i := hBi i
    rw [hamlingRRTotals_apply, hR0, mul_zero, div_zero, zero_sub,
      div_pos_iff_of_pos_right (hd i)] at hB0; linarith
  have hBA : ∀ i, B i * (a₀ * R i) = A i * b₀ := fun i ↦ by
    change hamlingRRTotals R V a₀ b₀ i * (a₀ * R i) = hamlingRRCases R V a₀ b₀ i * b₀
    rw [hamlingRRCases_apply, hamlingRRTotals_apply]
    field_simp [(hd i).ne', ha₀.ne', hb₀.ne', hRi_ne i]
  have hRatio : ∀ i, hamlingExposureRatio a₀ b₀ A B i = R i := fun i ↦ by
    rw [hamlingExposureRatio_apply, div_eq_iff (mul_ne_zero ha₀.ne' (hBi i).ne')]
    linarith [hBA i]
  have hVar : ∀ i, hamlingRRVar a₀ b₀ A B i = V i := fun i ↦ by
    set x := a₀ * R i / b₀; set di := V i - 1 / a₀ + 1 / b₀
    have hA_eq : A i = (1 - x) / di := hamlingRRCases_apply R V a₀ b₀ i
    have h1x : 1 - x ≠ 0 := ((div_pos_iff_of_pos_right (hd i)).mp (hA_eq ▸ hAi i)).ne'
    have h1B : 1 / B i = x * (1 / A i) := by
      simp only [x]; field_simp [(hAi i).ne', (hBi i).ne', hb₀.ne']; linarith [hBA i]
    have hdiff : 1 / A i - 1 / B i = di := by
      rw [h1B, hA_eq, one_div_div]
      calc di / (1 - x) - x * (di / (1 - x)) = di * (1 - x) / (1 - x) := by ring
        _ = di := mul_div_cancel_right₀ di h1x
    rw [hamlingRRVar_apply]; linarith [hdiff]
  have hsumA : 0 < a₀ + ∑ i, A i := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hAi i).le]
  have hsumB : 0 < b₀ + ∑ i, B i := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hBi i).le]
  have hzp_ne : z * p ≠ 0 := fun h0 ↦ by
    have hz' : 1 / (z * p) * b₀ - a₀ = ∑ i, A i := hz_eq
    rw [h0, div_zero, zero_mul, zero_sub] at hz'; linarith
  have hp_ne : p ≠ 0 := right_ne_zero_of_mul hzp_ne
  have hp_prop : hamlingControlProp b₀ B = p := by
    rw [hamlingControlProp_apply, div_eq_iff hsumB.ne']
    have hp' : (1 - p) / p * b₀ = ∑ i, B i := hp_eq
    rw [div_mul_eq_mul_div, div_eq_iff hp_ne] at hp'; linarith
  refine ⟨hRatio, hVar, hp_prop, ?_⟩
  rw [hamlingControlCaseRatio_apply, div_eq_iff hsumA.ne']
  have h1 : 1 / (z * p) * b₀ = a₀ + ∑ i, A i := by linarith [hz_eq]
  rw [one_div_mul_eq_div, div_eq_iff hzp_ne] at h1
  have h2 := hp_prop; rw [hamlingControlProp_apply, div_eq_iff hsumB.ne'] at h2
  exact (mul_right_inj' hp_ne).mp (by linarith)

/-- On any strictly valid relative-risk cohort table ($0 < a_0 < b_0$ and $0 < A_i < B_i$),
matching $(R, V, p, z)$ is equivalent to $A = A(a_0, b_0)$, $B = B(a_0, b_0)$, and
`IsFeasibleHamlingRRSolution R V p z a₀ b₀`. -/
theorem hamlingRR_system_iff {R V A B : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i) :
    ((∀ i, hamlingExposureRatio a₀ b₀ A B i = R i) ∧
      (∀ i, hamlingRRVar a₀ b₀ A B i = V i) ∧
      hamlingControlProp b₀ B = p ∧ hamlingControlCaseRatio a₀ b₀ A B = z) ↔
    (A = hamlingRRCases R V a₀ b₀ ∧ B = hamlingRRTotals R V a₀ b₀ ∧
      IsFeasibleHamlingRRSolution R V p z a₀ b₀) := by
  refine ⟨?_, fun ⟨hA_eq, hB_eq, hfeas⟩ ↦ by
    rw [hA_eq, hB_eq]; exact hamlingRR_reconstruct_of_feasible hfeas⟩
  rintro ⟨hR_eq, hV_eq, hp_eq, hz_eq⟩
  have hb₀ : 0 < b₀ := ha₀.trans hab₀; have hB : ∀ i, 0 < B i := fun i ↦ (hA i).trans (hAB i)
  have hd_eq : ∀ i, V i - 1 / a₀ + 1 / b₀ = (B i - A i) / (A i * B i) := fun i ↦ by
    have hVi := hV_eq i; rw [hamlingRRVar_apply] at hVi
    have h1 : V i - 1 / a₀ + 1 / b₀ = 1 / A i - 1 / B i := by linarith
    rw [h1]; field_simp [(hA i).ne', (hB i).ne']
  have hd : ∀ i, 0 < V i - 1 / a₀ + 1 / b₀ := fun i ↦ by
    rw [hd_eq i]; exact div_pos (sub_pos.mpr (hAB i)) (mul_pos (hA i) (hB i))
  have hA_rec : A = hamlingRRCases R V a₀ b₀ := by
    ext i; rw [hamlingRRCases_apply, hd_eq i, ← hR_eq i, hamlingExposureRatio_apply]
    have hnum : 1 - a₀ * (A i * b₀ / (a₀ * B i)) / b₀ = (B i - A i) / B i := by
      field_simp [ha₀.ne', hb₀.ne', (hB i).ne']
    rw [hnum]; field_simp [(hA i).ne', (hB i).ne', (sub_pos.mpr (hAB i)).ne']
  have hB_rec : B = hamlingRRTotals R V a₀ b₀ := by
    ext i; rw [hamlingRRTotals_apply, hd_eq i, ← hR_eq i, hamlingExposureRatio_apply]
    have hnum : b₀ / (a₀ * (A i * b₀ / (a₀ * B i))) - 1 = (B i - A i) / A i := by
      field_simp [ha₀.ne', hb₀.ne', (hA i).ne', (hB i).ne']
    rw [hnum]; field_simp [(hA i).ne', (hB i).ne', (sub_pos.mpr (hAB i)).ne']
  refine ⟨hA_rec, hB_rec, ?_⟩; rw [isFeasibleHamlingRRSolution_iff]
  refine ⟨ha₀, hab₀, hd, fun i ↦ by rw [← hA_rec, ← hB_rec]; exact ⟨hA i, hAB i⟩, ?_⟩
  rw [isHamlingRRSolution_iff, ← hA_rec, ← hB_rec]
  have hsumB : 0 < b₀ + ∑ i, B i := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hB i).le]
  have hsumA : 0 < a₀ + ∑ i, A i := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hA i).le]
  rw [hamlingControlProp_apply] at hp_eq; rw [hamlingControlCaseRatio_apply] at hz_eq
  exact ⟨fun i ↦ (hd i).ne', by rw [← hp_eq]; field_simp [hb₀.ne', hsumB.ne']; ring,
    by rw [← hp_eq, ← hz_eq]; field_simp [hb₀.ne', hsumB.ne', hsumA.ne']; ring⟩

/-- Any feasible Hamling relative-risk solution necessarily satisfies $z > 1$. -/
theorem one_lt_z_of_isFeasibleHamlingRRSolution {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (hfeas : IsFeasibleHamlingRRSolution R V p z a₀ b₀) : 1 < z := by
  have hrec := hamlingRR_reconstruct_of_feasible hfeas
  rw [isFeasibleHamlingRRSolution_iff] at hfeas; rcases hfeas with ⟨ha₀, hab₀, _, hAB, _⟩
  rw [← hrec.2.2.2]
  exact one_lt_hamlingControlCaseRatio ha₀ hab₀ (fun i ↦ (hAB i).1.le) (fun i ↦ (hAB i).2.le)

/-- At any feasible Hamling RR solution, the off-diagonal pairwise correlation and covariance
reduce to $(1/a_0 - 1/b_0) / (\sqrt{V_i}\sqrt{V_j})$ and $1/a_0 - 1/b_0$. -/
theorem rrPairwiseCorr_at_feasibleHamlingRR {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ}
    (hfeas : IsFeasibleHamlingRRSolution R V p z a₀ b₀) (i j : Fin n) :
    let A := hamlingRRCases R V a₀ b₀; let B := hamlingRRTotals R V a₀ b₀
    rrPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) =
      (1 / a₀ - 1 / b₀) / (Real.sqrt (V i) * Real.sqrt (V j)) ∧
      (i ≠ j → correctedCovMatrix (rrCorrMatrix a₀ b₀ A B) V i j = 1 / a₀ - 1 / b₀) := by
  have hrec := hamlingRR_reconstruct_of_feasible hfeas
  have hVi := hrec.2.1 i; have hVj := hrec.2.1 j; rw [hamlingRRVar_apply] at hVi hVj
  have hcorr : rrPairwiseCorr a₀ b₀ (hamlingRRCases R V a₀ b₀ i) (hamlingRRTotals R V a₀ b₀ i)
      (hamlingRRCases R V a₀ b₀ j) (hamlingRRTotals R V a₀ b₀ j) =
      (1 / a₀ - 1 / b₀) / (Real.sqrt (V i) * Real.sqrt (V j)) := by
    rw [rrPairwiseCorr_def, hVi, hVj]
  refine ⟨hcorr, fun hij ↦ ?_⟩
  rw [isFeasibleHamlingRRSolution_iff] at hfeas; rcases hfeas with ⟨ha₀, hab₀, hd, _, _⟩
  have hc₀ : 0 < 1 / a₀ - 1 / b₀ := sub_pos.mpr (one_div_lt_one_div_of_lt ha₀ hab₀)
  have hVi_pos : 0 < V i := by linarith [hd i]
  have hVj_pos : 0 < V j := by linarith [hd j]
  rw [correctedCovMatrix_apply, rrCorrMatrix_offDiag _ _ _ _ hij, hcorr, Real.sqrt_mul hVi_pos.le]
  exact div_mul_cancel₀ _
    (mul_ne_zero (Real.sqrt_pos.mpr hVi_pos).ne' (Real.sqrt_pos.mpr hVj_pos).ne')

end GeneralHamlingRR

section EquivariantHamlingRR

variable {n : ℕ}

/-- Ratio validity condition for a positive equal-variance solution $c = a_0 / b_0$ of
`IsHamlingRRSolution`: $c > 0$, $c < (p r_1 + 1 - p) / (n p + 1 - p)$, and $c \neq r_1 / n$. -/
def IsValidHamlingRRRatio (n : ℕ) (R : Fin n → ℝ) (p c : ℝ) : Prop :=
  0 < c ∧ c < (p * hamlingInvSum R + 1 - p) / ((n : ℝ) * p + 1 - p) ∧
    c ≠ hamlingInvSum R / (n : ℝ)

theorem isValidHamlingRRRatio_def (n : ℕ) (R : Fin n → ℝ) (p c : ℝ) :
    IsValidHamlingRRRatio n R p c = (0 < c ∧
      c < (p * hamlingInvSum R + 1 - p) / ((n : ℝ) * p + 1 - p) ∧
      c ≠ hamlingInvSum R / (n : ℝ)) := by rfl

@[simp] theorem isValidHamlingRRRatio_iff {n : ℕ} {R : Fin n → ℝ} {p c : ℝ} :
    IsValidHamlingRRRatio n R p c ↔ 0 < c ∧
      c < (p * hamlingInvSum R + 1 - p) / ((n : ℝ) * p + 1 - p) ∧
      c ≠ hamlingInvSum R / (n : ℝ) := by rfl

/-- Full-cohort ratio feasibility condition for an equal-variance solution $c = a_0 / b_0$ of
`IsFeasibleHamlingRRSolution`: $0 < c < 1$ and $c R_i < 1$ for every exposure group $i$. -/
def IsFeasibleHamlingRRRatio (R : Fin n → ℝ) (c : ℝ) : Prop := 0 < c ∧ c < 1 ∧ ∀ i, c * R i < 1

theorem isFeasibleHamlingRRRatio_def (R : Fin n → ℝ) (c : ℝ) :
    IsFeasibleHamlingRRRatio R c = (0 < c ∧ c < 1 ∧ ∀ i, c * R i < 1) := by rfl

@[simp] theorem isFeasibleHamlingRRRatio_iff {R : Fin n → ℝ} {c : ℝ} :
    IsFeasibleHamlingRRRatio R c ↔ 0 < c ∧ c < 1 ∧ ∀ i, c * R i < 1 := by rfl

/-- Repaired sufficient condition for strict positivity of `hamlingRRDiscriminant`: when
$(1 - p) z \ge 1$ and $((1 - p) / p)^2 (4 r_2) \le r_1 (1 - p) z$ (restoring $r_1$), the
discriminant satisfies $n^2 ((1 - p) z + 1)^2 \le D$ and $D > 0$. -/
theorem hamlingRRDiscriminant_ge_and_pos {R : Fin n → ℝ} {p z : ℝ}
    (hn : 0 < n) (hp₀ : 0 < p) (hp₁ : p < 1) (hR : ∀ i, 0 < R i) (hz₁ : 1 ≤ (1 - p) * z)
    (hz₂ : ((1 - p) / p) ^ 2 * (4 * hamlingSum R) ≤ hamlingInvSum R * (1 - p) * z) :
    (n : ℝ) ^ 2 * ((1 - p) * z + 1) ^ 2 ≤ hamlingRRDiscriminant n R p z ∧
      0 < hamlingRRDiscriminant n R p z := by
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hz : 0 < z := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos h1p.le hle]
  have hr₁ : 0 < hamlingInvSum R := by
    rw [hamlingInvSum_apply]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hR i)) Finset.univ_nonempty
  have hlin : 0 ≤ 2 * (n : ℝ) * z * p * hamlingInvSum R * ((1 - p) * z - 1) := by
    have : 0 ≤ (1 - p) * z - 1 := by linarith
    positivity
  have hconst : 0 ≤ hamlingInvSum R ^ 2 * z ^ 2 * p ^ 2 -
      4 * hamlingInvSum R * hamlingSum R * z * (1 - p) := by
    have hmul : 4 * hamlingSum R * (1 - p) ^ 2 ≤ hamlingInvSum R * (1 - p) * z * p ^ 2 := by
      have hz₂' := mul_le_mul_of_nonneg_right hz₂ (sq_pos_of_pos hp₀).le
      have hlhs : ((1 - p) / p) ^ 2 * (4 * hamlingSum R) * p ^ 2 =
          4 * hamlingSum R * (1 - p) ^ 2 := by field_simp [hp₀.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ hamlingInvSum R * z / (1 - p))
    have heq : hamlingInvSum R * z / (1 - p) * (hamlingInvSum R * (1 - p) * z * p ^ 2) -
        hamlingInvSum R * z / (1 - p) * (4 * hamlingSum R * (1 - p) ^ 2) =
        hamlingInvSum R ^ 2 * z ^ 2 * p ^ 2 -
          4 * hamlingInvSum R * hamlingSum R * z * (1 - p) := by field_simp [h1p.ne']
    linarith
  have hD : hamlingRRDiscriminant n R p z = (n : ℝ) ^ 2 * ((1 - p) * z + 1) ^ 2 +
      2 * (n : ℝ) * z * p * hamlingInvSum R * ((1 - p) * z - 1) +
      (hamlingInvSum R ^ 2 * z ^ 2 * p ^ 2 -
        4 * hamlingInvSum R * hamlingSum R * z * (1 - p)) := by rw [hamlingRRDiscriminant_def]; ring
  have hge : (n : ℝ) ^ 2 * ((1 - p) * z + 1) ^ 2 ≤ hamlingRRDiscriminant n R p z := by linarith
  exact ⟨hge, (by positivity : 0 < (n : ℝ) ^ 2 * ((1 - p) * z + 1) ^ 2).trans_le hge⟩

/-- Full-cohort ratio feasibility `IsFeasibleHamlingRRRatio R c` implies `c < r₁ / n` and hence
implies positive-solution ratio validity `IsValidHamlingRRRatio n R p c`. -/
theorem IsFeasibleHamlingRRRatio.isValidHamlingRRRatio {R : Fin n → ℝ} {p c : ℝ}
    (hn : 0 < n) (hp₀ : 0 < p) (hp₁ : p < 1) (hR : ∀ i, 0 < R i)
    (hfeas : IsFeasibleHamlingRRRatio R c) :
    c < hamlingInvSum R / (n : ℝ) ∧ IsValidHamlingRRRatio n R p c := by
  rw [isFeasibleHamlingRRRatio_iff] at hfeas; rcases hfeas with ⟨hc₀, hc₁, hcR⟩
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hsum_lt : (n : ℝ) * c < hamlingInvSum R := by
    rw [hamlingInvSum_apply]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      fun i _ ↦ (lt_div_iff₀ (hR i)).mpr (hcR i)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hcr₁ : c < hamlingInvSum R / (n : ℝ) := (lt_div_iff₀ hm).mpr (by linarith)
  refine ⟨hcr₁, hc₀, ?_, hcr₁.ne⟩; rw [lt_div_iff₀ (by nlinarith : 0 < (n : ℝ) * p + 1 - p)]
  nlinarith [mul_pos hp₀ (sub_pos.mpr hsum_lt), mul_pos h1p (sub_pos.mpr hc₁)]

private lemma refTotalsOfRatio_pos_iff {R : Fin n → ℝ} {v p c : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hc : 0 < c) :
    0 < hamlingRRRefTotalsOfRatio n R v p c ↔
      c < (p * hamlingInvSum R + 1 - p) / ((n : ℝ) * p + 1 - p) := by
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  rw [hamlingRRRefTotalsOfRatio_def, mul_pos_iff_of_pos_left (by positivity : 0 < 1 / (v * c)),
    lt_div_iff₀ (by nlinarith : 0 < (n : ℝ) * p + 1 - p)]
  have heq : (1 - p) * (p / (1 - p) * (hamlingInvSum R - c * (n : ℝ)) + (1 - c)) =
      p * hamlingInvSum R + 1 - p - c * ((n : ℝ) * p + 1 - p) := by field_simp [h1p.ne']; ring
  exact ⟨fun h ↦ by linarith [mul_pos h1p h, heq],
    fun h ↦ pos_of_mul_pos_right (by linarith : 0 < (1 - p) * _) h1p.le⟩

private lemma refTotalsOfRatio_variance_mul {R : Fin n → ℝ} {v p c a₀ b₀ : ℝ}
    (hv : 0 < v) (hp₁ : p < 1) (hc : 0 < c) (hb₀ : 0 < b₀)
    (hb₀_eq : b₀ = hamlingRRRefTotalsOfRatio n R v p c) (ha₀_cb : a₀ = c * b₀) :
    (v - 1 / a₀ + 1 / b₀) * b₀ = p / (1 - p) * ((hamlingInvSum R - c * (n : ℝ)) / c) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1 : (v - 1 / a₀ + 1 / b₀) * b₀ = v * b₀ - (1 - c) / c := by
    rw [ha₀_cb]; field_simp [hc.ne', hb₀.ne']; ring
  rw [h1, hb₀_eq, hamlingRRRefTotalsOfRatio_def]; field_simp [hv.ne', hc.ne', h1p.ne']; ring

private lemma quad_roots_iff {R : Fin n → ℝ} {p z c : ℝ}
    (hn : 0 < n) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    ((hamlingInvSum R - c * (n : ℝ)) * (1 - z * p * c) =
        (1 - p) * z * c * ((n : ℝ) - c * hamlingSum R)) ↔
      (0 ≤ hamlingRRDiscriminant n R p z ∧
        (c = hamlingRRRatioPlus n R p z ∨ c = hamlingRRRatioMinus n R p z)) := by
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hr₂ : 0 < hamlingSum R := by
    rw [hamlingSum_apply]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ ↦ hR i) Finset.univ_nonempty
  set twoAq := 2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)
  set Bnum := (n : ℝ) * (z - p * z + 1) + p * hamlingInvSum R * z
  have h2Aq : 0 < twoAq := by positivity
  have hsq_id : (twoAq * c - Bnum) ^ 2 - hamlingRRDiscriminant n R p z =
      2 * twoAq * ((hamlingInvSum R - c * (n : ℝ)) * (1 - z * p * c) -
        (1 - p) * z * c * ((n : ℝ) - c * hamlingSum R)) := by
    rw [hamlingRRDiscriminant_def]; simp only [twoAq, Bnum]; ring
  constructor
  · intro hquad
    have hsq_eq : (twoAq * c - Bnum) ^ 2 = hamlingRRDiscriminant n R p z := by
      have h0 := sub_eq_zero.mpr hquad; rw [h0, mul_zero] at hsq_id; linarith
    have hD : 0 ≤ hamlingRRDiscriminant n R p z := hsq_eq ▸ sq_nonneg _
    rw [← Real.sq_sqrt hD, sq_eq_sq_iff_eq_or_eq_neg] at hsq_eq
    exact ⟨hD, hsq_eq.imp
      (fun h ↦ by rw [hamlingRRRatioPlus_def, eq_div_iff h2Aq.ne']; linarith)
      (fun h ↦ by rw [hamlingRRRatioMinus_def, eq_div_iff h2Aq.ne']; linarith)⟩
  · rintro ⟨hD, hroot⟩
    have hsq_eq : (twoAq * c - Bnum) ^ 2 = hamlingRRDiscriminant n R p z := by
      rw [← Real.sq_sqrt hD, sq_eq_sq_iff_eq_or_eq_neg]
      rcases hroot with rfl | rfl
      · left; rw [hamlingRRRatioPlus_def]; field_simp [h2Aq.ne']; simp only [twoAq, Bnum]; ring
      · right; rw [hamlingRRRatioMinus_def]; field_simp [h2Aq.ne']; simp only [twoAq, Bnum]; ring
    have hprod0 : 2 * twoAq * ((hamlingInvSum R - c * (n : ℝ)) * (1 - z * p * c) -
        (1 - p) * z * c * ((n : ℝ) - c * hamlingSum R)) = 0 := by linarith [hsq_id, hsq_eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left (by positivity))

private lemma ratioPlus_eq_ratioMinus_iff {R : Fin n → ℝ} {p z : ℝ}
    (hn : 0 < n) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i)
    (hD : 0 ≤ hamlingRRDiscriminant n R p z) :
    hamlingRRRatioPlus n R p z = hamlingRRRatioMinus n R p z ↔
      hamlingRRDiscriminant n R p z = 0 := by
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hr₂ : 0 < hamlingSum R := by
    rw [hamlingSum_apply]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ ↦ hR i) Finset.univ_nonempty
  have hden : 0 < 2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) := by positivity
  rw [hamlingRRRatioPlus_def, hamlingRRRatioMinus_def, div_eq_div_iff hden.ne' hden.ne']
  refine ⟨fun h ↦ ?_, fun h0 ↦ by rw [h0, Real.sqrt_zero]; ring⟩
  have hmul : 2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R) *
      (2 * Real.sqrt (hamlingRRDiscriminant n R p z)) = 0 := by linarith
  exact (Real.sqrt_eq_zero hD).mp (by linarith [(mul_eq_zero.mp hmul).resolve_left hden.ne'])

/-- Sharp characterization of positive solutions $(a_0, b_0) \in (0, \infty)^2$ to the
equal-variance Hamling relative-risk nonlinear system `IsHamlingRRSolution R (fun _ ↦ v) p z`. -/
theorem isHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z a₀ b₀ : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z)
    (hR : ∀ i, 0 < R i) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    IsHamlingRRSolution R (fun _ ↦ v) p z a₀ b₀ ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        ∃ c, (c = hamlingRRRatioPlus n R p z ∨ c = hamlingRRRatioMinus n R p z) ∧
          IsValidHamlingRRRatio n R p c ∧
          b₀ = hamlingRRRefTotalsOfRatio n R v p c ∧
          a₀ = hamlingRRRefCasesOfRatio n R v p c := by
  have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  set d := v - 1 / a₀ + 1 / b₀
  have hsum_tot : (∑ i, hamlingRRTotals R (fun _ ↦ v) a₀ b₀ i) =
      (b₀ / a₀ * hamlingInvSum R - (n : ℝ)) / d := by
    simp only [hamlingRRTotals_apply, hamlingInvSum_apply]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, Finset.mul_sum]
    exact congrArg (· / d) (congrArg (· - (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ by ring))
  have hsum_cas : (∑ i, hamlingRRCases R (fun _ ↦ v) a₀ b₀ i) =
      ((n : ℝ) - a₀ / b₀ * hamlingSum R) / d := by
    simp only [hamlingRRCases_apply, hamlingSum_apply]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, Finset.mul_sum]
    exact congrArg (· / d) (congrArg ((n : ℝ) - ·) (Finset.sum_congr rfl fun i _ ↦ by ring))
  constructor
  · intro hsol
    rw [isHamlingRRSolution_iff] at hsol; rcases hsol with ⟨hd_all, heq₁, heq₂⟩
    have hd_ne : d ≠ 0 := hd_all ⟨0, hn⟩; rw [hsum_tot] at heq₁; rw [hsum_cas] at heq₂
    set c := a₀ / b₀; have hc_pos : 0 < c := div_pos ha₀ hb₀
    have ha₀_eq : a₀ = c * b₀ := (div_mul_cancel₀ a₀ hb₀.ne').symm
    have hbc : b₀ / a₀ = 1 / c := by simp only [c]; field_simp [ha₀.ne', hb₀.ne']
    have heq₁' : (d * b₀) * ((1 - p) / p) = (hamlingInvSum R - c * (n : ℝ)) / c := by
      have h1 := (eq_div_iff hd_ne).mp heq₁; rw [hbc] at h1
      field_simp [hc_pos.ne'] at h1 ⊢; linarith
    have hc_ne_r1 : c ≠ hamlingInvSum R / (n : ℝ) := fun hceq ↦ by
      have hnum0 : hamlingInvSum R - c * (n : ℝ) = 0 := by
        rw [hceq, div_mul_cancel₀ _ hm.ne', sub_self]
      rw [hnum0, zero_div] at heq₁'
      exact mul_ne_zero (mul_ne_zero hd_ne hb₀.ne') (div_pos h1p hp₀).ne' heq₁'
    have hdb₀ : d * b₀ = v * b₀ - (1 - c) / c := by
      simp only [d]; rw [ha₀_eq]; field_simp [hc_pos.ne', hb₀.ne']; ring
    have hb₀_sol : b₀ = hamlingRRRefTotalsOfRatio n R v p c := by
      have h1 : (v * b₀ - (1 - c) / c) * ((1 - p) / p) =
          (hamlingInvSum R - c * (n : ℝ)) / c := hdb₀ ▸ heq₁'
      have hvb : v * b₀ = 1 / c * (p / (1 - p) * (hamlingInvSum R - c * (n : ℝ)) + (1 - c)) := by
        field_simp [hp₀.ne', h1p.ne', hc_pos.ne'] at h1 ⊢; linarith
      rw [hamlingRRRefTotalsOfRatio_def]
      calc b₀ = (v * b₀) / v := (mul_div_cancel_left₀ b₀ hv.ne').symm
        _ = _ := by rw [hvb]; ring
    have hc_upper := (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc_pos).mp (hb₀_sol ▸ hb₀)
    have hquad : (hamlingInvSum R - c * (n : ℝ)) * (1 - z * p * c) =
        (1 - p) * z * c * ((n : ℝ) - c * hamlingSum R) := by
      have heq₂' : (d * b₀) * (1 / (z * p) - c) = (n : ℝ) - c * hamlingSum R := by
        calc (d * b₀) * (1 / (z * p) - c) = (1 / (z * p) * b₀ - a₀) * d := by rw [ha₀_eq]; ring
          _ = (n : ℝ) - c * hamlingSum R := (eq_div_iff hd_ne).mp heq₂
      rw [refTotalsOfRatio_variance_mul hv hp₁ hc_pos hb₀ hb₀_sol ha₀_eq] at heq₂'
      field_simp [hp₀.ne', h1p.ne', hz.ne', hc_pos.ne'] at heq₂'; linarith
    obtain ⟨hD, hroot⟩ := (quad_roots_iff hn hp₀ hp₁ hz hR).mp hquad
    refine ⟨hD, c, hroot, ⟨hc_pos, hc_upper, hc_ne_r1⟩, hb₀_sol, ?_⟩
    rw [hamlingRRRefCasesOfRatio_def, ← hb₀_sol, ha₀_eq]
  · rintro ⟨hD, c, hroot, hvalid, hb₀_eq, ha₀_eq⟩
    rw [isValidHamlingRRRatio_iff] at hvalid; rcases hvalid with ⟨hc_pos, _, hc_ne_r1⟩
    have ha₀_cb : a₀ = c * b₀ := by rw [ha₀_eq, hamlingRRRefCasesOfRatio_def, ← hb₀_eq]
    have hc_ab : a₀ / b₀ = c := by rw [ha₀_cb, mul_div_cancel_right₀ _ hb₀.ne']
    have hbc : b₀ / a₀ = 1 / c := by rw [ha₀_cb]; field_simp [hc_pos.ne', hb₀.ne']
    have hdb₀_p := refTotalsOfRatio_variance_mul hv hp₁ hc_pos hb₀ hb₀_eq ha₀_cb
    have hnum_ne : hamlingInvSum R - c * (n : ℝ) ≠ 0 := fun h0 ↦
      hc_ne_r1 ((eq_div_iff hm.ne').mpr (by linarith))
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      change d * b₀ = _ at hdb₀_p
      rw [hd0, zero_mul] at hdb₀_p
      exact mul_ne_zero (div_pos hp₀ h1p).ne' (div_ne_zero hnum_ne hc_pos.ne') hdb₀_p.symm
    have hquad := (quad_roots_iff hn hp₀ hp₁ hz hR).mpr ⟨hD, hroot⟩
    rw [isHamlingRRSolution_iff]; refine ⟨fun _ ↦ hd_ne, ?_, ?_⟩
    · rw [hsum_tot, hbc, eq_div_iff hd_ne]
      have h1 : (1 - p) / p * (d * b₀) = (hamlingInvSum R - c * (n : ℝ)) / c := by
        rw [hdb₀_p]; field_simp [hp₀.ne', h1p.ne', hc_pos.ne']
      field_simp [hc_pos.ne'] at h1 ⊢; linarith
    · rw [hsum_cas, hc_ab, eq_div_iff hd_ne]
      have h2 : (d * b₀) * (1 / (z * p) - c) = (n : ℝ) - c * hamlingSum R := by
        rw [hdb₀_p]; field_simp [hp₀.ne', h1p.ne', hz.ne', hc_pos.ne']; linarith [hquad]
      calc (1 / (z * p) * b₀ - a₀) * d = (d * b₀) * (1 / (z * p) - c) := by rw [ha₀_cb]; ring
        _ = (n : ℝ) - c * hamlingSum R := h2

private lemma exists_and_unique_of_two_roots
    {P : ℝ × ℝ → Prop} {Q : ℝ → Prop} {D c₁ c₂ : ℝ} {bOf aOf : ℝ → ℝ}
    (hP : ∀ ab : ℝ × ℝ, P ab ↔
      0 ≤ D ∧ ∃ c, (c = c₁ ∨ c = c₂) ∧ Q c ∧ ab.2 = bOf c ∧ ab.1 = aOf c)
    (hb_pos : ∀ {c}, Q c → 0 < bOf c) (ha_eq : ∀ c, aOf c = c * bOf c)
    (hc_eq : 0 ≤ D → (c₁ = c₂ ↔ D = 0)) :
    ((∃ ab : ℝ × ℝ, P ab) ↔ 0 ≤ D ∧ (Q c₁ ∨ Q c₂)) ∧
      ((∃! ab : ℝ × ℝ, P ab) ↔
        0 ≤ D ∧ ((D = 0 ∧ Q c₁) ∨ (0 < D ∧ (Q c₁ ↔ ¬ Q c₂)))) := by
  have hinj : ∀ {x y : ℝ}, Q x → bOf x = bOf y → aOf x = aOf y → x = y := fun hQx hb ha ↦ by
    rw [ha_eq _, ha_eq _, ← hb] at ha; exact mul_right_cancel₀ (hb_pos hQx).ne' ha
  have hmk : ∀ {c₀}, 0 ≤ D → (c₀ = c₁ ∨ c₀ = c₂) → Q c₀ →
      (∀ c, (c = c₁ ∨ c = c₂) → Q c → c = c₀) → ∃! ab, P ab :=
    fun {c₀} hD hor hQ₀ hall ↦ ⟨(aOf c₀, bOf c₀), (hP _).mpr ⟨hD, c₀, hor, hQ₀, rfl, rfl⟩,
      fun ab hab ↦ by
        rcases (hP ab).mp hab with ⟨_, c, hc_or, hQc, hb, ha⟩
        rcases hall c hc_or hQc with rfl; exact Prod.ext ha hb⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨ab, hab⟩; rcases (hP ab).mp hab with ⟨hD, c, rfl | rfl, hQc, _, _⟩
    · exact ⟨hD, Or.inl hQc⟩
    · exact ⟨hD, Or.inr hQc⟩
  · rintro ⟨hD, hQ | hQ⟩
    · exact ⟨(aOf c₁, bOf c₁), (hP _).mpr ⟨hD, c₁, Or.inl rfl, hQ, rfl, rfl⟩⟩
    · exact ⟨(aOf c₂, bOf c₂), (hP _).mpr ⟨hD, c₂, Or.inr rfl, hQ, rfl, rfl⟩⟩
  · rintro ⟨ab, hab, huniq⟩
    rcases (hP ab).mp hab with ⟨hD, c, hc_or, hQc, _, _⟩
    refine ⟨hD, ?_⟩; rcases eq_or_lt_of_le hD with hD0 | hDpos
    · left; have h12 : c₁ = c₂ := (hc_eq hD).mpr hD0.symm
      rcases hc_or with rfl | rfl <;> exact ⟨hD0.symm, by simpa [h12] using hQc⟩
    · right; have hne : c₁ ≠ c₂ := fun h12 ↦ hDpos.ne' ((hc_eq hD).mp h12)
      refine ⟨hDpos, fun hQ₁ hQ₂ ↦ ?_, fun hnot₂ ↦
        hc_or.elim (fun h ↦ h ▸ hQc) (fun h ↦ False.elim (hnot₂ (h ▸ hQc)))⟩
      have heq₁ := huniq (aOf c₁, bOf c₁) ((hP _).mpr ⟨hD, c₁, Or.inl rfl, hQ₁, rfl, rfl⟩)
      have heq₂ := huniq (aOf c₂, bOf c₂) ((hP _).mpr ⟨hD, c₂, Or.inr rfl, hQ₂, rfl, rfl⟩)
      have hpair := heq₁.trans heq₂.symm
      exact hne (hinj hQ₁ (Prod.ext_iff.mp hpair).2 (Prod.ext_iff.mp hpair).1)
  · rintro ⟨hD, ⟨hD0, hQ₁⟩ | ⟨_, hiff⟩⟩
    · have h12 : c₁ = c₂ := (hc_eq hD).mpr hD0
      exact hmk hD (Or.inl rfl) hQ₁ fun c hc _ ↦ hc.elim id fun h ↦ h.trans h12.symm
    · by_cases hQ₁ : Q c₁
      · exact hmk hD (Or.inl rfl) hQ₁ fun c hc hQc ↦
          hc.elim id fun h ↦ False.elim (hiff.mp hQ₁ (h ▸ hQc))
      · have hQ₂ : Q c₂ := by by_contra hnot₂; exact hQ₁ (hiff.mpr hnot₂)
        exact hmk hD (Or.inr rfl) hQ₂ fun c hc hQc ↦
          hc.elim (fun h ↦ False.elim (hQ₁ (h ▸ hQc))) id

private lemma pos_isHamlingRRSolution_pair_iff {R : Fin n → ℝ} {v p z : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z)
    (hR : ∀ i, 0 < R i) (ab : ℝ × ℝ) :
    (0 < ab.1 ∧ 0 < ab.2 ∧ IsHamlingRRSolution R (fun _ ↦ v) p z ab.1 ab.2) ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        ∃ c, (c = hamlingRRRatioPlus n R p z ∨ c = hamlingRRRatioMinus n R p z) ∧
          IsValidHamlingRRRatio n R p c ∧
          ab.2 = hamlingRRRefTotalsOfRatio n R v p c ∧
          ab.1 = hamlingRRRefCasesOfRatio n R v p c := by
  refine ⟨fun ⟨ha₀, hb₀, hsol⟩ ↦
    (isHamlingRRSolution_const_iff hn hv hp₀ hp₁ hz hR ha₀ hb₀).mp hsol, ?_⟩
  rintro ⟨hD, c, hroot, hvalid, hb₀_eq, ha₀_eq⟩
  have hb₀ := hb₀_eq ▸ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hvalid.1).mpr hvalid.2.1
  have ha₀ : 0 < ab.1 := by
    rw [ha₀_eq, hamlingRRRefCasesOfRatio_def, ← hb₀_eq]; exact mul_pos hvalid.1 hb₀
  exact ⟨ha₀, hb₀, (isHamlingRRSolution_const_iff hn hv hp₀ hp₁ hz hR ha₀ hb₀).mpr
    ⟨hD, c, hroot, hvalid, hb₀_eq, ha₀_eq⟩⟩

/-- Sharp existence criterion for a positive solution $(a_0, b_0) \in (0, \infty)^2$ to the
equal-variance Hamling relative-risk nonlinear system. -/
theorem exists_pos_isHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    (∃ a₀ > 0, ∃ b₀ > 0, IsHamlingRRSolution R (fun _ ↦ v) p z a₀ b₀) ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        (IsValidHamlingRRRatio n R p (hamlingRRRatioPlus n R p z) ∨
          IsValidHamlingRRRatio n R p (hamlingRRRatioMinus n R p z)) := by
  have hmain := (exists_and_unique_of_two_roots
    (pos_isHamlingRRSolution_pair_iff hn hv hp₀ hp₁ hz hR)
    (fun hc ↦ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc.1).mpr hc.2.1)
    (fun c ↦ hamlingRRRefCasesOfRatio_def n R v p c)
    (ratioPlus_eq_ratioMinus_iff hn hp₀ hp₁ hz hR)).1
  exact ⟨fun ⟨a₀, ha₀, b₀, hb₀, h⟩ ↦ hmain.mp ⟨(a₀, b₀), ha₀, hb₀, h⟩,
    fun h ↦ let ⟨⟨a₀, b₀⟩, ha₀, hb₀, hs⟩ := hmain.mpr h; ⟨a₀, ha₀, b₀, hb₀, hs⟩⟩

/-- Sharp unique-existence criterion for a positive solution $(a_0, b_0) \in (0, \infty)^2$ to the
equal-variance Hamling relative-risk nonlinear system. -/
theorem existsUnique_pos_isHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    (∃! ab : ℝ × ℝ, 0 < ab.1 ∧ 0 < ab.2 ∧
        IsHamlingRRSolution R (fun _ ↦ v) p z ab.1 ab.2) ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        ((hamlingRRDiscriminant n R p z = 0 ∧
            IsValidHamlingRRRatio n R p (hamlingRRRatioPlus n R p z)) ∨
          (0 < hamlingRRDiscriminant n R p z ∧
            (IsValidHamlingRRRatio n R p (hamlingRRRatioPlus n R p z) ↔
              ¬ IsValidHamlingRRRatio n R p (hamlingRRRatioMinus n R p z)))) :=
  (exists_and_unique_of_two_roots (pos_isHamlingRRSolution_pair_iff hn hv hp₀ hp₁ hz hR)
    (fun hc ↦ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc.1).mpr hc.2.1)
    (fun c ↦ hamlingRRRefCasesOfRatio_def n R v p c)
    (ratioPlus_eq_ratioMinus_iff hn hp₀ hp₁ hz hR)).2

/-- Sharp characterization of full-cohort feasible solutions `IsFeasibleHamlingRRSolution` to the
equal-variance Hamling relative-risk nonlinear system via `IsFeasibleHamlingRRRatio R`. -/
theorem isFeasibleHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z a₀ b₀ : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z a₀ b₀ ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        ∃ c, (c = hamlingRRRatioPlus n R p z ∨ c = hamlingRRRatioMinus n R p z) ∧
          IsFeasibleHamlingRRRatio R c ∧
          b₀ = hamlingRRRefTotalsOfRatio n R v p c ∧
          a₀ = hamlingRRRefCasesOfRatio n R v p c := by
  constructor
  · intro hfeas
    rw [isFeasibleHamlingRRSolution_iff] at hfeas; rcases hfeas with ⟨ha₀, hab₀, hd, hAB, hsol⟩
    have hb₀ : 0 < b₀ := ha₀.trans hab₀
    obtain ⟨hD, c, hroot, hvalid, hb₀_eq, ha₀_eq⟩ :=
      (isHamlingRRSolution_const_iff hn hv hp₀ hp₁ hz hR ha₀ hb₀).mp hsol
    have hc_ab : c = a₀ / b₀ := by
      rw [ha₀_eq, hamlingRRRefCasesOfRatio_def, ← hb₀_eq, mul_div_cancel_right₀ _ hb₀.ne']
    have hcR : ∀ i, c * R i < 1 := fun i ↦ by
      have hAi := (hAB i).1; rw [hamlingRRCases_apply, div_pos_iff_of_pos_right (hd i)] at hAi
      have hcr : a₀ * R i / b₀ = c * R i := by rw [hc_ab]; ring
      linarith
    exact ⟨hD, c, hroot, ⟨hvalid.1, hc_ab ▸ (div_lt_one hb₀).mpr hab₀, hcR⟩, hb₀_eq, ha₀_eq⟩
  · rintro ⟨hD, c, hroot, hfeas_c, hb₀_eq, ha₀_eq⟩
    obtain ⟨hcr₁, hvalid⟩ := hfeas_c.isValidHamlingRRRatio hn hp₀ hp₁ hR
    rw [isFeasibleHamlingRRRatio_iff] at hfeas_c; rcases hfeas_c with ⟨hc_pos, hc_lt1, hcR⟩
    have hb₀ := hb₀_eq ▸ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc_pos).mpr hvalid.2.1
    have ha₀_cb : a₀ = c * b₀ := by rw [ha₀_eq, hamlingRRRefCasesOfRatio_def, ← hb₀_eq]
    have ha₀ : 0 < a₀ := ha₀_cb ▸ mul_pos hc_pos hb₀
    have hsol := (isHamlingRRSolution_const_iff hn hv hp₀ hp₁ hz hR ha₀ hb₀).mpr
      ⟨hD, c, hroot, hvalid, hb₀_eq, ha₀_eq⟩
    have hm : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1p : 0 < 1 - p := sub_pos.mpr hp₁
    have hd_pos : 0 < v - 1 / a₀ + 1 / b₀ := by
      have hdb₀ := refTotalsOfRatio_variance_mul hv hp₁ hc_pos hb₀ hb₀_eq ha₀_cb
      have hnum_pos : 0 < hamlingInvSum R - c * (n : ℝ) := by linarith [(lt_div_iff₀ hm).mp hcr₁]
      exact pos_of_mul_pos_left
        (hdb₀.symm ▸ by positivity : 0 < (v - 1 / a₀ + 1 / b₀) * b₀) hb₀.le
    rw [isFeasibleHamlingRRSolution_iff]
    refine ⟨ha₀, by nlinarith, fun _ ↦ hd_pos, fun i ↦ ?_, hsol⟩
    have hAi_pos : 0 < hamlingRRCases R (fun _ ↦ v) a₀ b₀ i := by
      rw [hamlingRRCases_apply, div_pos_iff_of_pos_right hd_pos, ha₀_cb]
      have hcr : c * b₀ * R i / b₀ = c * R i := by field_simp [hb₀.ne']
      linarith [hcR i]
    exact ⟨hAi_pos, hamlingRRCases_lt_hamlingRRTotals_of_cases_pos ha₀ hb₀ (hR i) hd_pos hAi_pos⟩

/-- Sharp existence criterion for a full-cohort feasible equal-variance Hamling RR solution. -/
theorem exists_isFeasibleHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    (∃ a₀ b₀, IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z a₀ b₀) ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        (IsFeasibleHamlingRRRatio R (hamlingRRRatioPlus n R p z) ∨
          IsFeasibleHamlingRRRatio R (hamlingRRRatioMinus n R p z)) := by
  have hmain := (exists_and_unique_of_two_roots
    (fun ab : ℝ × ℝ ↦ @isFeasibleHamlingRRSolution_const_iff n R v p z ab.1 ab.2
      hn hv hp₀ hp₁ hz hR)
    (fun hc ↦ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc.1).mpr
      (hc.isValidHamlingRRRatio hn hp₀ hp₁ hR).2.2.1)
    (fun c ↦ hamlingRRRefCasesOfRatio_def n R v p c)
    (ratioPlus_eq_ratioMinus_iff hn hp₀ hp₁ hz hR)).1
  exact ⟨fun ⟨a₀, b₀, h⟩ ↦ hmain.mp ⟨(a₀, b₀), h⟩,
    fun h ↦ let ⟨⟨a₀, b₀⟩, hs⟩ := hmain.mpr h; ⟨a₀, b₀, hs⟩⟩

/-- Sharp unique-existence criterion for a full-cohort feasible equal-variance Hamling RR
solution. -/
theorem existsUnique_isFeasibleHamlingRRSolution_const_iff {R : Fin n → ℝ} {v p z : ℝ}
    (hn : 0 < n) (hv : 0 < v) (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hR : ∀ i, 0 < R i) :
    (∃! ab : ℝ × ℝ, IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z ab.1 ab.2) ↔
      0 ≤ hamlingRRDiscriminant n R p z ∧
        ((hamlingRRDiscriminant n R p z = 0 ∧
            IsFeasibleHamlingRRRatio R (hamlingRRRatioPlus n R p z)) ∨
          (0 < hamlingRRDiscriminant n R p z ∧
            (IsFeasibleHamlingRRRatio R (hamlingRRRatioPlus n R p z) ↔
              ¬ IsFeasibleHamlingRRRatio R (hamlingRRRatioMinus n R p z)))) :=
  (exists_and_unique_of_two_roots
    (fun ab : ℝ × ℝ ↦ @isFeasibleHamlingRRSolution_const_iff n R v p z ab.1 ab.2
      hn hv hp₀ hp₁ hz hR)
    (fun hc ↦ (refTotalsOfRatio_pos_iff hn hv hp₀ hp₁ hc.1).mpr
      (hc.isValidHamlingRRRatio hn hp₀ hp₁ hR).2.2.1)
    (fun c ↦ hamlingRRRefCasesOfRatio_def n R v p c)
    (ratioPlus_eq_ratioMinus_iff hn hp₀ hp₁ hz hR)).2

end EquivariantHamlingRR

section ConcreteExamples

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

private lemma sum_vec2 (a b : ℝ) : hamlingSum ![a, b] = a + b := by
  simp [hamlingSum_apply, Fin.sum_univ_two]

private lemma invSum_vec2 (a b : ℝ) : hamlingInvSum ![a, b] = 1 / a + 1 / b := by
  simp [hamlingInvSum_apply, Fin.sum_univ_two]

private lemma sum_vec3 (a b c : ℝ) : hamlingSum ![a, b, c] = a + b + c := by
  simp [hamlingSum_apply, Fin.sum_univ_three]

private lemma invSum_vec3 (a b c : ℝ) : hamlingInvSum ![a, b, c] = 1 / a + 1 / b + 1 / c := by
  simp [hamlingInvSum_apply, Fin.sum_univ_three]

private lemma roots_of_disc_sq {n : ℕ} {R : Fin n → ℝ} {p z s : ℝ} (hs : 0 ≤ s)
    (hD : hamlingRRDiscriminant n R p z = s ^ 2) :
    hamlingRRRatioPlus n R p z =
        ((n : ℝ) * (z - p * z + 1) + p * hamlingInvSum R * z + s) /
          (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) ∧
      hamlingRRRatioMinus n R p z =
        ((n : ℝ) * (z - p * z + 1) + p * hamlingInvSum R * z - s) /
          (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) := by
  have hsq : Real.sqrt (hamlingRRDiscriminant n R p z) = s := by rw [hD, Real.sqrt_sq hs]
  exact ⟨by rw [hamlingRRRatioPlus_def, hsq], by rw [hamlingRRRatioMinus_def, hsq]⟩

/-- For the two-group relative-risk benchmark $R = (0.9328, 0.062)$, $p = 0.1$, $z = 1.1$, the
discriminant satisfies $D < 0$, so for every $v > 0$ no positive $(a_0, b_0)$ solves
`IsHamlingRRSolution` and no valid cohort table matches the six defining RR equations. -/
theorem hamlingRR_main_text_nonexistence :
    let R : Fin 2 → ℝ := ![9328 / 10000, 62 / 1000]
    hamlingRRDiscriminant 2 R (1 / 10) (11 / 10) < 0 ∧
      (∀ v > 0, ∀ a₀ > 0, ∀ b₀ > 0,
        ¬ IsHamlingRRSolution R (fun _ ↦ v) (1 / 10) (11 / 10) a₀ b₀) ∧
      (∀ v > 0, ∀ a₀ b₀ : ℝ, ∀ A B : Fin 2 → ℝ,
        0 < a₀ → a₀ < b₀ → (∀ i, 0 < A i) → (∀ i, A i < B i) →
        ¬ ((∀ i, hamlingExposureRatio a₀ b₀ A B i = R i) ∧
            (∀ i, hamlingRRVar a₀ b₀ A B i = v) ∧ hamlingControlProp b₀ B = 1 / 10 ∧
            hamlingControlCaseRatio a₀ b₀ A B = 11 / 10)) := by
  dsimp only
  have hD : hamlingRRDiscriminant 2 ![9328 / 10000, 62 / 1000] (1 / 10) (11 / 10) < 0 := by
    rw [hamlingRRDiscriminant_def, invSum_vec2, sum_vec2]; norm_num
  have hR : ∀ i : Fin 2, (0 : ℝ) < (![9328 / 10000, 62 / 1000] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]; norm_num
  have hno : ∀ v > 0, ∀ a₀ > 0, ∀ b₀ > 0,
      ¬ IsHamlingRRSolution ![9328 / 10000, 62 / 1000] (fun _ ↦ v) (1 / 10) (11 / 10) a₀ b₀ :=
    fun v hv a₀ ha₀ b₀ hb₀ hsol ↦ by
      linarith [((isHamlingRRSolution_const_iff (by decide) hv (by norm_num) (by norm_num)
        (by norm_num) hR ha₀ hb₀).mp hsol).1]
  refine ⟨hD, hno, fun v hv a₀ b₀ A B ha₀ hab₀ hA hAB hsys ↦ ?_⟩
  have hfeas := ((hamlingRR_system_iff (V := fun _ ↦ v) ha₀ hab₀ hA hAB).mp hsys).2.2
  rw [isFeasibleHamlingRRSolution_iff] at hfeas
  exact hno v hv a₀ ha₀ b₀ (ha₀.trans hab₀) hfeas.2.2.2.2

/-- For the companion benchmark $R = (0.9328, 0.0672)$, $p = 0.1$, $z = 1.1$ with $r_2 = 1$, the
discriminant likewise satisfies $D < 0$, ruling out any positive solution for every $v > 0$. -/
theorem hamlingRR_appendix_nonexistence :
    let R : Fin 2 → ℝ := ![9328 / 10000, 672 / 10000]
    hamlingRRDiscriminant 2 R (1 / 10) (11 / 10) < 0 ∧
      ∀ v > 0, ∀ a₀ > 0, ∀ b₀ > 0,
        ¬ IsHamlingRRSolution R (fun _ ↦ v) (1 / 10) (11 / 10) a₀ b₀ := by
  dsimp only
  have hD : hamlingRRDiscriminant 2 ![9328 / 10000, 672 / 10000] (1 / 10) (11 / 10) < 0 := by
    rw [hamlingRRDiscriminant_def, invSum_vec2, sum_vec2]; norm_num
  have hR : ∀ i : Fin 2, (0 : ℝ) < (![9328 / 10000, 672 / 10000] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]; norm_num
  exact ⟨hD, fun v hv a₀ ha₀ b₀ hb₀ hsol ↦ by
    linarith [((isHamlingRRSolution_const_iff (by decide) hv (by norm_num) (by norm_num)
      (by norm_num) hR ha₀ hb₀).mp hsol).1]⟩

/-- Counterexample showing that $((1 - p) / p)^2 (4 r_2) \le (1 - p) z$ and $1 \le (1 - p) z$ do
not imply $D \ge 0$ or existence of a positive Hamling RR solution when $r_1 < 1$. -/
theorem hamlingRR_errata_sufficiency_counterexample :
    let R : Fin 2 → ℝ := ![2000, 10]; let p : ℝ := 99 / 100; let z : ℝ := 100; let v : ℝ := 1
    (0 < (2 : ℕ)) ∧ 0 < v ∧ (∀ i, 0 < R i) ∧ 0 < p ∧ p < 1 ∧ 0 < z ∧
      ((1 - p) / p) ^ 2 * (4 * hamlingSum R) ≤ (1 - p) * z ∧ 1 ≤ (1 - p) * z ∧
      hamlingRRDiscriminant 2 R p z < 0 ∧
      ¬ ∃ a₀ > 0, ∃ b₀ > 0, IsHamlingRRSolution R (fun _ ↦ v) p z a₀ b₀ := by
  dsimp only
  have hR : ∀ i : Fin 2, (0 : ℝ) < (![2000, 10] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]; norm_num
  have hD : hamlingRRDiscriminant 2 ![2000, 10] (99 / 100) 100 < 0 := by
    rw [hamlingRRDiscriminant_def, invSum_vec2, sum_vec2]; norm_num
  refine ⟨by decide, by norm_num, hR, by norm_num, by norm_num, by norm_num,
    by rw [sum_vec2]; norm_num, by norm_num, hD, fun hex ↦ ?_⟩
  linarith [((exists_pos_isHamlingRRSolution_const_iff (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR).mp hex).1]

/-- Counterexample showing that $(1 - p) z \ge 1$ and $((1 - p) / p)^2 (4 r_2) \le (1 - p) z$ are
not necessary for unique positive or cohort-feasible solvability: for $R = (1, 1)$, $p = 5/7$,
$z = 2$, $v = 3/5$, both fail while $(5, 10)$ is the unique positive solution. -/
theorem hamlingRR_errata_necessity_counterexample :
    let R : Fin 2 → ℝ := ![1, 1]; let p : ℝ := 5 / 7; let z : ℝ := 2; let v : ℝ := 3 / 5
    (0 < (2 : ℕ)) ∧ 0 < v ∧ (∀ i, 0 < R i) ∧ 0 < p ∧ p < 1 ∧ 0 < z ∧
      (1 - p) * z < 1 ∧ (1 - p) * z < ((1 - p) / p) ^ 2 * (4 * hamlingSum R) ∧
      IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z 5 10 ∧
      ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ 0 < ab.2 ∧ IsHamlingRRSolution R (fun _ ↦ v) p z ab.1 ab.2 := by
  dsimp only
  have hR : ∀ i : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) i := by rw [Fin.forall_fin_two]; norm_num
  have hD : hamlingRRDiscriminant 2 ![1, 1] (5 / 7) 2 = 2 ^ 2 := by
    rw [hamlingRRDiscriminant_def, invSum_vec2, sum_vec2]; norm_num
  obtain ⟨hcp, hcm⟩ := roots_of_disc_sq (by norm_num) hD
  have hc_plus : hamlingRRRatioPlus 2 ![1, 1] (5 / 7) 2 = 1 := by
    rw [hcp, invSum_vec2, sum_vec2]; norm_num
  have hc_minus : hamlingRRRatioMinus 2 ![1, 1] (5 / 7) 2 = 1 / 2 := by
    rw [hcm, invSum_vec2, sum_vec2]; norm_num
  have hb12 : hamlingRRRefTotalsOfRatio 2 ![1, 1] (3 / 5) (5 / 7) (1 / 2) = 10 := by
    rw [hamlingRRRefTotalsOfRatio_def, invSum_vec2]; norm_num
  refine ⟨by decide, by norm_num, hR, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [sum_vec2]; norm_num, (isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR).mpr ⟨by linarith, 1 / 2, Or.inr hc_minus.symm,
        by rw [isFeasibleHamlingRRRatio_iff, Fin.forall_fin_two]; norm_num, hb12.symm,
        by rw [hamlingRRRefCasesOfRatio_def, hb12]; norm_num⟩, ?_⟩
  rw [existsUnique_pos_isHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hR]
  refine ⟨by linarith, Or.inr ⟨by linarith, ?_⟩⟩
  rw [hc_plus, hc_minus, isValidHamlingRRRatio_iff, isValidHamlingRRRatio_iff, invSum_vec2]
  norm_num

/-- Counterexample showing that even when $(1 - p) z \ge 1$ and
$((1 - p) / p)^2 (4 r_2) \le (1 - p) z$ hold with $D > 0$, the $+\sqrt{D}$ root can yield negative
counts $(a_0, b_0) = (-1, -1/2)$, whereas $-\sqrt{D}$ yields the unique positive solution. -/
theorem hamlingRR_errata_branch_sign_counterexample :
    let R : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : ℝ := 3 / 4; let z : ℝ := 12; let v : ℝ := 1
    (0 < (2 : ℕ)) ∧ 0 < v ∧ (∀ i, 0 < R i) ∧ 0 < p ∧ p < 1 ∧ 0 < z ∧
      ((1 - p) / p) ^ 2 * (4 * hamlingSum R) ≤ (1 - p) * z ∧ 1 ≤ (1 - p) * z ∧
      hamlingRRDiscriminant 2 R p z = 1600 ∧
      hamlingRRRefTotalsOfRatio 2 R v p (hamlingRRRatioPlus 2 R p z) = -1 / 2 ∧
      hamlingRRRefCasesOfRatio 2 R v p (hamlingRRRatioPlus 2 R p z) = -1 ∧
      IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z
        (hamlingRRRefCasesOfRatio 2 R v p (hamlingRRRatioMinus 2 R p z))
        (hamlingRRRefTotalsOfRatio 2 R v p (hamlingRRRatioMinus 2 R p z)) ∧
      ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ 0 < ab.2 ∧ IsHamlingRRSolution R (fun _ ↦ v) p z ab.1 ab.2 := by
  dsimp only
  have hR : ∀ i : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]; norm_num
  have hD : hamlingRRDiscriminant 2 ![1 / 2, 1 / 2] (3 / 4) 12 = 1600 := by
    rw [hamlingRRDiscriminant_def, invSum_vec2, sum_vec2]; norm_num
  obtain ⟨hcp, hcm⟩ := roots_of_disc_sq (s := 40) (by norm_num) (by linarith)
  have hc_plus : hamlingRRRatioPlus 2 ![1 / 2, 1 / 2] (3 / 4) 12 = 2 := by
    rw [hcp, invSum_vec2, sum_vec2]; norm_num
  have hc_minus : hamlingRRRatioMinus 2 ![1 / 2, 1 / 2] (3 / 4) 12 = 2 / 21 := by
    rw [hcm, invSum_vec2, sum_vec2]; norm_num
  have hb_plus : hamlingRRRefTotalsOfRatio 2 ![1 / 2, 1 / 2] 1 (3 / 4)
      (hamlingRRRatioPlus 2 ![1 / 2, 1 / 2] (3 / 4) 12) = -1 / 2 := by
    rw [hc_plus, hamlingRRRefTotalsOfRatio_def, invSum_vec2]; norm_num
  have ha_plus : hamlingRRRefCasesOfRatio 2 ![1 / 2, 1 / 2] 1 (3 / 4)
      (hamlingRRRatioPlus 2 ![1 / 2, 1 / 2] (3 / 4) 12) = -1 := by
    rw [hamlingRRRefCasesOfRatio_def, hb_plus, hc_plus]; norm_num
  have hfeas_minus : IsFeasibleHamlingRRRatio ![1 / 2, 1 / 2]
      (hamlingRRRatioMinus 2 ![1 / 2, 1 / 2] (3 / 4) 12) := by
    rw [hc_minus, isFeasibleHamlingRRRatio_iff, Fin.forall_fin_two]; norm_num
  refine ⟨by decide, by norm_num, hR, by norm_num, by norm_num, by norm_num,
    by rw [sum_vec2]; norm_num, by norm_num, hD, hb_plus, ha_plus,
    (isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR).mpr ⟨by linarith, _, Or.inr rfl, hfeas_minus, rfl, rfl⟩, ?_⟩
  rw [existsUnique_pos_isHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hR]
  refine ⟨by linarith, Or.inr ⟨by linarith, ?_⟩⟩
  rw [hc_plus, hc_minus, isValidHamlingRRRatio_iff, isValidHamlingRRRatio_iff, invSum_vec2]
  norm_num

/-- Counterexample showing non-uniqueness of positive and full-cohort feasible equal-variance
Hamling RR solutions: for $n = 3$, $R = (1, 1, 1/2)$, $p = 1/10$, $z = 9/5$, $v = 1$, both
branches $c_- = 8/9$ and $c_+ = 50/51$ yield distinct feasible solutions. -/
theorem hamlingRR_errata_uniqueness_counterexample :
    let R : Fin 3 → ℝ := ![1, 1, 1 / 2]; let p : ℝ := 1 / 10; let z : ℝ := 9 / 5; let v : ℝ := 1
    (0 < (3 : ℕ)) ∧ 0 < v ∧ (∀ i, 0 < R i) ∧ 0 < p ∧ p < 1 ∧ 0 < z ∧
      ((7 / 27 : ℝ), (7 / 24 : ℝ)) ≠ (7 / 51, 7 / 50) ∧
      IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z (7 / 27) (7 / 24) ∧
      IsFeasibleHamlingRRSolution R (fun _ ↦ v) p z (7 / 51) (7 / 50) := by
  dsimp only
  have hR : ∀ i : Fin 3, (0 : ℝ) < (![1, 1, 1 / 2] : Fin 3 → ℝ) i := by
    rw [forall_fin_three]; norm_num
  have hD : hamlingRRDiscriminant 3 ![1, 1, 1 / 2] (1 / 10) (9 / 5) = (21 / 50) ^ 2 := by
    rw [hamlingRRDiscriminant_def, invSum_vec3, sum_vec3]; norm_num
  obtain ⟨hcp, hcm⟩ := roots_of_disc_sq (by norm_num) hD
  have hc_plus : hamlingRRRatioPlus 3 ![1, 1, 1 / 2] (1 / 10) (9 / 5) = 50 / 51 := by
    rw [hcp, invSum_vec3, sum_vec3]; norm_num
  have hc_minus : hamlingRRRatioMinus 3 ![1, 1, 1 / 2] (1 / 10) (9 / 5) = 8 / 9 := by
    rw [hcm, invSum_vec3, sum_vec3]; norm_num
  have hb1 : hamlingRRRefTotalsOfRatio 3 ![1, 1, 1 / 2] 1 (1 / 10) (8 / 9) = 7 / 24 := by
    rw [hamlingRRRefTotalsOfRatio_def, invSum_vec3]; norm_num
  have hb2 : hamlingRRRefTotalsOfRatio 3 ![1, 1, 1 / 2] 1 (1 / 10) (50 / 51) = 7 / 50 := by
    rw [hamlingRRRefTotalsOfRatio_def, invSum_vec3]; norm_num
  exact ⟨by decide, by norm_num, hR, by norm_num, by norm_num, by norm_num,
    fun heq ↦ by have h := (Prod.ext_iff.mp heq).1; norm_num at h,
    (isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR).mpr ⟨by linarith, 8 / 9, Or.inr hc_minus.symm,
        by rw [isFeasibleHamlingRRRatio_iff, forall_fin_three]; norm_num, hb1.symm,
        by rw [hamlingRRRefCasesOfRatio_def, hb1]; norm_num⟩,
    (isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR).mpr ⟨by linarith, 50 / 51, Or.inl hc_plus.symm,
        by rw [isFeasibleHamlingRRRatio_iff, forall_fin_three]; norm_num, hb2.symm,
        by rw [hamlingRRRefCasesOfRatio_def, hb2]; norm_num⟩⟩

/-- Explicit non-degenerate three-exposure epidemiological cohort witnesses verifying that the
GL OR interior, GL RR interior, Hamling OR solution, general Hamling RR feasible solution,
repaired equal-variance discriminant positivity condition, and unique equal-variance Hamling RR
feasible solution are simultaneously inhabited on multi-arm tables with distinct exposure effects.
-/
theorem hamlingRR_joint_cohort_nonvacuity :
    let A : Fin 3 → ℝ := ![8, 12, 15]; let Bctrl : Fin 3 → ℝ := ![22, 18, 25]
    let Npos : Fin 3 → ℝ := ![30, 30, 40]; let Req : Fin 3 → ℝ := ![1 / 2, 1, 2]
    A ∈ glORInterior 45 30 Npos ∧ A ∈ glRRInterior 45 ∧
      IsHamlingORSolution (hamlingExposureRatio 10 20 A Bctrl) (hamlingORVar 10 20 A Bctrl)
        (hamlingControlProp 20 Bctrl) (hamlingControlCaseRatio 10 20 A Bctrl) 10 20 ∧
      IsFeasibleHamlingRRSolution (hamlingExposureRatio 10 30 A Npos) (hamlingRRVar 10 30 A Npos)
        (hamlingControlProp 30 Npos) (hamlingControlCaseRatio 10 30 A Npos) 10 30 ∧
      (1 ≤ (1 - (50 / 93 : ℝ)) * (12400 / 231) ∧
        ((1 - (50 / 93 : ℝ)) / (50 / 93)) ^ 2 * (4 * hamlingSum Req) ≤
          hamlingInvSum Req * (1 - (50 / 93)) * (12400 / 231) ∧
        0 < hamlingRRDiscriminant 3 Req (50 / 93) (12400 / 231) ∧
        IsFeasibleHamlingRRSolution Req (fun _ ↦ (249 / 50 : ℝ))
          (50 / 93) (12400 / 231) 1 50 ∧
        ∃! ab : ℝ × ℝ, IsFeasibleHamlingRRSolution Req (fun _ ↦ (249 / 50 : ℝ))
          (50 / 93) (12400 / 231) ab.1 ab.2) := by
  dsimp only
  set A : Fin 3 → ℝ := ![8, 12, 15]; set Bctrl : Fin 3 → ℝ := ![22, 18, 25]
  set Npos : Fin 3 → ℝ := ![30, 30, 40]; set Req : Fin 3 → ℝ := ![1 / 2, 1, 2]
  have hGL_OR : A ∈ glORInterior 45 30 Npos := by
    rw [mem_glORInterior_iff, forall_fin_three, Fin.sum_univ_three]
    simp only [A, Npos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hAN := (mem_glORInterior_iff.mp hGL_OR).1
  have hGL_RR : A ∈ glRRInterior 45 :=
    mem_glRRInterior_iff.mpr ⟨fun i ↦ (hAN i).1, (mem_glORInterior_iff.mp hGL_OR).2.1⟩
  have hHam_OR : IsHamlingORSolution (hamlingExposureRatio 10 20 A Bctrl)
      (hamlingORVar 10 20 A Bctrl) (hamlingControlProp 20 Bctrl)
      (hamlingControlCaseRatio 10 20 A Bctrl) 10 20 := by
    rw [isHamlingORSolution_iff, forall_fin_three, Fin.sum_univ_three, Fin.sum_univ_three,
      hamlingControlProp_apply, hamlingControlCaseRatio_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [hamlingORVar_apply, hamlingORControls_apply, hamlingORCases_apply,
      hamlingExposureRatio_apply, A, Bctrl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  have hHam_RR := ((hamlingRR_system_iff (a₀ := 10) (b₀ := 30) (by norm_num) (by norm_num)
    (fun i ↦ (hAN i).1) (fun i ↦ (hAN i).2)).mp ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩).2.2
  have hReq : ∀ i : Fin 3, 0 < Req i := by
    rw [forall_fin_three]
    simp only [Req, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hz₁ : 1 ≤ (1 - (50 / 93 : ℝ)) * (12400 / 231) := by norm_num
  have hz₂ : ((1 - (50 / 93 : ℝ)) / (50 / 93)) ^ 2 * (4 * hamlingSum Req) ≤
      hamlingInvSum Req * (1 - (50 / 93)) * (12400 / 231) := by
    simp only [Req, invSum_vec3, sum_vec3]; norm_num
  have hD_pos := (hamlingRRDiscriminant_ge_and_pos (by decide) (by norm_num) (by norm_num)
    hReq hz₁ hz₂).2
  have hD_eq : hamlingRRDiscriminant 3 Req (50 / 93) (12400 / 231) = (118871 / 693) ^ 2 := by
    rw [hamlingRRDiscriminant_def]; simp only [Req, invSum_vec3, sum_vec3]; norm_num
  obtain ⟨hcp, hcm⟩ := roots_of_disc_sq (by norm_num) hD_eq
  have hc_plus : hamlingRRRatioPlus 3 Req (50 / 93) (12400 / 231) = 4851 / 4808 := by
    rw [hcp]; simp only [Req, invSum_vec3, sum_vec3]; norm_num
  have hc_minus : hamlingRRRatioMinus 3 Req (50 / 93) (12400 / 231) = 1 / 50 := by
    rw [hcm]; simp only [Req, invSum_vec3, sum_vec3]; norm_num
  have hf_minus : IsFeasibleHamlingRRRatio Req (1 / 50) := by
    rw [isFeasibleHamlingRRRatio_iff, forall_fin_three]
    simp only [Req, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hb50 : hamlingRRRefTotalsOfRatio 3 Req (249 / 50) (50 / 93) (1 / 50) = 50 := by
    rw [hamlingRRRefTotalsOfRatio_def]; simp only [Req, invSum_vec3]; norm_num
  have hfeas150 : IsFeasibleHamlingRRSolution Req (fun _ ↦ (249 / 50 : ℝ))
      (50 / 93) (12400 / 231) 1 50 :=
    (isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hReq).mpr ⟨hD_pos.le, 1 / 50, Or.inr hc_minus.symm, hf_minus,
        hb50.symm, by rw [hamlingRRRefCasesOfRatio_def, hb50]; norm_num⟩
  refine ⟨hGL_OR, hGL_RR, hHam_OR, hHam_RR, hz₁, hz₂, hD_pos, hfeas150, ?_⟩
  rw [existsUnique_isFeasibleHamlingRRSolution_const_iff (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hReq]
  refine ⟨hD_pos.le, Or.inr ⟨hD_pos, ?_⟩⟩
  rw [hc_plus, hc_minus]
  refine ⟨fun h _ ↦ ?_, fun hnot ↦ False.elim (hnot hf_minus)⟩
  rw [isFeasibleHamlingRRRatio_iff] at h; norm_num at h

end ConcreteExamples

end Papers.arxiv_2404_11678
