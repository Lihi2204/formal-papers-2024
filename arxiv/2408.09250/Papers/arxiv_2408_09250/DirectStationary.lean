module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
public import Papers.arxiv_2408_09250.Preliminaries
public import Papers.arxiv_2408_09250.DirectTransitions

/-!
# Direct Resupply Stationary Distributions (`arxiv-2408.09250`)

This module formalizes the remainder of Section 3 of Seungyeop Han, Takumi Noro, and Koki Ho,
*Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain*
(`arXiv:2408.09250v1`, `AAStemplatev2_0_6.tex`, lines 332–387):

1. **Self-transition matrices and event stationary distributions $\pi^q, \pi^r$**:
   `directSelfQ` ($P_{q/r} P_{r/q}$), `directSelfR` ($P_{r/q} P_{q/r}$), column stochasticity,
   unichainness of transposes (`isUnichain_transpose_directSelfQ`,
   `isUnichain_transpose_directSelfR`), unique stationary distributions `directPiQ` and
   `directPiR`, and mutual transitions (`directQToR_mulVec_directPiQ`,
   `directRToQ_mulVec_directPiR`).
2. **Non-reordering period $\pi^{\mathrm{np}}, T^{\mathrm{np}}$**: step distributions
   `directNonReorderStep`, unnormalized series `directNonReorderUnnorm`, duration
   `directNonReorderDuration`, strict positivity `directNonReorderDuration_pos` for `1 ≤ q`, and
   the normalized distribution `directPiNP`.
3. **Waiting period $\pi^{\mathrm{wp}}, T^{\mathrm{wp}}$ and source erratum**: step distributions
   `directWaitStep`, analytic unnormalized vector `directWaitUnnorm`, exact closed-form waiting
   duration `directWaitDuration_eq` ($m + (1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}})^{-1}$),
   normalized distribution `directPiWP`, and the counterexample `printedDirectWaitUnnorm_sum_gt`
   showing that replacing $\rho_m^c$ with $\rho_0^c$ adds $1$ to the total mass when `1 ≤ m`.
4. **Combined stationary distribution $\pi^{\mathrm{dr}}$, cycle length, and $P(X < y)$**:
   `directPi`, `directCycleDuration`, `isProbDist_directPi`, `directCycleDuration_pos`, and
   `stockBelowProb` with nonnegativity, unit upper bound, and monotonicity.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 3
  (lines 332–387): self-transitions and $\pi^q, \pi^r$ (lines 332–336), $\pi^{\mathrm{np}}$ and
  $T^{\mathrm{np}}$ (`\label{eq:direct_pi_np}`, lines 338–353), $\pi^{\mathrm{wp}}$ and
  $T^{\mathrm{wp}}$ (lines 355–372), and $\pi^{\mathrm{dr}}, T_{\mathrm{cycle}}^{\mathrm{dr}},
  P(X < y)$ (lines 374–387).

-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2408_09250

/-! ### 1. Self-transition matrices and stationary distributions $\pi^q, \pi^r$ -/

section DirectSelfAndStationary

/-- Self-transition matrix $P_{q/r} P_{r/q}$ for the post-replenishment distribution $\pi^q$. -/
noncomputable def directSelfQ (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ :=
  directRToQTransition q r N_sat m lam mu_LV T_mc * directQToRTransition q r N_sat lam

/-- Definitional formula for `directSelfQ`. -/
theorem directSelfQ_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    directSelfQ q r N_sat m lam mu_LV T_mc =
      directRToQTransition q r N_sat m lam mu_LV T_mc * directQToRTransition q r N_sat lam := by rfl

/-- Entrywise evaluation formula for `directSelfQ`. -/
@[simp, grind =]
theorem directSelfQ_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) (i j : Fin (q + r + 1)) :
    directSelfQ q r N_sat m lam mu_LV T_mc i j =
      (directRToQTransition q r N_sat m lam mu_LV T_mc *
        directQToRTransition q r N_sat lam) i j := by rfl

/-- Self-transition matrix $P_{r/q} P_{q/r}$ for the reorder-moment distribution $\pi^r$. -/
noncomputable def directSelfR (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ :=
  directQToRTransition q r N_sat lam * directRToQTransition q r N_sat m lam mu_LV T_mc

/-- Definitional formula for `directSelfR`. -/
theorem directSelfR_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    directSelfR q r N_sat m lam mu_LV T_mc =
      directQToRTransition q r N_sat lam * directRToQTransition q r N_sat m lam mu_LV T_mc := by rfl

/-- Entrywise evaluation formula for `directSelfR`. -/
@[simp, grind =]
theorem directSelfR_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) (i j : Fin (q + r + 1)) :
    directSelfR q r N_sat m lam mu_LV T_mc i j =
      (directQToRTransition q r N_sat lam *
        directRToQTransition q r N_sat m lam mu_LV T_mc) i j := by rfl

/-- `directSelfQ` is column-stochastic whenever `1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`, and
`0 < T_mc`. -/
theorem directSelfQ_mem_colStochastic (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directSelfQ q r N_sat m lam mu_LV T_mc ∈ Matrix.colStochastic ℝ (Fin (q + r + 1)) := by
  rw [directSelfQ_def]
  exact mul_mem (directRToQTransition_mem_colStochastic q r N_sat m hlam.le hmu hT)
    (directQToRTransition_mem_colStochastic q r N_sat hlam hN)

/-- `directSelfR` is column-stochastic whenever `1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`, and
`0 < T_mc`. -/
theorem directSelfR_mem_colStochastic (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directSelfR q r N_sat m lam mu_LV T_mc ∈ Matrix.colStochastic ℝ (Fin (q + r + 1)) := by
  rw [directSelfR_def]
  exact mul_mem (directQToRTransition_mem_colStochastic q r N_sat hlam hN)
    (directRToQTransition_mem_colStochastic q r N_sat m hlam.le hmu hT)

private lemma exists_col_pos_of_colStochastic {N : ℕ}
    {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin (N + 1))) (j : Fin (N + 1)) :
    ∃ i : Fin (N + 1), 0 < P i j := by
  by_contra hnot
  push Not at hnot
  have hsum := Matrix.sum_col_of_mem_colStochastic hP j
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hnot i]

/-- The transpose of `directSelfQ` is unichain whenever `1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`,
and `0 < T_mc`: row `⟨r, _⟩` (stock level `q`) is strictly positive across all columns. -/
theorem isUnichain_transpose_directSelfQ (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    (directSelfQ q r N_sat m lam mu_LV T_mc)ᵀ.IsUnichain := by
  have hS_col := directSelfQ_mem_colStochastic q r N_sat m hN hlam hmu hT
  have hQR_col := directQToRTransition_mem_colStochastic q r N_sat hlam hN
  have hRQ_col := directRToQTransition_mem_colStochastic q r N_sat m hlam.le hmu hT
  let x₀ : Fin (q + r + 1) := ⟨r, by omega⟩
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos hS_col x₀ 1 fun j ↦ ?_
  obtain ⟨a₀, ha₀⟩ := exists_col_pos_of_colStochastic hQR_col j
  rw [pow_one, directSelfQ_apply, Matrix.mul_apply]
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hRQ_col)
    (Matrix.nonneg_of_mem_colStochastic hQR_col)) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  exact mul_pos (directRToQTransition_row_q_pos q r N_sat m hN hlam hmu hT a₀) ha₀

/-- The transpose of `directSelfR` is unichain whenever `1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`,
and `0 < T_mc`. -/
theorem isUnichain_transpose_directSelfR (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    (directSelfR q r N_sat m lam mu_LV T_mc)ᵀ.IsUnichain := by
  have hS_col := directSelfR_mem_colStochastic q r N_sat m hN hlam hmu hT
  have hQR_col := directQToRTransition_mem_colStochastic q r N_sat hlam hN
  have hRQ_col := directRToQTransition_mem_colStochastic q r N_sat m hlam.le hmu hT
  let a₀ : Fin (q + r + 1) := ⟨r, by omega⟩
  obtain ⟨x₀, hx₀⟩ := exists_col_pos_of_colStochastic hQR_col a₀
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos hS_col x₀ 1 fun j ↦ ?_
  rw [pow_one, directSelfR_apply, Matrix.mul_apply]
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hQR_col)
    (Matrix.nonneg_of_mem_colStochastic hRQ_col)) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  exact mul_pos hx₀ (directRToQTransition_row_q_pos q r N_sat m hN hlam hmu hT j)

/-- Unique stationary post-replenishment distribution $\pi^q$ of `directSelfQ`. -/
noncomputable def directPiQ (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    Fin (q + r + 1) → ℝ :=
  colStochasticStationary (directSelfQ_mem_colStochastic q r N_sat m hN hlam hmu hT)
    (isUnichain_transpose_directSelfQ q r N_sat m hN hlam hmu hT)

/-- Definitional formula for `directPiQ`. -/
theorem directPiQ_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      colStochasticStationary (directSelfQ_mem_colStochastic q r N_sat m hN hlam hmu hT)
        (isUnichain_transpose_directSelfQ q r N_sat m hN hlam hmu hT) := by rfl

/-- Unique stationary reorder-moment distribution $\pi^r$ of `directSelfR`. -/
noncomputable def directPiR (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    Fin (q + r + 1) → ℝ :=
  colStochasticStationary (directSelfR_mem_colStochastic q r N_sat m hN hlam hmu hT)
    (isUnichain_transpose_directSelfR q r N_sat m hN hlam hmu hT)

/-- Definitional formula for `directPiR`. -/
theorem directPiR_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      colStochasticStationary (directSelfR_mem_colStochastic q r N_sat m hN hlam hmu hT)
        (isUnichain_transpose_directSelfR q r N_sat m hN hlam hmu hT) := by rfl

/-- `directPiQ` is a probability distribution on `Fin (q + r + 1)`. -/
theorem isProbDist_directPiQ (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    ProbabilityTheory.IsProbDist (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  rw [directPiQ_def]; exact isProbDist_colStochasticStationary _ _

/-- `directPiR` is a probability distribution on `Fin (q + r + 1)`. -/
theorem isProbDist_directPiR (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    ProbabilityTheory.IsProbDist (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  rw [directPiR_def]; exact isProbDist_colStochasticStationary _ _

/-- Self-transition eigenvector identity $\pi^q = (P_{q/r} P_{r/q}) \pi^q$. -/
theorem directPiQ_eq_mulVec (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      directSelfQ q r N_sat m lam mu_LV T_mc *ᵥ
        directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directPiQ_def]; exact (mulVec_colStochasticStationary _ _).symm

/-- Self-transition eigenvector identity $\pi^r = (P_{r/q} P_{q/r}) \pi^r$. -/
theorem directPiR_eq_mulVec (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      directSelfR q r N_sat m lam mu_LV T_mc *ᵥ
        directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directPiR_def]; exact (mulVec_colStochasticStationary _ _).symm

/-- Uniqueness of the stationary probability distribution $\pi^q$ for `directSelfQ`. -/
theorem eq_directPiQ_of_mulVec {q r N_sat m : ℕ} {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    {pi : Fin (q + r + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi)
    (hmul : directSelfQ q r N_sat m lam mu_LV T_mc *ᵥ pi = pi) :
    pi = directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directPiQ_def]; exact eq_colStochasticStationary_of_mulVec _ _ hpi hmul

/-- Uniqueness of the stationary probability distribution $\pi^r$ for `directSelfR`. -/
theorem eq_directPiR_of_mulVec {q r N_sat m : ℕ} {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    {pi : Fin (q + r + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi)
    (hmul : directSelfR q r N_sat m lam mu_LV T_mc *ᵥ pi = pi) :
    pi = directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directPiR_def]; exact eq_colStochasticStationary_of_mulVec _ _ hpi hmul

/-- Coupling identity $\pi^r = P_{r/q} \pi^q$. -/
theorem directQToR_mulVec_directPiQ (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directQToRTransition q r N_sat lam *ᵥ
        directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let P_rq := directQToRTransition q r N_sat lam
  have hQR_col := directQToRTransition_mem_colStochastic q r N_sat hlam hN
  have hpiq := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT)
  have hv_prob : ProbabilityTheory.IsProbDist (P_rq *ᵥ pi_q) :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hQR_col hpiq.1,
        (Matrix.sum_mulVec_of_mem_colStochastic hQR_col).trans hpiq.2⟩
  have hv_mul : directSelfR q r N_sat m lam mu_LV T_mc *ᵥ (P_rq *ᵥ pi_q) = P_rq *ᵥ pi_q := by
    calc
      directSelfR q r N_sat m lam mu_LV T_mc *ᵥ (P_rq *ᵥ pi_q)
          = P_rq *ᵥ (directSelfQ q r N_sat m lam mu_LV T_mc *ᵥ pi_q) := by
            simp only [directSelfR_def, directSelfQ_def, P_rq, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
      _ = P_rq *ᵥ pi_q := by rw [← directPiQ_eq_mulVec]
  exact eq_directPiR_of_mulVec hN hlam hmu hT hv_prob hv_mul

/-- Coupling identity $\pi^q = P_{q/r} \pi^r$. -/
theorem directRToQ_mulVec_directPiR (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ
        directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [← directQToR_mulVec_directPiQ q r N_sat m hN hlam hmu hT, Matrix.mulVec_mulVec,
    ← directSelfQ_def, ← directPiQ_eq_mulVec]

end DirectSelfAndStationary

/-! ### 2. Non-reordering period $\pi^{\mathrm{np}}, T^{\mathrm{np}}$ -/

section DirectNonReorder

/-- Relative state distribution $\pi^{\mathrm{np}, k} = C_r^+ (P_f C_r^+)^k \pi^q$ at time
step `k` during the non-reordering period. -/
noncomputable def directNonReorderStep (q r N_sat : ℕ) (lam : ℝ)
    (pi_q : Fin (q + r + 1) → ℝ) (k : ℕ) : Fin (q + r + 1) → ℝ :=
  stateDivPos (q + r) r *ᵥ
    ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q)

/-- Definitional formula for `directNonReorderStep`. -/
theorem directNonReorderStep_def (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ)
    (k : ℕ) :
    directNonReorderStep q r N_sat lam pi_q k =
      stateDivPos (q + r) r *ᵥ
        ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q) := by rfl

/-- Coordinate evaluation formula for `directNonReorderStep`. -/
@[simp, grind =]
theorem directNonReorderStep_apply (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ)
    (k : ℕ) (i : Fin (q + r + 1)) :
    directNonReorderStep q r N_sat lam pi_q k i =
      (stateDivPos (q + r) r *ᵥ
        ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q)) i := by rfl

/-- Unnormalized non-reordering state vector
$C_r^+ (I - P_f C_r^+)^{-1} \pi^q$. -/
noncomputable def directNonReorderUnnorm (q r N_sat : ℕ) (lam : ℝ)
    (pi_q : Fin (q + r + 1) → ℝ) : Fin (q + r + 1) → ℝ :=
  stateDivPos (q + r) r *ᵥ
    ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ pi_q)

/-- Definitional formula for `directNonReorderUnnorm`. -/
theorem directNonReorderUnnorm_def (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) :
    directNonReorderUnnorm q r N_sat lam pi_q =
      stateDivPos (q + r) r *ᵥ
        ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ pi_q) := by rfl

/-- Coordinate evaluation formula for `directNonReorderUnnorm`. -/
@[simp, grind =]
theorem directNonReorderUnnorm_apply (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ)
    (i : Fin (q + r + 1)) :
    directNonReorderUnnorm q r N_sat lam pi_q i =
      (stateDivPos (q + r) r *ᵥ
        ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ pi_q)) i := by rfl

/-- Expected non-reordering period duration $T^{\mathrm{np}}$ in units of $T_{\mathrm{mc}}$,
computed as the sum of entries of `directNonReorderUnnorm`. -/
noncomputable def directNonReorderDuration (q r N_sat : ℕ) (lam : ℝ)
    (pi_q : Fin (q + r + 1) → ℝ) : ℝ :=
  ∑ i : Fin (q + r + 1), directNonReorderUnnorm q r N_sat lam pi_q i

/-- Definitional formula for `directNonReorderDuration`. -/
theorem directNonReorderDuration_def (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) :
    directNonReorderDuration q r N_sat lam pi_q =
      ∑ i : Fin (q + r + 1), directNonReorderUnnorm q r N_sat lam pi_q i := by rfl

/-- Stationary state distribution $\pi^{\mathrm{np}}$ during the non-reordering period. -/
noncomputable def directPiNP (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) :
    Fin (q + r + 1) → ℝ :=
  (directNonReorderDuration q r N_sat lam pi_q)⁻¹ • directNonReorderUnnorm q r N_sat lam pi_q

/-- Definitional formula for `directPiNP`. -/
theorem directPiNP_def (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) :
    directPiNP q r N_sat lam pi_q =
      (directNonReorderDuration q r N_sat lam pi_q)⁻¹ •
        directNonReorderUnnorm q r N_sat lam pi_q := by rfl

/-- Coordinate evaluation formula for `directPiNP`. -/
theorem directPiNP_apply (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ)
    (i : Fin (q + r + 1)) :
    directPiNP q r N_sat lam pi_q i =
      (directNonReorderDuration q r N_sat lam pi_q)⁻¹ *
        directNonReorderUnnorm q r N_sat lam pi_q i := by rfl

/-- Entrywise nonnegativity of `directNonReorderStep` when `0 ≤ lam` and `0 ≤ pi_q`. -/
theorem directNonReorderStep_nonneg (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {pi_q : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_q i) (k : ℕ) (i : Fin (q + r + 1)) :
    0 ≤ directNonReorderStep q r N_sat lam pi_q k i := by
  let A := failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r
  have hA_nn : ∀ a b, 0 ≤ A a b := fun a b ↦ by
    dsimp only [A]
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (failureMatrix_nonneg (q + r) N_sat hlam a m) (stateDivPos_nonneg (q + r) r m b)
  have hpow_nn : ∀ k a b, 0 ≤ (A ^ k) a b := fun k ↦ by
    induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih a m) (hA_nn m b)
  rw [directNonReorderStep_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (stateDivPos_nonneg (q + r) r i m) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hpow_nn k m l) (hpi l)

/-- Infinite series expansion $\sum_{k=0}^\infty \pi^{\mathrm{np}, k} =
C_r^+ (I - P_f C_r^+)^{-1} \pi^q$ whenever `0 < lam` and `1 ≤ N_sat`. -/
theorem directNonReorderUnnorm_hasSum (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) (pi_q : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    HasSum (fun k : ℕ ↦ directNonReorderStep q r N_sat lam pi_q k i)
      (directNonReorderUnnorm q r N_sat lam pi_q i) := by
  have hsum := hasSum_sum fun m (_ : m ∈ Finset.univ) ↦
    (mulVec_inv_one_sub_failure_mul_stateDivPos_hasSum q r N_sat hlam hN pi_q m).mul_left
      (stateDivPos (q + r) r i m)
  have hterm : (fun k : ℕ ↦ ∑ m : Fin (q + r + 1), stateDivPos (q + r) r i m *
      ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q) m) =
      fun k : ℕ ↦ directNonReorderStep q r N_sat lam pi_q k i := by
    funext k; rw [directNonReorderStep_apply, Matrix.mulVec, dotProduct]
  have hlim : (∑ m : Fin (q + r + 1), stateDivPos (q + r) r i m *
      ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ pi_q) m) =
      directNonReorderUnnorm q r N_sat lam pi_q i := by
    rw [directNonReorderUnnorm_apply, Matrix.mulVec, dotProduct]
  rwa [hterm, hlim] at hsum

/-- Infinite series representation $T^{\mathrm{np}} = \sum_{k=0}^\infty \sum_i
\pi^{\mathrm{np}, k}_i$ whenever `0 < lam` and `1 ≤ N_sat`. -/
theorem directNonReorderDuration_hasSum (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) (pi_q : Fin (q + r + 1) → ℝ) :
    HasSum (fun k : ℕ ↦ ∑ i : Fin (q + r + 1), directNonReorderStep q r N_sat lam pi_q k i)
      (directNonReorderDuration q r N_sat lam pi_q) :=
  hasSum_sum fun i _ ↦ directNonReorderUnnorm_hasSum q r N_sat hlam hN pi_q i

/-- Entrywise nonnegativity of `directNonReorderUnnorm` when `0 < lam`, `1 ≤ N_sat`, and
`0 ≤ pi_q`. -/
theorem directNonReorderUnnorm_nonneg (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) {pi_q : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_q i)
    (i : Fin (q + r + 1)) :
    0 ≤ directNonReorderUnnorm q r N_sat lam pi_q i :=
  (directNonReorderUnnorm_hasSum q r N_sat hlam hN pi_q i).nonneg
    fun k ↦ directNonReorderStep_nonneg q r N_sat hlam.le hpi k i

/-- Nonnegativity of `directNonReorderDuration` when `0 < lam`, `1 ≤ N_sat`, and `0 ≤ pi_q`. -/
theorem directNonReorderDuration_nonneg (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) {pi_q : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_q i) :
    0 ≤ directNonReorderDuration q r N_sat lam pi_q :=
  Finset.sum_nonneg fun i _ ↦ directNonReorderUnnorm_nonneg q r N_sat hlam hN hpi i

/-- Strict positivity $T^{\mathrm{np}} > 0$ at `pi_q = directPiQ ...` whenever `1 ≤ q`,
`1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`, and `0 < T_mc`. -/
theorem directNonReorderDuration_pos {q : ℕ} (hq : 1 ≤ q) (r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    0 < directNonReorderDuration q r N_sat lam
      (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hex : ∃ i₀ : Fin (q + r + 1), r < stockLevel (q + r) i₀ ∧ 0 < pi_q i₀ := by
    by_contra hno
    push Not at hno
    have hCr_pos : stateDivPos (q + r) r *ᵥ pi_q = 0 := by
      ext i
      rw [stateDivPos_mulVec_apply, Pi.zero_apply]
      split_ifs with hi
      · exact le_antisymm (hno i hi) (hpiq.nonneg i)
      · rfl
    have hstep0 : ∀ k : ℕ, k ≠ 0 → directQToRStep q r N_sat lam pi_q k = 0 := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [directQToRStep_def, pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCr_pos,
        Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hstep_zero_eq : directQToRStep q r N_sat lam pi_q 0 = pi_q := by
      rw [directQToRStep_def, pow_zero, Matrix.one_mulVec]
      have hres := congr_arg (· *ᵥ pi_q) (stateDivPos_add_stateDivNeg (q + r) r)
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hCr_pos, zero_add] at hres
      exact hres
    have hpi_r_eq : directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT = pi_q := by
      rw [← directQToR_mulVec_directPiQ q r N_sat m hN hlam hmu hT]
      ext i
      have hs1 := directQToR_hasSum q r N_sat hlam hN pi_q i
      have hs2 : HasSum (fun k : ℕ ↦ directQToRStep q r N_sat lam pi_q k i)
          (directQToRStep q r N_sat lam pi_q 0 i) :=
        hasSum_single 0 fun k hk ↦ by rw [hstep0 k hk]; rfl
      rw [hstep_zero_eq] at hs2
      exact hs1.unique hs2
    let S : Finset (Fin (q + r + 1)) := Finset.univ.filter fun i ↦ 0 < pi_q i
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hle0 : ∀ i : Fin (q + r + 1), pi_q i ≤ 0 := fun i ↦ by
        by_contra hpos
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hpos⟩
        rw [hS_empty] at hmem
        exact Finset.notMem_empty i hmem
      linarith [Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) ↦ hle0 i), hpiq.sum_eq_one]
    obtain ⟨i_max, hi_max_mem, hi_max_top⟩ := S.exists_max_image (stockLevel (q + r)) hS_ne
    have hi_max_pos : 0 < pi_q i_max := (Finset.mem_filter.mp hi_max_mem).2
    have hM_le : stockLevel (q + r) i_max ≤ r := by
      by_contra hlt
      exact absurd hi_max_pos (not_lt.mpr (hno i_max (not_le.mp hlt)))
    let M : ℕ := stockLevel (q + r) i_max
    let i_next : Fin (q + r + 1) := stockIdx (q + r) ⟨M + q, by omega⟩
    have hi_next_level : stockLevel (q + r) i_next = M + q := by
      simp [i_next]
    have hi_next_zero : pi_q i_next = 0 := by
      refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hpiq.nonneg i_next)
      have hmem : i_next ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i_next, hpos⟩
      have hle := hi_max_top i_next hmem
      rw [hi_next_level] at hle
      omega
    have hi_next_le_r : (i_next : ℕ) ≤ r := by
      have hsub := stockLevel_eq_sub (q + r) i_next
      rw [hi_next_level] at hsub
      omega
    have hi_next_add : (⟨(i_next : ℕ) + q, by omega⟩ : Fin (q + r + 1)) = i_max := by
      ext
      have h1 := stockLevel_eq_sub (q + r) i_next
      have h2 := stockLevel_eq_sub (q + r) i_max
      rw [hi_next_level] at h1
      change (i_next : ℕ) + q = (i_max : ℕ)
      omega
    have hpow_pos : 0 < (failureMatrix (q + r) N_sat lam ^ (m + 1) *ᵥ pi_q) i_max := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg
        (Matrix.nonneg_of_mem_colStochastic
          (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam.le (m + 1)))
        (hpiq.nonneg j)) ⟨i_max, Finset.mem_univ i_max, ?_⟩
      exact mul_pos (failureMatrix_pow_diag_pos (q + r) N_sat hlam.le (m + 1) i_max) hi_max_pos
    have hPq_pos :
        0 < (replenishMatrix q r *ᵥ
          (failureMatrix (q + r) N_sat lam ^ (m + 1) *ᵥ pi_q)) i_next := by
      rw [replenishMatrix_mulVec_apply]
      simp only [hi_next_le_r, ↓reduceDIte, hi_next_add]
      have hfst : 0 ≤ if (i_next : ℕ) < q then
          (failureMatrix (q + r) N_sat lam ^ (m + 1) *ᵥ pi_q) i_next else 0 := by
        split_ifs
        · exact Matrix.nonneg_mulVec_of_mem_colStochastic
            (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam.le (m + 1)) hpiq.nonneg _
        · exact le_rfl
      linarith
    have hrho_pos : 0 < leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc m := by
      rw [leadTimeProb_of_ge mu_LV hT le_rfl]
      have hexp_lt : Real.exp (-(mu_LV * T_mc)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
      simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
      linarith
    have hstep_m_pos :
        0 < directRToQStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_q m i_next := by
      rw [directRToQStep_apply]
      exact mul_pos hrho_pos hPq_pos
    have hstep_nonneg : ∀ k : ℕ,
        0 ≤ directRToQStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_q k i_next := fun k ↦ by
      rw [directRToQStep_apply]
      refine mul_nonneg (leadTimeProb_nonneg hmu _ hT k) ?_
      exact Matrix.nonneg_mulVec_of_mem_colStochastic (replenishMatrix_mem_colStochastic q r)
        (Matrix.nonneg_mulVec_of_mem_colStochastic
          (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam.le (k + 1)) hpiq.nonneg) _
    have hs_r2q := directRToQ_hasSum q r N_sat m hlam.le hmu hT rfl pi_q i_next
    have hle_r2q :
        directRToQStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_q m i_next ≤
          (directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ pi_q) i_next :=
      (hs_r2q.summable.le_tsum m fun k _ ↦ hstep_nonneg k).trans_eq hs_r2q.tsum_eq
    have hmul_eq :
        (directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ pi_q) i_next = pi_q i_next := by
      conv_lhs => rw [← hpi_r_eq]
      exact congr_fun (directRToQ_mulVec_directPiR q r N_sat m hN hlam hmu hT) i_next
    linarith
  obtain ⟨i₀, hi₀_gt, hi₀_pos⟩ := hex
  have hstep0_pos : 0 < directNonReorderStep q r N_sat lam pi_q 0 i₀ := by
    rw [directNonReorderStep_apply, pow_zero, Matrix.one_mulVec, stateDivPos_mulVec_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hi₀_gt).elim]
    exact hi₀_pos
  have hs := directNonReorderUnnorm_hasSum q r N_sat hlam hN pi_q i₀
  have hle_unnorm :
      directNonReorderStep q r N_sat lam pi_q 0 i₀ ≤
        directNonReorderUnnorm q r N_sat lam pi_q i₀ :=
    (hs.summable.le_tsum 0 fun k _ ↦
      directNonReorderStep_nonneg q r N_sat hlam.le hpiq.nonneg k i₀).trans_eq hs.tsum_eq
  have hle_dur :
      directNonReorderUnnorm q r N_sat lam pi_q i₀ ≤
        directNonReorderDuration q r N_sat lam pi_q := by
    rw [directNonReorderDuration_def]
    exact Finset.single_le_sum (fun i _ ↦
      directNonReorderUnnorm_nonneg q r N_sat hlam hN hpiq.nonneg i) (Finset.mem_univ i₀)
  linarith

/-- `directPiNP` is a probability distribution whenever `0 < lam`, `1 ≤ N_sat`, `0 ≤ pi_q`,
and `0 < directNonReorderDuration q r N_sat lam pi_q`. -/
theorem isProbDist_directPiNP_of_pos {q r N_sat : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) {pi_q : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_q i)
    (hpos : 0 < directNonReorderDuration q r N_sat lam pi_q) :
    ProbabilityTheory.IsProbDist (directPiNP q r N_sat lam pi_q) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [directPiNP_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (directNonReorderUnnorm_nonneg q r N_sat hlam hN hpi i)
  · simp_rw [directPiNP_apply, ← Finset.mul_sum, ← directNonReorderDuration_def]
    exact inv_mul_cancel₀ hpos.ne'

/-- `directPiNP` evaluated at `directPiQ` is a probability distribution whenever `1 ≤ q`,
`1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`, and `0 < T_mc`. -/
theorem isProbDist_directPiNP {q : ℕ} (hq : 1 ≤ q) (r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    ProbabilityTheory.IsProbDist
      (directPiNP q r N_sat lam (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT)) :=
  isProbDist_directPiNP_of_pos hlam hN
    (isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT).nonneg
    (directNonReorderDuration_pos hq r N_sat m hN hlam hmu hT)

end DirectNonReorder

/-! ### 3. Waiting period $\pi^{\mathrm{wp}}, T^{\mathrm{wp}}$ and source erratum -/

section DirectWait

/-- Relative state distribution $\pi^{\mathrm{wp}, k}$ at time step `k` during the reorder
waiting period (`\pi^r` at `k = 0`, and $\rho_{k-1}^c P_f^k \pi^r$ for `1 ≤ k`). -/
noncomputable def directWaitStep (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) : Fin (q + r + 1) → ℝ :=
  if k = 0 then pi_r
  else leadTimeTailProb mu_LV T_LV T_mc (k - 1) • (failureMatrix (q + r) N_sat lam ^ k *ᵥ pi_r)

/-- Definitional formula for `directWaitStep`. -/
theorem directWaitStep_def (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) :
    directWaitStep q r N_sat lam mu_LV T_LV T_mc pi_r k =
      if k = 0 then pi_r
      else
        leadTimeTailProb mu_LV T_LV T_mc (k - 1) •
          (failureMatrix (q + r) N_sat lam ^ k *ᵥ pi_r) := by rfl

/-- Coordinate evaluation formula for `directWaitStep`. -/
@[simp, grind =]
theorem directWaitStep_apply (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) (i : Fin (q + r + 1)) :
    directWaitStep q r N_sat lam mu_LV T_LV T_mc pi_r k i =
      if k = 0 then pi_r i
      else
        leadTimeTailProb mu_LV T_LV T_mc (k - 1) *
          (failureMatrix (q + r) N_sat lam ^ k *ᵥ pi_r) i := by
  rw [directWaitStep_def]; split_ifs <;> simp

/-- Analytic unnormalized waiting-period state vector under $T_{\mathrm{LV}} = m T_{\mathrm{mc}}$:
$\bigl(\sum_{i=0}^m P_f^i + e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} P_f^{m+1}
(I - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} P_f)^{-1}\bigr) \pi^r$. -/
noncomputable def directWaitUnnorm (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) : Fin (q + r + 1) → ℝ :=
  (∑ i ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ i +
    (Real.exp (-(mu_LV * T_mc)) • (failureMatrix (q + r) N_sat lam ^ (m + 1) *
      (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ pi_r

/-- Definitional formula for `directWaitUnnorm`. -/
theorem directWaitUnnorm_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) :
    directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r =
      (∑ i ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ i +
        (Real.exp (-(mu_LV * T_mc)) • (failureMatrix (q + r) N_sat lam ^ (m + 1) *
          (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ pi_r := by rfl

/-- Coordinate evaluation formula for `directWaitUnnorm`. -/
@[simp, grind =]
theorem directWaitUnnorm_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i =
      ((∑ k ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ k +
        (Real.exp (-(mu_LV * T_mc)) • (failureMatrix (q + r) N_sat lam ^ (m + 1) *
          (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ
        pi_r) i := by rfl

/-- Expected waiting-period duration $T^{\mathrm{wp}}$ in units of $T_{\mathrm{mc}}$. -/
noncomputable def directWaitDuration (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) : ℝ :=
  ∑ i : Fin (q + r + 1), directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i

/-- Definitional formula for `directWaitDuration`. -/
theorem directWaitDuration_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) :
    directWaitDuration q r N_sat m lam mu_LV T_mc pi_r =
      ∑ i : Fin (q + r + 1), directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i := by rfl

/-- Stationary state distribution $\pi^{\mathrm{wp}}$ during the reorder waiting period. -/
noncomputable def directPiWP (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) : Fin (q + r + 1) → ℝ :=
  (directWaitDuration q r N_sat m lam mu_LV T_mc pi_r)⁻¹ •
    directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r

/-- Definitional formula for `directPiWP`. -/
theorem directPiWP_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) :
    directPiWP q r N_sat m lam mu_LV T_mc pi_r =
      (directWaitDuration q r N_sat m lam mu_LV T_mc pi_r)⁻¹ •
        directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r := by rfl

/-- Coordinate evaluation formula for `directPiWP`. -/
theorem directPiWP_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    directPiWP q r N_sat m lam mu_LV T_mc pi_r i =
      (directWaitDuration q r N_sat m lam mu_LV T_mc pi_r)⁻¹ *
        directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i := by rfl

private lemma leadTimeTailProb_nonneg {mu_LV T_LV T_mc : ℝ} (hmu : 0 < mu_LV)
    (hT_LV : 0 ≤ T_LV) (hT_mc : 0 < T_mc) (k : ℕ) :
    0 ≤ leadTimeTailProb mu_LV T_LV T_mc k := by
  have hsum := hasSum_leadTimeProb_one hmu hT_LV hT_mc
  have hle : ∑ i ∈ Finset.range (k + 1), leadTimeProb mu_LV T_LV T_mc i ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range (k + 1))
      fun i _ ↦ leadTimeProb_nonneg hmu T_LV hT_mc i
  rw [leadTimeTailProb_apply]
  linarith

/-- Entrywise nonnegativity of `directWaitStep` when `0 ≤ lam`, `0 < mu_LV`, `0 ≤ T_LV`,
`0 < T_mc`, and `0 ≤ pi_r`. -/
theorem directWaitStep_nonneg (q r N_sat : ℕ) {lam mu_LV T_LV T_mc : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (k : ℕ) (i : Fin (q + r + 1)) :
    0 ≤ directWaitStep q r N_sat lam mu_LV T_LV T_mc pi_r k i := by
  rw [directWaitStep_apply]
  split_ifs
  · exact hpi i
  · exact mul_nonneg (leadTimeTailProb_nonneg hmu hT_LV hT_mc (k - 1))
      (Matrix.nonneg_mulVec_of_mem_colStochastic
        (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam k) hpi i)

/-- Infinite series expansion $\sum_{k=0}^\infty \pi^{\mathrm{wp}, k} =
\mathrm{directWaitUnnorm}$ when $T_{\mathrm{LV}} = m T_{\mathrm{mc}}$, `0 ≤ lam`, `0 < mu_LV`,
and `0 < T_mc`. -/
theorem directWaitUnnorm_hasSum (q r N_sat m : ℕ) {lam mu_LV T_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hT : T_LV = (m : ℝ) * T_mc)
    (pi_r : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    HasSum (fun k : ℕ ↦ directWaitStep q r N_sat lam mu_LV T_LV T_mc pi_r k i)
      (directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i) := by
  subst hT
  set c : ℝ := Real.exp (-(mu_LV * T_mc))
  set P_f := failureMatrix (q + r) N_sat lam
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam
  have hprefix :
      ∑ k ∈ Finset.range (m + 1),
          directWaitStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_r k i =
        ((∑ k ∈ Finset.range (m + 1), P_f ^ k) *ᵥ pi_r) i := by
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [directWaitStep_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : k - 1 < m := by have := Finset.mem_range.mp hk; omega
      rw [ite_eq_right hk_pos.ne', leadTimeTailProb_of_lt mu_LV hT_mc hk1, one_mul]
  rw [← hasSum_nat_add_iff' (m + 1), hprefix]
  have hvec : ∀ l : Fin (q + r + 1),
      HasSum (fun j : ℕ ↦ ((c • P_f) ^ j *ᵥ pi_r) l) (((1 - c • P_f)⁻¹ *ᵥ pi_r) l) := fun l ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun r₀ _ ↦
      (hasSum_smul_pow_inv_one_sub_of_colStochastic hPf hc0 hc1 l r₀).mul_right (pi_r r₀)
  have hsum_scaled : HasSum
      (fun j : ℕ ↦ c * ∑ l : Fin (q + r + 1), (P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l)
      (c * ∑ l : Fin (q + r + 1), (P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l) :=
    (hasSum_sum fun l _ ↦ (hvec l).mul_left ((P_f ^ (m + 1)) i l)).mul_left c
  have hterm : (fun j : ℕ ↦ c * ∑ l : Fin (q + r + 1),
      (P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l) =
      fun j : ℕ ↦
        directWaitStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_r (j + (m + 1)) i := by
    funext j
    have hne : j + (m + 1) ≠ 0 := by omega
    have hsub : j + (m + 1) - 1 = j + m := by omega
    have htail : leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc (j + m) = c * c ^ j := by
      rw [leadTimeTailProb_of_ge mu_LV hT_mc (Nat.le_add_left m j)]
      have hexp : Real.exp (-(mu_LV * (((j + m + 1 - m : ℕ) : ℝ) * T_mc))) = c ^ (j + 1) := by
        dsimp [c]
        rw [← Real.exp_nat_mul, show j + m + 1 - m = j + 1 by omega]
        congr 1; push_cast; ring
      rw [hexp, pow_succ']
    have hpow : P_f ^ (j + (m + 1)) = P_f ^ (m + 1) * P_f ^ j := by
      rw [add_comm j (m + 1), pow_add]
    have hmul : ∑ l : Fin (q + r + 1), (P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l =
        (P_f ^ (m + 1) *ᵥ ((c • P_f) ^ j *ᵥ pi_r)) i := by rfl
    rw [directWaitStep_apply, ite_eq_right hne, hsub, htail, hmul, hpow, smul_pow,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    ring
  have hlim : c * ∑ l : Fin (q + r + 1), (P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l =
      directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i -
        ((∑ k ∈ Finset.range (m + 1), P_f ^ k) *ᵥ pi_r) i := by
    have hmul : ∑ l : Fin (q + r + 1), (P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l =
        (P_f ^ (m + 1) *ᵥ ((1 - c • P_f)⁻¹ *ᵥ pi_r)) i := by rfl
    rw [hmul, directWaitUnnorm_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    dsimp [c, P_f]; ring
  rwa [hterm, hlim] at hsum_scaled

/-- Infinite series expansion for `directWaitDuration` when `T_LV = m * T_mc`. -/
theorem directWaitDuration_hasSum (q r N_sat m : ℕ) {lam mu_LV T_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hT : T_LV = (m : ℝ) * T_mc)
    (pi_r : Fin (q + r + 1) → ℝ) :
    HasSum
      (fun k : ℕ ↦ ∑ i : Fin (q + r + 1), directWaitStep q r N_sat lam mu_LV T_LV T_mc pi_r k i)
      (directWaitDuration q r N_sat m lam mu_LV T_mc pi_r) :=
  hasSum_sum fun i _ ↦ directWaitUnnorm_hasSum q r N_sat m hlam hmu hT_mc hT pi_r i

/-- Entrywise nonnegativity of `directWaitUnnorm` when `0 ≤ lam`, `0 < mu_LV`, `0 < T_mc`, and
`0 ≤ pi_r`. -/
theorem directWaitUnnorm_nonneg (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i)
    (i : Fin (q + r + 1)) :
    0 ≤ directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i :=
  (directWaitUnnorm_hasSum q r N_sat m hlam hmu hT rfl pi_r i).nonneg fun k ↦
    directWaitStep_nonneg q r N_sat hlam hmu (mul_nonneg (Nat.cast_nonneg m) hT.le) hT hpi k i

private lemma waitDuration_sum_with_coeff (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) (α : ℝ) :
    ∑ i : Fin (q + r + 1),
        ((∑ k ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ k +
          (α • (failureMatrix (q + r) N_sat lam ^ (m + 1) *
            (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ pi_r) i =
      (m : ℝ) + 1 + α * (1 - Real.exp (-(mu_LV * T_mc)))⁻¹ := by
  let c : ℝ := Real.exp (-(mu_LV * T_mc))
  let P_f := failureMatrix (q + r) N_sat lam
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam
  have hPf_pow := failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam (m + 1)
  simp_rw [Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (m + 1), ∑ i : Fin (q + r + 1), (P_f ^ k *ᵥ pi_r) i = 1 :=
      fun k _ ↦ (Matrix.sum_mulVec_of_mem_colStochastic
        (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam k)).trans hpi.sum_eq_one
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp_rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Matrix.mulVec_mulVec]
    rw [Matrix.sum_mulVec_of_mem_colStochastic hPf_pow,
      sum_inv_one_sub_smul_mulVec hPf hc0 hc1 pi_r, hpi.sum_eq_one, mul_one]

/-- Exact closed form $T^{\mathrm{wp}} = m + (1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}})^{-1}$
for any probability distribution `pi_r` whenever `0 ≤ lam`, `0 < mu_LV`, and `0 < T_mc`. -/
theorem directWaitDuration_eq (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) :
    directWaitDuration q r N_sat m lam mu_LV T_mc pi_r =
      (m : ℝ) + (1 - Real.exp (-(mu_LV * T_mc)))⁻¹ := by
  have h1c : 1 - Real.exp (-(mu_LV * T_mc)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT)))).ne'
  rw [directWaitDuration_def]
  simp_rw [directWaitUnnorm_apply]
  rw [waitDuration_sum_with_coeff q r N_sat m hlam hmu hT hpi (Real.exp (-(mu_LV * T_mc)))]
  field_simp [h1c]
  ring

/-- Strict positivity $T^{\mathrm{wp}} > 0$ for any probability distribution `pi_r`. -/
theorem directWaitDuration_pos (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) :
    0 < directWaitDuration q r N_sat m lam mu_LV T_mc pi_r := by
  rw [directWaitDuration_eq q r N_sat m hlam hmu hT hpi]
  have h1c : 0 < 1 - Real.exp (-(mu_LV * T_mc)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT)))
  positivity

/-- `directPiWP` is a probability distribution whenever `0 ≤ lam`, `0 < mu_LV`, `0 < T_mc`, and
`IsProbDist pi_r`. -/
theorem isProbDist_directPiWP (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) :
    ProbabilityTheory.IsProbDist (directPiWP q r N_sat m lam mu_LV T_mc pi_r) := by
  have hpos := directWaitDuration_pos q r N_sat m hlam hmu hT hpi
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [directPiWP_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (directWaitUnnorm_nonneg q r N_sat m hlam hmu hT hpi.nonneg i)
  · simp_rw [directPiWP_apply, ← Finset.mul_sum, ← directWaitDuration_def]
    exact inv_mul_cancel₀ hpos.ne'

/-- Printed waiting-period unnormalized vector from Section 3 (line 371), using
`leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc 0` ($\rho_0^c$) instead of
`Real.exp (-(mu_LV * T_mc))` ($\rho_m^c$). -/
noncomputable def printedDirectWaitUnnorm (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) : Fin (q + r + 1) → ℝ :=
  (∑ i ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ i +
    (leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc 0 •
      (failureMatrix (q + r) N_sat lam ^ (m + 1) *
        (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ pi_r

/-- Definitional formula for `printedDirectWaitUnnorm`. -/
theorem printedDirectWaitUnnorm_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) :
    printedDirectWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r =
      (∑ i ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ i +
        (leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc 0 •
          (failureMatrix (q + r) N_sat lam ^ (m + 1) *
            (1 - Real.exp (-(mu_LV * T_mc)) •
              failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ pi_r := by rfl

/-- Coordinate evaluation formula for `printedDirectWaitUnnorm`. -/
@[simp, grind =]
theorem printedDirectWaitUnnorm_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    printedDirectWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i =
      ((∑ k ∈ Finset.range (m + 1), failureMatrix (q + r) N_sat lam ^ k +
        (leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc 0 •
          (failureMatrix (q + r) N_sat lam ^ (m + 1) *
            (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹))) *ᵥ
        pi_r) i := by rfl

/-- Erratum counterexample: whenever `1 ≤ m`, `0 ≤ lam`, `0 < mu_LV`, `0 < T_mc`, and
`IsProbDist pi_r`, the printed formula `printedDirectWaitUnnorm` has total coordinate sum equal to
`directWaitDuration ... + 1`, strictly exceeding `directWaitDuration`. -/
theorem printedDirectWaitUnnorm_sum_gt (q r N_sat : ℕ) {m : ℕ} (hm : 1 ≤ m) {lam mu_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) {pi_r : Fin (q + r + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) :
    ∑ i : Fin (q + r + 1), printedDirectWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i =
        directWaitDuration q r N_sat m lam mu_LV T_mc pi_r + 1 ∧
      directWaitDuration q r N_sat m lam mu_LV T_mc pi_r <
        ∑ i : Fin (q + r + 1), printedDirectWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i := by
  have heq :
      ∑ i : Fin (q + r + 1), printedDirectWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r i =
        directWaitDuration q r N_sat m lam mu_LV T_mc pi_r + 1 := by
    simp_rw [printedDirectWaitUnnorm_apply]
    rw [waitDuration_sum_with_coeff q r N_sat m hlam hmu hT hpi,
      leadTimeTailProb_of_lt mu_LV hT hm, one_mul,
      directWaitDuration_eq q r N_sat m hlam hmu hT hpi]
    ring
  exact ⟨heq, heq ▸ lt_add_one _⟩

end DirectWait

/-! ### 4. Combined stationary distribution $\pi^{\mathrm{dr}}$, cycle period, and $P(X < y)$ -/

section DirectCombined

/-- Overall stationary state distribution $\pi^{\mathrm{dr}}$ of the direct resupply $(r, q)$
strategy. -/
noncomputable def directPi (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    Fin (q + r + 1) → ℝ :=
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_r := directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let T_np := directNonReorderDuration q r N_sat lam pi_q
  let T_wp := directWaitDuration q r N_sat m lam mu_LV T_mc pi_r
  (T_np / (T_np + T_wp)) • directPiNP q r N_sat lam pi_q +
    (T_wp / (T_np + T_wp)) • directPiWP q r N_sat m lam mu_LV T_mc pi_r

/-- Definitional formula for `directPi`. -/
theorem directPi_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      (directNonReorderDuration q r N_sat lam
          (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) /
        (directNonReorderDuration q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitDuration q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT))) •
        directPiNP q r N_sat lam (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
      (directWaitDuration q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT) /
        (directNonReorderDuration q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitDuration q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT))) •
        directPiWP q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by rfl

/-- Coordinate evaluation formula for `directPi`. -/
theorem directPi_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    (i : Fin (q + r + 1)) :
    directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT i =
      (directNonReorderDuration q r N_sat lam
          (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) /
        (directNonReorderDuration q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitDuration q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT))) *
        directPiNP q r N_sat lam (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) i +
      (directWaitDuration q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT) /
        (directNonReorderDuration q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitDuration q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT))) *
        directPiWP q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT) i := by rfl

/-- Average replenishment cycle period $T_{\mathrm{cycle}}^{\mathrm{dr}} =
(T^{\mathrm{np}} + T^{\mathrm{wp}}) T_{\mathrm{mc}}$. -/
noncomputable def directCycleDuration (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) : ℝ :=
  (directNonReorderDuration q r N_sat lam (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
    directWaitDuration q r N_sat m lam mu_LV T_mc
      (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT)) * T_mc

/-- Definitional formula for `directCycleDuration`. -/
theorem directCycleDuration_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      (directNonReorderDuration q r N_sat lam
          (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directWaitDuration q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT)) * T_mc := by rfl

/-- Unnormalized representation of `directPi` as `(T_np + T_wp)⁻¹ • (unnorm_np + unnorm_wp)`. -/
theorem directPi_eq_inv_smul_add (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT =
      (directNonReorderDuration q r N_sat lam
          (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directWaitDuration q r N_sat m lam mu_LV T_mc
          (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT))⁻¹ •
        (directNonReorderUnnorm q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitUnnorm q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT)) := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_r := directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let u_np := directNonReorderUnnorm q r N_sat lam pi_q
  let u_wp := directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r
  let T_np := directNonReorderDuration q r N_sat lam pi_q
  let T_wp := directWaitDuration q r N_sat m lam mu_LV T_mc pi_r
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpir := isProbDist_directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hTnp_nn : 0 ≤ T_np := directNonReorderDuration_nonneg q r N_sat hlam hN hpiq.nonneg
  have hTwp_pos : 0 < T_wp := directWaitDuration_pos q r N_sat m hlam.le hmu hT hpir
  ext i
  rw [directPi_apply, directPiNP_apply, directPiWP_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hwp : (T_wp / (T_np + T_wp)) * (T_wp⁻¹ * u_wp i) = (T_np + T_wp)⁻¹ * u_wp i := by
    field_simp [hTwp_pos.ne']
  have hnp : (T_np / (T_np + T_wp)) * (T_np⁻¹ * u_np i) = (T_np + T_wp)⁻¹ * u_np i := by
    rcases eq_or_lt_of_le hTnp_nn with hzero | hpos
    · have hu0 : u_np i = 0 := by
        have hsum0 : ∑ j : Fin (q + r + 1), u_np j = 0 := hzero.symm
        exact Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ directNonReorderUnnorm_nonneg q r N_sat hlam hN hpiq.nonneg j) |>.mp hsum0
          i (Finset.mem_univ i)
      simp [← hzero, hu0]
    · field_simp [hpos.ne']
  rw [hnp, hwp, mul_add]

/-- `directPi` is a probability distribution on `Fin (q + r + 1)`. -/
theorem isProbDist_directPi (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    ProbabilityTheory.IsProbDist (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_r := directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let T_np := directNonReorderDuration q r N_sat lam pi_q
  let T_wp := directWaitDuration q r N_sat m lam mu_LV T_mc pi_r
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpir := isProbDist_directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hTnp_nn : 0 ≤ T_np := directNonReorderDuration_nonneg q r N_sat hlam hN hpiq.nonneg
  have hTwp_pos : 0 < T_wp := directWaitDuration_pos q r N_sat m hlam.le hmu hT hpir
  have htot_pos : 0 < T_np + T_wp := by linarith
  rw [directPi_eq_inv_smul_add, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htot_pos.le) (add_nonneg
      (directNonReorderUnnorm_nonneg q r N_sat hlam hN hpiq.nonneg i)
      (directWaitUnnorm_nonneg q r N_sat m hlam.le hmu hT hpir.nonneg i))
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    change (T_np + T_wp)⁻¹ * (T_np + T_wp) = 1
    exact inv_mul_cancel₀ htot_pos.ne'

/-- Strict positivity of `directCycleDuration`. -/
theorem directCycleDuration_pos (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    0 < directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directCycleDuration_def]
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpir := isProbDist_directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hTnp_nn := directNonReorderDuration_nonneg q r N_sat hlam hN hpiq.nonneg
  have hTwp_pos := directWaitDuration_pos q r N_sat m hlam.le hmu hT hpir
  exact mul_pos (by linarith) hT

/-- Probability $P(X < y) = \sum_{k=0}^{y-1} \pi_k$ that the stock level is strictly below `y`.
-/
def stockBelowProb (N : ℕ) (pi : Fin (N + 1) → ℝ) (y : ℕ) : ℝ :=
  ∑ k ∈ Finset.range y, if hk : k < N + 1 then pi (stockIdx N ⟨k, hk⟩) else 0

/-- Definitional formula for `stockBelowProb`. -/
theorem stockBelowProb_def :
    stockBelowProb = fun (N : ℕ) (pi : Fin (N + 1) → ℝ) (y : ℕ) ↦
      ∑ k ∈ Finset.range y, if hk : k < N + 1 then pi (stockIdx N ⟨k, hk⟩) else 0 := by rfl

/-- Evaluation formula for `stockBelowProb`. -/
@[simp, grind =]
theorem stockBelowProb_apply (N : ℕ) (pi : Fin (N + 1) → ℝ) (y : ℕ) :
    stockBelowProb N pi y =
      ∑ k ∈ Finset.range y, if hk : k < N + 1 then pi (stockIdx N ⟨k, hk⟩) else 0 := by rfl

/-- Equivalent filtered-sum form of `stockBelowProb` over `Fin (N + 1)`. -/
theorem stockBelowProb_eq_sum_filter (N : ℕ) (pi : Fin (N + 1) → ℝ) (y : ℕ) :
    stockBelowProb N pi y =
      ∑ i : Fin (N + 1), if stockLevel N i < y then pi i else 0 := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then pi (stockIdx N ⟨k, hk⟩) else 0
  have hbij :
      ∑ i : Fin (N + 1), (if stockLevel N i < y then pi i else 0) =
        ∑ k : Fin (N + 1), if (k : ℕ) < y then f k else 0 := by
    refine (Fintype.sum_bijective (stockIdx N) (stockIdx N).bijective _ _ fun k ↦ ?_).symm
    rw [stockLevel_stockIdx]
    simp only [f, k.isLt, ↓reduceDIte]
  rw [hbij, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < y then f k else 0)]
  have hL :
      (∑ k ∈ Finset.range (N + 1), if k < y then f k else 0) =
        ∑ k ∈ Finset.range (N + 1), if k ∈ Finset.range y then f k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.mem_range]
  have hR :
      (∑ k ∈ Finset.range y, f k) =
        ∑ k ∈ Finset.range y, if k ∈ Finset.range (N + 1) then f k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k < N + 1
    · simp [Finset.mem_range.mpr hk]
    · dsimp only [f]; simp [Finset.mem_range, hk]
  rw [stockBelowProb_apply, hL, hR, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]

/-- `stockBelowProb N pi 0 = 0`. -/
@[grind =]
theorem stockBelowProb_zero (N : ℕ) (pi : Fin (N + 1) → ℝ) :
    stockBelowProb N pi 0 = 0 := by
  simp [stockBelowProb_apply]

/-- Nonnegativity of `stockBelowProb` when `pi` is entrywise nonnegative. -/
theorem stockBelowProb_nonneg (N : ℕ) {pi : Fin (N + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi i) (y : ℕ) :
    0 ≤ stockBelowProb N pi y := by
  rw [stockBelowProb_apply]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hpi _; exact le_rfl]

/-- Upper bound `stockBelowProb N pi y ≤ 1` for any probability distribution `pi`. -/
theorem stockBelowProb_le_one (N : ℕ) {pi : Fin (N + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi)
    (y : ℕ) :
    stockBelowProb N pi y ≤ 1 := by
  rw [stockBelowProb_eq_sum_filter]
  calc
    ∑ i : Fin (N + 1), (if stockLevel N i < y then pi i else 0)
        ≤ ∑ i : Fin (N + 1), pi i :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hpi.nonneg i]
    _ = 1 := hpi.sum_eq_one

/-- Monotonicity of `stockBelowProb N pi` in the threshold `y` when `pi` is nonnegative. -/
theorem stockBelowProb_mono (N : ℕ) {pi : Fin (N + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi i) :
    Monotone (stockBelowProb N pi) := by
  intro y₁ y₂ hy
  rw [stockBelowProb_apply, stockBelowProb_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hy) fun k _ _ ↦ ?_
  split_ifs <;> [exact hpi _; exact le_rfl]

/-- `stockBelowProb N pi y = 1` whenever `N + 1 ≤ y` and `IsProbDist pi`. -/
theorem stockBelowProb_eq_one_of_le (N : ℕ) {pi : Fin (N + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi) {y : ℕ} (hy : N + 1 ≤ y) :
    stockBelowProb N pi y = 1 := by
  rw [stockBelowProb_eq_sum_filter]
  have hcongr :
      ∑ i : Fin (N + 1), (if stockLevel N i < y then pi i else 0) = ∑ i : Fin (N + 1), pi i :=
    Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦
      (h ((stockLevel_lt_succ N i).trans_le hy)).elim
  rw [hcongr, hpi.sum_eq_one]

end DirectCombined

end Papers.arxiv_2408_09250
