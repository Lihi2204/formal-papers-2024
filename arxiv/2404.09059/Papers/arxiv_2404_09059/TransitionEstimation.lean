module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Rayanne A. Luke, Anthony
   J. Kearsley, "Prevalence estimation methods for time-dependent antibody kinetics of infected
   and vaccinated individuals: a graph-theoretic approach", arXiv:2404.09059 (v1),
   https://arxiv.org/abs/2404.09059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09059.Defs
public import Papers.arxiv_2404_09059.ProbabilityModel
public import Papers.arxiv_2404_09059.MarkovChain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sequential Transition Matrix Estimation and Equivalence with Prevalence Estimation

Formalization of Section 4.4 (`sec:tran_est`) and the estimator equivalence noted in Section 5.1
of `arXiv:2404.09059v1` under standard Lean axioms: subdomain measurement probabilities expressed
via the first-column entries $H_{t,(k,1)} = \langle H_t \mathbf{e}_1, \mathbf{e}_k \rangle$, the
$3 \times 3$ sequential linear system for $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$, determinant
equivalence $\det(\text{transEstMat}) = \det(\mathbf{M}(1) - \mathbf{N}^*)$, recursive
transition-matrix estimators $\widehat{q}_N(k)$, $\widehat{H}_{k,(3,1)}$, $\widehat{H}_{k,(5,1)}$,
$\widehat{H}_{k,(2,1)}$, $\widehat{H}_{k,(4,1)}$, and algebraic equivalence with the Section 3.2
recursive prevalence estimators.

## Main declarations

- `Papers.«arxiv-2404.09059».multiStepTransCol1Entry`: first-column entry
  $H_{t,(k,1)} = \langle H_t \mathbf{e}_1, \mathbf{e}_k \rangle$ of the $t$-step transition matrix.
- `Papers.«arxiv-2404.09059».subdomainMeasProb_eq_multiStepTrans`: subdomain measurement
  probability expansion in terms of $q_N(T - 1)$, $H_{t,(3,1)}$, and $H_{t,(5,1)}$
  (Eqs. `eq:totalProb` and `eq:totalProbT1`).
- `Papers.«arxiv-2404.09059».transEstMat`, `Papers.«arxiv-2404.09059».det_transEstMat_eq`,
  `Papers.«arxiv-2404.09059».isUnit_transEstMat_iff`: $3 \times 3$ estimation matrix and
  determinant/invertibility equivalence with $\mathbf{M}(1) - \mathbf{N}^*$.
- `Papers.«arxiv-2404.09059».transCol1Vec`,
  `Papers.«arxiv-2404.09059».transEstMat_mulVec_transCol1Vec`,
  `Papers.«arxiv-2404.09059».transCol1Vec_eq_inv_mulVec`: $3 \times 3$ linear system and its
  inversion (Eqs. `eq:tranProbEst0` and `eq:tranProbEstT`).
- `Papers.«arxiv-2404.09059».estTransCol1Vec`,
  `Papers.«arxiv-2404.09059».estPrevInfectedEntry`,
  `Papers.«arxiv-2404.09059».estPrevVaccinatedEntry`: recursive transition-matrix estimators
  (Eqs. `eq:tranProbH2` and `eq:tranProbH4`).
- `Papers.«arxiv-2404.09059».estTransCol1Vec_eq_estIncVec`,
  `Papers.«arxiv-2404.09059».estPrevInfectedEntry_eq_estPrevVec`,
  `Papers.«arxiv-2404.09059».estPrevVaccinatedEntry_eq_estPrevVec`: equivalence with the
  Section 3.2 incidence and prevalence estimators and exact recovery under noiseless data.

## Source correspondence

- `main.tex`, Section 4.4 (`sec:tran_est`, lines 520--606,
  Eqs. `eq:totalProb`--`eq:tranProbH4`) and Section 5.1 (line 689).
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset Matrix

/-! ### First-column transition matrix entries and subdomain measurement probabilities -/

/-- First-column entry $H_{t,(k,1)} = \langle H_t \mathbf{e}_1, \mathbf{e}_k \rangle$ of the
$t$-step transition matrix $H_t$ (Section 4.4 of `arXiv:2404.09059v1`). -/
noncomputable def multiStepTransCol1Entry (fI fV : ℕ → ℝ) (t : ℕ) (k : Fin 5) : ℝ :=
  dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single k 1)

theorem multiStepTransCol1Entry_def (fI fV : ℕ → ℝ) (t : ℕ) (k : Fin 5) :
    multiStepTransCol1Entry fI fV t k =
      dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single k 1) := by
  unfold multiStepTransCol1Entry; rfl

@[simp]
theorem multiStepTransCol1Entry_eq_mulVec (fI fV : ℕ → ℝ) (t : ℕ) (k : Fin 5) :
    multiStepTransCol1Entry fI fV t k = (multiStepTransMat fI fV t *ᵥ initialNaiveVec) k := by
  rw [multiStepTransCol1Entry_def]
  simp [dotProduct, Pi.single_apply]

theorem multiStepTransCol1Entry_zero_eq_qN {fI fV : ℕ → ℝ} (hf : IsValidIncidence fI fV) (t : ℕ) :
    multiStepTransCol1Entry fI fV t 0 = qN fI fV t := by
  rw [multiStepTransCol1Entry_eq_mulVec]
  exact stateProb_naive_eq_qN hf t

theorem multiStepTransCol1Entry_one_eq_qIPrev {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (t : ℕ) :
    multiStepTransCol1Entry fI fV t 1 = qIPrev fI t := by
  rw [multiStepTransCol1Entry_eq_mulVec]
  exact stateProb_prevInfected_eq_qIPrev hf t

theorem multiStepTransCol1Entry_two_eq_fI {fI fV : ℕ → ℝ} (hf : IsValidIncidence fI fV) (t : ℕ) :
    multiStepTransCol1Entry fI fV t 2 = fI t := by
  rw [multiStepTransCol1Entry_eq_mulVec]
  exact stateProb_newInfected_eq_fI hf t

theorem multiStepTransCol1Entry_three_eq_qVPrev {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (t : ℕ) :
    multiStepTransCol1Entry fI fV t 3 = qVPrev fV t := by
  rw [multiStepTransCol1Entry_eq_mulVec]
  exact stateProb_prevVaccinated_eq_qVPrev hf t

theorem multiStepTransCol1Entry_four_eq_fV {fI fV : ℕ → ℝ} (hf : IsValidIncidence fI fV) (t : ℕ) :
    multiStepTransCol1Entry fI fV t 4 = fV t := by
  rw [multiStepTransCol1Entry_eq_mulVec]
  exact stateProb_newVaccinated_eq_fV hf t

/-- Initial boundary condition $H_{0,(2,1)} = 0$ for the previously infected transition entry
(Eq. `eq:tranProbH2`). -/
theorem multiStepTransCol1Entry_one_zero (fI fV : ℕ → ℝ) :
    multiStepTransCol1Entry fI fV 0 1 = 0 := by
  rw [multiStepTransCol1Entry_eq_mulVec, (stateProb_formula fI fV 0).2.1, range_zero, sum_empty]

/-- One-step recurrence $H_{t+1,(2,1)} = H_{t,(2,1)} + H_{t,(3,1)}$ (Eq. `eq:tranProbH2`). -/
theorem multiStepTransCol1Entry_one_succ (fI fV : ℕ → ℝ) (t : ℕ) :
    multiStepTransCol1Entry fI fV (t + 1) 1 =
      multiStepTransCol1Entry fI fV t 1 + multiStepTransCol1Entry fI fV t 2 := by
  simp only [multiStepTransCol1Entry_eq_mulVec, (stateProb_formula fI fV _).2.1,
    (stateProb_formula fI fV _).2.2.1, sum_range_succ]

/-- Cumulative sum identity $H_{k,(2,1)} = \sum_{\tau=0}^{k-1} H_{\tau,(3,1)}$
(Eq. `eq:tranProbH2`). -/
theorem multiStepTransCol1Entry_one_eq_sum (fI fV : ℕ → ℝ) (k : ℕ) :
    multiStepTransCol1Entry fI fV k 1 = ∑ τ ∈ range k, multiStepTransCol1Entry fI fV τ 2 := by
  induction k with
  | zero => exact multiStepTransCol1Entry_one_zero fI fV
  | succ k ih =>
    rw [multiStepTransCol1Entry_one_succ, ih, sum_range_succ]

/-- Initial boundary condition $H_{0,(4,1)} = 0$ for the previously vaccinated transition entry
(Eq. `eq:tranProbH4`). -/
theorem multiStepTransCol1Entry_three_zero (fI fV : ℕ → ℝ) :
    multiStepTransCol1Entry fI fV 0 3 = 0 := by
  rw [multiStepTransCol1Entry_eq_mulVec, (stateProb_formula fI fV 0).2.2.2.1, range_zero, sum_empty]

/-- One-step recurrence $H_{t+1,(4,1)} = H_{t,(4,1)} + H_{t,(5,1)}$ (Eq. `eq:tranProbH4`). -/
theorem multiStepTransCol1Entry_three_succ (fI fV : ℕ → ℝ) (t : ℕ) :
    multiStepTransCol1Entry fI fV (t + 1) 3 =
      multiStepTransCol1Entry fI fV t 3 + multiStepTransCol1Entry fI fV t 4 := by
  simp only [multiStepTransCol1Entry_eq_mulVec, (stateProb_formula fI fV _).2.2.2.1,
    (stateProb_formula fI fV _).2.2.2.2, sum_range_succ]

/-- Cumulative sum identity $H_{k,(4,1)} = \sum_{\tau=0}^{k-1} H_{\tau,(5,1)}$
(Eq. `eq:tranProbH4`). -/
theorem multiStepTransCol1Entry_three_eq_sum (fI fV : ℕ → ℝ) (k : ℕ) :
    multiStepTransCol1Entry fI fV k 3 = ∑ τ ∈ range k, multiStepTransCol1Entry fI fV τ 4 := by
  induction k with
  | zero => exact multiStepTransCol1Entry_three_zero fI fV
  | succ k ih =>
    rw [multiStepTransCol1Entry_three_succ, ih, sum_range_succ]

/-- Subdomain measurement probability expressed in terms of first-column entries of the multi-step
transition matrices $H_t$ (Eq. `eq:totalProb` of `arXiv:2404.09059v1`). -/
theorem subdomainMeasProb_eq_multiStepTrans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D : Set Ω) (T : ℕ) :
    subdomainTimeProb μ D (measDensity N R W fI fV) T =
      qNPrev fI fV T * subdomainProb μ D N +
        ∑ t ∈ range T, subdomainTimeProb μ D R (T - t) * multiStepTransCol1Entry fI fV t 2 +
        ∑ t ∈ range T, subdomainTimeProb μ D W (T - t) * multiStepTransCol1Entry fI fV t 4 := by
  rw [subdomainTimeProb_measDensity_eq_qNPrev_add hf hk hN hR hW D T]
  simp only [multiStepTransCol1Entry_two_eq_fI hf, multiStepTransCol1Entry_four_eq_fV hf]

/-- At $T = 0$, the subdomain measurement probability equals the naive subdomain probability
$Q_D(0) = N_D$. -/
theorem subdomainMeasProb_zero_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D : Set Ω) :
    subdomainTimeProb μ D (measDensity N R W fI fV) 0 = subdomainProb μ D N := by
  simp [subdomainMeasProb_eq_multiStepTrans hf hk hN hR hW D 0]

/-- At $T = 1$, $Q_D(1) = q_N(0) N_D + R_D(1) H_{0,(3,1)} + W_D(1) H_{0,(5,1)}$
(Eq. `eq:totalProbT1` of `arXiv:2404.09059v1`). -/
theorem subdomainMeasProb_one_eq_multiStepTrans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D : Set Ω) :
    subdomainTimeProb μ D (measDensity N R W fI fV) 1 =
      qN fI fV 0 * subdomainProb μ D N +
        subdomainTimeProb μ D R 1 * multiStepTransCol1Entry fI fV 0 2 +
        subdomainTimeProb μ D W 1 * multiStepTransCol1Entry fI fV 0 4 := by
  simp [subdomainMeasProb_eq_multiStepTrans hf hk hN hR hW D 1]

/-! ### $3 \times 3$ transition matrix estimation linear system and determinant equivalence -/

/-- $3 \times 3$ linear system matrix for sequential estimation of
$[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$ on subdomains $D_1, D_2$
(Eqs. `eq:tranProbEst0` and `eq:tranProbEstT` of `arXiv:2404.09059v1`). -/
noncomputable def transEstMat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![subdomainProb μ D₁ N, subdomainTimeProb μ D₁ R 1, subdomainTimeProb μ D₁ W 1;
     subdomainProb μ D₂ N, subdomainTimeProb μ D₂ R 1, subdomainTimeProb μ D₂ W 1;
     1, 1, 1]

theorem transEstMat_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) :
    transEstMat μ N R W D₁ D₂ =
      !![subdomainProb μ D₁ N, subdomainTimeProb μ D₁ R 1, subdomainTimeProb μ D₁ W 1;
         subdomainProb μ D₂ N, subdomainTimeProb μ D₂ R 1, subdomainTimeProb μ D₂ W 1;
         1, 1, 1] := by
  unfold transEstMat; rfl

/-- Determinant identity $\det(\text{transEstMat}) = \det(\mathbf{M}(1) - \mathbf{N}^*)$ linking
solvability of the $3 \times 3$ transition-matrix system in Section 4.4 with the $2 \times 2$
prevalence system in Section 3.2. -/
theorem det_transEstMat_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) :
    (transEstMat μ N R W D₁ D₂).det =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂).det := by
  rw [transEstMat_def, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.sub_apply, responseMat_apply,
    naiveMat_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- Invertibility equivalence between `transEstMat` and $\mathbf{M}(1) - \mathbf{N}^*$. -/
theorem isUnit_transEstMat_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) :
    IsUnit (transEstMat μ N R W D₁ D₂) ↔
      IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_transEstMat_eq]

/-- Unknown vector $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$ at time step $k$
(Eqs. `eq:tranProbEst0` and `eq:tranProbEstT` of `arXiv:2404.09059v1`). -/
noncomputable def transCol1Vec (fI fV : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![qN fI fV k, multiStepTransCol1Entry fI fV k 2, multiStepTransCol1Entry fI fV k 4]

theorem transCol1Vec_def (fI fV : ℕ → ℝ) (k : ℕ) :
    transCol1Vec fI fV k =
      ![qN fI fV k, multiStepTransCol1Entry fI fV k 2, multiStepTransCol1Entry fI fV k 4] := by
  unfold transCol1Vec; rfl

@[simp]
theorem transCol1Vec_zero_idx (fI fV : ℕ → ℝ) (k : ℕ) :
    transCol1Vec fI fV k 0 = qN fI fV k := by
  rw [transCol1Vec_def]; rfl

@[simp]
theorem transCol1Vec_one_idx (fI fV : ℕ → ℝ) (k : ℕ) :
    transCol1Vec fI fV k 1 = multiStepTransCol1Entry fI fV k 2 := by
  rw [transCol1Vec_def]; rfl

@[simp]
theorem transCol1Vec_two_idx (fI fV : ℕ → ℝ) (k : ℕ) :
    transCol1Vec fI fV k 2 = multiStepTransCol1Entry fI fV k 4 := by
  rw [transCol1Vec_def]; rfl

/-- Conservation relation $q_N(k) + H_{k,(3,1)} + H_{k,(5,1)} = q_N(k - 1)$ forming the third
row of the $3 \times 3$ estimation system. -/
theorem transCol1Vec_sum_eq_qNPrev {fI fV : ℕ → ℝ} (hf : IsValidIncidence fI fV) (k : ℕ) :
    transCol1Vec fI fV k 0 + transCol1Vec fI fV k 1 + transCol1Vec fI fV k 2 =
      qNPrev fI fV k := by
  simp only [transCol1Vec_zero_idx, transCol1Vec_one_idx, transCol1Vec_two_idx,
    multiStepTransCol1Entry_two_eq_fI hf, multiStepTransCol1Entry_four_eq_fV hf]
  exact (qNPrev_eq_qN_add fI fV k).symm

private lemma transEstMat_mulVec_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) (v : Fin 3 → ℝ) :
    (transEstMat μ N R W D₁ D₂ *ᵥ v) 0 =
      subdomainProb μ D₁ N * v 0 + subdomainTimeProb μ D₁ R 1 * v 1 +
        subdomainTimeProb μ D₁ W 1 * v 2 ∧
    (transEstMat μ N R W D₁ D₂ *ᵥ v) 1 =
      subdomainProb μ D₂ N * v 0 + subdomainTimeProb μ D₂ R 1 * v 1 +
        subdomainTimeProb μ D₂ W 1 * v 2 ∧
    (transEstMat μ N R W D₁ D₂ *ᵥ v) 2 = v 0 + v 1 + v 2 := by
  rw [transEstMat_def]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- $3 \times 3$ linear system relating $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$ to
subdomain measurement probabilities at step $k + 1$ and earlier transition entries
(Eq. `eq:tranProbEstT` of `arXiv:2404.09059v1` with $T = k + 1$). -/
theorem transEstMat_mulVec_transCol1Vec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D₁ D₂ : Set Ω) (k : ℕ) :
    transEstMat μ N R W D₁ D₂ *ᵥ transCol1Vec fI fV k =
      ![subdomainTimeProb μ D₁ (measDensity N R W fI fV) (k + 1) -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₁ R (k + 1 - t) * multiStepTransCol1Entry fI fV t 2 +
             subdomainTimeProb μ D₁ W (k + 1 - t) * multiStepTransCol1Entry fI fV t 4),
        subdomainTimeProb μ D₂ (measDensity N R W fI fV) (k + 1) -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₂ R (k + 1 - t) * multiStepTransCol1Entry fI fV t 2 +
             subdomainTimeProb μ D₂ W (k + 1 - t) * multiStepTransCol1Entry fI fV t 4),
        qNPrev fI fV k] := by
  have hm := transEstMat_mulVec_apply μ N R W D₁ D₂ (transCol1Vec fI fV k)
  have hsub : k + 1 - k = 1 := by omega
  ext i
  fin_cases i
  · dsimp
    rw [hm.1, subdomainMeasProb_eq_multiStepTrans hf hk hN hR hW D₁ (k + 1),
      sum_range_succ, sum_range_succ, hsub, qNPrev_succ]
    simp only [transCol1Vec_zero_idx, transCol1Vec_one_idx, transCol1Vec_two_idx, sum_add_distrib]
    ring
  · dsimp
    rw [hm.2.1, subdomainMeasProb_eq_multiStepTrans hf hk hN hR hW D₂ (k + 1),
      sum_range_succ, sum_range_succ, hsub, qNPrev_succ]
    simp only [transCol1Vec_zero_idx, transCol1Vec_one_idx, transCol1Vec_two_idx, sum_add_distrib]
    ring
  · dsimp
    rw [hm.2.2]
    exact transCol1Vec_sum_eq_qNPrev hf k

/-- Initial $3 \times 3$ linear system at $k = 0$ ($T = 1$, Eq. `eq:tranProbEst0` of
`arXiv:2404.09059v1`). -/
theorem transEstMat_mulVec_transCol1Vec_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D₁ D₂ : Set Ω) :
    transEstMat μ N R W D₁ D₂ *ᵥ transCol1Vec fI fV 0 =
      ![subdomainTimeProb μ D₁ (measDensity N R W fI fV) 1,
        subdomainTimeProb μ D₂ (measDensity N R W fI fV) 1,
        1] := by
  simp [transEstMat_mulVec_transCol1Vec hf hk hN hR hW D₁ D₂ 0]

/-- Inversion of the $3 \times 3$ linear system when `transEstMat` is invertible. -/
theorem transCol1Vec_eq_inv_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {D₁ D₂ : Set Ω}
    (hinv : IsUnit (transEstMat μ N R W D₁ D₂))
    (k : ℕ) :
    transCol1Vec fI fV k =
      (transEstMat μ N R W D₁ D₂)⁻¹ *ᵥ
        ![subdomainTimeProb μ D₁ (measDensity N R W fI fV) (k + 1) -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₁ R (k + 1 - t) * multiStepTransCol1Entry fI fV t 2 +
               subdomainTimeProb μ D₁ W (k + 1 - t) * multiStepTransCol1Entry fI fV t 4),
          subdomainTimeProb μ D₂ (measDensity N R W fI fV) (k + 1) -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₂ R (k + 1 - t) * multiStepTransCol1Entry fI fV t 2 +
               subdomainTimeProb μ D₂ W (k + 1 - t) * multiStepTransCol1Entry fI fV t 4),
          qNPrev fI fV k] := by
  rw [← transEstMat_mulVec_transCol1Vec hf hk hN hR hW D₁ D₂ k, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), Matrix.one_mulVec]

/-! ### Recursive transition-matrix estimators and equivalence with Section 3.2 estimators -/

/-- Recursive estimator $[\widehat{q}_N(k), \widehat{H}_{k,(3,1)}, \widehat{H}_{k,(5,1)}]^T$ of the
first-column transition matrix entries at time step $k$ from estimated subdomain measurement
probabilities $\widehat{\mathbf{Q}}(t + 1)$ (Eqs. `eq:tranProbEst0` and `eq:tranProbEstT` of
`arXiv:2404.09059v1`). -/
noncomputable def estTransCol1Vec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  let prevNaive : ℝ :=
    match k with
    | 0 => 1
    | m + 1 => estTransCol1Vec μ N R W D₁ D₂ Qhat m 0
  (transEstMat μ N R W D₁ D₂)⁻¹ *ᵥ
    ![Qhat (k + 1) 0 -
        ∑ t ∈ (range k).attach,
          (subdomainTimeProb μ D₁ R (k + 1 - t.1) *
              estTransCol1Vec μ N R W D₁ D₂ Qhat t.1 1 +
           subdomainTimeProb μ D₁ W (k + 1 - t.1) *
              estTransCol1Vec μ N R W D₁ D₂ Qhat t.1 2),
      Qhat (k + 1) 1 -
        ∑ t ∈ (range k).attach,
          (subdomainTimeProb μ D₂ R (k + 1 - t.1) *
              estTransCol1Vec μ N R W D₁ D₂ Qhat t.1 1 +
           subdomainTimeProb μ D₂ W (k + 1 - t.1) *
              estTransCol1Vec μ N R W D₁ D₂ Qhat t.1 2),
      prevNaive]
termination_by k
decreasing_by
  · exact Nat.lt_succ_self m
  · exact mem_range.mp t.2
  · exact mem_range.mp t.2
  · exact mem_range.mp t.2
  · exact mem_range.mp t.2

/-- Base case $[\widehat{q}_N(0), \widehat{H}_{0,(3,1)}, \widehat{H}_{0,(5,1)}]^T$
(Eq. `eq:tranProbEst0` of `arXiv:2404.09059v1`). -/
theorem estTransCol1Vec_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) :
    estTransCol1Vec μ N R W D₁ D₂ Qhat 0 =
      (transEstMat μ N R W D₁ D₂)⁻¹ *ᵥ ![Qhat 1 0, Qhat 1 1, 1] := by
  rw [estTransCol1Vec]
  simp

/-- Inductive step $[\widehat{q}_N(m + 1), \widehat{H}_{m+1,(3,1)}, \widehat{H}_{m+1,(5,1)}]^T$
(Eq. `eq:tranProbEstT` of `arXiv:2404.09059v1` with $T = m + 2$). -/
theorem estTransCol1Vec_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (m : ℕ) :
    estTransCol1Vec μ N R W D₁ D₂ Qhat (m + 1) =
      (transEstMat μ N R W D₁ D₂)⁻¹ *ᵥ
        ![Qhat (m + 2) 0 -
            ∑ t ∈ range (m + 1),
              (subdomainTimeProb μ D₁ R (m + 2 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₁ W (m + 2 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 2),
          Qhat (m + 2) 1 -
            ∑ t ∈ range (m + 1),
              (subdomainTimeProb μ D₂ R (m + 2 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₂ W (m + 2 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 2),
          estTransCol1Vec μ N R W D₁ D₂ Qhat m 0] := by
  rw [estTransCol1Vec]
  simp only [sum_attach (range (m + 1)) fun t ↦
    subdomainTimeProb μ D₁ R (m + 1 + 1 - t) * estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
      subdomainTimeProb μ D₁ W (m + 1 + 1 - t) * estTransCol1Vec μ N R W D₁ D₂ Qhat t 2,
    sum_attach (range (m + 1)) fun t ↦
    subdomainTimeProb μ D₂ R (m + 1 + 1 - t) * estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
      subdomainTimeProb μ D₂ W (m + 1 + 1 - t) * estTransCol1Vec μ N R W D₁ D₂ Qhat t 2]

/-- Estimator $\widehat{H}_{k,(2,1)} = \sum_{\tau=0}^{k-1} \widehat{H}_{\tau,(3,1)}$ of the
previously infected state probability at time step $k$ (Eq. `eq:tranProbH2` of
`arXiv:2404.09059v1`). -/
noncomputable def estPrevInfectedEntry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ τ ∈ range k, estTransCol1Vec μ N R W D₁ D₂ Qhat τ 1

/-- Estimator $\widehat{H}_{k,(4,1)} = \sum_{\tau=0}^{k-1} \widehat{H}_{\tau,(5,1)}$ of the
previously vaccinated state probability at time step $k$ (Eq. `eq:tranProbH4` of
`arXiv:2404.09059v1`). -/
noncomputable def estPrevVaccinatedEntry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ τ ∈ range k, estTransCol1Vec μ N R W D₁ D₂ Qhat τ 2

theorem estPrevInfectedEntry_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estPrevInfectedEntry μ N R W D₁ D₂ Qhat k =
      ∑ τ ∈ range k, estTransCol1Vec μ N R W D₁ D₂ Qhat τ 1 := by
  unfold estPrevInfectedEntry; rfl

theorem estPrevVaccinatedEntry_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat k =
      ∑ τ ∈ range k, estTransCol1Vec μ N R W D₁ D₂ Qhat τ 2 := by
  unfold estPrevVaccinatedEntry; rfl

@[simp]
theorem estPrevInfectedEntry_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) :
    estPrevInfectedEntry μ N R W D₁ D₂ Qhat 0 = 0 := by
  simp [estPrevInfectedEntry_def]

@[simp]
theorem estPrevVaccinatedEntry_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) :
    estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat 0 = 0 := by
  simp [estPrevVaccinatedEntry_def]

theorem estPrevInfectedEntry_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estPrevInfectedEntry μ N R W D₁ D₂ Qhat (k + 1) =
      estPrevInfectedEntry μ N R W D₁ D₂ Qhat k +
        estTransCol1Vec μ N R W D₁ D₂ Qhat k 1 := by
  simp [estPrevInfectedEntry_def, sum_range_succ]

theorem estPrevVaccinatedEntry_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat (k + 1) =
      estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat k +
        estTransCol1Vec μ N R W D₁ D₂ Qhat k 2 := by
  simp [estPrevVaccinatedEntry_def, sum_range_succ]

private lemma response_sub_naive_mulVec_estInc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (m t : ℕ) (i : Fin 2) :
    ((responseMat μ R W D₁ D₂ m - naiveMat μ N D₁ D₂) *ᵥ estIncVec μ N R W D₁ D₂ Qhat t) i =
      (subdomainTimeProb μ (if i = 0 then D₁ else D₂) R m -
        subdomainProb μ (if i = 0 then D₁ else D₂) N) *
          estIncVec μ N R W D₁ D₂ Qhat t 0 +
      (subdomainTimeProb μ (if i = 0 then D₁ else D₂) W m -
        subdomainProb μ (if i = 0 then D₁ else D₂) N) *
          estIncVec μ N R W D₁ D₂ Qhat t 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, responseMat_apply, naiveMat_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  split_ifs <;> rfl

private lemma estIncVec_linear_relation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂) *ᵥ estIncVec μ N R W D₁ D₂ Qhat k =
      Qhat (k + 1) - naiveVec μ N D₁ D₂ -
        ∑ t ∈ range k,
          (responseMat μ R W D₁ D₂ (k + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ
            estIncVec μ N R W D₁ D₂ Qhat t := by
  rw [estIncVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), Matrix.one_mulVec]

private lemma estNaivePrev_add_estIncVec (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estNaivePrev μ N R W D₁ D₂ Qhat k + estIncVec μ N R W D₁ D₂ Qhat k 0 +
        estIncVec μ N R W D₁ D₂ Qhat k 1 =
      match k with
      | 0 => 1
      | m + 1 => estNaivePrev μ N R W D₁ D₂ Qhat m := by
  cases k with
  | zero =>
    rw [estNaivePrev_def, estPrevVec_def]
    simp
    ring
  | succ m =>
    rw [estNaivePrev_def, estPrevVec_def]
    simp only [sum_range_succ, Finset.sum_apply]
    rw [estNaivePrev_def, estPrevVec_def]
    simp only [sum_range_succ, Finset.sum_apply]
    ring

private lemma row_eq_estInc_rhs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) (i : Fin 2) :
    let D := if i = 0 then D₁ else D₂
    subdomainProb μ D N * estNaivePrev μ N R W D₁ D₂ Qhat k +
      subdomainTimeProb μ D R 1 * estIncVec μ N R W D₁ D₂ Qhat k 0 +
      subdomainTimeProb μ D W 1 * estIncVec μ N R W D₁ D₂ Qhat k 1 =
    Qhat (k + 1) i -
      ∑ t ∈ range k,
        (subdomainTimeProb μ D R (k + 1 - t) * estIncVec μ N R W D₁ D₂ Qhat t 0 +
         subdomainTimeProb μ D W (k + 1 - t) * estIncVec μ N R W D₁ D₂ Qhat t 1) := by
  intro D
  have hlin := congr_fun (estIncVec_linear_relation hinv Qhat k) i
  simp only [Pi.sub_apply, Finset.sum_apply, naiveVec_apply,
    response_sub_naive_mulVec_estInc] at hlin
  have hnaive :
      estNaivePrev μ N R W D₁ D₂ Qhat k =
        1 - (∑ t ∈ range k, estIncVec μ N R W D₁ D₂ Qhat t 0) -
          estIncVec μ N R W D₁ D₂ Qhat k 0 -
          (∑ t ∈ range k, estIncVec μ N R W D₁ D₂ Qhat t 1) -
          estIncVec μ N R W D₁ D₂ Qhat k 1 := by
    rw [estNaivePrev_def, estPrevVec_def]
    simp only [sum_range_succ, Finset.sum_apply]
    ring
  have hnaive_sub :
      (if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N) =
        subdomainProb μ D N := by
    dsimp [D]
    split_ifs <;> rfl
  rw [hnaive_sub] at hlin
  rw [hnaive]
  simp only [sub_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hlin ⊢
  linarith

/-- Equivalence of the recursive $3 \times 3$ transition-matrix estimators
$\widehat{q}_N(k), \widehat{H}_{k,(3,1)}, \widehat{H}_{k,(5,1)}$ with the Section 3.2 prevalence
and incidence estimators $\widehat{q}_N(k), \widehat{f}_I(k), \widehat{f}_V(k)$
(Section 5.1 of `arXiv:2404.09059v1`). -/
theorem estTransCol1Vec_eq_estIncVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estTransCol1Vec μ N R W D₁ D₂ Qhat k 0 = estNaivePrev μ N R W D₁ D₂ Qhat k ∧
      estTransCol1Vec μ N R W D₁ D₂ Qhat k 1 = estIncVec μ N R W D₁ D₂ Qhat k 0 ∧
      estTransCol1Vec μ N R W D₁ D₂ Qhat k 2 = estIncVec μ N R W D₁ D₂ Qhat k 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hinv3 : IsUnit (transEstMat μ N R W D₁ D₂) :=
      (isUnit_transEstMat_iff μ N R W D₁ D₂).mpr hinv
    let v : Fin 3 → ℝ :=
      ![estNaivePrev μ N R W D₁ D₂ Qhat k,
        estIncVec μ N R W D₁ D₂ Qhat k 0,
        estIncVec μ N R W D₁ D₂ Qhat k 1]
    have hv0 : v 0 = estNaivePrev μ N R W D₁ D₂ Qhat k := rfl
    have hv1 : v 1 = estIncVec μ N R W D₁ D₂ Qhat k 0 := rfl
    have hv2 : v 2 = estIncVec μ N R W D₁ D₂ Qhat k 1 := rfl
    have hrow2_zero : k = 0 → v 0 + v 1 + v 2 = 1 := by
      intro hk0
      rw [hv0, hv1, hv2, estNaivePrev_add_estIncVec, hk0]
    have hrow2_succ :
        ∀ m, k = m + 1 → v 0 + v 1 + v 2 = estTransCol1Vec μ N R W D₁ D₂ Qhat m 0 := by
      intro m hkm
      rw [hv0, hv1, hv2, estNaivePrev_add_estIncVec, hkm]
      exact (ih m (by omega)).1.symm
    have hmv : transEstMat μ N R W D₁ D₂ *ᵥ v =
        ![Qhat (k + 1) 0 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₁ R (k + 1 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₁ W (k + 1 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 2),
          Qhat (k + 1) 1 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₂ R (k + 1 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₂ W (k + 1 - t) *
                  estTransCol1Vec μ N R W D₁ D₂ Qhat t 2),
          match k with
          | 0 => 1
          | m + 1 => estTransCol1Vec μ N R W D₁ D₂ Qhat m 0] := by
      have hm := transEstMat_mulVec_apply μ N R W D₁ D₂ v
      ext i
      fin_cases i
      · dsimp
        rw [hm.1, hv0, hv1, hv2]
        have hr0 := row_eq_estInc_rhs hinv Qhat k 0
        dsimp at hr0
        rw [hr0]
        congr 1
        refine sum_congr rfl fun t ht ↦ ?_
        have htk : t < k := mem_range.mp ht
        rw [(ih t htk).2.1, (ih t htk).2.2]
      · dsimp
        rw [hm.2.1, hv0, hv1, hv2]
        have hr1 := row_eq_estInc_rhs hinv Qhat k 1
        dsimp at hr1
        rw [hr1]
        congr 1
        refine sum_congr rfl fun t ht ↦ ?_
        have htk : t < k := mem_range.mp ht
        rw [(ih t htk).2.1, (ih t htk).2.2]
      · dsimp
        rw [hm.2.2]
        cases k with
        | zero => exact hrow2_zero rfl
        | succ m => exact hrow2_succ m rfl
    have hv_eq : v = estTransCol1Vec μ N R W D₁ D₂ Qhat k := by
      have hsol :
          v = (transEstMat μ N R W D₁ D₂)⁻¹ *ᵥ (transEstMat μ N R W D₁ D₂ *ᵥ v) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv3),
          Matrix.one_mulVec]
      rw [hsol, hmv]
      cases k with
      | zero =>
        rw [estTransCol1Vec_zero]
        simp
      | succ m =>
        rw [estTransCol1Vec_succ]
    refine ⟨?_, ?_, ?_⟩
    · exact (congr_fun hv_eq 0).symm
    · exact (congr_fun hv_eq 1).symm
    · exact (congr_fun hv_eq 2).symm

/-- Equivalence of the accumulated transition-matrix estimator $\widehat{H}_{T+1,(2,1)}$ with the
Section 3.2 cumulative infected prevalence estimator $\widehat{q}_I(T)$. -/
theorem estPrevInfectedEntry_eq_estPrevVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) :
    estPrevInfectedEntry μ N R W D₁ D₂ Qhat (T + 1) =
      estPrevVec μ N R W D₁ D₂ Qhat T 0 := by
  rw [estPrevInfectedEntry_def, estPrevVec_def, Finset.sum_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  exact (estTransCol1Vec_eq_estIncVec hinv Qhat t).2.1

/-- Equivalence of the accumulated transition-matrix estimator $\widehat{H}_{T+1,(4,1)}$ with the
Section 3.2 cumulative vaccinated prevalence estimator $\widehat{q}_V(T)$. -/
theorem estPrevVaccinatedEntry_eq_estPrevVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) :
    estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat (T + 1) =
      estPrevVec μ N R W D₁ D₂ Qhat T 1 := by
  rw [estPrevVaccinatedEntry_def, estPrevVec_def, Finset.sum_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  exact (estTransCol1Vec_eq_estIncVec hinv Qhat t).2.2

/-- Exact recovery of $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$ when $\widehat{\mathbf{Q}}(t + 1) =
\mathbf{Q}(t + 1)$ for all $t \le k$. -/
theorem estTransCol1Vec_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t ≤ k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estTransCol1Vec μ N R W D₁ D₂ Qhat k = transCol1Vec fI fV k := by
  have heq := estTransCol1Vec_eq_estIncVec hinv Qhat k
  have hnaive := estNaivePrev_of_exact hf hk hN hR hW hinv hQ
  have hinc := estIncVec_of_exact hf hk hN hR hW hinv hQ
  ext i
  fin_cases i
  · dsimp; rw [heq.1, hnaive]; rfl
  · dsimp; rw [heq.2.1, hinc, incVec_apply, transCol1Vec_one_idx,
      multiStepTransCol1Entry_two_eq_fI hf]
    simp only [↓reduceIte]
  · dsimp; rw [heq.2.2, hinc, incVec_apply, transCol1Vec_two_idx,
      multiStepTransCol1Entry_four_eq_fV hf]
    simp only [one_ne_zero, ↓reduceIte]

/-- Exact recovery of $H_{k,(2,1)} = q_I(k - 1)$ when $\widehat{\mathbf{Q}}(t + 1) =
\mathbf{Q}(t + 1)$ for all $t < k$. -/
theorem estPrevInfectedEntry_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t < k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estPrevInfectedEntry μ N R W D₁ D₂ Qhat k = multiStepTransCol1Entry fI fV k 1 := by
  rw [estPrevInfectedEntry_def, multiStepTransCol1Entry_one_eq_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have htk : t < k := mem_range.mp ht
  have hex := estTransCol1Vec_of_exact hf hk hN hR hW hinv
    (fun s hs ↦ hQ s (lt_of_le_of_lt hs htk))
  exact congr_fun hex 1

/-- Exact recovery of $H_{k,(4,1)} = q_V(k - 1)$ when $\widehat{\mathbf{Q}}(t + 1) =
\mathbf{Q}(t + 1)$ for all $t < k$. -/
theorem estPrevVaccinatedEntry_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t < k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estPrevVaccinatedEntry μ N R W D₁ D₂ Qhat k = multiStepTransCol1Entry fI fV k 3 := by
  rw [estPrevVaccinatedEntry_def, multiStepTransCol1Entry_three_eq_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have htk : t < k := mem_range.mp ht
  have hex := estTransCol1Vec_of_exact hf hk hN hR hW hinv
    (fun s hs ↦ hQ s (lt_of_le_of_lt hs htk))
  exact congr_fun hex 2

end Papers.arxiv_2404_09059
