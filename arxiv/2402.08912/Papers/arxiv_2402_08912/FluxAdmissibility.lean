module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2402_08912.DDGScheme

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# DDG Flux Admissibility, Hilbert Matrix Criterion, and Coercivity

This module formalizes Definition 1 (admissibility of the DDG diffusive numerical flux), Lemma 1
and Corollary 1 (the Rayleigh-quotient criterion and mesh-independent penalty bound), Lemma 2 (the
$\beta_1 = 0$ Hilbert-matrix spectral criterion), Lemma 3 (Galerkin orthogonality), and Lemma 4
(coercivity and unique discrete solvability in `dgSpace P k`) for `arXiv:2402.08912v1` under
standard Lean axioms. Compiling counterexamples for the source discrepancies below are formalized
in `Papers/arxiv_2402_08912/ErrataCounterexamples.lean`.

## Main declarations

- `Papers.arxiv_2402_08912.IsAdmissibleDDGFlux`, `ddgFluxRayleighSup`, `ddgFluxBoundConst`,
  `isAdmissibleDDGFlux_of_rayleigh_bound`, `exists_admissible_beta0`:
  Definition 1, Lemma 1, and Corollary 1.
- `Papers.arxiv_2402_08912.onesMatrix`, `hilbertOnesRayleighMax`,
  `hilbertOnesRayleighMax_eq_sq`, `isAdmissibleDDGFlux_zero_beta1_of_hilbert`:
  exact spectral-Rayleigh maximum $k^2$ of $H^{-1/2} O H^{-1/2}$ and repaired Lemma 2.
- `Papers.arxiv_2402_08912.ddgBilin_galerkin_orthogonality`, `ddgB2_add_ddgB3_self_ge`,
  `ddgBilin_coercive_of_admissible`, `ddgBilin_half_energyNormSq_le`,
  `existsUnique_isDDGSolution`:
  Lemma 3, Lemma 4 coercivity bounds (including the Shishkin penalty schedules), and discrete
  unique solvability.

## Source correspondence

- Section 3.2 (`\label{eq: K-1}`, `lines 324–432`): Definition 1, Lemma 1, Corollary 1, and Lemma 2.
- Section 3.3 (`\label{eq:energy norm 1}`, `lines 434–476`): Lemma 3 (Galerkin orthogonality) and
  Lemma 4 (coercivity).

## Formalization Notes

- In `\eqref{eq:A-1}` (`lines 303–304`), omitting boundary jump penalties at $j = 0, N$ violates
  Definition 1 and Lemma 4 on nonzero boundary jumps (disproved in `ErrataCounterexamples.lean`
  via `not_admissible_ddgDiffusiveFluxLiteral` and `not_coercive_ddgDiffusiveFluxLiteral`).
- In Lemma 2 (`\label{PPPPPP}`, `line 397`), the coefficient $1 / (4 \mu_1)$ is too small on
  general meshes (`not_isAdmissibleDDGFlux_hilbert_quarter_factor` in `ErrataCounterexamples.lean`
  at $k = 1, N = 4$); replacing $1 / (4 \mu_1)$ by $2 / \mu_1$ restores validity.
- In Lemma 4 (`\eqref{eq:energy norm 1}`, `line 470`), the coercivity constant $1$ fails on
  Shishkin meshes (`not_ddgBilin_ge_one_mul_energyNormSq` in `ErrataCounterexamples.lean`), whereas
  `min (1 - μ₁) μ₂` (or $1 / 2$ when $\beta_{0, j} \ge 4 C_{\mathrm{flux}}(k, \beta_1)$) holds;
  moreover, the literal schedule `\eqref{eq:Arrr-4}` loses coercivity for large $N$
  (`ddgBilin_neg_of_penaltyScheduleThm4Literal` in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ENNReal ContDiff Matrix

/-! ### 1. Definition 1, Lemma 1, and Corollary 1 -/

section Admissibility

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Admissibility of the DDG diffusive numerical flux (`Definition 1`):
there exist $\mu_1 \in (0, 1)$ and $\mu_2 \in (0, 1]$ such that for every $w_h \in V_h$,
$\mu_1 \sum_{j=1}^N \Vert w_h' \Vert_{I_j}^2 + \sum_{j=0}^N (\widehat{w_h}(x_j) [w_h]_j
  + [w_h]_j \{w_h'\}_j) \ge \mu_2 \sum_{j=0}^N [w_h]_j^2 / \Delta h_j$. -/
def IsAdmissibleDDGFlux (k : ℕ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) : Prop :=
  ∃ μ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ₂ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ wh : dgSpace P k,
      μ₁ * (∑ j : Fin N, cellNormSq P j (deriv wh.1)) +
          (∑ j : Fin (N + 1),
            (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P wh.1 j +
              nodeJump P wh.1 j * nodeAvg P (deriv wh.1) j)) ≥
        μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j

/-- Definitional unfolding of `IsAdmissibleDDGFlux`. -/
theorem isAdmissibleDDGFlux_def (k : ℕ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) :
    IsAdmissibleDDGFlux P k β0 β1 ↔
      ∃ μ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ₂ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ wh : dgSpace P k,
          μ₁ * (∑ j : Fin N, cellNormSq P j (deriv wh.1)) +
              (∑ j : Fin (N + 1),
                (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P wh.1 j +
                  nodeJump P wh.1 j * nodeAvg P (deriv wh.1) j)) ≥
            μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j := by rfl

@[simp, grind =] theorem isAdmissibleDDGFlux_iff (k : ℕ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) :
    IsAdmissibleDDGFlux P k β0 β1 ↔
      ∃ μ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ₂ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ wh : dgSpace P k,
          μ₁ * (∑ j : Fin N, cellNormSq P j (deriv wh.1)) +
              (∑ j : Fin (N + 1),
                (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P wh.1 j +
                  nodeJump P wh.1 j * nodeAvg P (deriv wh.1) j)) ≥
            μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j := by rfl

/-- Auxiliary interface flux term $A_j(w) = \{w'\}_j + \frac{\beta_1}{2} \Delta h_j [w'']_j$
at interior nodes and $\{w'\}_j$ at boundary nodes. -/
noncomputable def ddgFluxAuxTerm (β1 : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  nodeAvg P (deriv w) j +
    if 0 < j.val ∧ j.val < N then (β1 / 2) * P.minStep j * nodeJump P (deriv (deriv w)) j else 0
/-- Definitional unfolding of `ddgFluxAuxTerm`. -/
theorem ddgFluxAuxTerm_def (β1 : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) :
    ddgFluxAuxTerm P β1 w j = nodeAvg P (deriv w) j +
      if 0 < j.val ∧ j.val < N then (β1 / 2) * P.minStep j * nodeJump P (deriv (deriv w)) j
      else 0 := by rfl

/-- Exact algebraic decomposition of the interface pairing when `v = w`. -/
theorem ddgDiffusiveFlux_jump_identity (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ)
    (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 w j * nodeJump P w j + nodeJump P w j * nodeAvg P (deriv w) j =
      (β0 j / P.minStep j) * (nodeJump P w j) ^ 2 + 2 * ddgFluxAuxTerm P β1 w j * nodeJump P w j :=
  by rw [ddgDiffusiveFlux_def, ddgFluxAuxTerm_def]; split_ifs <;> ring

/-- Rayleigh numerator $\sum_{j=0}^N \Delta h_j A_j(w)^2$ in Lemma 1. -/
noncomputable def ddgFluxRayleighNum (β1 : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (N + 1), P.minStep j * (ddgFluxAuxTerm P β1 w j) ^ 2
/-- Definitional unfolding of `ddgFluxRayleighNum`. -/
theorem ddgFluxRayleighNum_def (β1 : ℝ) (w : ℝ → ℝ) :
    ddgFluxRayleighNum P β1 w =
      ∑ j : Fin (N + 1), P.minStep j * (ddgFluxAuxTerm P β1 w j) ^ 2 := by rfl
/-- Nonnegativity of `ddgFluxRayleighNum`. -/
theorem ddgFluxRayleighNum_nonneg (β1 : ℝ) (w : ℝ → ℝ) : 0 ≤ ddgFluxRayleighNum P β1 w :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.minStep_nonneg j) (sq_nonneg _)

/-- Set of Rayleigh quotients (including `0`) defining $M(k, \beta_1)$ in Lemma 1. -/
noncomputable def ddgFluxRayleighSet (k : ℕ) (β1 : ℝ) : Set ℝ :=
  insert 0 {r : ℝ | ∃ w : dgSpace P k, 0 < ∑ j : Fin N, cellNormSq P j (deriv w.1) ∧
    r = ddgFluxRayleighNum P β1 w.1 / ∑ j : Fin N, cellNormSq P j (deriv w.1)}
/-- Supremum $M(k, \beta_1)$ of the DDG flux Rayleigh quotient on `dgSpace P k`. -/
noncomputable def ddgFluxRayleighSup (k : ℕ) (β1 : ℝ) : ℝ := sSup (ddgFluxRayleighSet P k β1)

/-- Explicit mesh-independent upper bound $C_{\mathrm{flux}}(k, \beta_1)$ in Corollary 1. -/
noncomputable def ddgFluxBoundConst (k : ℕ) (β1 : ℝ) : ℝ :=
  4 * ((k : ℝ) + 1) ^ 2 + 2 * β1 ^ 2 * (polyDerivSupInvConst k) ^ 2

/-- Definitional unfolding of `ddgFluxBoundConst`. -/
theorem ddgFluxBoundConst_def (k : ℕ) (β1 : ℝ) :
    ddgFluxBoundConst k β1 =
      4 * ((k : ℝ) + 1) ^ 2 + 2 * β1 ^ 2 * (polyDerivSupInvConst k) ^ 2 := by rfl

/-- Strict positivity `0 < ddgFluxBoundConst k β1`. -/
theorem ddgFluxBoundConst_pos (k : ℕ) (β1 : ℝ) : 0 < ddgFluxBoundConst k β1 := by
  rw [ddgFluxBoundConst_def]; positivity

private lemma sum_node_adjacent_cell_bound (hNpos : 0 < N) (C : ℝ) (f : Fin N → ℝ)
    (g : Fin (N + 1) → ℝ)
    (hg : ∀ j : Fin (N + 1), g j ≤
      (if hj0 : j.val = 0 then 0 else C * f ⟨j.val - 1, by omega⟩) +
      (if hjN : j.val = N then 0 else C * f ⟨j.val, by omega⟩)) :
    ∑ j : Fin (N + 1), g j ≤ 2 * C * ∑ i : Fin N, f i := by
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hg j
  have h1 : ∀ j : Fin (N + 1), (if hj0 : j.val = 0 then 0 else C * f ⟨j.val - 1, by omega⟩) =
      if j.val = 0 then 0 else C * f ⟨min (j.val - 1) (N - 1), by omega⟩ := fun j ↦ by
    have := j.isLt; split_ifs; · rfl
    · congr 2; ext; simp; omega
  have h2 : ∀ j : Fin (N + 1), (if hjN : j.val = N then 0 else C * f ⟨j.val, by omega⟩) =
      if j.val = N then 0 else C * f ⟨min j.val (N - 1), by omega⟩ := fun j ↦ by
    have := j.isLt; split_ifs; · rfl
    · congr 2; ext; simp; omega
  simp_rw [h1, h2] at hsum; rw [Finset.sum_add_distrib] at hsum
  have hL : (∑ j : Fin (N + 1),
      if j.val = 0 then 0 else C * f ⟨min (j.val - 1) (N - 1), by omega⟩) =
      C * ∑ i : Fin N, f i := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]; simp only [Fin.val_zero, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := i.isLt
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; ext; simp; omega
  have hR : (∑ j : Fin (N + 1), if j.val = N then 0 else C * f ⟨min j.val (N - 1), by omega⟩) =
      C * ∑ i : Fin N, f i := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]; simp only [Fin.val_last, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt; simp only [Fin.val_castSucc, Nat.ne_of_lt hi, ↓reduceIte]
    congr 2; ext; simp; omega
  rw [hL, hR] at hsum; linarith

private lemma minStep_le_left_cell {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val ≤ N) :
    P.minStep j ≤ P.cellLen ⟨j.val - 1, by omega⟩ := by
  have h := P.minStep_le_left j
  have hext : P.extLen j.castSucc = P.cellLen ⟨j.val - 1, by omega⟩ := by
    rw [Partition1D.extLen_def]
    simp only [Fin.val_castSucc, show j.val ≠ 0 by omega, hjN, ↓reduceDIte]
  rwa [hext] at h

private lemma minStep_le_right_cell {j : Fin (N + 1)} (hjN : j.val < N) :
    P.minStep j ≤ P.cellLen ⟨j.val, hjN⟩ := by
  have h := P.minStep_le_right j
  rwa [show j.succ = (⟨j.val, hjN⟩ : Fin N).castSucc.succ by ext; simp, P.extLen_castSucc_succ] at h

private lemma minStep_mul_nodeAvg_deriv_sq_le_of_trace {k : ℕ} (w : dgSpace P k) (K : ℝ)
    (hR_sq : ∀ i : Fin N, (rightLim (deriv w.1) (P.node i.castSucc)) ^ 2 ≤
      K / P.cellLen i * cellNormSq P i (deriv w.1))
    (hL_sq : ∀ i : Fin N, (leftLim (deriv w.1) (P.node i.succ)) ^ 2 ≤
      K / P.cellLen i * cellNormSq P i (deriv w.1))
    (j : Fin (N + 1)) :
    P.minStep j * (nodeAvg P (deriv w.1) j) ^ 2 ≤
      (if hj0 : j.val = 0 then 0 else K * cellNormSq P ⟨j.val - 1, by omega⟩ (deriv w.1)) +
      (if hjN : j.val = N then 0 else K * cellNormSq P ⟨j.val, by omega⟩ (deriv w.1)) := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeAvg_zero, P.minStep_zero]
    simp only [Fin.val_zero, ↓reduceDIte, P.ne_zero_N.symm, zero_add]
    have hsq := hR_sq ⟨0, P.hN⟩
    change rightLim (deriv w.1) (P.node 0) ^ 2 ≤ _ at hsq; rw [P.node_zero] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (P.cellLen_nonneg _)).trans_eq
      (by field_simp [(P.cellLen_pos _).ne'])
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeAvg_last, P.minStep_last]
      simp only [Fin.val_last, P.ne_zero_N, ↓reduceDIte, add_zero]
      let iL : Fin N := ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩
      have hsq := hL_sq iL
      rw [show iL.succ = Fin.last N by ext; simp [iL]; omega, P.node_last] at hsq
      exact (mul_le_mul_of_nonneg_left hsq (P.cellLen_nonneg _)).trans_eq
        (by field_simp [(P.cellLen_pos iL).ne']; dsimp only [iL]; ring)
    · have hp : 0 < j.val := by omega
      have hl : j.val < N := by omega
      let iL : Fin N := ⟨j.val - 1, by omega⟩; let iR : Fin N := ⟨j.val, hl⟩
      rw [nodeAvg_interior P _ hp hl]; simp only [hj0, hjN, ↓reduceDIte]
      have hsqL := hL_sq iL; rw [show iL.succ = j by ext; simp [iL]; omega] at hsqL
      have hsqR := hR_sq iR; rw [show iR.castSucc = j by ext; simp [iR]] at hsqR
      have hL_bd : P.minStep j * (leftLim (deriv w.1) (P.node j)) ^ 2 ≤
          K * cellNormSq P iL (deriv w.1) :=
        (mul_le_mul (minStep_le_left_cell P hp (by omega)) hsqL (sq_nonneg _)
          (P.cellLen_nonneg iL)).trans_eq (by field_simp [(P.cellLen_pos iL).ne']; dsimp [iL]; ring)
      have hR_bd : P.minStep j * (rightLim (deriv w.1) (P.node j)) ^ 2 ≤
          K * cellNormSq P iR (deriv w.1) :=
        (mul_le_mul (minStep_le_right_cell P hl) hsqR (sq_nonneg _)
          (P.cellLen_nonneg iR)).trans_eq (by field_simp [(P.cellLen_pos iR).ne']; dsimp [iR]; ring)
      nlinarith [sq_nonneg (rightLim (deriv w.1) (P.node j) - leftLim (deriv w.1) (P.node j)),
        P.minStep_nonneg j]

private lemma minStep_mul_nodeAvg_deriv_sq_le {k : ℕ} (w : dgSpace P k) (j : Fin (N + 1)) :
    P.minStep j * (nodeAvg P (deriv w.1) j) ^ 2 ≤
      (if hj0 : j.val = 0 then 0 else
        ((k : ℝ) + 1) ^ 2 * cellNormSq P ⟨j.val - 1, by omega⟩ (deriv w.1)) +
      (if hjN : j.val = N then 0 else
        ((k : ℝ) + 1) ^ 2 * cellNormSq P ⟨j.val, by omega⟩ (deriv w.1)) :=
  minStep_mul_nodeAvg_deriv_sq_le_of_trace P w (((k : ℝ) + 1) ^ 2)
    (rightLim_deriv_dgSpace_sq_le P w) (leftLim_deriv_dgSpace_sq_le P w) j

private lemma minStep_cube_mul_deriv_deriv_sq_le {k : ℕ} (w : dgSpace P k) {j : Fin (N + 1)}
    {i : Fin N} (hmin : P.minStep j ≤ P.cellLen i) {val : ℝ}
    (hval : |val| ≤ polyDerivSupInvConst k * (P.cellLen i) ^ (-(3 / 2 : ℝ)) *
      cellNorm P i (deriv w.1)) :
    P.minStep j ^ 3 * val ^ 2 ≤ (polyDerivSupInvConst k) ^ 2 * cellNormSq P i (deriv w.1) := by
  have hh := P.cellLen_pos i
  have h3 : (P.cellLen i) ^ (3 : ℝ) = (P.cellLen i) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hval_sq : val ^ 2 ≤ (polyDerivSupInvConst k) ^ 2 * (P.cellLen i)⁻¹ ^ 3 *
      cellNormSq P i (deriv w.1) := by
    calc val ^ 2 = |val| ^ 2 := (sq_abs val).symm
      _ ≤ (polyDerivSupInvConst k * (P.cellLen i) ^ (-(3 / 2 : ℝ)) *
            cellNorm P i (deriv w.1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hval 2
      _ = (polyDerivSupInvConst k) ^ 2 * ((P.cellLen i) ^ (-(3 / 2 : ℝ))) ^ 2 *
            cellNormSq P i (deriv w.1) := by rw [mul_pow, mul_pow, cellNorm_sq]
      _ = (polyDerivSupInvConst k) ^ 2 * (P.cellLen i)⁻¹ ^ 3 * cellNormSq P i (deriv w.1) := by
          rw [← Real.rpow_natCast ((P.cellLen i) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hh.le,
            show (-(3 / 2 : ℝ)) * (2 : ℕ) = (-3 : ℝ) by norm_num, Real.rpow_neg hh.le, h3,
            ← inv_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (P.minStep_nonneg j) hmin 3) hval_sq (sq_nonneg _)
    (by positivity)).trans_eq (by field_simp [hh.ne'])

/-- Uniform mesh-independent numerator bound for `ddgFluxRayleighNum` on `dgSpace P k`. -/
theorem ddgFluxRayleighNum_le_ddgFluxBoundConst_mul (k : ℕ) (β1 : ℝ) (w : dgSpace P k) :
    ddgFluxRayleighNum P β1 w.1 ≤
      ddgFluxBoundConst k β1 * ∑ j : Fin N, cellNormSq P j (deriv w.1) := by
  rw [ddgFluxRayleighNum_def]
  let C0 : ℝ := 2 * ((k : ℝ) + 1) ^ 2 + β1 ^ 2 * (polyDerivSupInvConst k) ^ 2
  have hterm : ∀ j : Fin (N + 1), P.minStep j * (ddgFluxAuxTerm P β1 w.1 j) ^ 2 ≤
      (if hj0 : j.val = 0 then 0 else C0 * cellNormSq P ⟨j.val - 1, by omega⟩ (deriv w.1)) +
      (if hjN : j.val = N then 0 else C0 * cellNormSq P ⟨j.val, by omega⟩ (deriv w.1)) := by
    intro j; rw [ddgFluxAuxTerm_def]
    by_cases hji : 0 < j.val ∧ j.val < N
    · obtain ⟨hp, hl⟩ := hji
      have hj0 : j.val ≠ 0 := by omega
      have hjN : j.val ≠ N := by omega
      simp only [hp, hl, and_self, ↓reduceIte, hj0, hjN, ↓reduceDIte]
      have hsq_split : (nodeAvg P (deriv w.1) j +
          (β1 / 2) * P.minStep j * nodeJump P (deriv (deriv w.1)) j) ^ 2 ≤
          2 * (nodeAvg P (deriv w.1) j) ^ 2 +
            (1 / 2 : ℝ) * β1 ^ 2 * (P.minStep j * nodeJump P (deriv (deriv w.1)) j) ^ 2 := by
        nlinarith [sq_nonneg (nodeAvg P (deriv w.1) j -
          (β1 / 2) * P.minStep j * nodeJump P (deriv (deriv w.1)) j)]
      have havg := minStep_mul_nodeAvg_deriv_sq_le P w j; simp only [hj0, hjN, ↓reduceDIte] at havg
      let iL : Fin N := ⟨j.val - 1, by omega⟩; let iR : Fin N := ⟨j.val, hl⟩
      have hbdL := minStep_cube_mul_deriv_deriv_sq_le P w (minStep_le_left_cell P hp (by omega))
        (by simpa [show iL.succ = j by ext; simp [iL]; omega] using
          abs_leftLim_deriv_deriv_dgSpace_le P w iL)
      have hbdR := minStep_cube_mul_deriv_deriv_sq_le P w (minStep_le_right_cell P hl)
        (by simpa [show iR.castSucc = j by ext; simp [iR]] using
          abs_rightLim_deriv_deriv_dgSpace_le P w iR)
      have hjmp_sq : P.minStep j * (P.minStep j * nodeJump P (deriv (deriv w.1)) j) ^ 2 ≤
          2 * (polyDerivSupInvConst k) ^ 2 *
            (cellNormSq P iL (deriv w.1) + cellNormSq P iR (deriv w.1)) := by
        rw [nodeJump_interior P _ hp hl, show P.minStep j * (P.minStep j *
            (rightLim (deriv (deriv w.1)) (P.node j) -
              leftLim (deriv (deriv w.1)) (P.node j))) ^ 2 =
            P.minStep j ^ 3 * (rightLim (deriv (deriv w.1)) (P.node j) -
              leftLim (deriv (deriv w.1)) (P.node j)) ^ 2 by ring]
        nlinarith [sq_nonneg (rightLim (deriv (deriv w.1)) (P.node j) +
          leftLim (deriv (deriv w.1)) (P.node j)), pow_nonneg (P.minStep_nonneg j) 3]
      calc P.minStep j * (nodeAvg P (deriv w.1) j +
            (β1 / 2) * P.minStep j * nodeJump P (deriv (deriv w.1)) j) ^ 2
          ≤ 2 * (P.minStep j * (nodeAvg P (deriv w.1) j) ^ 2) + ((1 / 2 : ℝ) * β1 ^ 2) *
              (P.minStep j * (P.minStep j * nodeJump P (deriv (deriv w.1)) j) ^ 2) := by
            nlinarith [P.minStep_nonneg j]
        _ ≤ C0 * cellNormSq P iL (deriv w.1) + C0 * cellNormSq P iR (deriv w.1) := by
            have := mul_le_mul_of_nonneg_left hjmp_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * β1 ^ 2)
            dsimp [C0]; linarith
    · simp only [hji, ↓reduceIte, add_zero]
      have hle : ∀ i : Fin N, ((k : ℝ) + 1) ^ 2 * cellNormSq P i (deriv w.1) ≤
          C0 * cellNormSq P i (deriv w.1) := fun i ↦ mul_le_mul_of_nonneg_right
        (by dsimp [C0]; nlinarith [sq_nonneg (β1 * polyDerivSupInvConst k)])
        (cellNormSq_nonneg P i _)
      refine (minStep_mul_nodeAvg_deriv_sq_le P w j).trans (add_le_add ?_ ?_)
      · split_ifs
        · exact le_rfl
        · exact hle _
      · split_ifs
        · exact le_rfl
        · exact hle _
  exact (sum_node_adjacent_cell_bound P.hN C0 (fun i ↦ cellNormSq P i (deriv w.1)) _ hterm).trans_eq
    (by rw [ddgFluxBoundConst_def]; dsimp [C0]; ring)

/-- `ddgFluxRayleighSet P k β1` is bounded above by `ddgFluxBoundConst k β1`. -/
theorem bddAbove_ddgFluxRayleighSet (k : ℕ) (β1 : ℝ) : BddAbove (ddgFluxRayleighSet P k β1) :=
  ⟨ddgFluxBoundConst k β1, by
    rintro r (rfl | ⟨w, hpos, rfl⟩)
    · exact (ddgFluxBoundConst_pos k β1).le
    · exact (div_le_iff₀ hpos).mpr (ddgFluxRayleighNum_le_ddgFluxBoundConst_mul P k β1 w)⟩

/-- **Corollary 1 (Rayleigh supremum bound)**: `ddgFluxRayleighSup P k β1 ≤ ddgFluxBoundConst k β1`
on every partition `P`. -/
theorem ddgFluxRayleighSup_le_ddgFluxBoundConst (k : ℕ) (β1 : ℝ) :
    ddgFluxRayleighSup P k β1 ≤ ddgFluxBoundConst k β1 :=
  csSup_le ⟨0, Or.inl rfl⟩ <| by
    rintro r (rfl | ⟨w, hpos, rfl⟩)
    · exact (ddgFluxBoundConst_pos k β1).le
    · exact (div_le_iff₀ hpos).mpr (ddgFluxRayleighNum_le_ddgFluxBoundConst_mul P k β1 w)

/-- Nonnegativity `0 ≤ ddgFluxRayleighSup P k β1`. -/
theorem ddgFluxRayleighSup_nonneg (k : ℕ) (β1 : ℝ) : 0 ≤ ddgFluxRayleighSup P k β1 :=
  le_csSup (bddAbove_ddgFluxRayleighSet P k β1) (Or.inl rfl)

/-- Fundamental Rayleigh-quotient inequality on `dgSpace P k`:
`ddgFluxRayleighNum P β1 w.1 ≤ ddgFluxRayleighSup P k β1 * ∑ j, cellNormSq P j (deriv w.1)`. -/
theorem ddgFluxRayleighNum_le_sup_mul (k : ℕ) (β1 : ℝ) (w : dgSpace P k) :
    ddgFluxRayleighNum P β1 w.1 ≤
      ddgFluxRayleighSup P k β1 * ∑ j : Fin N, cellNormSq P j (deriv w.1) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg P j (deriv w.1)) with h0 | hp
  · have hle := ddgFluxRayleighNum_le_ddgFluxBoundConst_mul P k β1 w
    rw [← h0, mul_zero] at hle ⊢; exact hle
  · exact (div_le_iff₀ hp).mp (le_csSup (bddAbove_ddgFluxRayleighSet P k β1)
      (Or.inr ⟨w, hp, rfl⟩))

private lemma two_mul_aux_mul_jump_add_penalty_ge {α h β : ℝ} (A J : ℝ)
    (hα : 0 < α) (hh : 0 < h) (hβ : α ≤ β) :
    -(h / α) * A ^ 2 ≤ (β / h) * J ^ 2 + 2 * A * J := by
  have hsq : 0 ≤ (α * J + h * A) ^ 2 / (α * h) := div_nonneg (sq_nonneg _) (mul_pos hα hh).le
  have hid : (α * J + h * A) ^ 2 / (α * h) = (α / h) * J ^ 2 + 2 * A * J + (h / α) * A ^ 2 := by
    field_simp [hα.ne', hh.ne']; ring
  have hpen : (α / h) * J ^ 2 ≤ (β / h) * J ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ hh.le) (sq_nonneg J)
  linarith

/-- **Lemma 1**: If $\mu_1 \in (0, 1)$, $\mu_2 \in (0, 1]$, and
$\beta_{0, j} \ge \mu_2 + M(k, \beta_1) / \mu_1$ for all $0 \le j \le N$, then `ddgDiffusiveFlux`
is admissible (`IsAdmissibleDDGFlux P k β0 β1`). -/
theorem isAdmissibleDDGFlux_of_rayleigh_bound {k : ℕ} {β0 : Fin (N + 1) → ℝ} {β1 μ₁ μ₂ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hβ0 : ∀ j : Fin (N + 1), β0 j ≥ μ₂ + ddgFluxRayleighSup P k β1 / μ₁) :
    IsAdmissibleDDGFlux P k β0 β1 := by
  refine ⟨μ₁, hμ₁, μ₂, hμ₂, fun wh ↦ ?_⟩
  simp_rw [ddgDiffusiveFlux_jump_identity P β0 β1 wh.1]
  have hray := ddgFluxRayleighNum_le_sup_mul P k β1 wh
  have hS1_nn : 0 ≤ μ₁ * ∑ j : Fin N, cellNormSq P j (deriv wh.1) :=
    mul_nonneg hμ₁.1.le (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg P j _)
  rcases eq_or_lt_of_le (ddgFluxRayleighSup_nonneg P k β1) with hM0 | hMpos
  · rw [← hM0, zero_mul] at hray
    have hnum0 := le_antisymm hray (ddgFluxRayleighNum_nonneg P β1 wh.1)
    have hsum_j : (∑ j : Fin (N + 1), ((β0 j / P.minStep j) * (nodeJump P wh.1 j) ^ 2 +
        2 * ddgFluxAuxTerm P β1 wh.1 j * nodeJump P wh.1 j)) ≥
        μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : P.minStep j * (ddgFluxAuxTerm P β1 wh.1 j) ^ 2 = 0 :=
        le_antisymm (hnum0 ▸ Finset.single_le_sum (fun i _ ↦ mul_nonneg (P.minStep_nonneg i)
          (sq_nonneg _)) (Finset.mem_univ j)) (mul_nonneg (P.minStep_nonneg j) (sq_nonneg _))
      rw [sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (P.minStep_ne_zero j)), mul_zero,
        zero_mul, add_zero]
      have hβj : μ₂ ≤ β0 j := by have := hβ0 j; rwa [← hM0, zero_div, add_zero] at this
      exact (show μ₂ * ((nodeJump P wh.1 j) ^ 2 / P.minStep j) =
          (μ₂ / P.minStep j) * (nodeJump P wh.1 j) ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβj (P.minStep_nonneg j))
          (sq_nonneg _))
    linarith
  · set δ : ℝ := ddgFluxRayleighSup P k β1 / μ₁
    have hδ_pos : 0 < δ := div_pos hMpos hμ₁.1
    have hS_ge : ∑ j : Fin (N + 1), (P.minStep j / δ) * (ddgFluxAuxTerm P β1 wh.1 j) ^ 2 ≤
        μ₁ * ∑ j : Fin N, cellNormSq P j (deriv wh.1) := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ δ⁻¹, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [← ddgFluxRayleighNum_def, div_le_iff₀ hδ_pos]
      exact hray.trans_eq (by dsimp [δ]; field_simp [hμ₁.1.ne'])
    have hsq_j : ∀ j : Fin (N + 1), μ₂ * ((nodeJump P wh.1 j) ^ 2 / P.minStep j) -
          (P.minStep j / δ) * (ddgFluxAuxTerm P β1 wh.1 j) ^ 2 ≤
        (β0 j / P.minStep j) * (nodeJump P wh.1 j) ^ 2 +
          2 * ddgFluxAuxTerm P β1 wh.1 j * nodeJump P wh.1 j := fun j ↦ by
      have hcs := two_mul_aux_mul_jump_add_penalty_ge (ddgFluxAuxTerm P β1 wh.1 j)
        (nodeJump P wh.1 j) hδ_pos (P.minStep_pos j) (show δ ≤ β0 j - μ₂ by linarith [hβ0 j])
      linarith [show (β0 j / P.minStep j) * (nodeJump P wh.1 j) ^ 2 =
        μ₂ * ((nodeJump P wh.1 j) ^ 2 / P.minStep j) +
          ((β0 j - μ₂) / P.minStep j) * (nodeJump P wh.1 j) ^ 2 by ring]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsq_j j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum; linarith

/-- **Corollary 1**: For any degree `k : ℕ`, `β1 : ℝ`, `μ₁ ∈ (0, 1)`, and `μ₂ ∈ (0, 1]`,
selecting `β0 j ≥ μ₂ + ddgFluxBoundConst k β1 / μ₁` makes `ddgDiffusiveFlux` admissible on every
partition `P`. -/
theorem exists_admissible_beta0 (k : ℕ) (β1 : ℝ) {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β0 : Fin (N + 1) → ℝ), (∀ j, C ≤ β0 j) →
      IsAdmissibleDDGFlux P k β0 β1 := by
  refine ⟨μ₂ + ddgFluxBoundConst k β1 / μ₁,
    by have := ddgFluxBoundConst_pos k β1; positivity [hμ₁.1, hμ₂.1],
    fun β0 hβ0 ↦ isAdmissibleDDGFlux_of_rayleigh_bound P hμ₁ hμ₂ fun j ↦ ?_⟩
  have := div_le_div_of_nonneg_right (ddgFluxRayleighSup_le_ddgFluxBoundConst P k β1) hμ₁.1.le
  linarith [hβ0 j]

end Admissibility

/-! ### 2. Hilbert Matrix Identity and Repaired Lemma 2 (`β₁ = 0`) -/

section HilbertLemma2

/-- The `k × k` all-ones real matrix `O_{m, l} = 1` in Lemma 2. -/
def onesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_def (k : ℕ) : onesMatrix k = Matrix.of fun _ _ : Fin k ↦ 1 := by
  unfold onesMatrix; rfl

@[simp, grind =] theorem onesMatrix_apply (k : ℕ) (i j : Fin k) : onesMatrix k i j = 1 := by
  unfold onesMatrix; simp

/-- Rayleigh quotient set of `(onesMatrix k, Matrix.hilbertMatrix ℝ k)` (including `0`). -/
noncomputable def hilbertOnesRayleighSet (k : ℕ) : Set ℝ :=
  insert 0 {r : ℝ | ∃ x : Fin k → ℝ,
    0 < (∑ m : Fin k, ∑ l : Fin k, x m * Matrix.hilbertMatrix ℝ k m l * x l) ∧
    r = (∑ m : Fin k, ∑ l : Fin k, x m * onesMatrix k m l * x l) /
      (∑ m : Fin k, ∑ l : Fin k, x m * Matrix.hilbertMatrix ℝ k m l * x l)}

/-- Spectral-Rayleigh maximum $\lambda_{\max}(H^{-1/2} O H^{-1/2})$ for `k × k` matrices. -/
noncomputable def hilbertOnesRayleighMax (k : ℕ) : ℝ := sSup (hilbertOnesRayleighSet k)

private noncomputable def unitIntervalPartition : Partition1D 0 1 1 where
  hN := le_rfl
  node i := (i.val : ℝ)
  node_zero := by simp
  node_last := by simp
  strictMono_node _ _ hij := Nat.cast_lt.mpr hij

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_Ioc_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Set.Ioc (0 : ℝ) 1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ((hf a (Finset.mem_insert_self a s)).integrableOn_Ioc)
      ((continuous_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).integrableOn_Ioc),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sq_poly_coeffs {k : ℕ} (x : Fin k → ℝ) :
    (∫ t in (0 : ℝ)..1,
      ((∑ m : Fin k, Polynomial.C (x m) * Polynomial.X ^ m.val).eval t) ^ 2) =
      ∑ m : Fin k, ∑ l : Fin k, x m * Matrix.hilbertMatrix ℝ k m l * x l := by
  have heq : (fun t : ℝ ↦ ((∑ m : Fin k, Polynomial.C (x m) * Polynomial.X ^ m.val).eval t) ^ 2) =
      fun t : ℝ ↦ ∑ m : Fin k, ∑ l : Fin k, (x m * x l) * t ^ (m.val + l.val) := by
    ext t; rw [Polynomial.eval_finsetSum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_add]; ring
  rw [heq, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_finset_sum _ _ fun m _ ↦ continuous_finset_sum' _ _ fun l _ ↦
      (continuous_pow _).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_Ioc_finset_sum _ _ fun l _ ↦ (continuous_pow _).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow, Matrix.hilbertMatrix_apply]
  simp only [one_pow, zero_pow (Nat.add_pos_right _ zero_lt_one).ne', sub_zero, Nat.cast_add]; ring

/-- Sharp Hilbert-matrix quadratic bound:
`(∑ m : Fin k, x m) ^ 2 ≤ k ^ 2 * ∑ m, ∑ l, x m * Matrix.hilbertMatrix ℝ k m l * x l`. -/
theorem sum_sq_le_sq_mul_hilbert_quad (k : ℕ) (x : Fin k → ℝ) :
    (∑ m : Fin k, x m) ^ 2 ≤
      (k : ℝ) ^ 2 * ∑ m : Fin k, ∑ l : Fin k, x m * Matrix.hilbertMatrix ℝ k m l * x l := by
  let q : ℝ[X] := ∑ m : Fin k, Polynomial.C (x m) * Polynomial.X ^ m.val
  have hq_deg : q.degree < (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun m _ ↦
        (Polynomial.degree_C_mul_X_pow_le m.val (x m)).trans_lt (Nat.cast_lt.mpr m.isLt)
  have hbound := poly_eval_sq_le_of_degree_lt unitIntervalPartition 0 hq_deg
    (unitIntervalPartition.right_mem_closedCell 0)
  have hcell : cellNormSq unitIntervalPartition 0 (fun t ↦ q.eval t) =
      ∫ t in (0 : ℝ)..1, (q.eval t) ^ 2 := by
    rw [cellNormSq_eq_intervalIntegral]; simp [unitIntervalPartition]
  rw [show unitIntervalPartition.node (0 : Fin 1).succ = 1 by simp [unitIntervalPartition],
    show q.eval 1 = ∑ m : Fin k, x m by simp [q, Polynomial.eval_finsetSum],
    show unitIntervalPartition.cellLen 0 = 1 by
      simp [Partition1D.cellLen_def, unitIntervalPartition],
    div_one, hcell, integral_sq_poly_coeffs] at hbound
  exact hbound

private lemma sum_range_two_mul_add_one' (k : ℕ) :
    (∑ n ∈ Finset.range k, (2 * (n : ℝ) + 1)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact spectral-Rayleigh maximum `hilbertOnesRayleighMax k = (k : ℝ) ^ 2` for every `k : ℕ`. -/
@[simp] theorem hilbertOnesRayleighMax_eq_sq (k : ℕ) : hilbertOnesRayleighMax k = (k : ℝ) ^ 2 := by
  have hub_mem : ∀ r ∈ hilbertOnesRayleighSet k, r ≤ (k : ℝ) ^ 2 := by
    rintro r (rfl | ⟨x, hpos, rfl⟩)
    · positivity
    · rw [div_le_iff₀ hpos, show (∑ m : Fin k, ∑ l : Fin k, x m * onesMatrix k m l * x l) =
          (∑ m : Fin k, x m) ^ 2 by
        simp only [onesMatrix_apply, mul_one, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]]
      exact sum_sq_le_sq_mul_hilbert_quad k x
  have hub : BddAbove (hilbertOnesRayleighSet k) := ⟨(k : ℝ) ^ 2, hub_mem⟩
  have hle : hilbertOnesRayleighMax k ≤ (k : ℝ) ^ 2 := csSup_le ⟨0, Or.inl rfl⟩ hub_mem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_antisymm hle (by rw [Nat.cast_zero, sq, mul_zero]; exact le_csSup hub (Or.inl rfl))
  · refine le_antisymm hle ?_
    let sPoly : ℝ[X] := Polynomial.C 2 * Polynomial.X - Polynomial.C 1
    have hs_deg : sPoly.natDegree ≤ 1 := (Polynomial.natDegree_sub_C).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    let pStar : ℝ[X] := ∑ n ∈ Finset.range k,
      Polynomial.C (2 * (n : ℝ) + 1) * (Polynomial.legendre n).comp sPoly
    let xStar : Fin k → ℝ := fun m ↦ pStar.coeff m.val
    have hp_deg : pStar.natDegree < k := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt
        ((Finset.fold_max_lt k).mpr ⟨hk, fun n hn ↦ ?_⟩)
      have hn_lt : n < k := Finset.mem_range.mp hn
      calc (Polynomial.C (2 * (n : ℝ) + 1) * (Polynomial.legendre n).comp sPoly).natDegree
          ≤ ((Polynomial.legendre n).comp sPoly).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ (Polynomial.legendre n).natDegree * sPoly.natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * 1 := by rw [Polynomial.natDegree_legendre]; exact Nat.mul_le_mul_left n hs_deg
        _ < k := by omega
    have hp_eq : pStar = ∑ m : Fin k, Polynomial.C (xStar m) * Polynomial.X ^ m.val := by
      rw [Polynomial.as_sum_range_C_mul_X_pow' pStar hp_deg, ← Fin.sum_univ_eq_sum_range]
    have hp1 : pStar.eval 1 = (k : ℝ) ^ 2 := by
      simp only [pStar, sPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
      simp_rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Polynomial.legendre_eval_one, mul_one]
      exact sum_range_two_mul_add_one' k
    have hp_int : (∫ t in (0 : ℝ)..1, (pStar.eval t) ^ 2) = (k : ℝ) ^ 2 := by
      have heval : ∀ t : ℝ, pStar.eval t = ∑ n ∈ Finset.range k,
          Real.sqrt (2 * (n : ℝ) + 1) * Polynomial.shiftedLegendreOrthonormal n t := fun t ↦ by
        simp only [pStar, sPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.shiftedLegendreOrthonormal_apply]
        refine Finset.sum_congr rfl fun n _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hsq : (fun t : ℝ ↦ (pStar.eval t) ^ 2) = fun t : ℝ ↦
          ∑ n ∈ Finset.range k, ∑ m ∈ Finset.range k,
            (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
              (Polynomial.shiftedLegendreOrthonormal n t *
                Polynomial.shiftedLegendreOrthonormal m t) := by
        ext t; rw [heval t, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsq, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_finset_sum (Finset.range k)
          (fun n x ↦ ∑ m ∈ Finset.range k,
            (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
              (Polynomial.shiftedLegendreOrthonormal n x *
                Polynomial.shiftedLegendreOrthonormal m x))
          (fun n _ ↦ continuous_finset_sum' _ _ fun m _ ↦
            ((Polynomial.continuous_shiftedLegendreOrthonormal n).mul
              (Polynomial.continuous_shiftedLegendreOrthonormal m)).const_mul _)]
      refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans (sum_range_two_mul_add_one' k)
      rw [integral_Ioc_finset_sum (Finset.range k)
        (fun m x ↦ (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
          (Polynomial.shiftedLegendreOrthonormal n x *
            Polynomial.shiftedLegendreOrthonormal m x))
        (fun m _ ↦ ((Polynomial.continuous_shiftedLegendreOrthonormal n).mul
          (Polynomial.continuous_shiftedLegendreOrthonormal m)).const_mul _)]
      simp_rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        Polynomial.integral_shiftedLegendreOrthonormal_mul, mul_ite, mul_one, mul_zero]
      simp [Finset.mem_range.mp hn, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
    have hquad_pos : 0 < ∑ m : Fin k, ∑ l : Fin k,
        xStar m * Matrix.hilbertMatrix ℝ k m l * xStar l := by
      rw [← integral_sq_poly_coeffs, ← hp_eq, hp_int]; positivity
    refine le_csSup hub (Or.inr ⟨xStar, hquad_pos, ?_⟩)
    rw [show (∑ m : Fin k, ∑ l : Fin k, xStar m * onesMatrix k m l * xStar l) =
        (∑ m : Fin k, xStar m) ^ 2 by
          simp only [onesMatrix_apply, mul_one, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm],
      ← integral_sq_poly_coeffs, ← hp_eq, hp_int,
      show (∑ m : Fin k, xStar m) = pStar.eval 1 by rw [hp_eq]; simp [Polynomial.eval_finsetSum],
      hp1]
    have hk_ne : ((k : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hk_ne]

/-- **Repaired Lemma 2**: For `1 ≤ k`, `β1 = 0`, `μ₁ ∈ (0, 1)`, and
`μ₂ ∈ (0, 1]`, `ddgDiffusiveFlux P β0 0` is admissible on any partition `P` whenever
`∀ j, β0 j ≥ μ₂ + (2 / μ₁) * hilbertOnesRayleighMax k`. -/
theorem isAdmissibleDDGFlux_zero_beta1_of_hilbert {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    {k : ℕ} (hk : 1 ≤ k) {β0 : Fin (N + 1) → ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hβ0 : ∀ j : Fin (N + 1), β0 j ≥ μ₂ + (2 / μ₁) * hilbertOnesRayleighMax k) :
    IsAdmissibleDDGFlux P k β0 0 := by
  refine isAdmissibleDDGFlux_of_rayleigh_bound P hμ₁ hμ₂ fun j ↦ ?_
  have hsup : ddgFluxRayleighSup P k 0 ≤ 2 * (k : ℝ) ^ 2 := by
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨w, hpos, rfl⟩)
    · positivity
    · rw [div_le_iff₀ hpos, ddgFluxRayleighNum_def]
      refine sum_node_adjacent_cell_bound P.hN ((k : ℝ) ^ 2)
        (fun i ↦ cellNormSq P i (deriv w.1)) _ fun i ↦ ?_
      rw [show ddgFluxAuxTerm P 0 w.1 i = nodeAvg P (deriv w.1) i by
        rw [ddgFluxAuxTerm_def]; split_ifs <;> ring]
      exact minStep_mul_nodeAvg_deriv_sq_le_of_trace P w ((k : ℝ) ^ 2)
        (rightLim_deriv_dgSpace_sq_le_sharp P hk w)
        (leftLim_deriv_dgSpace_sq_le_sharp P hk w) i
  have hdiv : ddgFluxRayleighSup P k 0 / μ₁ ≤ (2 / μ₁) * hilbertOnesRayleighMax k := by
    rw [hilbertOnesRayleighMax_eq_sq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsup hμ₁.1.le
  linarith [hβ0 j]

end HilbertLemma2

/-! ### 3. Lemma 3 (Galerkin Orthogonality) and Lemma 4 (Coercivity & Unique Solvability) -/

section GalerkinAndCoercivity

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

private lemma rightLim_congr_eqOn_cell {u v : ℝ → ℝ} (h : ∀ j : Fin N, Set.EqOn u v (P.cell j))
    {j : Fin (N + 1)} (hj : j.val < N) : rightLim u (P.node j) = rightLim v (P.node j) := by
  let iR : Fin N := ⟨j.val, hj⟩
  rw [← (show iR.castSucc = j by ext; simp [iR])]
  exact rightLim_congr_Ioo (P.node_castSucc_lt_succ iR) (by rw [← Partition1D.cell_def]; exact h iR)

private lemma leftLim_congr_eqOn_cell {u v : ℝ → ℝ} (h : ∀ j : Fin N, Set.EqOn u v (P.cell j))
    {j : Fin (N + 1)} (hj : 0 < j.val) : leftLim u (P.node j) = leftLim v (P.node j) := by
  let iL : Fin N := ⟨j.val - 1, by omega⟩
  rw [← (show iL.succ = j by ext; simp [iL]; omega)]
  exact leftLim_congr_Ioo (P.node_castSucc_lt_succ iL) (by rw [← Partition1D.cell_def]; exact h iL)

private lemma nodeAvg_congr_eqOn_cell {u v : ℝ → ℝ} (h : ∀ j : Fin N, Set.EqOn u v (P.cell j))
    (j : Fin (N + 1)) : nodeAvg P u j = nodeAvg P v j := by
  have hN := P.hN; have := j.isLt
  rw [nodeAvg_def, nodeAvg_def]; split_ifs with hj0 hjN
  · exact rightLim_congr_eqOn_cell P h (by omega)
  · exact leftLim_congr_eqOn_cell P h (by omega)
  · rw [rightLim_congr_eqOn_cell P h (by omega), leftLim_congr_eqOn_cell P h (by omega)]

private lemma nodeJump_congr_eqOn_cell {u v : ℝ → ℝ} (h : ∀ j : Fin N, Set.EqOn u v (P.cell j))
    (j : Fin (N + 1)) : nodeJump P u j = nodeJump P v j := by
  have hN := P.hN; have := j.isLt
  rw [nodeJump_def, nodeJump_def]; split_ifs with hj0 hjN
  · exact rightLim_congr_eqOn_cell P h (by omega)
  · exact congrArg Neg.neg (leftLim_congr_eqOn_cell P h (by omega))
  · rw [rightLim_congr_eqOn_cell P h (by omega), leftLim_congr_eqOn_cell P h (by omega)]

private def IsCellwiseC2 (u : ℝ → ℝ) : Prop :=
  ∀ j : Fin N, ∃ gu : ℝ → ℝ, ContDiffOn ℝ 2 gu (P.closedCell j) ∧ Set.EqOn u gu (P.cell j)

private lemma isCellwiseC2_of_contDiffOn {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) :
    IsCellwiseC2 P w := fun j ↦ ⟨w, hw.mono (P.closedCell_subset_Icc j), fun _ _ ↦ rfl⟩

private lemma isCellwiseC2_dgSpace {k : ℕ} (v : dgSpace P k) : IsCellwiseC2 P v.1 := fun j ↦
  ⟨fun x ↦ (dgCellPoly P v j).eval x,
    (Polynomial.contDiff_aeval (n := 2) (dgCellPoly P v j)).contDiffOn, eqOn_dgCellPoly_cell P v j⟩

private lemma IsCellwiseC2.sub {P : Partition1D a b N} {u w : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) (hw : IsCellwiseC2 P w) : IsCellwiseC2 P (u - w) := fun j ↦
  let ⟨gu, hgu, heu⟩ := hu j; let ⟨gw, hgw, hew⟩ := hw j
  ⟨gu - gw, hgu.sub hgw, fun _ hx ↦ by simp [heu hx, hew hx]⟩

private lemma IsCellwiseC2.hasCellTraces {P : Partition1D a b N} {u : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) : HasCellTraces P u := fun j ↦
  let ⟨g, hg, he⟩ := hu j; ⟨g, hg.continuousOn, he⟩

private lemma IsCellwiseC2.deriv_data {P : Partition1D a b N} {u : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) (j : Fin N) :
    ∃ g1 : ℝ → ℝ, ContDiffOn ℝ 1 g1 (P.closedCell j) ∧ Set.EqOn (deriv u) g1 (P.cell j) := by
  obtain ⟨g, hg, he⟩ := hu j
  refine ⟨derivWithin g (P.closedCell j), ?_, fun x hx ↦
    (eqOn_deriv_of_eqOn_Ioo (by rwa [← Partition1D.cell_def])
      (by rwa [← Partition1D.cell_def])).trans
      (derivWithin_of_mem_nhds (Filter.mem_of_superset ((P.isOpen_cell j).mem_nhds hx)
        (P.cell_subset_closedCell j))).symm⟩
  rw [Partition1D.closedCell_def] at hg ⊢
  exact (hg : ContDiffOn ℝ ((1 : ℕ) + 1) g _).derivWithin
    (uniqueDiffOn_Icc (P.node_castSucc_lt_succ j)) le_rfl

private lemma IsCellwiseC2.hasCellTraces_deriv {P : Partition1D a b N} {u : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) : HasCellTraces P (deriv u) := fun j ↦
  let ⟨g1, hg1, he1⟩ := hu.deriv_data j; ⟨g1, hg1.continuousOn, he1⟩

private lemma IsCellwiseC2.hasCellTraces_deriv_deriv {P : Partition1D a b N} {u : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) : HasCellTraces P (deriv (deriv u)) := fun j ↦ by
  obtain ⟨g1, hg1, he1⟩ := hu.deriv_data j
  have hg2 : ContDiffOn ℝ 0 (derivWithin g1 (P.closedCell j)) (P.closedCell j) := by
    rw [Partition1D.closedCell_def] at hg1 ⊢
    exact (hg1 : ContDiffOn ℝ ((0 : ℕ) + 1) g1 _).derivWithin
      (uniqueDiffOn_Icc (P.node_castSucc_lt_succ j)) le_rfl
  exact ⟨derivWithin g1 (P.closedCell j), hg2.continuousOn, fun x hx ↦
    (eqOn_deriv_of_eqOn_Ioo (by rwa [← Partition1D.cell_def])
      (by rwa [← Partition1D.cell_def])).trans
      (derivWithin_of_mem_nhds (Filter.mem_of_superset ((P.isOpen_cell j).mem_nhds hx)
        (P.cell_subset_closedCell j))).symm⟩

private lemma IsCellwiseC2.diffOn {P : Partition1D a b N} {u : ℝ → ℝ} (hu : IsCellwiseC2 P u)
    (j : Fin N) : DifferentiableOn ℝ u (P.cell j) :=
  let ⟨_, hg, he⟩ := hu j
  (hg.differentiableOn (by norm_num) |>.mono (P.cell_subset_closedCell j)).congr he

private lemma IsCellwiseC2.diffOn_deriv {P : Partition1D a b N} {u : ℝ → ℝ} (hu : IsCellwiseC2 P u)
    (j : Fin N) : DifferentiableOn ℝ (deriv u) (P.cell j) :=
  let ⟨_, hg1, he1⟩ := hu.deriv_data j
  (hg1.differentiableOn one_ne_zero |>.mono (P.cell_subset_closedCell j)).congr he1

private lemma ddgDiffusiveFlux_add (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) {u w : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) (hw : IsCellwiseC2 P w) (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 (u + w) j =
      ddgDiffusiveFlux P β0 β1 u j + ddgDiffusiveFlux P β0 β1 w j := by
  have hd_eq : ∀ i : Fin N, Set.EqOn (deriv (u + w)) (deriv u + deriv w) (P.cell i) :=
    fun i x hx ↦ deriv_add ((hu.diffOn i x hx).differentiableAt ((P.isOpen_cell i).mem_nhds hx))
      ((hw.diffOn i x hx).differentiableAt ((P.isOpen_cell i).mem_nhds hx))
  have hd2_eq : ∀ i : Fin N, Set.EqOn (deriv (deriv (u + w)))
      (deriv (deriv u) + deriv (deriv w)) (P.cell i) := fun i x hx ↦
    (eqOn_deriv_of_eqOn_Ioo (by rw [← Partition1D.cell_def]; exact hd_eq i)
      (by rwa [← Partition1D.cell_def])).trans (deriv_add
        ((hu.diffOn_deriv i x hx).differentiableAt ((P.isOpen_cell i).mem_nhds hx))
        ((hw.diffOn_deriv i x hx).differentiableAt ((P.isOpen_cell i).mem_nhds hx)))
  rw [ddgDiffusiveFlux_def, ddgDiffusiveFlux_def, ddgDiffusiveFlux_def,
    nodeJump_add P hu.hasCellTraces hw.hasCellTraces j, nodeAvg_congr_eqOn_cell P hd_eq,
    nodeAvg_add P hu.hasCellTraces_deriv hw.hasCellTraces_deriv, nodeJump_congr_eqOn_cell P hd2_eq,
    nodeJump_add P hu.hasCellTraces_deriv_deriv hw.hasCellTraces_deriv_deriv]
  split_ifs <;> ring

private lemma ddgDiffusiveFlux_smul (β0 : Fin (N + 1) → ℝ) (β1 c : ℝ) {u : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 (c • u) j = c * ddgDiffusiveFlux P β0 β1 u j := by
  have hd_eq : ∀ i : Fin N, Set.EqOn (deriv (c • u)) (c • deriv u) (P.cell i) := fun i x hx ↦ by
    simpa [Pi.smul_apply] using ((hu.diffOn i x hx).differentiableAt
      ((P.isOpen_cell i).mem_nhds hx)).hasDerivAt.const_smul c |>.deriv
  have hd2_eq : ∀ i : Fin N, Set.EqOn (deriv (deriv (c • u))) (c • deriv (deriv u)) (P.cell i) :=
    fun i x hx ↦ (eqOn_deriv_of_eqOn_Ioo (by rw [← Partition1D.cell_def]; exact hd_eq i)
      (by rwa [← Partition1D.cell_def])).trans (by
        simpa [Pi.smul_apply] using ((hu.diffOn_deriv i x hx).differentiableAt
          ((P.isOpen_cell i).mem_nhds hx)).hasDerivAt.const_smul c |>.deriv)
  rw [ddgDiffusiveFlux_def, ddgDiffusiveFlux_def, nodeJump_smul P c hu.hasCellTraces j,
    nodeAvg_congr_eqOn_cell P hd_eq, nodeAvg_smul P c hu.hasCellTraces_deriv j,
    nodeJump_congr_eqOn_cell P hd2_eq, nodeJump_smul P c hu.hasCellTraces_deriv_deriv j]
  split_ifs <;> ring

private lemma upwindFlux_add (θ : ℝ) {u w : ℝ → ℝ} (hu : HasCellTraces P u)
    (hw : HasCellTraces P w) (j : Fin (N + 1)) :
    upwindFlux P θ (u + w) j = upwindFlux P θ u j + upwindFlux P θ w j := by
  rw [upwindFlux_def, upwindFlux_def, upwindFlux_def]; split_ifs with hj0 hjN
  · ring
  · exact hu.leftLim_add hw (by omega)
  · rw [upwindTrace_def, upwindTrace_def, upwindTrace_def,
      hu.leftLim_add hw (by omega), hu.rightLim_add hw (by omega)]; ring

private lemma upwindFlux_smul (θ c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin (N + 1)) :
    upwindFlux P θ (c • u) j = c * upwindFlux P θ u j := by
  rw [upwindFlux_def, upwindFlux_def]; split_ifs with hj0 hjN
  · ring
  · exact hu.leftLim_smul c (by omega)
  · rw [upwindTrace_def, upwindTrace_def, hu.leftLim_smul c (by omega),
      hu.rightLim_smul c (by omega)]; ring

private lemma integrableOn_mul_dgSpace {k : ℕ} {g : ℝ → ℝ} (vh : dgSpace P k) {j : Fin N}
    (hg : ContinuousOn g (P.closedCell j)) :
    IntegrableOn (fun x ↦ g x * vh.1 x) (P.cell j) :=
  (((hg.mul (dgCellPoly P vh j).continuous.continuousOn).integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)).congr_fun
    (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P vh j hx])
    (P.measurableSet_cell j)

private lemma integrableOn_mul_deriv_dgSpace {k : ℕ} {g : ℝ → ℝ} (vh : dgSpace P k) {j : Fin N}
    (hg : ContinuousOn g (P.closedCell j)) :
    IntegrableOn (fun x ↦ g x * deriv vh.1 x) (P.cell j) := by
  have hd : Set.EqOn (deriv vh.1) (fun x ↦ (dgCellPoly P vh j).derivative.eval x) (P.cell j) := by
    rw [← piecewisePoly_dgCellPoly P vh]; exact eqOn_deriv_piecewisePoly_cell P _ j
  exact (((hg.mul (dgCellPoly P vh j).derivative.continuous.continuousOn).integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)).congr_fun
    (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hd hx]) (P.measurableSet_cell j)

private lemma integrableOn_eqOn_mul_dgSpace {k : ℕ} {ψ g : ℝ → ℝ} (vh : dgSpace P k) {j : Fin N}
    (hg : ContinuousOn g (P.closedCell j)) (hψ : Set.EqOn g ψ (P.cell j)) :
    IntegrableOn (fun x ↦ ψ x * vh.1 x) (P.cell j) :=
  (integrableOn_mul_dgSpace P vh hg).congr_fun (fun _ hx ↦ by dsimp only; rw [hψ hx])
    (P.measurableSet_cell j)

private lemma cellInner_add_dgSpace {k : ℕ} {ψ g : ℝ → ℝ} {j : Fin N}
    (hg : ContinuousOn g (P.closedCell j)) (heq : Set.EqOn ψ g (P.cell j)) (u v : dgSpace P k) :
    cellInner P j ψ (u.1 + v.1) = cellInner P j ψ u.1 + cellInner P j ψ v.1 := by
  rw [cellInner_congr_eqOn P j heq (fun _ _ ↦ rfl),
    cellInner_add_right P j (integrableOn_mul_dgSpace P u hg) (integrableOn_mul_dgSpace P v hg),
    cellInner_congr_eqOn P j (fun x hx ↦ (heq hx).symm) (fun _ _ ↦ rfl),
    cellInner_congr_eqOn P j (fun x hx ↦ (heq hx).symm) (fun _ _ ↦ rfl)]

private lemma cellInner_add_deriv_dgSpace {k : ℕ} {ψ g : ℝ → ℝ} {j : Fin N}
    (hg : ContinuousOn g (P.closedCell j)) (heq : Set.EqOn ψ g (P.cell j)) (u v : dgSpace P k) :
    cellInner P j ψ (deriv u.1 + deriv v.1) =
      cellInner P j ψ (deriv u.1) + cellInner P j ψ (deriv v.1) := by
  rw [cellInner_congr_eqOn P j heq (fun _ _ ↦ rfl),
    cellInner_add_right P j (integrableOn_mul_deriv_dgSpace P u hg)
      (integrableOn_mul_deriv_dgSpace P v hg),
    cellInner_congr_eqOn P j (fun x hx ↦ (heq hx).symm) (fun _ _ ↦ rfl),
    cellInner_congr_eqOn P j (fun x hx ↦ (heq hx).symm) (fun _ _ ↦ rfl)]

/-- **Lemma 3 (PDE consistency)**: If $w \in C^2([a, b])$ satisfies $w(a) = w(b) = 0$ and
$-\varepsilon w'' + a w' + b w = f$ on $(a, b)$, then $B(w, v_h) = F(v_h)$ for every
$v_h \in V_h$. -/
theorem ddgBilin_eq_ddgRhs_of_bvp {k : ℕ} (ε : ℝ) {aFn bFn f : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hpde : ∀ x ∈ Set.Ioo a b, -ε * deriv (deriv w) x + aFn x * deriv w x + bFn x * w x = f x)
    (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ w vh.1 = ddgRhs P f vh.1 := by
  have hlt := P.lt_endpoints
  have hw1 : ContDiffOn ℝ 1 w (Set.Icc a b) := hw.of_le (by norm_num)
  have hdw : ContDiffOn ℝ 1 (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    (hw : ContDiffOn ℝ ((1 : ℕ) + 1) w (Set.Icc a b)).derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hd2w_c := hdw.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hda_eq : Set.EqOn (deriv aFn) (derivWithin aFn (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hdw_eq : Set.EqOn (deriv w) (derivWithin w (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hd2w_eq : Set.EqOn (deriv (deriv w))
      (derivWithin (derivWithin w (Set.Icc a b)) (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (eqOn_deriv_of_eqOn_Ioo hdw_eq hx).trans (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hibp1 := sum_cell_integration_by_parts_continuous_left P hdw
    (exists_contDiffOn_closedCell_dgSpace P vh)
  have hB1 : ddgB1 P ε β0 β1 w vh.1 =
      ∑ j : Fin N, cellInner P j (fun x ↦ -ε * deriv (deriv w) x) vh.1 := by
    rw [ddgB1_def]
    have hcell_eq : (∑ j : Fin N, ε * cellInner P j (deriv w) (deriv vh.1)) =
        ε * (∑ j : Fin N, (cellInner P j (deriv (derivWithin w (Set.Icc a b))) vh.1 +
          cellInner P j (derivWithin w (Set.Icc a b)) (deriv vh.1))) -
          ε * ∑ j : Fin N, cellInner P j (deriv (deriv w)) vh.1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cellInner_congr_eqOn P j (fun x hx ↦
            (eqOn_deriv_of_eqOn_Ioo hdw_eq (P.cell_subset_Ioo j hx)).symm) (fun _ _ ↦ rfl),
        cellInner_congr_eqOn P j (fun x hx ↦ (hdw_eq (P.cell_subset_Ioo j hx)).symm)
          (fun _ _ ↦ rfl)]; ring
    have hnode_eq : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 w j * nodeJump P vh.1 j +
        nodeJump P w j * nodeAvg P (deriv vh.1) j)) =
        ∑ j : Fin (N + 1), derivWithin w (Set.Icc a b) (P.node j) * nodeJump P vh.1 j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [ddgDiffusiveFlux_eq_derivWithin_of_contDiffOn P β0 β1 hw hwa hwb j,
          nodeJump_eq_zero_of_continuousOn_zero P hw.continuousOn hwa hwb j, zero_mul, add_zero]
    have hneg : (∑ j : Fin N, cellInner P j (fun x ↦ -ε * deriv (deriv w) x) vh.1) =
        ε * -∑ j : Fin N, cellInner P j (deriv (deriv w)) vh.1 := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun x ↦ -ε * deriv (deriv w) x) = (-ε) • deriv (deriv w) by ext x; simp,
        cellInner_smul_left]; ring
    rw [hcell_eq, hibp1, hnode_eq, hneg]; ring
  have hibp2 := sum_cell_integration_by_parts_continuous_left P (ha.mul hw1)
    (exists_contDiffOn_closedCell_dgSpace P vh)
  have hB2 : ddgB2 P aFn θ w vh.1 =
      ∑ j : Fin N, cellInner P j (fun x ↦ aFn x * deriv w x) vh.1 := by
    rw [ddgB2_def]
    have hprod_der : ∀ j : Fin N, cellInner P j (deriv (fun x ↦ aFn x * w x)) vh.1 =
        cellInner P j (fun x ↦ deriv aFn x * w x) vh.1 +
          cellInner P j (fun x ↦ aFn x * deriv w x) vh.1 := fun j ↦ by
      have hpt : Set.EqOn (deriv (fun x ↦ aFn x * w x))
          (fun x ↦ deriv aFn x * w x + aFn x * deriv w x) (P.cell j) := fun x hx ↦ by
        have hioo := P.cell_subset_Ioo j hx
        have hda := ((ha.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hioo)
          |>.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hioo.1 hioo.2))
        have hdw' := ((hw1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hioo)
          |>.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hioo.1 hioo.2))
        have hmul := (hda.mul hdw').deriv; rwa [← hda_eq hioo, ← hdw_eq hioo] at hmul
      rw [cellInner_congr_eqOn P j hpt (fun _ _ ↦ rfl)]
      exact cellInner_add_left P j
        (integrableOn_eqOn_mul_dgSpace P vh
          ((hda_c.mul hw1.continuousOn).mono (P.closedCell_subset_Icc j))
          fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [← hda_eq (P.cell_subset_Ioo j hx)])
        (integrableOn_eqOn_mul_dgSpace P vh
          ((ha.continuousOn.mul hdw.continuousOn).mono (P.closedCell_subset_Icc j))
          fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [← hdw_eq (P.cell_subset_Ioo j hx)])
    have hnode2 : (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P vh.1 j) =
        ∑ j : Fin (N + 1), (aFn (P.node j) * w (P.node j)) * nodeJump P vh.1 j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [upwindFlux_of_continuousOn_zero_left P θ hw.continuousOn hwa j]
    simp_rw [hprod_der, Finset.sum_add_distrib] at hibp2; rw [hnode2]; linarith
  rw [ddgBilin_def, hB1, hB2, ddgB3_def, ddgRhs_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_d2 : IntegrableOn (fun x ↦ (-ε * deriv (deriv w) x) * vh.1 x) (P.cell j) :=
    integrableOn_eqOn_mul_dgSpace P vh
      ((hd2w_c.const_mul (-ε)).mono (P.closedCell_subset_Icc j))
      fun x hx ↦ by rw [← hd2w_eq (P.cell_subset_Ioo j hx)]
  have hint_d1 : IntegrableOn (fun x ↦ (aFn x * deriv w x) * vh.1 x) (P.cell j) :=
    integrableOn_eqOn_mul_dgSpace P vh
      ((ha.continuousOn.mul hdw.continuousOn).mono (P.closedCell_subset_Icc j))
      fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [← hdw_eq (P.cell_subset_Ioo j hx)]
  have hint_b : IntegrableOn (fun x ↦ (bFn x * w x) * vh.1 x) (P.cell j) :=
    integrableOn_eqOn_mul_dgSpace P vh
      ((hb.mul hw1.continuousOn).mono (P.closedCell_subset_Icc j)) (fun _ _ ↦ rfl)
  rw [← cellInner_add_left P j hint_d2 hint_d1,
    ← cellInner_add_left P j ((hint_d2.add hint_d1).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) (P.measurableSet_cell j)) hint_b]
  exact cellInner_congr_eqOn P j (fun x hx ↦ hpde x (P.cell_subset_Ioo j hx)) (fun _ _ ↦ rfl)

private lemma ddgBilin_add_left {k : ℕ} (ε : ℝ) {aFn bFn : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) {u w : ℝ → ℝ}
    (hu : IsCellwiseC2 P u) (hw : IsCellwiseC2 P w) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (u + w) vh.1 =
      ddgBilin P ε aFn bFn β0 β1 θ u vh.1 + ddgBilin P ε aFn bFn β0 β1 θ w vh.1 := by
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc P.lt_endpoints) le_rfl
  have hcell_add : ∀ (g : Fin N → ℝ → ℝ) (ψ : ℝ → ℝ),
      (∀ j : Fin N, ContinuousOn (g j) (P.closedCell j)) →
      (∀ j : Fin N, Set.EqOn (g j) ψ (P.cell j)) →
      (∑ j : Fin N, cellInner P j (fun x ↦ ψ x * (u + w) x) vh.1) =
        (∑ j : Fin N, cellInner P j (fun x ↦ ψ x * u x) vh.1) +
          ∑ j : Fin N, cellInner P j (fun x ↦ ψ x * w x) vh.1 := fun g ψ hg hψ ↦ by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : ∀ {z : ℝ → ℝ} (hz : IsCellwiseC2 P z),
        IntegrableOn (fun x ↦ (ψ x * z x) * vh.1 x) (P.cell j) := fun hz ↦
      let ⟨gz, hgz, hez⟩ := hz j
      integrableOn_eqOn_mul_dgSpace P vh ((hg j).mul hgz.continuousOn)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hψ j hx, hez hx]
    rw [show (fun x ↦ ψ x * (u + w) x) = (fun x ↦ ψ x * u x) + (fun x ↦ ψ x * w x) by
      ext x; simp; ring, cellInner_add_left P j (hi hu) (hi hw)]
  have hc0 : (∑ j : Fin N, ε * cellInner P j (deriv (u + w)) (deriv vh.1)) =
      (∑ j : Fin N, ε * cellInner P j (deriv u) (deriv vh.1)) +
        ∑ j : Fin N, ε * cellInner P j (deriv w) (deriv vh.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : Set.EqOn (deriv (u + w)) (deriv u + deriv w) (P.cell j) := fun x hx ↦
      deriv_add ((hu.diffOn j x hx).differentiableAt ((P.isOpen_cell j).mem_nhds hx))
        ((hw.diffOn j x hx).differentiableAt ((P.isOpen_cell j).mem_nhds hx))
    have hi : ∀ {z : ℝ → ℝ} (hz : IsCellwiseC2 P z),
        IntegrableOn (fun x ↦ deriv z x * deriv vh.1 x) (P.cell j) := fun hz ↦
      let ⟨gz, hgz, hez⟩ := hz.hasCellTraces_deriv j
      (integrableOn_mul_deriv_dgSpace P vh hgz).congr_fun
        (fun x hx ↦ by rw [hez hx]) (P.measurableSet_cell j)
    rw [cellInner_congr_eqOn P j heq (fun _ _ ↦ rfl), cellInner_add_left P j (hi hu) (hi hw)]; ring
  have hn1 : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 (u + w) j * nodeJump P vh.1 j +
      nodeJump P (u + w) j * nodeAvg P (deriv vh.1) j)) =
      (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 u j * nodeJump P vh.1 j +
        nodeJump P u j * nodeAvg P (deriv vh.1) j)) +
        ∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 w j * nodeJump P vh.1 j +
          nodeJump P w j * nodeAvg P (deriv vh.1) j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ddgDiffusiveFlux_add P β0 β1 hu hw j, nodeJump_add P hu.hasCellTraces hw.hasCellTraces j]
    ring
  have hc1 : (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * (u + w) x) (deriv vh.1)) =
      (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * u x) (deriv vh.1)) +
        ∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv vh.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : ∀ {z : ℝ → ℝ} (hz : IsCellwiseC2 P z),
        IntegrableOn (fun x ↦ (aFn x * z x) * deriv vh.1 x) (P.cell j) := fun hz ↦
      let ⟨gz, hgz, hez⟩ := hz j
      (integrableOn_mul_deriv_dgSpace P vh
        ((ha.continuousOn.mono (P.closedCell_subset_Icc j)).mul hgz.continuousOn)).congr_fun
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hez hx]) (P.measurableSet_cell j)
    rw [show (fun x ↦ aFn x * (u + w) x) = (fun x ↦ aFn x * u x) + (fun x ↦ aFn x * w x) by
      ext x; simp; ring, cellInner_add_left P j (hi hu) (hi hw)]
  have hc2 := hcell_add (fun _ ↦ derivWithin aFn (Set.Icc a b)) (deriv aFn)
    (fun j ↦ hda_c.mono (P.closedCell_subset_Icc j))
    (fun j x hx ↦ derivWithin_of_mem_nhds (Icc_mem_nhds (P.cell_subset_Ioo j hx).1
      (P.cell_subset_Ioo j hx).2))
  have hB3 := hcell_add (fun _ ↦ bFn) bFn (fun j ↦ hb.mono (P.closedCell_subset_Icc j))
    (fun _ _ _ ↦ rfl)
  have hn2 : (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ (u + w) j * nodeJump P vh.1 j) =
      (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ u j * nodeJump P vh.1 j) +
        ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P vh.1 j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [upwindFlux_add P θ hu.hasCellTraces hw.hasCellTraces j]; ring
  simp only [ddgBilin_def, ddgB1_def, ddgB2_def, ddgB3_def, hc0, hn1, hc1, hc2, hn2, hB3]; ring

private lemma ddgBilin_smul_left {k : ℕ} (ε : ℝ) (aFn bFn : ℝ → ℝ)
    (β0 : Fin (N + 1) → ℝ) (β1 θ c : ℝ) {u : ℝ → ℝ} (hu : IsCellwiseC2 P u) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (c • u) vh.1 = c * ddgBilin P ε aFn bFn β0 β1 θ u vh.1 := by
  have hs0 : (∑ j : Fin N, ε * cellInner P j (deriv (c • u)) (deriv vh.1)) =
      c * ∑ j : Fin N, ε * cellInner P j (deriv u) (deriv vh.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : Set.EqOn (deriv (c • u)) (c • deriv u) (P.cell j) := fun x hx ↦ by
      simpa [Pi.smul_apply] using ((hu.diffOn j x hx).differentiableAt
        ((P.isOpen_cell j).mem_nhds hx)).hasDerivAt.const_smul c |>.deriv
    rw [cellInner_congr_eqOn P j heq (fun _ _ ↦ rfl), cellInner_smul_left]; ring
  have hs1 : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 (c • u) j * nodeJump P vh.1 j +
      nodeJump P (c • u) j * nodeAvg P (deriv vh.1) j)) =
      c * ∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 u j * nodeJump P vh.1 j +
        nodeJump P u j * nodeAvg P (deriv vh.1) j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ddgDiffusiveFlux_smul P β0 β1 c hu j, nodeJump_smul P c hu.hasCellTraces j]; ring
  have hs_mul : ∀ (ψ w : ℝ → ℝ), (∑ j : Fin N, cellInner P j (fun x ↦ ψ x * (c • u) x) w) =
      c * ∑ j : Fin N, cellInner P j (fun x ↦ ψ x * u x) w := fun ψ w ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun x ↦ ψ x * (c • u) x) = c • (fun x ↦ ψ x * u x) by ext x; simp; ring,
      cellInner_smul_left]
  have hs4 : (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ (c • u) j * nodeJump P vh.1 j) =
      c * ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ u j * nodeJump P vh.1 j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [upwindFlux_smul P θ c hu.hasCellTraces j]; ring
  simp only [ddgBilin_def, ddgB1_def, ddgB2_def, ddgB3_def, hs0, hs1, hs_mul, hs4]; ring

/-- Left subtraction linearity of `ddgBilin` on `dgSpace P k`:
`B(wh - vh, zh) = B(wh, zh) - B(vh, zh)`. -/
theorem ddgBilin_sub_left_dgSpace {k : ℕ} (ε : ℝ) {aFn bFn : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) (wh vh zh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (wh.1 - vh.1) zh.1 =
      ddgBilin P ε aFn bFn β0 β1 θ wh.1 zh.1 - ddgBilin P ε aFn bFn β0 β1 θ vh.1 zh.1 := by
  have h := ddgBilin_add_left P ε ha hb β0 β1 θ ((isCellwiseC2_dgSpace P wh).sub
    (isCellwiseC2_dgSpace P vh)) (isCellwiseC2_dgSpace P vh) zh
  rw [sub_add_cancel] at h; linarith

/-- **Lemma 3 (Galerkin orthogonality)**: For any BVP solution `w` and discrete DDG solution
`wh : dgSpace P k`, `ddgBilin P ε aFn bFn β0 β1 θ (w - wh.1) vh.1 = 0` for all `vh`. -/
theorem ddgBilin_galerkin_orthogonality {k : ℕ} (ε : ℝ) {aFn bFn f : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hpde : ∀ x ∈ Set.Ioo a b, -ε * deriv (deriv w) x + aFn x * deriv w x + bFn x * w x = f x)
    {wh : dgSpace P k} (hwh : IsDDGSolution P k ε aFn bFn f β0 β1 θ wh) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (w - wh.1) vh.1 = 0 := by
  rw [isDDGSolution_def] at hwh
  have h1 := ddgBilin_eq_ddgRhs_of_bvp P ε ha hb β0 β1 θ hw hwa hwb hpde vh
  have h2 := hwh vh
  have hadd := ddgBilin_add_left P ε ha hb β0 β1 θ
    ((isCellwiseC2_of_contDiffOn P hw).sub (isCellwiseC2_dgSpace P wh))
    (isCellwiseC2_dgSpace P wh) vh
  rw [sub_add_cancel] at hadd; linarith

/-- Convective-reactive coercivity on `dgSpace P k`:
`ddgB2 P aFn θ vh.1 vh.1 + ddgB3 P bFn vh.1 vh.1 ≥ γ * ∑ j, cellNormSq P j vh.1`. -/
theorem ddgB2_add_ddgB3_self_ge {k : ℕ} {aFn bFn : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    {θ γ : ℝ} (hθ : 1 / 2 ≤ θ) (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x) (vh : dgSpace P k) :
    ddgB2 P aFn θ vh.1 vh.1 + ddgB3 P bFn vh.1 vh.1 ≥
      γ * ∑ j : Fin N, cellNormSq P j vh.1 := by
  rw [ddgB2_add_ddgB3_eq_of_memLp P ha hb θ (memLp_dgSpace P vh) (memLp_dgSpace P vh)]
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc P.lt_endpoints) le_rfl
  have hda_eq : Set.EqOn (deriv aFn) (derivWithin aFn (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hftc_cell : ∀ j : Fin N,
      2 * cellInner P j (fun x ↦ aFn x * vh.1 x) (deriv vh.1) +
        cellInner P j (fun x ↦ deriv aFn x * vh.1 x) vh.1 =
      aFn (P.node j.succ) * (leftLim vh.1 (P.node j.succ)) ^ 2 -
        aFn (P.node j.castSucc) * (rightLim vh.1 (P.node j.castSucc)) ^ 2 := fun j ↦ by
    let q := dgCellPoly P vh j
    have hlt_j := P.node_castSucc_lt_succ j
    have hq_c1 : ContDiffOn ℝ 1 (fun x ↦ q.eval x) (P.closedCell j) :=
      (Polynomial.contDiff_aeval (n := 1) q).contDiffOn
    have haq_c1 : ContDiffOn ℝ 1 (fun x ↦ aFn x * q.eval x) (P.closedCell j) :=
      (ha.mono (P.closedCell_subset_Icc j)).mul hq_c1
    have hq_eq := eqOn_dgCellPoly_cell P vh j
    have haq_eq : Set.EqOn (fun x ↦ aFn x * vh.1 x) (fun x ↦ aFn x * q.eval x) (P.cell j) :=
      fun x hx ↦ congrArg (aFn x * ·) (hq_eq hx)
    have hibp := cell_integration_by_parts P j haq_c1 hq_c1 haq_eq hq_eq
    have hd_prod : Set.EqOn (deriv (fun x ↦ aFn x * vh.1 x))
        (fun x ↦ deriv aFn x * vh.1 x + aFn x * deriv vh.1 x) (P.cell j) := fun x hx ↦ by
      have hioo := P.cell_subset_Ioo j hx
      have hda := ((ha.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hioo)
        |>.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hioo.1 hioo.2))
      have hdv := (((isCellwiseC2_dgSpace P vh).diffOn j x hx).differentiableAt
        ((P.isOpen_cell j).mem_nhds hx)).hasDerivAt
      have hmul := (hda.mul hdv).deriv; rwa [← hda_eq hioo] at hmul
    have hint1 : IntegrableOn (fun x ↦ (deriv aFn x * vh.1 x) * vh.1 x) (P.cell j) :=
      integrableOn_eqOn_mul_dgSpace P vh
        ((hda_c.mono (P.closedCell_subset_Icc j)).mul q.continuous.continuousOn) fun x hx ↦ by
          dsimp only [Pi.mul_apply]; rw [← hda_eq (P.cell_subset_Ioo j hx), hq_eq hx]
    have hint2 : IntegrableOn (fun x ↦ (aFn x * deriv vh.1 x) * vh.1 x) (P.cell j) := by
      have hdq : Set.EqOn (deriv vh.1) (fun x ↦ q.derivative.eval x) (P.cell j) := by
        rw [← piecewisePoly_dgCellPoly P vh]; exact eqOn_deriv_piecewisePoly_cell P _ j
      exact integrableOn_eqOn_mul_dgSpace P vh
        ((ha.continuousOn.mono (P.closedCell_subset_Icc j)).mul
          q.derivative.continuous.continuousOn)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hdq hx]
    have hsplit : cellInner P j (deriv (fun x ↦ aFn x * vh.1 x)) vh.1 =
        cellInner P j (fun x ↦ deriv aFn x * vh.1 x) vh.1 +
          cellInner P j (fun x ↦ aFn x * vh.1 x) (deriv vh.1) := by
      rw [cellInner_congr_eqOn P j hd_prod (fun _ _ ↦ rfl),
        show (fun x ↦ deriv aFn x * vh.1 x + aFn x * deriv vh.1 x) =
          (fun x ↦ deriv aFn x * vh.1 x) + (fun x ↦ aFn x * deriv vh.1 x) from rfl,
        cellInner_add_left P j hint1 hint2,
        show cellInner P j (fun x ↦ aFn x * deriv vh.1 x) vh.1 =
          cellInner P j (fun x ↦ aFn x * vh.1 x) (deriv vh.1) by
          simp only [cellInner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
    have ha_cont : ContinuousOn aFn (Set.Icc (P.node j.castSucc) (P.node j.succ)) :=
      ha.continuousOn.mono (P.closedCell_subset_Icc j)
    have hL : leftLim (fun x ↦ aFn x * vh.1 x) (P.node j.succ) =
        aFn (P.node j.succ) * leftLim vh.1 (P.node j.succ) :=
      leftLim_eq_of_tendsto (((ha_cont _ (Set.right_mem_Icc.mpr hlt_j.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt_j)
          Set.Ioo_subset_Icc_self))).mul
        ((hasCellTraces_dgSpace P vh).tendsto_leftLim (by simp)))
    have hR : rightLim (fun x ↦ aFn x * vh.1 x) (P.node j.castSucc) =
        aFn (P.node j.castSucc) * rightLim vh.1 (P.node j.castSucc) :=
      rightLim_eq_of_tendsto (((ha_cont _ (Set.left_mem_Icc.mpr hlt_j.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt_j)
          Set.Ioo_subset_Icc_self))).mul
        ((hasCellTraces_dgSpace P vh).tendsto_rightLim j.isLt))
    rw [hsplit, hL, hR] at hibp; linarith
  have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hftc_cell j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cell_boundary_eq_sum_nodes P (fun i ↦ aFn (P.node i) * (leftLim vh.1 (P.node i)) ^ 2)
      (fun i ↦ aFn (P.node i) * (rightLim vh.1 (P.node i)) ^ 2)] at hs
  have hnode_nn : 0 ≤ -(1 / 2 : ℝ) * (∑ i : Fin (N + 1),
      (if i.val = 0 then -(aFn (P.node i) * (rightLim vh.1 (P.node i)) ^ 2)
       else if i.val = N then aFn (P.node i) * (leftLim vh.1 (P.node i)) ^ 2
       else aFn (P.node i) * (leftLim vh.1 (P.node i)) ^ 2 -
         aFn (P.node i) * (rightLim vh.1 (P.node i)) ^ 2)) -
      ∑ i : Fin (N + 1), aFn (P.node i) * upwindFlux P θ vh.1 i * nodeJump P vh.1 i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun i _ ↦ ?_
    have hai := ha_nn (P.node i) (P.node_mem_Icc i)
    have hθ' : 0 ≤ θ - 1 / 2 := by linarith
    rw [upwindFlux_def, nodeJump_def, upwindTrace_def]; split_ifs with hi0 hiN
    · nlinarith [sq_nonneg (rightLim vh.1 (P.node i))]
    · nlinarith [sq_nonneg (leftLim vh.1 (P.node i))]
    · nlinarith [mul_nonneg (mul_nonneg hai hθ')
        (sq_nonneg (rightLim vh.1 (P.node i) - leftLim vh.1 (P.node i)))]
  have hcell_ge : γ * ∑ j : Fin N, cellNormSq P j vh.1 ≤
      (1 / 2 : ℝ) * (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * vh.1 x) vh.1) +
        ∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * vh.1 x) vh.1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; let q := dgCellPoly P vh j
    have hint_a : IntegrableOn (fun x ↦ (deriv aFn x * vh.1 x) * vh.1 x) (P.cell j) :=
      integrableOn_eqOn_mul_dgSpace P vh
        ((hda_c.mono (P.closedCell_subset_Icc j)).mul q.continuous.continuousOn) fun x hx ↦ by
          dsimp only [Pi.mul_apply]; rw [← hda_eq (P.cell_subset_Ioo j hx),
            eqOn_dgCellPoly_cell P vh j hx]
    have hint_b : IntegrableOn (fun x ↦ ((bFn x - deriv aFn x) * vh.1 x) * vh.1 x) (P.cell j) :=
      integrableOn_eqOn_mul_dgSpace P vh
        (((hb.sub hda_c).mono (P.closedCell_subset_Icc j)).mul q.continuous.continuousOn)
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [← hda_eq (P.cell_subset_Ioo j hx), eqOn_dgCellPoly_cell P vh j hx]
    rw [cellInner_def, cellInner_def, ← integral_const_mul,
      ← integral_add (hint_a.const_mul (1 / 2 : ℝ)) hint_b, cellNormSq_def, ← integral_const_mul]
    refine setIntegral_mono_on
      ((((q.continuous.pow 2).continuousOn.const_mul γ).integrableOn_compact
        (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j) |>.congr_fun
        (fun x hx ↦ by dsimp only [Pi.pow_apply]; rw [eqOn_dgCellPoly_cell P vh j hx])
        (P.measurableSet_cell j))
      ((hint_a.const_mul (1 / 2 : ℝ)).add hint_b) (P.measurableSet_cell j) fun x hx ↦ ?_
    nlinarith [hcoer x (Set.Ioo_subset_Icc_self (P.cell_subset_Ioo j hx)), sq_nonneg (vh.1 x)]
  linarith

/-- **Lemma 4 (Coercivity under admissible flux)**: Under `IsAdmissibleDDGFlux P k β0 β1` with
constants `μ₁ ∈ (0, 1)` and `μ₂ ∈ (0, 1]`,
`ddgBilin P ε aFn bFn β0 β1 θ vh.1 vh.1 ≥ min (1 - μ₁) μ₂ * ddgEnergyNormSq P ε γ (fun _ ↦ 1) vh.1`.
-/
theorem ddgBilin_coercive_of_admissible {k : ℕ} {ε γ θ : ℝ} {aFn bFn : ℝ → ℝ}
    {β0 : Fin (N + 1) → ℝ} {β1 μ₁ μ₂ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ : 1 / 2 ≤ θ)
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x)
    (_hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hadm : ∀ wh : dgSpace P k,
      μ₁ * (∑ j : Fin N, cellNormSq P j (deriv wh.1)) +
          (∑ j : Fin (N + 1),
            (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P wh.1 j +
              nodeJump P wh.1 j * nodeAvg P (deriv wh.1) j)) ≥
        μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j)
    (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ vh.1 vh.1 ≥
      min (1 - μ₁) μ₂ * ddgEnergyNormSq P ε γ (fun _ ↦ 1) vh.1 := by
  have hc_le1 : min (1 - μ₁) μ₂ ≤ 1 := (min_le_right _ _).trans hμ₂.2
  have hB1 : ddgB1 P ε β0 β1 vh.1 vh.1 ≥
      (1 - μ₁) * (ε * ∑ j : Fin N, cellNormSq P j (deriv vh.1)) +
        μ₂ * (ε * ∑ j : Fin (N + 1), (1 / P.minStep j) * (nodeJump P vh.1 j) ^ 2) := by
    rw [ddgB1_def]; simp_rw [← cellNormSq_eq_cellInner_self]; rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hadm vh) hε.le
    rw [show (∑ j : Fin (N + 1), (nodeJump P vh.1 j) ^ 2 / P.minStep j) =
      ∑ j : Fin (N + 1), (1 / P.minStep j) * (nodeJump P vh.1 j) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring] at h1; linarith
  have hB23 := ddgB2_add_ddgB3_self_ge P ha hb hθ ha_nn hcoer vh
  have hS1 := mul_nonneg hε.le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cellNormSq_nonneg P i (deriv vh.1))
  have hS2 := mul_nonneg hγ.le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cellNormSq_nonneg P i vh.1)
  have hS3 := mul_nonneg hε.le (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
    mul_nonneg (one_div_nonneg.mpr (P.minStep_nonneg j)) (sq_nonneg (nodeJump P vh.1 j)))
  rw [ddgBilin_def, ddgEnergyNormSq_def]
  nlinarith [min_le_left (1 - μ₁) μ₂, min_le_right (1 - μ₁) μ₂]

/-- **Lemma 4 (Explicit `1 / 2` coercivity in full energy norm)**: When
`∀ j, β0 j ≥ 4 * ddgFluxBoundConst k β1`,
`ddgBilin P ε aFn bFn β0 β1 θ vh.1 vh.1 ≥ (1 / 2) * ddgEnergyNormSq P ε γ β0 vh.1`. -/
theorem ddgBilin_half_energyNormSq_le {k : ℕ} {ε γ θ : ℝ} {aFn bFn : ℝ → ℝ}
    {β0 : Fin (N + 1) → ℝ} {β1 : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ : 1 / 2 ≤ θ)
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x)
    (hβ0 : ∀ j : Fin (N + 1), β0 j ≥ 4 * ddgFluxBoundConst k β1) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ vh.1 vh.1 ≥ (1 / 2 : ℝ) * ddgEnergyNormSq P ε γ β0 vh.1 := by
  set C := ddgFluxBoundConst k β1; have hC_pos : 0 < C := ddgFluxBoundConst_pos k β1
  have hray := ddgFluxRayleighNum_le_ddgFluxBoundConst_mul P k β1 vh
  have hnode : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 vh.1 j * nodeJump P vh.1 j +
        nodeJump P vh.1 j * nodeAvg P (deriv vh.1) j)) ≥
      (1 / 2 : ℝ) * (∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P vh.1 j) ^ 2) -
        (1 / 2 : ℝ) * ∑ j : Fin N, cellNormSq P j (deriv vh.1) := by
    simp_rw [ddgDiffusiveFlux_jump_identity P β0 β1 vh.1]
    have hterm : ∀ j : Fin (N + 1),
        (1 / 2 : ℝ) * ((β0 j / P.minStep j) * (nodeJump P vh.1 j) ^ 2) -
          (P.minStep j / (2 * C)) * (ddgFluxAuxTerm P β1 vh.1 j) ^ 2 ≤
        (β0 j / P.minStep j) * (nodeJump P vh.1 j) ^ 2 +
          2 * ddgFluxAuxTerm P β1 vh.1 j * nodeJump P vh.1 j := fun j ↦ by
      have hcs := two_mul_aux_mul_jump_add_penalty_ge (ddgFluxAuxTerm P β1 vh.1 j)
        (nodeJump P vh.1 j) (by positivity : (0 : ℝ) < 2 * C)
        (P.minStep_pos j) (show 2 * C ≤ β0 j / 2 by linarith [hβ0 j])
      linarith [show (β0 j / P.minStep j) * (nodeJump P vh.1 j) ^ 2 =
        (1 / 2 : ℝ) * ((β0 j / P.minStep j) * (nodeJump P vh.1 j) ^ 2) +
          ((β0 j / 2) / P.minStep j) * (nodeJump P vh.1 j) ^ 2 by ring]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp_rw [div_eq_mul_inv, mul_right_comm _ (2 * C)⁻¹, ← Finset.sum_mul, ← div_eq_mul_inv] at hsum
    rw [← ddgFluxRayleighNum_def] at hsum
    have hray_div : ddgFluxRayleighNum P β1 vh.1 / (2 * C) ≤
        (1 / 2 : ℝ) * ∑ j : Fin N, cellNormSq P j (deriv vh.1) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hB23 := ddgB2_add_ddgB3_self_ge P ha hb hθ ha_nn hcoer vh
  have hS2 := mul_nonneg hγ.le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cellNormSq_nonneg P i vh.1)
  rw [ddgBilin_def, ddgB1_def, ddgEnergyNormSq_def]
  simp_rw [← cellNormSq_eq_cellInner_self]; rw [← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hnode hε.le]

/-- Admissibility of `ddgDiffusiveFlux` when `∀ j, β0 j ≥ 4 * ddgFluxBoundConst k β1`
(with `μ₁ = 1 / 2`, `μ₂ = 1`). -/
theorem isAdmissibleDDGFlux_of_four_mul_bound {k : ℕ} {β0 : Fin (N + 1) → ℝ} {β1 : ℝ}
    (hβ0 : ∀ j : Fin (N + 1), β0 j ≥ 4 * ddgFluxBoundConst k β1) :
    IsAdmissibleDDGFlux P k β0 β1 := by
  refine isAdmissibleDDGFlux_of_rayleigh_bound P (μ₁ := 1 / 2) (μ₂ := 1) (by norm_num) (by norm_num)
    fun j ↦ ?_
  have hC_ge : 4 ≤ ddgFluxBoundConst k β1 := by
    rw [ddgFluxBoundConst_def]
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 ≤ 2 * β1 ^ 2 * (polyDerivSupInvConst k) ^ 2 := by positivity
    linarith
  have := div_le_div_of_nonneg_right (ddgFluxRayleighSup_le_ddgFluxBoundConst P k β1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith [hβ0 j]

/-- Coercivity in the full energy norm for `penaltyScheduleThm3` when `ε * N ≤ C_ε` and
`κ₀ ≥ 4 * max 1 C_ε * ddgFluxBoundConst k β1`. -/
theorem ddgBilin_half_energyNormSq_le_penaltyScheduleThm3 {k : ℕ} {ε γ θ C_ε κ₀ β1 : ℝ}
    {aFn bFn : ℝ → ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ : 1 / 2 ≤ θ) (hC : 0 < C_ε)
    (hεN : ε * (N : ℝ) ≤ C_ε) (hκ : max 1 C_ε * (4 * ddgFluxBoundConst k β1) ≤ κ₀)
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn (penaltyScheduleThm3 ε κ₀ N) β1 θ vh.1 vh.1 ≥
      (1 / 2 : ℝ) * ddgEnergyNormSq P ε γ (penaltyScheduleThm3 ε κ₀ N) vh.1 :=
  ddgBilin_half_energyNormSq_le P hε hγ hθ ha hb ha_nn hcoer
    (fun j ↦ le_penaltyScheduleThm3 hε P.hN hC hεN
      (by positivity [ddgFluxBoundConst_pos k β1]) hκ j) vh

/-- Coercivity in the full energy norm for the repaired `penaltyScheduleThm4` when
`κ₀ ≥ 4 * ddgFluxBoundConst k β1`. -/
theorem ddgBilin_half_energyNormSq_le_penaltyScheduleThm4 {k : ℕ} {ε γ θ κ₀ β1 : ℝ}
    {aFn bFn : ℝ → ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ : 1 / 2 ≤ θ)
    (hκ : 4 * ddgFluxBoundConst k β1 ≤ κ₀) (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b))
    (hb : ContinuousOn bFn (Set.Icc a b)) (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x) (vh : dgSpace P k) :
    ddgBilin P ε aFn bFn (penaltyScheduleThm4 κ₀ N) β1 θ vh.1 vh.1 ≥
      (1 / 2 : ℝ) * ddgEnergyNormSq P ε γ (penaltyScheduleThm4 κ₀ N) vh.1 :=
  ddgBilin_half_energyNormSq_le P hε hγ hθ ha hb ha_nn hcoer
    (fun j ↦ le_penaltyScheduleThm4 P.hN (by positivity [ddgFluxBoundConst_pos k β1]) hκ j) vh

private lemma ddgBilin_add_right_dgSpace {k : ℕ} (ε : ℝ) {aFn bFn : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) (wh u v : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ wh.1 (u.1 + v.1) =
      ddgBilin P ε aFn bFn β0 β1 θ wh.1 u.1 + ddgBilin P ε aFn bFn β0 β1 θ wh.1 v.1 := by
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc P.lt_endpoints) le_rfl
  have hduv : ∀ j : Fin N, Set.EqOn (deriv (u.1 + v.1)) (deriv u.1 + deriv v.1) (P.cell j) :=
    fun j x hx ↦ deriv_add
      (((isCellwiseC2_dgSpace P u).diffOn j x hx).differentiableAt ((P.isOpen_cell j).mem_nhds hx))
      (((isCellwiseC2_dgSpace P v).diffOn j x hx).differentiableAt ((P.isOpen_cell j).mem_nhds hx))
  have hdw_eq : ∀ j : Fin N, Set.EqOn (deriv wh.1) (fun x ↦ (dgCellPoly P wh j).derivative.eval x)
      (P.cell j) := fun j ↦ by
    rw [← piecewisePoly_dgCellPoly P wh]; exact eqOn_deriv_piecewisePoly_cell P _ j
  have hc0 : (∑ j : Fin N, ε * cellInner P j (deriv wh.1) (deriv (u.1 + v.1))) =
      (∑ j : Fin N, ε * cellInner P j (deriv wh.1) (deriv u.1)) +
        ∑ j : Fin N, ε * cellInner P j (deriv wh.1) (deriv v.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellInner_congr_eqOn P j (fun _ _ ↦ rfl) (hduv j),
      cellInner_add_deriv_dgSpace P (dgCellPoly P wh j).derivative.continuous.continuousOn
        (hdw_eq j) u v]; ring
  have hn1 : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P (u.1 + v.1) j +
      nodeJump P wh.1 j * nodeAvg P (deriv (u.1 + v.1)) j)) =
      (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P u.1 j +
        nodeJump P wh.1 j * nodeAvg P (deriv u.1) j)) +
        ∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P v.1 j +
          nodeJump P wh.1 j * nodeAvg P (deriv v.1) j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nodeJump_add P (hasCellTraces_dgSpace P u) (hasCellTraces_dgSpace P v) j,
      nodeAvg_congr_eqOn_cell P hduv,
      nodeAvg_add P (hasCellTraces_deriv_dgSpace P u) (hasCellTraces_deriv_dgSpace P v) j]; ring
  have hc1 : (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * wh.1 x) (deriv (u.1 + v.1))) =
      (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * wh.1 x) (deriv u.1)) +
        ∑ j : Fin N, cellInner P j (fun x ↦ aFn x * wh.1 x) (deriv v.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellInner_congr_eqOn P j (fun _ _ ↦ rfl) (hduv j)]
    exact cellInner_add_deriv_dgSpace P ((ha.continuousOn.mono (P.closedCell_subset_Icc j)).mul
      (dgCellPoly P wh j).continuous.continuousOn)
      (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P wh j hx]) u v
  have hc2 : (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * wh.1 x) (u.1 + v.1)) =
      (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * wh.1 x) u.1) +
        ∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * wh.1 x) v.1 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦
      cellInner_add_dgSpace P ((hda_c.mono (P.closedCell_subset_Icc j)).mul
        (dgCellPoly P wh j).continuous.continuousOn)
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [← derivWithin_of_mem_nhds
          (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2),
          eqOn_dgCellPoly_cell P wh j hx]) u v
  have hn2 : (∑ j : Fin (N + 1),
        aFn (P.node j) * upwindFlux P θ wh.1 j * nodeJump P (u.1 + v.1) j) =
      (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ wh.1 j * nodeJump P u.1 j) +
        ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ wh.1 j * nodeJump P v.1 j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nodeJump_add P (hasCellTraces_dgSpace P u) (hasCellTraces_dgSpace P v) j]; ring
  have hB3 : (∑ j : Fin N, cellInner P j (fun x ↦ bFn x * wh.1 x) (u.1 + v.1)) =
      (∑ j : Fin N, cellInner P j (fun x ↦ bFn x * wh.1 x) u.1) +
        ∑ j : Fin N, cellInner P j (fun x ↦ bFn x * wh.1 x) v.1 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦
      cellInner_add_dgSpace P ((hb.mono (P.closedCell_subset_Icc j)).mul
        (dgCellPoly P wh j).continuous.continuousOn)
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P wh j hx]) u v
  simp only [ddgBilin_def, ddgB1_def, ddgB2_def, ddgB3_def, hc0, hn1, hc1, hc2, hn2, hB3]; ring

private lemma ddgBilin_smul_right_dgSpace {k : ℕ} (ε : ℝ) (aFn bFn : ℝ → ℝ)
    (β0 : Fin (N + 1) → ℝ) (β1 θ c : ℝ) (wh u : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ wh.1 (c • u.1) = c * ddgBilin P ε aFn bFn β0 β1 θ wh.1 u.1 := by
  have hdu : ∀ j : Fin N, Set.EqOn (deriv (c • u.1)) (c • deriv u.1) (P.cell j) := fun j x hx ↦ by
    simpa [Pi.smul_apply] using (((isCellwiseC2_dgSpace P u).diffOn j x hx).differentiableAt
      ((P.isOpen_cell j).mem_nhds hx)).hasDerivAt.const_smul c |>.deriv
  have hs0 : (∑ j : Fin N, ε * cellInner P j (deriv wh.1) (deriv (c • u.1))) =
      c * ∑ j : Fin N, ε * cellInner P j (deriv wh.1) (deriv u.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellInner_congr_eqOn P j (fun _ _ ↦ rfl) (hdu j), cellInner_smul_right]; ring
  have hs1 : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P (c • u.1) j +
      nodeJump P wh.1 j * nodeAvg P (deriv (c • u.1)) j)) =
      c * ∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 wh.1 j * nodeJump P u.1 j +
        nodeJump P wh.1 j * nodeAvg P (deriv u.1) j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nodeJump_smul P c (hasCellTraces_dgSpace P u) j, nodeAvg_congr_eqOn_cell P hdu,
      nodeAvg_smul P c (hasCellTraces_deriv_dgSpace P u) j]; ring
  have hs2 : (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * wh.1 x) (deriv (c • u.1))) =
      c * ∑ j : Fin N, cellInner P j (fun x ↦ aFn x * wh.1 x) (deriv u.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellInner_congr_eqOn P j (fun _ _ ↦ rfl) (hdu j), cellInner_smul_right]
  have hs3 : ∀ ψ : ℝ → ℝ, (∑ j : Fin N, cellInner P j ψ (c • u.1)) =
      c * ∑ j : Fin N, cellInner P j ψ u.1 := fun ψ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ cellInner_smul_right _ _ _ _ _
  have hs4 : (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ wh.1 j * nodeJump P (c • u.1) j) =
      c * ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ wh.1 j * nodeJump P u.1 j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nodeJump_smul P c (hasCellTraces_dgSpace P u) j]; ring
  simp only [ddgBilin_def, ddgB1_def, ddgB2_def, ddgB3_def, hs0, hs1, hs2, hs3, hs4]; ring

private lemma integrableOn_mul_dgSpace_left {k : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b)) (u : dgSpace P k) (j : Fin N) :
    IntegrableOn (fun x ↦ f x * u.1 x) (P.cell j) := by
  obtain ⟨c, hc⟩ := (P.isCompact_closedCell j).exists_bound_of_continuousOn
    (dgCellPoly P u j).continuous.continuousOn
  have hmeas : AEStronglyMeasurable u.1 (volume.restrict (P.cell j)) :=
    ((dgCellPoly P u j).continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
      (ae_restrict_of_forall_mem (P.measurableSet_cell j) fun x hx ↦
        (eqOn_dgCellPoly_cell P u j hx).symm)
  exact ((hf.mono_set (P.cell_subset_Ioo j)).bdd_mul hmeas
    (ae_restrict_of_forall_mem (P.measurableSet_cell j) fun x hx ↦ by
      rw [eqOn_dgCellPoly_cell P u j hx]; exact hc x (P.cell_subset_closedCell j hx))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- **Unique solvability of the discrete DDG problem** in `dgSpace P k` whenever the diffusive
flux is admissible and the PDE coefficients satisfy `0 < ε`, `0 < γ`, `1 / 2 ≤ θ`, `0 ≤ aFn`,
and `γ ≤ bFn - (1 / 2) * deriv aFn`. -/
theorem existsUnique_isDDGSolution {k : ℕ} {ε γ θ : ℝ} {aFn bFn f : ℝ → ℝ}
    {β0 : Fin (N + 1) → ℝ} {β1 : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hθ : 1 / 2 ≤ θ)
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (ha_nn : ∀ x ∈ Set.Icc a b, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc a b, γ ≤ bFn x - (1 / 2) * deriv aFn x)
    (hf : IntegrableOn f (Set.Ioo a b)) (hadm : IsAdmissibleDDGFlux P k β0 β1) :
    ∃! wh : dgSpace P k, IsDDGSolution P k ε aFn bFn f β0 β1 θ wh := by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hadm_ineq⟩ := hadm
  let L : dgSpace P k →ₗ[ℝ] Module.Dual ℝ (dgSpace P k) :=
    { toFun := fun wh ↦
        { toFun := fun vh ↦ ddgBilin P ε aFn bFn β0 β1 θ wh.1 vh.1
          map_add' := fun u v ↦ ddgBilin_add_right_dgSpace P ε ha hb β0 β1 θ wh u v
          map_smul' := fun c u ↦ by
            simpa [smul_eq_mul] using ddgBilin_smul_right_dgSpace P ε aFn bFn β0 β1 θ c wh u }
      map_add' := fun u v ↦ by
        ext vh; exact ddgBilin_add_left P ε ha hb β0 β1 θ (isCellwiseC2_dgSpace P u)
          (isCellwiseC2_dgSpace P v) vh
      map_smul' := fun c u ↦ by
        ext vh; simpa [smul_eq_mul] using
          ddgBilin_smul_left P ε aFn bFn β0 β1 θ c (isCellwiseC2_dgSpace P u) vh }
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun wh hwh0 ↦ by
    have h0 : ddgBilin P ε aFn bFn β0 β1 θ wh.1 wh.1 = 0 := by
      simpa [L] using DFunLike.congr_fun hwh0 wh
    have hcoer_wh :=
      ddgBilin_coercive_of_admissible P hε hγ hθ ha hb ha_nn hcoer hμ₁ hμ₂ hadm_ineq wh
    have he0 : ddgEnergyNormSq P ε γ (fun _ ↦ 1) wh.1 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (lt_min (by linarith [hμ₁.2]) hμ₂.1))
        (ddgEnergyNormSq_nonneg P hε.le hγ.le (fun _ ↦ zero_le_one) wh.1)
    rw [ddgEnergyNormSq_def] at he0
    have hS1 := mul_nonneg hε.le
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cellNormSq_nonneg P i (deriv wh.1))
    have hS2 := mul_nonneg hγ.le
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cellNormSq_nonneg P i wh.1)
    have hS3 := mul_nonneg hε.le (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
      mul_nonneg (one_div_nonneg.mpr (P.minStep_nonneg j)) (sq_nonneg (nodeJump P wh.1 j)))
    have hsum0 : ∑ j : Fin N, cellNormSq P j wh.1 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hγ.ne'
    exact (dgSpace_eq_zero_iff_forall_cellNormSq P wh).mpr fun j ↦
      le_antisymm (hsum0 ▸ Finset.single_le_sum (fun i _ ↦ cellNormSq_nonneg P i wh.1)
        (Finset.mem_univ j)) (cellNormSq_nonneg P j wh.1)
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj⟩
  let rhs : Module.Dual ℝ (dgSpace P k) :=
    { toFun := fun vh ↦ ddgRhs P f vh.1
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, ddgRhs_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦
          cellInner_add_right P j (integrableOn_mul_dgSpace_left P hf u j)
            (integrableOn_mul_dgSpace_left P hf v j)
      map_smul' := fun c u ↦ by
        simp only [Submodule.coe_smul, ddgRhs_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ cellInner_smul_right P j c f u.1 }
  obtain ⟨wh, hwh, huniq⟩ := hbij.existsUnique rhs
  simp_rw [isDDGSolution_def]
  exact ⟨wh, fun vh ↦ by simpa [L, rhs] using DFunLike.congr_fun hwh vh,
    fun yh hyh ↦ huniq yh (LinearMap.ext fun vh ↦ hyh vh)⟩

end GalerkinAndCoercivity

end Papers.arxiv_2402_08912
