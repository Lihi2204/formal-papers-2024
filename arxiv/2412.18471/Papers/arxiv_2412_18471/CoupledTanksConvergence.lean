module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_2412_18471.CoupledTanks
public import Papers.arxiv_2412_18471.Observer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Gronwall

/-!
# Coupled Tanks Lyapunov Certificate, Finite-Time Convergence, and Benchmark Witness

This module formalizes the concrete Lyapunov-Rayleigh certificate for `K = [30, 200]ᵀ`, the
inverse modulating-transformation operator-norm bound, the sharp finite-time `κ`-fast and
exact-fast convergence theorems, and the joint intended-domain physical witness for Section 4
(`Example and Simulation study`) of Bahia Hadj Ali, Ania Adil, and Fazia Bedouhene,
*"Modulating function-based fast convergent observer for the Coupled Tanks system"*
(`arXiv:2412.18471v1`), under standard Lean axioms.

## Main declarations

* **Concrete Lyapunov and Rayleigh certificate (`K = !![30; 200]`)**:
  `coupledTanksGainK`, `coupledTanksLyapunovP`, `coupledTanksLyapunovQ`,
  `coupledTanksLyapunovP_posDef`, `coupledTanksLyapunovQ_posDef`, `coupledTanks_lyapunov_eq`,
  `coupledTanksLyapunovP_lambdaMax_le`, `coupledTanksLyapunovP_lambdaMin_ge`,
  `coupledTanksLyapunovQ_lambdaMin_ge`, `coupledTanksVarpi`, and
  `coupledTanksVarpi_gt_17_div_100`.
* **Inverse transformation bound and finite-time convergence**:
  `coupledTanks_inv_modulatingMatrix_two`, `coupledTanksTauBound`,
  `coupledTanks_inv_mulVec_norm_sq_le`, `coupledTanksTauBound_le_of_ge_038014`,
  `coupledTanks_error_sq_bound_of_nonneg`, `coupledTanks_finite_time_error_bound`,
  `coupledTanks_kappa_fast_convergent`, `coupledTanks_exact_fast_convergent`, and
  `coupledTanks_benchmark_finite_time_error_bound`.
* **Joint intended-domain physical witness and general-theory bridge**:
  `exists_coupledTanks_observer_witness`, `coupledTanksTransformedState_eq_transformedState`,
  `coupledTanksEstimate_eq_observerStateEstimate`, `coupledTanksVarpi_eq_lyapunovDecayRate`,
  `isCoupledTanksObserver_of_modulatingObserverTrajectory`, and
  `coupledTanks_kappa_fast_convergent_observerStateEstimate`.

## Source correspondence

Corresponds to `moad.tex`, Section `\label{sec_sim}`:
* Observer gain $K = [30, 200]^T$ and Lyapunov equation $(A_2 - K C_2)^T P + P (A_2 - K C_2) = -Q$:
  `coupledTanksGainK`, `coupledTanksLyapunovP`, `coupledTanksLyapunovQ`,
  `coupledTanks_lyapunov_eq`, `coupledTanksVarpi`.
* Inverse modulating matrix $T_2(\mu(t))^{-1}$ and finite-time estimation error bounds for
  $t \ge t_a$: `coupledTanks_inv_modulatingMatrix_two`, `coupledTanksTauBound`,
  `coupledTanks_finite_time_error_bound`, `coupledTanks_kappa_fast_convergent`,
  `coupledTanks_exact_fast_convergent`, `coupledTanks_benchmark_finite_time_error_bound`.
* Simulation setup ($z_0 = [4, 4]^T$, $\hat{\xi}_0 = [0, 4]^T$, $K = [30, 200]^T$,
  $t_a = 0.38014$) inside the physical operating domain: `exists_coupledTanks_observer_witness`.

## Formalization Notes note

In Section 4 of `arXiv:2412.18471v1`:
1. The stated condition $t_a > 0.38$ (and simulation setting $t_a = 0.38013$) is slightly below
   the exact threshold $-\ln(1 - 0.01^{1/4}) \approx 0.38013046$ for $\det T_2(\mu(t)) > 0.01$;
   the benchmark error bound and physical witness certify $t_a = 0.38014$.
2. The second row of the transformed system has $-\mu^{(2)}(t) y(t)$ rather than
   $+\mu^{(2)}(t) y(t)$, matching the observer equation so the output-dependent second-derivative
   terms cancel in the error dynamics.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2412_18471

/-! ### Concrete Lyapunov and Rayleigh Certificate for `K = !![30; 200]` -/

section LyapunovCertificate

/-- Observer gain matrix `K = [30, 200]ᵀ` used in the coupled-tanks observer. -/
def coupledTanksGainK : Matrix (Fin 2) (Fin 1) ℝ :=
  !![(30 : ℝ); 200]

/-- Definitional unfolding of `coupledTanksGainK`. -/
theorem coupledTanksGainK_def : coupledTanksGainK = !![(30 : ℝ); 200] := by rfl

/-- Entrywise evaluation of `coupledTanksGainK`. -/
@[simp, grind =]
theorem coupledTanksGainK_apply (r : Fin 2) (c : Fin 1) :
    coupledTanksGainK r c = (!![(30 : ℝ); 200] : Matrix (Fin 2) (Fin 1) ℝ) r c := by rfl

/-- Symmetric positive-definite Lyapunov certificate matrix
`P = [[1/25, -1/200], [-1/200, 1/1000]]`. -/
noncomputable def coupledTanksLyapunovP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 25, -1 / 200; -1 / 200, 1 / 1000]

/-- Definitional unfolding of `coupledTanksLyapunovP`. -/
theorem coupledTanksLyapunovP_def :
    coupledTanksLyapunovP = !![1 / 25, -1 / 200; -1 / 200, 1 / 1000] := by rfl

/-- Entrywise evaluation of `coupledTanksLyapunovP`. -/
@[simp, grind =]
theorem coupledTanksLyapunovP_apply (r c : Fin 2) :
    coupledTanksLyapunovP r c =
      (!![1 / 25, -1 / 200; -1 / 200, 1 / 1000] : Matrix (Fin 2) (Fin 2) ℝ) r c := by rfl

/-- Symmetric positive-definite Lyapunov RHS matrix
`Q = [[2/5, 1/100], [1/100, 1/100]]`. -/
noncomputable def coupledTanksLyapunovQ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / 5, 1 / 100; 1 / 100, 1 / 100]

/-- Definitional unfolding of `coupledTanksLyapunovQ`. -/
theorem coupledTanksLyapunovQ_def :
    coupledTanksLyapunovQ = !![2 / 5, 1 / 100; 1 / 100, 1 / 100] := by rfl

/-- Entrywise evaluation of `coupledTanksLyapunovQ`. -/
@[simp, grind =]
theorem coupledTanksLyapunovQ_apply (r c : Fin 2) :
    coupledTanksLyapunovQ r c =
      (!![2 / 5, 1 / 100; 1 / 100, 1 / 100] : Matrix (Fin 2) (Fin 2) ℝ) r c := by rfl

/-- Trace of `coupledTanksLyapunovP` equals `41 / 1000`. -/
theorem coupledTanksLyapunovP_trace : coupledTanksLyapunovP.trace = 41 / 1000 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, coupledTanksLyapunovP_apply]
  norm_num

/-- Lower quadratic-form bound `3 / 10000 * ‖x‖² ≤ xᵀ P x` for `coupledTanksLyapunovP`. -/
theorem coupledTanksLyapunovP_quad_lower (x : Fin 2 → ℝ) :
    (3 / 10000 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ coupledTanksLyapunovP *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledTanksLyapunovP_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : 0 ≤ 279 * x 0 ^ 2 + (50 * x 0 - 7 * x 1) ^ 2 := by positivity
  linarith

/-- Positive definiteness of `coupledTanksLyapunovP`. -/
theorem coupledTanksLyapunovP_posDef : coupledTanksLyapunovP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coupledTanksLyapunovP_apply]
  · intro x hx
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · change x 0 = 0
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      · change x 1 = 0
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) hne.symm
    have hq := coupledTanksLyapunovP_quad_lower x
    simp only [star_trivial]
    nlinarith

/-- Lower quadratic-form bound `9 / 1000 * ‖x‖² ≤ xᵀ Q x` for `coupledTanksLyapunovQ`. -/
theorem coupledTanksLyapunovQ_quad_lower (x : Fin 2 → ℝ) :
    (9 / 1000 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ coupledTanksLyapunovQ *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledTanksLyapunovQ_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : 0 ≤ 291 * x 0 ^ 2 + (10 * x 0 + x 1) ^ 2 := by positivity
  linarith

/-- Positive definiteness of `coupledTanksLyapunovQ`. -/
theorem coupledTanksLyapunovQ_posDef : coupledTanksLyapunovQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coupledTanksLyapunovQ_apply]
  · intro x hx
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · change x 0 = 0
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      · change x 1 = 0
        exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) hne.symm
    have hq := coupledTanksLyapunovQ_quad_lower x
    simp only [star_trivial]
    nlinarith

/-- Exact Lyapunov equation `(A₂ - K C₂)ᵀ P + P (A₂ - K C₂) = -Q` for `K = !![30; 200]`. -/
theorem coupledTanks_lyapunov_eq :
    (brunovskyA 2 - coupledTanksGainK * brunovskyC 2)ᵀ * coupledTanksLyapunovP +
      coupledTanksLyapunovP * (brunovskyA 2 - coupledTanksGainK * brunovskyC 2) =
      -coupledTanksLyapunovQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, brunovskyA_apply, brunovskyC_apply,
      coupledTanksGainK_apply, coupledTanksLyapunovP_apply, coupledTanksLyapunovQ_apply] <;>
    norm_num

private lemma le_eigenvalues₀_of_quad_lower {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsHermitian) {c : ℝ}
    (hquad : ∀ x : Fin 2 → ℝ, c * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ B *ᵥ x)
    (k : Fin (Fintype.card (Fin 2))) :
    c ≤ hB.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  set j : Fin 2 := e k
  set u : EuclideanSpace ℝ (Fin 2) := hB.eigenvectorBasis j
  have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hu : ‖u‖ = 1 := hB.eigenvectorBasis.orthonormal.1 j
    have hsq := EuclideanSpace.real_norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at hsq
    exact hsq.symm
  have heig : u.ofLp ⬝ᵥ B *ᵥ u.ofLp = hB.eigenvalues₀ k := by
    have hmul : B *ᵥ u.ofLp = hB.eigenvalues j • u.ofLp := hB.mulVec_eigenvectorBasis j
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hnorm
    rw [hdot, mul_one]
    exact hB.eigenvalues_apply_equivOfCardEq k
  have hq := hquad u.ofLp
  rw [heig] at hq
  change c * (u 0 ^ 2 + u 1 ^ 2) ≤ hB.eigenvalues₀ k at hq
  rwa [hnorm, mul_one] at hq

/-- Strict positivity of `λ_max(coupledTanksLyapunovP)`. -/
theorem coupledTanksLyapunovP_lambdaMax_pos :
    0 < coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [← coupledTanksLyapunovP_posDef.isHermitian.eigenvalues_apply_equivOfCardEq
    ⟨0, Fintype.card_pos⟩]
  exact coupledTanksLyapunovP_posDef.eigenvalues_pos _

/-- Explicit trace upper bound `λ_max(coupledTanksLyapunovP) ≤ 41 / 1000`. -/
theorem coupledTanksLyapunovP_lambdaMax_le :
    coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 41 / 1000 := by
  calc
    coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        ≤ coupledTanksLyapunovP.trace :=
          coupledTanksLyapunovP_posDef.posSemidef.eigenvalues₀_zero_le_trace
    _ = 41 / 1000 := coupledTanksLyapunovP_trace

/-- Explicit lower bound `3 / 10000 ≤ λ_min(coupledTanksLyapunovP)`. -/
theorem coupledTanksLyapunovP_lambdaMin_ge :
    (3 / 10000 : ℝ) ≤
      coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  le_eigenvalues₀_of_quad_lower coupledTanksLyapunovP_posDef.isHermitian
    coupledTanksLyapunovP_quad_lower _

/-- Strict positivity of `λ_min(coupledTanksLyapunovP)`. -/
theorem coupledTanksLyapunovP_lambdaMin_pos :
    0 < coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  lt_of_lt_of_le (by norm_num) coupledTanksLyapunovP_lambdaMin_ge

/-- Explicit lower bound `9 / 1000 ≤ λ_min(coupledTanksLyapunovQ)`. -/
theorem coupledTanksLyapunovQ_lambdaMin_ge :
    (9 / 1000 : ℝ) ≤
      coupledTanksLyapunovQ_posDef.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  le_eigenvalues₀_of_quad_lower coupledTanksLyapunovQ_posDef.isHermitian
    coupledTanksLyapunovQ_quad_lower _

/-- Coupled-tanks exponential decay rate `ϖ = λ_min(Q) / λ_max(P) - 1 * λ_max(P) * (1 + 0² + 0)`
corresponding to `M₀ = 1`, `M_u = 0`, `γ_f = γ_g = 0`. -/
noncomputable def coupledTanksVarpi : ℝ :=
  let lamMinQ := coupledTanksLyapunovQ_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  lamMinQ / lamMaxP - 1 * lamMaxP * (1 + 0 ^ 2 + 0)

/-- Definitional unfolding of `coupledTanksVarpi`. -/
theorem coupledTanksVarpi_def :
    coupledTanksVarpi =
      coupledTanksLyapunovQ_posDef.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
      1 * coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
        (1 + 0 ^ 2 + 0) := by rfl

/-- Numerical certificate `17 / 100 < coupledTanksVarpi`. -/
theorem coupledTanksVarpi_gt_17_div_100 : (17 / 100 : ℝ) < coupledTanksVarpi := by
  rw [coupledTanksVarpi_def]
  set lamMinQ := coupledTanksLyapunovQ_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hQ : (9 / 1000 : ℝ) ≤ lamMinQ := coupledTanksLyapunovQ_lambdaMin_ge
  have hPpos : 0 < lamMaxP := coupledTanksLyapunovP_lambdaMax_pos
  have hP : lamMaxP ≤ 41 / 1000 := coupledTanksLyapunovP_lambdaMax_le
  have hdiv : (9 / 41 : ℝ) ≤ lamMinQ / lamMaxP := by
    calc
      (9 / 41 : ℝ) = (9 / 1000 : ℝ) / (41 / 1000) := by norm_num
      _ ≤ (9 / 1000 : ℝ) / lamMaxP := div_le_div_of_nonneg_left (by norm_num) hPpos hP
      _ ≤ lamMinQ / lamMaxP := div_le_div_of_nonneg_right hQ hPpos.le
  linarith

/-- Strict positivity `0 < coupledTanksVarpi`. -/
theorem coupledTanksVarpi_pos : 0 < coupledTanksVarpi :=
  lt_trans (by norm_num) coupledTanksVarpi_gt_17_div_100

end LyapunovCertificate

/-! ### Inverse Transformation Bound and Finite-Time Convergence -/

section FiniteTimeErrorBound

/-- Explicit inverse of a `2 × 2` modulating transformation matrix `T₂(d)` when `d 0 ≠ 0`. -/
theorem coupledTanks_inv_modulatingMatrix_two {d : ℕ → ℝ} (hd : d 0 ≠ 0) :
    (modulatingMatrix 2 d)⁻¹ = !![(d 0)⁻¹, 0; d 1 / d 0 ^ 2, (d 0)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modulatingMatrix_two, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hd]
  · field_simp [hd]; ring
  · field_simp [hd]

/-- Explicit uniform upper bound on `‖T₂(μ(t))⁻¹‖²` for `t ≥ tₐ > 0`:
`τ(tₐ) = 2 / μ(tₐ)² + 4 e^{-2 tₐ} / μ(tₐ)³`. -/
noncomputable def coupledTanksTauBound (tₐ : ℝ) : ℝ :=
  2 / coupledTanksMu tₐ ^ 2 + 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3

/-- Definitional unfolding of `coupledTanksTauBound`. -/
theorem coupledTanksTauBound_def :
    coupledTanksTauBound =
      fun tₐ ↦ 2 / coupledTanksMu tₐ ^ 2 + 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3 := by
  rfl

/-- Pointwise evaluation of `coupledTanksTauBound`. -/
@[simp, grind =]
theorem coupledTanksTauBound_apply (tₐ : ℝ) :
    coupledTanksTauBound tₐ =
      2 / coupledTanksMu tₐ ^ 2 + 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3 := by rfl

/-- Positivity of `coupledTanksTauBound tₐ` for `tₐ > 0`. -/
theorem coupledTanksTauBound_pos {tₐ : ℝ} (htₐ : 0 < tₐ) : 0 < coupledTanksTauBound tₐ := by
  have hμ := coupledTanksMu_pos htₐ
  rw [coupledTanksTauBound_apply]
  positivity

/-- Uniform Euclidean operator norm-squared bound on `T₂(μ(t))⁻¹` for all `t ≥ tₐ > 0`. -/
theorem coupledTanks_inv_mulVec_norm_sq_le {tₐ t : ℝ} (htₐ : 0 < tₐ) (ht : tₐ ≤ t)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2
        ((modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t))⁻¹ *ᵥ v.ofLp)‖ ^ 2 ≤
      coupledTanksTauBound tₐ * ‖v‖ ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le htₐ ht
  have hμt_pos : 0 < coupledTanksMu t := coupledTanksMu_pos ht_pos
  have hμa_pos : 0 < coupledTanksMu tₐ := coupledTanksMu_pos htₐ
  have hd0 : (fun k ↦ iteratedDeriv k coupledTanksMu t) 0 ≠ 0 := by
    simpa [iteratedDeriv_zero] using hμt_pos.ne'
  rw [coupledTanks_inv_modulatingMatrix_two hd0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnormv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hnormv]
  set a : ℝ := (coupledTanksMu t)⁻¹
  set b : ℝ := iteratedDeriv 1 coupledTanksMu t / coupledTanksMu t ^ 2
  set Tinv : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(iteratedDeriv 0 coupledTanksMu t)⁻¹, 0;
        iteratedDeriv 1 coupledTanksMu t / iteratedDeriv 0 coupledTanksMu t ^ 2,
        (iteratedDeriv 0 coupledTanksMu t)⁻¹]
  have hcoord0 : ((WithLp.toLp 2 (Tinv *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 =
      (a * v 0) ^ 2 := by
    simp only [Tinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, iteratedDeriv_zero]
    simp [a]
  have hcoord1 : ((WithLp.toLp 2 (Tinv *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 =
      (b * v 0 + a * v 1) ^ 2 := by
    simp only [Tinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, iteratedDeriv_zero]
    simp [a, b]
  rw [hcoord0, hcoord1]
  have hcs :
      (a * v 0) ^ 2 + (b * v 0 + a * v 1) ^ 2 ≤ (2 * a ^ 2 + b ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hsq : 0 ≤ (a * v 0 - b * v 1) ^ 2 := sq_nonneg _
    have hsq0 : 0 ≤ a ^ 2 * v 1 ^ 2 := by positivity
    nlinarith
  have ha_le : a ^ 2 ≤ 1 / coupledTanksMu tₐ ^ 2 := by
    rw [show a ^ 2 = 1 / coupledTanksMu t ^ 2 by simp [a, div_eq_mul_inv]]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hμa_pos)
      (pow_le_pow_left₀ hμa_pos.le (coupledTanksMu_le_of_le htₐ.le ht) 2)
  have hb_eq : b ^ 2 = 4 * Real.exp (-2 * t) / coupledTanksMu t ^ 3 := by
    dsimp [b]
    rw [coupledTanksMu_deriv1, coupledTanksMu_apply]
    have hexp1 : 1 - Real.exp (-t) ≠ 0 :=
      sub_ne_zero.2 (Real.exp_lt_one_iff.2 (by linarith)).ne'
    have hexp_mul : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    field_simp [hexp1]
    rw [hexp_mul, show -(2 * t) = -2 * t by ring]
    ring
  have hb_le : b ^ 2 ≤ 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3 := by
    rw [hb_eq]
    have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-2 * tₐ) := Real.exp_le_exp.2 (by linarith)
    have hpow_le : coupledTanksMu tₐ ^ 3 ≤ coupledTanksMu t ^ 3 :=
      pow_le_pow_left₀ hμa_pos.le (coupledTanksMu_le_of_le htₐ.le ht) 3
    calc
      4 * Real.exp (-2 * t) / coupledTanksMu t ^ 3
          ≤ 4 * Real.exp (-2 * tₐ) / coupledTanksMu t ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (pow_pos hμt_pos 3).le
      _ ≤ 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hμa_pos 3) hpow_le
  have hsum : 2 * a ^ 2 + b ^ 2 ≤ coupledTanksTauBound tₐ := by
    rw [coupledTanksTauBound_apply]
    have h2a : 2 * a ^ 2 ≤ 2 / coupledTanksMu tₐ ^ 2 := by
      linarith [ha_le, show 2 * (1 / coupledTanksMu tₐ ^ 2) = 2 / coupledTanksMu tₐ ^ 2 by ring]
    linarith [h2a, hb_le]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum (by positivity))

/-- Explicit numerical bound `coupledTanksTauBound tₐ ≤ 4200` whenever `tₐ ≥ 0.38014`. -/
theorem coupledTanksTauBound_le_of_ge_038014 {tₐ : ℝ} (htₐ : 38014 / 100000 ≤ tₐ) :
    coupledTanksTauBound tₐ ≤ 4200 := by
  have ht_pos : 0 < tₐ := by linarith
  have hdet : (1 / 100 : ℝ) < coupledTanksMu tₐ ^ 2 := by
    simpa [det_modulatingMatrix_two, iteratedDeriv_zero] using
      coupledTanks_det_gt_of_ge_038014 htₐ
  have hμ_ge : (1 / 10 : ℝ) < coupledTanksMu tₐ := by
    by_contra hle
    push Not at hle
    have hsq := pow_le_pow_left₀ (coupledTanksMu_nonneg ht_pos.le) hle 2
    linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
  have hexp_le : Real.exp (-2 * tₐ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : 2 / coupledTanksMu tₐ ^ 2 ≤ 200 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    linarith
  have h2 : 4 * Real.exp (-2 * tₐ) / coupledTanksMu tₐ ^ 3 ≤ 4000 := by
    have hpow : (1 / 1000 : ℝ) ≤ coupledTanksMu tₐ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) hμ_ge.le 3
      linarith [show ((1 / 10 : ℝ) ^ 3) = 1 / 1000 by norm_num]
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    nlinarith
  rw [coupledTanksTauBound_apply]
  linarith

private lemma dotProduct_lyapunov_symm {M P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (v : Fin 2 → ℝ) :
    2 * (v ⬝ᵥ (P *ᵥ (M *ᵥ v))) = v ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ v) := by
  have hsym : Pᵀ = P := by simpa [Matrix.IsHermitian] using hP
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hswap : v ⬝ᵥ (Mᵀ *ᵥ (P *ᵥ v)) = v ⬝ᵥ (P *ᵥ (M *ᵥ v)) := by
    rw [dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, ← Matrix.vecMul_transpose,
      hsym, ← dotProduct_mulVec]
  rw [hswap]
  ring

/-- Concrete Lyapunov-Gronwall bound on the transformed coupled-tanks observer error
`‖ξ(t) - ξ̂(t)‖²` for all `t ≥ 0` when `K = !![30; 200]` and `|φ(z(t), Vp(t))| ≤ δ`. -/
theorem coupledTanks_error_sq_bound_of_nonneg {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hδ : 0 ≤ δ) (hphi : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) :
    let ξ := coupledTanksTransformedState z
    let lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ‖ξ t - ξHat t‖ ^ 2 ≤
      (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * t) +
        (δ ^ 2 / (coupledTanksVarpi * lamMinP)) * (1 - Real.exp (-coupledTanksVarpi * t)) := by
  dsimp only
  set ξ := coupledTanksTransformedState z
  set e : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ξ s - ξHat s
  set P := coupledTanksLyapunovP
  set Q := coupledTanksLyapunovQ
  set hP := coupledTanksLyapunovP_posDef
  set hQ := coupledTanksLyapunovQ_posDef
  set lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinP := hP.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMinQ := hQ.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set V : ℝ → ℝ := fun s ↦ ⟪e s, P.toEuclideanLin (e s)⟫_ℝ
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    nlinarith [norm_nonneg e₁]
  set M : Matrix (Fin 2) (Fin 2) ℝ := brunovskyA 2 - coupledTanksGainK * brunovskyC 2
  set V' : ℝ → ℝ := fun s ↦
    -⟪e s, Q.toEuclideanLin (e s)⟫_ℝ +
      2 * (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) *
        ⟪P.toEuclideanLin (e s), e₁⟫_ℝ
  have hV_deriv : ∀ s ≥ 0, HasDerivWithinAt V (V' s) (Set.Ici 0) s := by
    intro s hs
    have he_deriv := hasDerivWithinAt_coupledTanks_error_lp hz hobs hs
    let Pclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) P
    have hclm := Pclm.hasFDerivAt.comp_hasDerivWithinAt s he_deriv
    have hinner := HasDerivWithinAt.inner ℝ he_deriv hclm
    have hfn : (fun τ ↦ ⟪e τ, (Pclm ∘ e) τ⟫_ℝ) = V := by
      ext τ
      simp [V, Pclm, Matrix.toEuclideanCLM_apply]
    have hsym_op := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      (M *ᵥ (e s).ofLp + (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) •
        fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
    have heq : ⟪e s, Pclm w⟫_ℝ + ⟪w, Pclm (e s)⟫_ℝ = V' s := by
      simp only [Pclm, Matrix.toEuclideanCLM_apply]
      have hswap : ⟪w, P.toEuclideanLin (e s)⟫_ℝ = ⟪e s, P.toEuclideanLin w⟫_ℝ := by
        rw [← hsym_op w (e s), real_inner_comm]
      rw [hswap, ← two_mul]
      have hlin : P.toEuclideanLin w =
          P.toEuclideanLin (WithLp.toLp 2 (M *ᵥ (e s).ofLp)) +
            (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) • P.toEuclideanLin e₁ := by
        rw [← map_smul, ← map_add]
        rfl
      rw [hlin, inner_add_right, real_inner_smul_right, mul_add]
      have hlyap : 2 * ⟪e s, P.toEuclideanLin (WithLp.toLp 2 (M *ᵥ (e s).ofLp))⟫_ℝ =
          -⟪e s, Q.toEuclideanLin (e s)⟫_ℝ := by
        have hdot1 : ⟪e s, P.toEuclideanLin (WithLp.toLp 2 (M *ᵥ (e s).ofLp))⟫_ℝ =
            (e s).ofLp ⬝ᵥ (P *ᵥ (M *ᵥ (e s).ofLp)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        have hdot2 : ⟪e s, Q.toEuclideanLin (e s)⟫_ℝ = (e s).ofLp ⬝ᵥ (Q *ᵥ (e s).ofLp) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hdot1, hdot2, dotProduct_lyapunov_symm hP.isHermitian,
          show Mᵀ * P + P * M = -Q from coupledTanks_lyapunov_eq, Matrix.neg_mulVec,
          dotProduct_neg]
      have hsym2 : ⟪e s, P.toEuclideanLin e₁⟫_ℝ = ⟪P.toEuclideanLin (e s), e₁⟫_ℝ :=
        (hsym_op (e s) e₁).symm
      rw [hlyap, hsym2]
      dsimp only [V']
      ring
    rw [hfn] at hinner
    dsimp only [e, ξ, Function.comp_apply] at hinner heq
    exact hinner.congr_deriv heq
  have hV_ineq : ∀ s ≥ 0, V' s ≤ -coupledTanksVarpi * V s + δ ^ 2 := by
    intro s hs
    have hQ_lo : lamMinQ * ‖e s‖ ^ 2 ≤ ⟪e s, Q.toEuclideanLin (e s)⟫_ℝ :=
      hQ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (e s)
    have hP_norm : ‖P.toEuclideanLin (e s)‖ ≤ lamMaxP * ‖e s‖ :=
      hP.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm (e s)
    have hcs_inner : |⟪P.toEuclideanLin (e s), e₁⟫_ℝ| ≤ lamMaxP * ‖e s‖ := by
      calc
        |⟪P.toEuclideanLin (e s), e₁⟫_ℝ| ≤ ‖P.toEuclideanLin (e s)‖ * ‖e₁‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖P.toEuclideanLin (e s)‖ := by rw [he₁_norm, mul_one]
        _ ≤ lamMaxP * ‖e s‖ := hP_norm
    have hcoeff_abs : |coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)| ≤ δ := by
      rw [abs_mul]
      calc
        |coupledTanksMu s| * |coupledTanksPhi p (z s) (Vp s)|
            ≤ 1 * δ := mul_le_mul (abs_coupledTanksMu_le_one hs) (hphi s hs)
              (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ
    have hyoung : 2 * (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) *
        ⟪P.toEuclideanLin (e s), e₁⟫_ℝ ≤ lamMaxP ^ 2 * ‖e s‖ ^ 2 + δ ^ 2 := by
      have h1 : 2 * (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) *
          ⟪P.toEuclideanLin (e s), e₁⟫_ℝ ≤
          2 * (|coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)| *
            |⟪P.toEuclideanLin (e s), e₁⟫_ℝ|) := by
        calc
          2 * (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) *
              ⟪P.toEuclideanLin (e s), e₁⟫_ℝ
              ≤ |2 * (coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)) *
                  ⟪P.toEuclideanLin (e s), e₁⟫_ℝ| := le_abs_self _
          _ = 2 * (|coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)| *
                |⟪P.toEuclideanLin (e s), e₁⟫_ℝ|) := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
      have h2 : |coupledTanksMu s * coupledTanksPhi p (z s) (Vp s)| *
          |⟪P.toEuclideanLin (e s), e₁⟫_ℝ| ≤ δ * (lamMaxP * ‖e s‖) :=
        mul_le_mul hcoeff_abs hcs_inner (abs_nonneg _) hδ
      have h3 : 2 * (δ * (lamMaxP * ‖e s‖)) ≤ (lamMaxP * ‖e s‖) ^ 2 + δ ^ 2 := by
        nlinarith [sq_nonneg (lamMaxP * ‖e s‖ - δ)]
      linarith [show (lamMaxP * ‖e s‖) ^ 2 = lamMaxP ^ 2 * ‖e s‖ ^ 2 by ring]
    have hV_up : V s ≤ lamMaxP * ‖e s‖ ^ 2 :=
      hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (e s)
    have hϖ_pos : 0 < coupledTanksVarpi := coupledTanksVarpi_pos
    have hPmax_pos : 0 < lamMaxP := coupledTanksLyapunovP_lambdaMax_pos
    have hϖ_mul : coupledTanksVarpi * lamMaxP = lamMinQ - lamMaxP ^ 2 := by
      rw [coupledTanksVarpi_def]
      change (lamMinQ / lamMaxP - 1 * lamMaxP * (1 + 0 ^ 2 + 0)) * lamMaxP = lamMinQ - lamMaxP ^ 2
      field_simp [hPmax_pos.ne']
      ring
    have hVs_scaled : coupledTanksVarpi * V s ≤ (lamMinQ - lamMaxP ^ 2) * ‖e s‖ ^ 2 := by
      calc
        coupledTanksVarpi * V s ≤ coupledTanksVarpi * (lamMaxP * ‖e s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV_up hϖ_pos.le
        _ = (coupledTanksVarpi * lamMaxP) * ‖e s‖ ^ 2 := by ring
        _ = (lamMinQ - lamMaxP ^ 2) * ‖e s‖ ^ 2 := by rw [hϖ_mul]
    dsimp only [V']
    linarith
  have hϖ_ne : coupledTanksVarpi ≠ 0 := coupledTanksVarpi_pos.ne'
  let g : ℝ → ℝ := fun s ↦ V s - δ ^ 2 / coupledTanksVarpi
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    have hcd := ((hV_deriv s hs.1).sub_const (δ ^ 2 / coupledTanksVarpi)).continuousWithinAt
    exact hcd.mono Set.Icc_subset_Ici_self
  have hg_deriv : ∀ x ∈ Set.Ico 0 t, ∀ r, V' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (g z - g x) < r := by
    intro x hx r hr
    have hx_deriv := ((hV_deriv x hx.1).sub_const (δ ^ 2 / coupledTanksVarpi)).mono
      (Set.Ici_subset_Ici.2 hx.1)
    exact hx_deriv.liminf_right_slope_le hr
  have hg_bound : ∀ x ∈ Set.Ico 0 t, V' x ≤ (-coupledTanksVarpi) * g x + 0 := by
    intro x hx
    have hx_ineq := hV_ineq x hx.1
    change V' x ≤ (-coupledTanksVarpi) * (V x - δ ^ 2 / coupledTanksVarpi) + 0
    have hcalc : (-coupledTanksVarpi) * (V x - δ ^ 2 / coupledTanksVarpi) =
        -coupledTanksVarpi * V x + δ ^ 2 := by
      field_simp [hϖ_ne]
      ring
    linarith
  have hgr := le_gronwallBound_of_liminf_deriv_right_le hg_cont hg_deriv le_rfl hg_bound t
    ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at hgr
  have hVt : V t ≤ V 0 * Real.exp (-coupledTanksVarpi * t) +
      (δ ^ 2 / coupledTanksVarpi) * (1 - Real.exp (-coupledTanksVarpi * t)) := by
    change V t - δ ^ 2 / coupledTanksVarpi ≤
      (V 0 - δ ^ 2 / coupledTanksVarpi) * Real.exp (-coupledTanksVarpi * t) at hgr
    linarith
  have hV0 : V 0 ≤ lamMaxP * ‖ξHat 0‖ ^ 2 := by
    have h0_up : V 0 ≤ lamMaxP * ‖e 0‖ ^ 2 :=
      hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (e 0)
    have he0 : e 0 = -ξHat 0 := by
      change coupledTanksTransformedState z 0 - ξHat 0 = -ξHat 0
      rw [coupledTanksTransformedState_zero_time, zero_sub]
    rwa [he0, norm_neg] at h0_up
  have hVt_lo : lamMinP * ‖e t‖ ^ 2 ≤ V t :=
    hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (e t)
  have hPmin_pos : 0 < lamMinP := coupledTanksLyapunovP_lambdaMin_pos
  have hexp_nn : 0 ≤ Real.exp (-coupledTanksVarpi * t) := (Real.exp_pos _).le
  have hV_comb : lamMinP * ‖e t‖ ^ 2 ≤
      lamMaxP * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * t) +
        (δ ^ 2 / coupledTanksVarpi) * (1 - Real.exp (-coupledTanksVarpi * t)) := by
    calc
      lamMinP * ‖e t‖ ^ 2 ≤ V t := hVt_lo
      _ ≤ V 0 * Real.exp (-coupledTanksVarpi * t) +
            (δ ^ 2 / coupledTanksVarpi) * (1 - Real.exp (-coupledTanksVarpi * t)) := hVt
      _ ≤ (lamMaxP * ‖ξHat 0‖ ^ 2) * Real.exp (-coupledTanksVarpi * t) +
            (δ ^ 2 / coupledTanksVarpi) * (1 - Real.exp (-coupledTanksVarpi * t)) := by
          gcongr
  have hdiv := div_le_div_of_nonneg_right hV_comb hPmin_pos.le
  rw [mul_div_cancel_left₀ _ hPmin_pos.ne'] at hdiv
  calc
    ‖ξ t - ξHat t‖ ^ 2 = ‖e t‖ ^ 2 := rfl
    _ ≤ (lamMaxP * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * t) +
          (δ ^ 2 / coupledTanksVarpi) * (1 - Real.exp (-coupledTanksVarpi * t))) / lamMinP := hdiv
    _ = (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * t) +
          (δ ^ 2 / (coupledTanksVarpi * lamMinP)) * (1 - Real.exp (-coupledTanksVarpi * t)) := by
        field_simp [hPmin_pos.ne', hϖ_ne]

/-- Concrete finite-time state estimation error bound for the coupled-tanks observer with gain
`K = !![30; 200]` at any post-activation time `t ≥ tₐ > 0`. -/
theorem coupledTanks_finite_time_error_bound {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {tₐ δ : ℝ}
    (htₐ : 0 < tₐ) (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hδ : 0 ≤ δ) (hphi : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ δ)
    {t : ℝ} (ht : tₐ ≤ t) :
    let lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ‖z t - coupledTanksEstimate tₐ ξHat t‖ ^ 2 ≤
      coupledTanksTauBound tₐ *
        ((lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
          δ ^ 2 / (coupledTanksVarpi * lamMinP)) := by
  dsimp only
  have ht_pos : 0 < t := lt_of_lt_of_le htₐ ht
  set T : Matrix (Fin 2) (Fin 2) ℝ :=
    modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t)
  have hunit : IsUnit T := isUnit_modulatingMatrix_coupledTanksMu ht_pos
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hunit
  have hdiff : z t - coupledTanksEstimate tₐ ξHat t =
      WithLp.toLp 2 (T⁻¹ *ᵥ (coupledTanksTransformedState z t - ξHat t).ofLp) := by
    rw [coupledTanksEstimate_of_ge ξHat ht]
    have hinv : T⁻¹ *ᵥ (coupledTanksTransformedState z t).ofLp = (z t).ofLp := by
      rw [coupledTanksTransformedState_ofLp, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T hdet, Matrix.one_mulVec]
    ext i
    change (z t).ofLp i - (T⁻¹ *ᵥ (ξHat t).ofLp) i =
      (T⁻¹ *ᵥ ((coupledTanksTransformedState z t).ofLp - (ξHat t).ofLp)) i
    rw [Matrix.mulVec_sub, Pi.sub_apply, hinv]
  have htau :=
    coupledTanks_inv_mulVec_norm_sq_le htₐ ht (coupledTanksTransformedState z t - ξHat t)
  set lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have herr := coupledTanks_error_sq_bound_of_nonneg hz hobs hδ hphi ht_pos.le
  dsimp only at herr
  have hexp_le : Real.exp (-coupledTanksVarpi * t) ≤ Real.exp (-coupledTanksVarpi * tₐ) :=
    Real.exp_le_exp.2 (by nlinarith [coupledTanksVarpi_pos])
  have hone_sub_le : 1 - Real.exp (-coupledTanksVarpi * t) ≤ 1 := by
    linarith [(Real.exp_pos (-coupledTanksVarpi * t)).le]
  have hPmax_nn : 0 ≤ lamMaxP := coupledTanksLyapunovP_lambdaMax_pos.le
  have hPmin_pos : 0 < lamMinP := coupledTanksLyapunovP_lambdaMin_pos
  have hϖ_pos : 0 < coupledTanksVarpi := coupledTanksVarpi_pos
  have hterm1 : (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * t) ≤
      (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) := by
    gcongr
  have hterm2 : (δ ^ 2 / (coupledTanksVarpi * lamMinP)) * (1 - Real.exp (-coupledTanksVarpi * t)) ≤
      δ ^ 2 / (coupledTanksVarpi * lamMinP) :=
    (mul_le_mul_of_nonneg_left hone_sub_le (by positivity)).trans_eq (mul_one _)
  have herr' : ‖coupledTanksTransformedState z t - ξHat t‖ ^ 2 ≤
      (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
        δ ^ 2 / (coupledTanksVarpi * lamMinP) :=
    herr.trans (add_le_add hterm1 hterm2)
  rw [hdiff]
  exact htau.trans (mul_le_mul_of_nonneg_left herr' (coupledTanksTauBound_pos htₐ).le)

/-- Sharp `κ`-fast convergence of the coupled-tanks observer when `0 < δ` or `ξ̂(0) ≠ 0`, with
`κ = √(τ(tₐ) * ((λ_max(P) / λ_min(P)) * ‖ξ̂(0)‖² * e^{-ϖ tₐ} + δ² / (ϖ * λ_min(P))))`. -/
theorem coupledTanks_kappa_fast_convergent {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {tₐ δ : ℝ}
    (htₐ : 0 < tₐ) (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hδ : 0 ≤ δ) (hphi : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ δ)
    (hpos : 0 < δ ∨ ξHat 0 ≠ 0) :
    let lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let κ := Real.sqrt (coupledTanksTauBound tₐ *
      ((lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
        δ ^ 2 / (coupledTanksVarpi * lamMinP)))
    IsKappaFastConvergent 0 tₐ κ z (coupledTanksEstimate tₐ ξHat) := by
  dsimp only
  set lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set R : ℝ := coupledTanksTauBound tₐ *
    ((lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
      δ ^ 2 / (coupledTanksVarpi * lamMinP))
  have hPmax_pos : 0 < lamMaxP := coupledTanksLyapunovP_lambdaMax_pos
  have hPmin_pos : 0 < lamMinP := coupledTanksLyapunovP_lambdaMin_pos
  have hϖ_pos : 0 < coupledTanksVarpi := coupledTanksVarpi_pos
  have htau_pos : 0 < coupledTanksTauBound tₐ := coupledTanksTauBound_pos htₐ
  have hsum_pos :
      0 < (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
        δ ^ 2 / (coupledTanksVarpi * lamMinP) := by
    rcases hpos with hδ_pos | hξ0_ne
    · have ht1 : 0 ≤ (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) :=
        by positivity
      have ht2 : 0 < δ ^ 2 / (coupledTanksVarpi * lamMinP) := by positivity
      linarith
    · have hnorm_pos : 0 < ‖ξHat 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ0_ne)
      have ht1 : 0 < (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) :=
        mul_pos (mul_pos (div_pos hPmax_pos hPmin_pos) hnorm_pos) (Real.exp_pos _)
      have ht2 : 0 ≤ δ ^ 2 / (coupledTanksVarpi * lamMinP) := by positivity
      linarith
  have hR_pos : 0 < R := mul_pos htau_pos hsum_pos
  have hκ_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hR_pos
  refine isKappaFastConvergent_iff.2 ⟨htₐ.le, hκ_pos, fun t ht ↦ ?_⟩
  have hsq : ‖z t - coupledTanksEstimate tₐ ξHat t‖ ^ 2 ≤ R :=
    coupledTanks_finite_time_error_bound htₐ hz hobs hδ hphi ht
  calc
    ‖z t - coupledTanksEstimate tₐ ξHat t‖
        = Real.sqrt (‖z t - coupledTanksEstimate tₐ ξHat t‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hsq

/-- Exact-fast convergence (`‖z(t) - ẑ(t)‖ = 0` for all `t ≥ tₐ`) of the coupled-tanks observer
when `ξ̂(0) = 0` and `φ(z(t), Vp(t)) = 0` on `[0, ∞)`. -/
theorem coupledTanks_exact_fast_convergent {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {tₐ : ℝ}
    (htₐ : 0 < tₐ) (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hξ0 : ξHat 0 = 0)
    (hphi : ∀ t ≥ 0, coupledTanksPhi p (z t) (Vp t) = 0) :
    IsExactFastConvergent 0 tₐ z (coupledTanksEstimate tₐ ξHat) := by
  refine isExactFastConvergent_iff.2 ⟨htₐ.le, fun t ht ↦ ?_⟩
  have hphi0 : ∀ s ≥ 0, |coupledTanksPhi p (z s) (Vp s)| ≤ 0 := fun s hs ↦ by
    rw [hphi s hs, abs_zero]
  have hsq := coupledTanks_finite_time_error_bound htₐ hz hobs le_rfl hphi0 ht
  dsimp only at hsq
  rw [hξ0] at hsq
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, add_zero] at hsq
  exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))

/-- Benchmark specialization of the finite-time error bound with `ξ̂(0) = [0, 4]ᵀ` (`‖ξ̂(0)‖² = 16`)
and activation time `tₐ ≥ 0.38014` (`det T₂(μ(t)) > 0.01`), yielding an explicit rational
coefficient bound in `δ`. -/
theorem coupledTanks_benchmark_finite_time_error_bound {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {tₐ δ : ℝ}
    (htₐ : 38014 / 100000 ≤ tₐ) (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hξ0 : ξHat 0 = WithLp.toLp 2 ![0, 4])
    (hδ : 0 ≤ δ) (hphi : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ δ)
    {t : ℝ} (ht : tₐ ≤ t) :
    ‖z t - coupledTanksEstimate tₐ ξHat t‖ ^ 2 ≤
      4200 * ((410 / 3) * 16 * Real.exp (-(17 / 100) * tₐ) +
        δ ^ 2 / ((17 / 100) * (3 / 10000))) := by
  set lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have ht_pos : 0 < tₐ := by linarith
  have hbase := coupledTanks_finite_time_error_bound ht_pos hz hobs hδ hphi ht
  dsimp only at hbase
  have hnorm0 : ‖ξHat 0‖ ^ 2 = 16 := by
    rw [hξ0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have htau : coupledTanksTauBound tₐ ≤ 4200 := coupledTanksTauBound_le_of_ge_038014 htₐ
  have hPmax_le : lamMaxP ≤ 41 / 1000 := coupledTanksLyapunovP_lambdaMax_le
  have hPmin_ge : (3 / 10000 : ℝ) ≤ lamMinP := coupledTanksLyapunovP_lambdaMin_ge
  have hϖ_gt : (17 / 100 : ℝ) < coupledTanksVarpi := coupledTanksVarpi_gt_17_div_100
  have hPmin_pos : 0 < lamMinP := coupledTanksLyapunovP_lambdaMin_pos
  have hratio : lamMaxP / lamMinP ≤ 410 / 3 := by
    calc
      lamMaxP / lamMinP ≤ (41 / 1000 : ℝ) / lamMinP :=
        div_le_div_of_nonneg_right hPmax_le hPmin_pos.le
      _ ≤ (41 / 1000 : ℝ) / (3 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPmin_ge
      _ = 410 / 3 := by norm_num
  have hexp_le : Real.exp (-coupledTanksVarpi * tₐ) ≤ Real.exp (-(17 / 100) * tₐ) :=
    Real.exp_le_exp.2 (by nlinarith [ht_pos, hϖ_gt])
  have hterm1 : (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) ≤
      (410 / 3) * 16 * Real.exp (-(17 / 100) * tₐ) := by
    rw [hnorm0]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hratio (by norm_num)) hexp_le
      (Real.exp_pos _).le (by positivity)
  have hterm2 : δ ^ 2 / (coupledTanksVarpi * lamMinP) ≤ δ ^ 2 / ((17 / 100) * (3 / 10000)) := by
    refine div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) ?_
    exact mul_le_mul hϖ_gt.le hPmin_ge (by norm_num) coupledTanksVarpi_pos.le
  have hcomb := add_le_add hterm1 hterm2
  refine hbase.trans (mul_le_mul htau hcomb ?_ (by positivity))
  have hPmax_nn : 0 ≤ lamMaxP := coupledTanksLyapunovP_lambdaMax_pos.le
  have hϖ_pos : 0 < coupledTanksVarpi := coupledTanksVarpi_pos
  positivity

end FiniteTimeErrorBound

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for the coupled-tanks system and unknown-`φ`
observer (`K = !![30; 200]`, `z₀ = [4, 4]ᵀ`, `ξ̂₀ = [0, 4]ᵀ`, `tₐ = 0.38014`): exhibits a genuine
non-constant trajectory `z` inside `coupledTanksPhysicalDomain coupledTanksBenchmark`, a bounded
time-varying input `Vp`, bounded non-constant acceleration `φ(z, Vp)`, and a matching observer
trajectory `ξ̂` satisfying `det T₂(μ(t)) > 0.01` and `κ`-fast convergence for all `t ≥ tₐ`. -/
theorem exists_coupledTanks_observer_witness :
    ∃ (Vp : ℝ → ℝ) (z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (κ : ℝ),
      z 0 = WithLp.toLp 2 ![4, 4] ∧
      ξHat 0 = WithLp.toLp 2 ![0, 4] ∧
      (∀ t ≥ 0, z t ∈ coupledTanksPhysicalDomain coupledTanksBenchmark) ∧
      IsCoupledTanksTrajectory coupledTanksBenchmark 0 Vp z ∧
      IsBoundedInputFrom 0 Vp 6000 ∧
      (∀ t ≥ 0, |coupledTanksPhi coupledTanksBenchmark (z t) (Vp t)| ≤ 4) ∧
      IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat ∧
      IsKappaFastConvergent 0 (38014 / 100000) κ z
        (coupledTanksEstimate (38014 / 100000) ξHat) ∧
      z 0 ≠ z 1 ∧ ξHat 0 ≠ ξHat 1 ∧
      coupledTanksPhi coupledTanksBenchmark (z 0) (Vp 0) ≠
        coupledTanksPhi coupledTanksBenchmark (z 1) (Vp 1) := by
  let p := coupledTanksBenchmark
  let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![8 - 4 * Real.exp (-t), 4 * Real.exp (-t)]
  let Vp : ℝ → ℝ :=
    fun t ↦ (-4 * Real.exp (-t) - coupledTanksDrift p (z t)) / coupledTanksInputCoeff p (z t)
  let p0 : ℝ := -4 / 171 + 1 / 18 - 4 / 119
  let p1 : ℝ := 4 / 171 - 2 / 18 + 12 / 119
  let c2 : ℝ := (4 + p1) / 10 + p0
  let c1 : ℝ := -p0 - c2
  let e1 : ℝ → ℝ := fun t ↦
    c1 * Real.exp (-10 * t) + c2 * Real.exp (-20 * t) -
      (4 / 171) * Real.exp (-t) + (1 / 18) * Real.exp (-2 * t) - (4 / 119) * Real.exp (-3 * t)
  let e2 : ℝ → ℝ := fun t ↦
    -10 * c1 * Real.exp (-10 * t) - 20 * c2 * Real.exp (-20 * t) +
      (4 / 171) * Real.exp (-t) - (2 / 18) * Real.exp (-2 * t) + (12 / 119) * Real.exp (-3 * t) +
      30 * e1 t
  let ξHat : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ coupledTanksTransformedState z t - WithLp.toLp 2 ![e1 t, e2 t]
  have hz_dom : ∀ t ≥ 0, z t ∈ coupledTanksPhysicalDomain p := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [mem_coupledTanksPhysicalDomain_iff]
    have hz0 : 4 ≤ z t 0 := by
      change 4 ≤ 8 - 4 * Real.exp (-t)
      linarith
    have hz1 : 0 < z t 1 := by
      change 0 < 4 * Real.exp (-t)
      linarith
    have hsqrt : 0 < Real.sqrt (2 * p.g * z t 0) :=
      Real.sqrt_pos.2 (mul_pos (mul_pos two_pos p.g_pos) (by linarith))
    refine ⟨by linarith, ?_⟩
    exact add_pos (mul_pos p.At2_pos hz1) (mul_pos p.Ao2_pos hsqrt)
  have hphi_eq : ∀ t ≥ 0, coupledTanksPhi p (z t) (Vp t) = -4 * Real.exp (-t) := by
    intro t ht
    rw [coupledTanksPhi_eq_affine]
    have hcoeff_ne : coupledTanksInputCoeff p (z t) ≠ 0 :=
      (coupledTanksInputCoeff_neg_of_mem_domain (hz_dom t ht)).ne
    change coupledTanksDrift p (z t) +
      coupledTanksInputCoeff p (z t) *
        ((-4 * Real.exp (-t) - coupledTanksDrift p (z t)) / coupledTanksInputCoeff p (z t)) =
      -4 * Real.exp (-t)
    rw [mul_div_cancel₀ _ hcoeff_ne]
    ring
  have hz_traj : IsCoupledTanksTrajectory p 0 Vp z := by
    rw [isCoupledTanksTrajectory_iff_coords]
    refine ⟨hz_dom, fun t ht ↦ ?_⟩
    rw [hphi_eq t ht]
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · change HasDerivAt (fun s ↦ 8 - 4 * Real.exp (-s)) (4 * Real.exp (-t)) t
      exact ((hasDerivAt_const t (8 : ℝ)).sub (hexp_d.const_mul 4)).congr_deriv (by ring)
    · change HasDerivAt (fun s ↦ 4 * Real.exp (-s)) (-4 * Real.exp (-t)) t
      exact (hexp_d.const_mul 4).congr_deriv (by ring)
  have d_exp : ∀ (c t : ℝ), HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
    intro c t
    exact ((Real.hasDerivAt_exp (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  have he1_deriv : ∀ t : ℝ, HasDerivAt e1 (e2 t - 30 * e1 t) t := by
    intro t
    have d1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hsum := ((((((d_exp (-10) t).const_mul c1).add ((d_exp (-20) t).const_mul c2)).sub
      (d1.const_mul (4 / 171))).add ((d_exp (-2) t).const_mul (1 / 18))).sub
      ((d_exp (-3) t).const_mul (4 / 119)))
    exact hsum.congr_deriv (by dsimp [e1, e2]; ring)
  have he2_deriv : ∀ t : ℝ,
      HasDerivAt e2 (-200 * e1 t + coupledTanksMu t * (-4 * Real.exp (-t))) t := by
    intro t
    have d1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hsum := ((((((d_exp (-10) t).const_mul (-10 * c1)).sub
      ((d_exp (-20) t).const_mul (20 * c2))).add
      (d1.const_mul (4 / 171))).sub ((d_exp (-2) t).const_mul (2 / 18))).add
      ((d_exp (-3) t).const_mul (12 / 119))).add ((he1_deriv t).const_mul 30)
    refine hsum.congr_deriv ?_
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp3 : Real.exp (-t) ^ 2 * Real.exp (-t) = Real.exp (-3 * t) := by
      rw [hexp2, ← Real.exp_add]; congr 1; ring
    rw [coupledTanksMu_apply]
    symm
    calc
      -200 * e1 t + (1 - Real.exp (-t)) ^ 2 * (-4 * Real.exp (-t))
          = -200 * e1 t - 4 * Real.exp (-t) + 8 * Real.exp (-t) ^ 2 -
              4 * (Real.exp (-t) ^ 2 * Real.exp (-t)) := by ring
      _ = -200 * e1 t - 4 * Real.exp (-t) + 8 * Real.exp (-2 * t) - 4 * Real.exp (-3 * t) := by
          rw [hexp3, hexp2]
      _ = -10 * c1 * (-10 * Real.exp (-10 * t)) - 20 * c2 * (-20 * Real.exp (-20 * t)) +
            4 / 171 * -Real.exp (-t) - 2 / 18 * (-2 * Real.exp (-2 * t)) +
            12 / 119 * (-3 * Real.exp (-3 * t)) + 30 * (e2 t - 30 * e1 t) := by
          dsimp [e1, e2]; ring
  have he1_0 : e1 0 = 0 := by
    dsimp [e1, c1, c2, p0, p1]; simp only [mul_zero, neg_zero, Real.exp_zero]; norm_num
  have he2_0 : e2 0 = -4 := by
    dsimp [e2, e1, c1, c2, p0, p1]; simp only [mul_zero, neg_zero, Real.exp_zero]; norm_num
  have hξHat0_eq : ξHat 0 = WithLp.toLp 2 ![0, 4] := by
    change coupledTanksTransformedState z 0 - WithLp.toLp 2 ![e1 0, e2 0] = WithLp.toLp 2 ![0, 4]
    rw [coupledTanksTransformedState_zero_time, zero_sub, he1_0, he2_0]
    ext i; fin_cases i <;> norm_num
  have hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat := by
    rw [isCoupledTanksObserver_iff_eliminated]
    refine ⟨by rw [hξHat0_eq]; rfl, fun t ht ↦ ?_⟩
    obtain ⟨hξ0, hξ1⟩ := hasDerivAt_coupledTanksTransformedState hz_traj ht
    have hcoord0 : coupledTanksTransformedState z t 0 = coupledTanksMu t * outputOf z t :=
      coupledTanksTransformedState_coord_zero z t
    refine ⟨?_, ?_⟩
    · have hd := (hξ0.hasDerivWithinAt (s := Set.Ici 0)).sub
        ((he1_deriv t).hasDerivWithinAt (s := Set.Ici 0))
      convert hd using 1
      · ext s; simp [ξHat]
      · have hsub : ξHat t 1 = coupledTanksTransformedState z t 1 - e2 t := by simp [ξHat]
        have hsub0 : ξHat t 0 = coupledTanksTransformedState z t 0 - e1 t := by simp [ξHat]
        rw [hsub, hsub0, hcoord0]; norm_num [coupledTanksGainK_apply]; ring
    · have hd := (hξ1.hasDerivWithinAt (s := Set.Ici 0)).sub
        ((he2_deriv t).hasDerivWithinAt (s := Set.Ici 0))
      convert hd using 1
      · ext s; simp [ξHat]
      · have hsub0 : ξHat t 0 = coupledTanksTransformedState z t 0 - e1 t := by simp [ξHat]
        rw [hsub0, hcoord0, hphi_eq t ht]; norm_num [coupledTanksGainK_apply]; ring
  have hphi_bdd : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ 4 := by
    intro t ht
    rw [hphi_eq t ht, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    norm_num; linarith
  have hVp_bdd : IsBoundedInputFrom 0 Vp 6000 := by
    rw [isBoundedInputFrom_iff]
    refine ⟨by norm_num, fun t ht ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hz0_ge : 4 ≤ z t 0 := by change 4 ≤ 8 - 4 * Real.exp (-t); linarith
    have hz0_le : z t 0 ≤ 8 := by change 8 - 4 * Real.exp (-t) ≤ 8; linarith
    have hz1_pos : 0 < z t 1 := by change 0 < 4 * Real.exp (-t); linarith
    have hz1_le : z t 1 ≤ 4 := by change 4 * Real.exp (-t) ≤ 4; linarith
    have hpg : p.g = 981 := coupledTanksBenchmark_g
    have hp1 : p.At1 = 155179 / 10000 := coupledTanksBenchmark_At1
    have hp2 : p.At2 = 155179 / 10000 := coupledTanksBenchmark_At2
    have ho1 : p.Ao1 = 1781 / 10000 := coupledTanksBenchmark_Ao1
    have ho2 : p.Ao2 = 1781 / 10000 := coupledTanksBenchmark_Ao2
    have hkp : p.Kp = 33 / 10 := coupledTanksBenchmark_Kp
    have hsqrt_lo : 88 ≤ Real.sqrt (2 * p.g * z t 0) := by
      rw [hpg, Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqrt_hi : Real.sqrt (2 * p.g * z t 0) ≤ 126 := by
      rw [hpg, Real.sqrt_le_left (by norm_num)]; linarith
    have hdrift_abs : |coupledTanksDrift p (z t)| ≤ 2 := by
      rw [coupledTanksDrift_apply]
      have ht1 : |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2)| ≤ 1 := by
        rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos p.Ao1_pos)
          p.g_pos)) (mul_pos p.At1_pos p.At2_pos)), hp1, hp2, ho1, hpg]
        norm_num
      have ht2 : |(p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))| ≤ 1 := by
        have hpos_term : 0 ≤ (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0)) :=
          mul_nonneg (div_nonneg (mul_nonneg p.Ao2_pos.le p.g_pos.le) p.At2_pos.le)
            (div_nonneg hz1_pos.le (by linarith))
        rw [abs_of_nonneg hpos_term]
        have hratio : z t 1 / Real.sqrt (2 * p.g * z t 0) ≤ 4 / 88 :=
          div_le_div₀ (by norm_num) hz1_le (by norm_num) hsqrt_lo
        calc
          (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))
              ≤ (p.Ao2 * p.g / p.At2) * (4 / 88) :=
                mul_le_mul_of_nonneg_left hratio
                  (div_nonneg (mul_nonneg p.Ao2_pos.le p.g_pos.le) p.At2_pos.le)
          _ ≤ 1 := by rw [ho2, hpg, hp2]; norm_num
      calc
        |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) -
            (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))|
            ≤ |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2)| +
                |(p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add ht1 ht2
        _ = 2 := by norm_num
    have hcoeff_lo : (1 / 1000 : ℝ) ≤ |coupledTanksInputCoeff p (z t)| := by
      have hneg := coupledTanksInputCoeff_neg_of_mem_domain (hz_dom t ht)
      rw [abs_of_neg hneg, coupledTanksInputCoeff_apply]
      have hdenom_le : p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)) ≤
          48640 := by rw [hp1, hp2, ho2]; nlinarith
      have hdenom_pos :
          0 < p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)) :=
        mul_pos (mul_pos p.At1_pos p.At2_pos) (coupledTanks_denom_pos (hz_dom t ht))
      have hnum_ge : (80 : ℝ) ≤ p.Ao1 ^ 2 * p.g * p.Kp := by rw [ho1, hpg, hkp]; norm_num
      calc
        (1 / 1000 : ℝ) ≤ 80 / 48640 := by norm_num
        _ ≤ (p.Ao1 ^ 2 * p.g * p.Kp) /
              (p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0))) :=
            div_le_div₀ (by linarith [hnum_ge]) hnum_ge hdenom_pos hdenom_le
        _ = -(-(p.Ao1 ^ 2 * p.g * p.Kp) /
              (p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)))) := by ring
    have hnum_le : |-4 * Real.exp (-t) - coupledTanksDrift p (z t)| ≤ 6 := by
      have h1 : |-4 * Real.exp (-t)| ≤ 4 := by
        rw [abs_mul, abs_neg, abs_of_pos hexp_pos]; norm_num; linarith
      calc
        |-4 * Real.exp (-t) - coupledTanksDrift p (z t)|
            ≤ |-4 * Real.exp (-t)| + |coupledTanksDrift p (z t)| := abs_sub _ _
        _ ≤ 4 + 2 := add_le_add h1 hdrift_abs
        _ = 6 := by norm_num
    change |(-4 * Real.exp (-t) - coupledTanksDrift p (z t)) /
      coupledTanksInputCoeff p (z t)| ≤ 6000
    rw [abs_div]
    calc
      |-4 * Real.exp (-t) - coupledTanksDrift p (z t)| / |coupledTanksInputCoeff p (z t)|
          ≤ 6 / (1 / 1000) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hcoeff_lo
      _ = 6000 := by norm_num
  have hconv := coupledTanks_kappa_fast_convergent (p := p) (tₐ := 38014 / 100000) (δ := 4)
    (by norm_num) hz_traj hobs (by norm_num) hphi_bdd (Or.inl (by norm_num))
  dsimp only at hconv
  refine ⟨Vp, z, ξHat, _, ?_, hξHat0_eq, hz_dom, hz_traj, hVp_bdd, hphi_bdd, hobs, hconv,
    ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [z]; norm_num
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp only [z, Matrix.cons_val_zero, neg_zero, Real.exp_zero, mul_one] at h0
    linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have hξ0 : ξHat 0 0 = 0 := by rw [hξHat0_eq]; rfl
    have he1_1 : ξHat 1 0 = coupledTanksMu 1 * (8 - 4 * Real.exp (-1)) - e1 1 := by
      change coupledTanksTransformedState z 1 0 - e1 1 = _
      rw [coupledTanksTransformedState_coord_zero, outputOf_succ]; rfl
    rw [hξ0, he1_1] at h0
    have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_prod : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_neg1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1 : ℝ)]
    have hmu1_ge : (1 / 4 : ℝ) ≤ coupledTanksMu 1 := by
      rw [coupledTanksMu_apply]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1 : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2
      linarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    have hz1_ge : (6 : ℝ) ≤ 8 - 4 * Real.exp (-1 : ℝ) := by linarith
    have hprod_ge : (3 / 2 : ℝ) ≤ coupledTanksMu 1 * (8 - 4 * Real.exp (-1 : ℝ)) := by nlinarith
    have he1_lt : e1 1 < 1 := by
      dsimp [e1, c1, c2, p0, p1]; simp only [mul_one]
      linarith [Real.exp_pos (-10 : ℝ),
        Real.exp_le_one_iff.2 (show (-20 : ℝ) ≤ 0 by norm_num), Real.exp_pos (-1 : ℝ),
        Real.exp_le_one_iff.2 (show (-2 : ℝ) ≤ 0 by norm_num), Real.exp_pos (-3 : ℝ)]
    linarith only [h0, hprod_ge, he1_lt]
  · rw [hphi_eq 0 le_rfl, hphi_eq 1 zero_le_one]
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

end NonVacuityWitness

/-! ### Bridge to General Modulating-Function Observer Theory -/

section GeneralTheoryBridge

/-- On `[0, ∞)`, `coupledTanksTransformedState` agrees with the general `transformedState`
instantiated at `n = 2`, `t₀ = 0`, and `μ = coupledTanksMu`. -/
theorem coupledTanksTransformedState_eq_transformedState
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    coupledTanksTransformedState z t = transformedState 2 0 coupledTanksMu z t := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  change (coupledTanksTransformedState z t).ofLp = (transformedState 2 0 coupledTanksMu z t).ofLp
  rw [coupledTanksTransformedState_eq_iteratedDerivWithin z ht, transformedState_ofLp]
  congr 2
  ext k
  rw [modulatingJet_apply]

/-- For nonnegative activation time `0 ≤ tₐ`, `coupledTanksEstimate` agrees identically with the
general `observerStateEstimate` instantiated at `n = 2`, `t₀ = 0`, and `μ = coupledTanksMu`. -/
theorem coupledTanksEstimate_eq_observerStateEstimate {tₐ : ℝ} (htₐ : 0 ≤ tₐ)
    (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) :
    coupledTanksEstimate tₐ ξHat = observerStateEstimate 2 0 tₐ coupledTanksMu ξHat := by
  ext t i
  by_cases hlt : t < tₐ
  · rw [coupledTanksEstimate_of_lt ξHat hlt, observerStateEstimate_of_lt hlt]
  · have hge : tₐ ≤ t := not_lt.mp hlt
    have ht0 : 0 ≤ t := htₐ.trans hge
    have hjet : (fun k ↦ iteratedDeriv k coupledTanksMu t) =
        modulatingJet 0 coupledTanksMu t := by
      ext k
      rw [modulatingJet_apply, iteratedDerivWithin_coupledTanksMu_eq ht0]
    rw [coupledTanksEstimate_of_ge ξHat hge, observerStateEstimate_of_le hge, hjet]

/-- `coupledTanksVarpi` equals the general `lyapunovDecayRate` at `M₀ = 1`, `Mᵤ = 0`,
`γₐ = 0`, `γ_b = 0`. -/
theorem coupledTanksVarpi_eq_lyapunovDecayRate :
    coupledTanksVarpi =
      lyapunovDecayRate 1 0 0 0
        (eigenMax (by omega : 1 ≤ 2) coupledTanksLyapunovP coupledTanksLyapunovP_posDef.isHermitian)
        (eigenMin (by omega : 1 ≤ 2) coupledTanksLyapunovQ
          coupledTanksLyapunovQ_posDef.isHermitian) := by
  rw [coupledTanksVarpi_def, lyapunovDecayRate_apply, eigenMax_def, eigenMin_def]
  ring

/-- Every general `IsModulatingObserverTrajectory` with zero drift approximations `(0, 0)` on
`Fin 2` at `t₀ = 0` and `μ = coupledTanksMu` satisfies `IsCoupledTanksObserver`. -/
theorem isCoupledTanksObserver_of_modulatingObserverTrajectory
    {K : Matrix (Fin 2) (Fin 1) ℝ} {u y : ℝ → ℝ} {ξHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsModulatingObserverTrajectory 2 0 coupledTanksMu 0 0 K u y ξHat) :
    IsCoupledTanksObserver K y ξHat := by
  rw [isModulatingObserverTrajectory_iff] at h
  rcases h with ⟨h0, yHat, hyHat, hode⟩
  rw [isCoupledTanksObserver_def]
  refine ⟨h0 (by omega), yHat, fun t ht ↦ ⟨hyHat (by omega) t ht, ?_, ?_⟩⟩
  · have hjet1 : modulatingJet 0 coupledTanksMu t 1 = iteratedDeriv 1 coupledTanksMu t := by
      rw [modulatingJet_apply, iteratedDerivWithin_coupledTanksMu_eq ht]
    have hd0 := ((hasDerivAt_pi.mp (hode t ht)) 0).hasDerivWithinAt (s := Set.Ici 0)
    have hrhs :
        (brunovskyA 2 *ᵥ (ξHat t).ofLp +
            y t • modulatingBAlpha 2 (modulatingJet 0 coupledTanksMu t) +
            (coupledTanksMu t * ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t (ξHat t) +
              (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t (ξHat t) * u t)) •
              (fun i ↦ brunovskyB0 2 i 0) +
            (coupledTanksMu t * (y t - yHat t)) • fun i ↦ K i 0) 0 =
          ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * y t +
            K 0 0 * coupledTanksMu t * (y t - yHat t) := by
      simp only [Pi.zero_apply, zero_mul, add_zero, mul_zero, zero_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, brunovskyA_mulVec_apply, modulatingBAlpha_two, hjet1]
      dsimp
      ring
    exact hrhs ▸ hd0
  · have hjet2 : modulatingJet 0 coupledTanksMu t 2 = iteratedDeriv 2 coupledTanksMu t := by
      rw [modulatingJet_apply, iteratedDerivWithin_coupledTanksMu_eq ht]
    have hd1 := ((hasDerivAt_pi.mp (hode t ht)) 1).hasDerivWithinAt (s := Set.Ici 0)
    have hrhs :
        (brunovskyA 2 *ᵥ (ξHat t).ofLp +
            y t • modulatingBAlpha 2 (modulatingJet 0 coupledTanksMu t) +
            (coupledTanksMu t * ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t (ξHat t) +
              (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t (ξHat t) * u t)) •
              (fun i ↦ brunovskyB0 2 i 0) +
            (coupledTanksMu t * (y t - yHat t)) • fun i ↦ K i 0) 1 =
          -iteratedDeriv 2 coupledTanksMu t * y t +
            K 1 0 * coupledTanksMu t * (y t - yHat t) := by
      simp only [Pi.zero_apply, zero_mul, add_zero, mul_zero, zero_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, brunovskyA_mulVec_apply, modulatingBAlpha_two, hjet2]
      dsimp
      ring
    exact hrhs ▸ hd1

/-- `κ`-fast convergence of the coupled-tanks observer expressed directly in terms of the general
`observerStateEstimate 2 0 tₐ coupledTanksMu ξHat`. -/
theorem coupledTanks_kappa_fast_convergent_observerStateEstimate {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} {tₐ δ : ℝ}
    (htₐ : 0 < tₐ) (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver coupledTanksGainK (outputOf z) ξHat)
    (hδ : 0 ≤ δ) (hphi : ∀ t ≥ 0, |coupledTanksPhi p (z t) (Vp t)| ≤ δ)
    (hpos : 0 < δ ∨ ξHat 0 ≠ 0) :
    let lamMaxP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinP := coupledTanksLyapunovP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let κ := Real.sqrt (coupledTanksTauBound tₐ *
      ((lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-coupledTanksVarpi * tₐ) +
        δ ^ 2 / (coupledTanksVarpi * lamMinP)))
    IsKappaFastConvergent 0 tₐ κ z (observerStateEstimate 2 0 tₐ coupledTanksMu ξHat) := by
  dsimp only
  rw [← coupledTanksEstimate_eq_observerStateEstimate htₐ.le ξHat]
  exact coupledTanks_kappa_fast_convergent htₐ hz hobs hδ hphi hpos

end GeneralTheoryBridge

end Papers.arxiv_2412_18471
