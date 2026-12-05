module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel O. Ferreira, Chiara Ravazzi,
   Fabrizio Dabbene, Giuseppe C. Calafiore, "Power minimization and resource allocation in
   HetNets with uncertain channel-gains", arXiv:2411.05440, https://arxiv.org/abs/2411.05440.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Problem Formulation: Non-Convex OFDMA and Deterministic MIGP

This module formalizes Section III of Ferreira, Ravazzi, Dabbene, and Calafiore
(`arXiv:2411.05440`), defining the Signal-to-Interference-plus-Noise Ratio (SINR), the non-convex
mixed-integer OFDMA power minimization problem `(non-convex-OFDMA)`, the log-transformed
deterministic Mixed-Integer Geometric Program `(MIGP)` via piecewise power function
approximations of the Shannon–Hartley capacity law, and the exact upper-bound feasibility theorem
mapping any feasible `(MIGP)` point to a feasible `(non-convex-OFDMA)` point with equal power
objective.

## Main declarations

- `Papers.arxiv_2411_05440.ofdmaPowerObj`, `Papers.arxiv_2411_05440.migpPowerObj`: total base
  station transmission power objectives.
- `Papers.arxiv_2411_05440.sinr`: Signal-to-Interference-plus-Noise Ratio $S_{ij}(\mathcal{P})$.
- `Papers.arxiv_2411_05440.IsNonconvexOFDMAFeasible`: feasibility predicate for
  `(non-convex-OFDMA)`.
- `Papers.arxiv_2411_05440.IsPiecewisePowerLowerBound`: piecewise power function lower bound
  $a_\ell (1 + S)^{b_\ell} \leq \log_2(1 + S)$ on the Shannon–Hartley rate.
- `Papers.arxiv_2411_05440.migpConstraintVal`, `Papers.arxiv_2411_05440.migpRhs`: log-sum-exp
  constraint function $\hat{f}_\ell(q_j, u_{ij})$ and right-hand side $A_{ij\ell}$.
- `Papers.arxiv_2411_05440.IsDeterministicMIGPFeasible`: feasibility predicate for `(MIGP)`.
- `Papers.arxiv_2411_05440.isNonconvexOFDMAFeasible_of_isDeterministicMIGPFeasible`: every
  feasible solution of `(MIGP)` induces a feasible solution of `(non-convex-OFDMA)` with
  identical objective value.

## Source correspondence

Compiled source `MainArXiv.tex` (`arXiv:2411.05440`, Section III):
- `\label{SINR}`: `sinr`, `sinr_def`, `sinr_pos`, `sinr_nonneg`.
- `\label{eq:MIGP}`, `\label{eq:PCA}`: `migpPowerObj`, `migpConstraintVal`,
  `migpRhs`, `IsDeterministicMIGPFeasible`.
- `\label{min_NC}`, `\label{nonconvex-OFDMA}`: `ofdmaPowerObj`, `IsNonconvexOFDMAFeasible`,
  `isNonconvexOFDMAFeasible_of_isDeterministicMIGPFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Real Set

namespace Papers.arxiv_2411_05440

section Objectives

variable {N : ℕ}

/-- Total base station transmission power $\sum_{j=1}^N P_j$ in linear power variables. -/
def ofdmaPowerObj (P : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, P j

theorem ofdmaPowerObj_def (P : Fin N → ℝ) :
    ofdmaPowerObj P = ∑ j : Fin N, P j := rfl

/-- Total base station transmission power $\sum_{j=1}^N e^{q_j}$ in log-power variables
$q_j = \log P_j$. -/
noncomputable def migpPowerObj (q : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, Real.exp (q j)

theorem migpPowerObj_def (q : Fin N → ℝ) :
    migpPowerObj q = ∑ j : Fin N, Real.exp (q j) := rfl

@[simp]
theorem ofdmaPowerObj_exp_eq_migpPowerObj (q : Fin N → ℝ) :
    ofdmaPowerObj (fun j ↦ Real.exp (q j)) = migpPowerObj q := rfl

end Objectives

section SINR

variable {n N : ℕ}

/-- Signal-to-Interference-plus-Noise Ratio (SINR)
$$S_{ij}(\mathcal{P}) = \frac{P_j g_{ij}}{\eta^2 + \sum_{k \neq j} P_k g_{ik}}$$
for user `i : Fin n` and base station `j : Fin N`. -/
noncomputable def sinr (etaSq : ℝ) (g : Fin n → Fin N → ℝ) (P : Fin N → ℝ)
    (i : Fin n) (j : Fin N) : ℝ :=
  (P j * g i j) / (etaSq + ∑ k ∈ Finset.univ.erase j, P k * g i k)

theorem sinr_def (etaSq : ℝ) (g : Fin n → Fin N → ℝ) (P : Fin N → ℝ) (i : Fin n) (j : Fin N) :
    sinr etaSq g P i j =
      (P j * g i j) / (etaSq + ∑ k ∈ Finset.univ.erase j, P k * g i k) := rfl

/-- Strict positivity of SINR under positive noise power, transmit powers, and channel gains. -/
theorem sinr_pos {etaSq : ℝ} {g : Fin n → Fin N → ℝ} {P : Fin N → ℝ} {i : Fin n}
    (heta : 0 < etaSq) (hP : ∀ k, 0 < P k) (hg : ∀ k, 0 < g i k) (j : Fin N) :
    0 < sinr etaSq g P i j := by
  rw [sinr_def]
  have hnum : 0 < P j * g i j := mul_pos (hP j) (hg j)
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, P k * g i k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k).le (hg k).le
  exact div_pos hnum (by linarith)

/-- Nonnegativity of SINR under nonnegative noise power, transmit powers, and channel gains. -/
theorem sinr_nonneg {etaSq : ℝ} {g : Fin n → Fin N → ℝ} {P : Fin N → ℝ} {i : Fin n}
    (heta : 0 ≤ etaSq) (hP : ∀ k, 0 ≤ P k) (hg : ∀ k, 0 ≤ g i k) (j : Fin N) :
    0 ≤ sinr etaSq g P i j := by
  rw [sinr_def]
  have hnum : 0 ≤ P j * g i j := mul_nonneg (hP j) (hg j)
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, P k * g i k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hg k)
  exact div_nonneg hnum (by linarith)

end SINR

section NonconvexOFDMA

variable {n N : ℕ}

/-- Feasibility predicate for the non-convex mixed-integer OFDMA power minimization problem
`(non-convex-OFDMA)`:
1. Resource shares $x_{ij} \in [0, 1]$;
2. Binary user-BS association indicators $z_{ij} \in \{0, 1\}$;
3. Base station transmission powers $0 \leq P_j \leq \hat{P}_j$;
4. Each user connects to exactly one base station: $\sum_{j=1}^N z_{ij} = 1$;
5. Each base station allocates at most its full bandwidth: $\sum_{i=1}^n x_{ij} \leq 1$;
6. Individual user Shannon–Hartley throughput requirements:
   $\sum_{j=1}^N x_{ij} B_j \log_2(1 + S_{ij}(\mathcal{P})) z_{ij} \geq r_i$. -/
noncomputable def IsNonconvexOFDMAFeasible (etaSq : ℝ) (pHat B : Fin N → ℝ) (r : Fin n → ℝ)
    (g : Fin n → Fin N → ℝ) (x z : Fin n → Fin N → ℝ) (P : Fin N → ℝ) : Prop :=
  (∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i j, z i j = 0 ∨ z i j = 1) ∧
  (∀ j, P j ∈ Set.Icc (0 : ℝ) (pHat j)) ∧
  (∀ i, ∑ j : Fin N, z i j = 1) ∧
  (∀ j, ∑ i : Fin n, x i j ≤ 1) ∧
  (∀ i, r i ≤ ∑ j : Fin N, (x i j * B j * Real.logb 2 (1 + sinr etaSq g P i j)) * z i j)

theorem isNonconvexOFDMAFeasible_def (etaSq : ℝ) (pHat B : Fin N → ℝ) (r : Fin n → ℝ)
    (g : Fin n → Fin N → ℝ) (x z : Fin n → Fin N → ℝ) (P : Fin N → ℝ) :
    IsNonconvexOFDMAFeasible etaSq pHat B r g x z P ↔
      (∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, z i j = 0 ∨ z i j = 1) ∧
      (∀ j, P j ∈ Set.Icc (0 : ℝ) (pHat j)) ∧
      (∀ i, ∑ j : Fin N, z i j = 1) ∧
      (∀ j, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ i, r i ≤ ∑ j : Fin N,
        (x i j * B j * Real.logb 2 (1 + sinr etaSq g P i j)) * z i j) := Iff.rfl

end NonconvexOFDMA

section DeterministicMIGP

variable {n N m : ℕ}

/-- Piecewise power function lower bound on the Shannon–Hartley spectral efficiency
$\log_2(1 + S)$ over an operating SINR range `S : Set ℝ`: for every $s \in S$, at least one
approximation piece $\ell \in \{1, \dots, m\}$ satisfies
$a_\ell (1 + s)^{b_\ell} \leq \log_2(1 + s)$. -/
noncomputable def IsPiecewisePowerLowerBound (S : Set ℝ) (a b : Fin m → ℝ) : Prop :=
  ∀ s ∈ S, ∃ l : Fin m, a l * (1 + s) ^ (b l) ≤ Real.logb 2 (1 + s)

theorem isPiecewisePowerLowerBound_def (S : Set ℝ) (a b : Fin m → ℝ) :
    IsPiecewisePowerLowerBound S a b ↔
      ∀ s ∈ S, ∃ l : Fin m, a l * (1 + s) ^ (b l) ≤ Real.logb 2 (1 + s) := Iff.rfl

/-- Left-hand side $\hat{f}_\ell(q_j, u_{ij})$ of the deterministic `(MIGP)` throughput constraint:
$$\hat{f}_\ell(q_j, u_{ij}) = \log\left(\frac{\eta^2}{g_{ij}} e^{-q_j - u_{ij}/b_\ell}
  + \sum_{k \neq j} \frac{g_{ik}}{g_{ij}} e^{q_k - q_j - u_{ij}/b_\ell}\right).$$ -/
noncomputable def migpConstraintVal (etaSq : ℝ) (b : Fin m → ℝ) (g : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ) (i : Fin n) (j : Fin N) (l : Fin m) : ℝ :=
  Real.log
    ((etaSq / g i j) * Real.exp (-q j - u i j / b l) +
      ∑ k ∈ Finset.univ.erase j, (g i k / g i j) * Real.exp (q k - q j - u i j / b l))

theorem migpConstraintVal_def (etaSq : ℝ) (b : Fin m → ℝ) (g : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ) (i : Fin n) (j : Fin N) (l : Fin m) :
    migpConstraintVal etaSq b g q u i j l =
      Real.log
        ((etaSq / g i j) * Real.exp (-q j - u i j / b l) +
          ∑ k ∈ Finset.univ.erase j, (g i k / g i j) * Real.exp (q k - q j - u i j / b l)) := rfl

/-- Right-hand side constant $A_{ij\ell} = \frac{\log(B_j a_\ell / r_i)}{b_\ell}$ of the
`(MIGP)` throughput constraint. -/
noncomputable def migpRhs (B : Fin N → ℝ) (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) : ℝ :=
  Real.log (B j * a l / r i) / b l

theorem migpRhs_def (B : Fin N → ℝ) (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) :
    migpRhs B r a b i j l = Real.log (B j * a l / r i) / b l := rfl

/-- Feasibility predicate for the deterministic Mixed-Integer Geometric Program `(MIGP)` in
log-transformed variables $q_j = \log P_j$, $u_{ij} = \log x_{ij}$, and complement binary
association variables $\bar{z}_{ij} = 1 - z_{ij}$. -/
noncomputable def IsDeterministicMIGPFeasible (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ) (g : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) : Prop :=
  (∀ i j, Real.exp (u i j) ≤ 1) ∧
  (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
  (∀ j, Real.exp (q j) ≤ pHat j) ∧
  (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
  (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
  (∀ i j l, migpConstraintVal etaSq b g q u i j l ≤ migpRhs B r a b i j l + bigM * zBar i j)

theorem isDeterministicMIGPFeasible_def (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ) (g : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) :
    IsDeterministicMIGPFeasible etaSq bigM pHat B r a b g q u zBar ↔
      (∀ i j, Real.exp (u i j) ≤ 1) ∧
      (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
      (∀ j, Real.exp (q j) ≤ pHat j) ∧
      (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
      (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
      (∀ i j l,
        migpConstraintVal etaSq b g q u i j l ≤ migpRhs B r a b i j l + bigM * zBar i j) := Iff.rfl

/-- Strict positivity of the inner sum inside `migpConstraintVal` when $\eta^2 > 0$ and
$g_{ij} > 0$. -/
theorem migpConstraintVal_inner_pos {etaSq : ℝ} {b : Fin m → ℝ} {g : Fin n → Fin N → ℝ}
    {q : Fin N → ℝ} {u : Fin n → Fin N → ℝ} {i : Fin n}
    (heta : 0 < etaSq) (hg : ∀ k, 0 < g i k) (j : Fin N) (l : Fin m) :
    0 < (etaSq / g i j) * Real.exp (-q j - u i j / b l) +
      ∑ k ∈ Finset.univ.erase j, (g i k / g i j) * Real.exp (q k - q j - u i j / b l) := by
  have h1 : 0 < (etaSq / g i j) * Real.exp (-q j - u i j / b l) :=
    mul_pos (div_pos heta (hg j)) (Real.exp_pos _)
  have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase j,
      (g i k / g i j) * Real.exp (q k - q j - u i j / b l) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (div_nonneg (hg k).le (hg j).le) (Real.exp_nonneg _)
  linarith

/-- Exact algebraic identity linking `migpConstraintVal` to the SINR:
$$\exp(\hat{f}_\ell(q_j, u_{ij})) = e^{-u_{ij}/b_\ell} S_{ij}(e^q)^{-1}.$$ -/
theorem exp_migpConstraintVal_eq {etaSq : ℝ} {b : Fin m → ℝ} {g : Fin n → Fin N → ℝ}
    {q : Fin N → ℝ} {u : Fin n → Fin N → ℝ} {i : Fin n}
    (heta : 0 < etaSq) (hg : ∀ k, 0 < g i k) (j : Fin N) (l : Fin m) :
    Real.exp (migpConstraintVal etaSq b g q u i j l) =
      Real.exp (-u i j / b l) * (sinr etaSq g (fun k ↦ Real.exp (q k)) i j)⁻¹ := by
  rw [migpConstraintVal_def,
    Real.exp_log (migpConstraintVal_inner_pos heta hg j l)]
  have hgj : g i j ≠ 0 := (hg j).ne'
  have hqj : Real.exp (q j) ≠ 0 := Real.exp_ne_zero (q j)
  have hterm0 : (etaSq / g i j) * Real.exp (-q j - u i j / b l) =
      Real.exp (-u i j / b l) * (etaSq / (Real.exp (q j) * g i j)) := by
    have hexp : Real.exp (-q j - u i j / b l) =
        Real.exp (-u i j / b l) * (Real.exp (q j))⁻¹ := by
      rw [sub_eq_add_neg, add_comm (-q j), ← neg_div, Real.exp_add, Real.exp_neg]
    rw [hexp]
    field_simp
  have hsum : ∑ k ∈ Finset.univ.erase j,
      (g i k / g i j) * Real.exp (q k - q j - u i j / b l) =
      Real.exp (-u i j / b l) *
        ((∑ k ∈ Finset.univ.erase j, Real.exp (q k) * g i k) / (Real.exp (q j) * g i j)) := by
    have hmul_sum : Real.exp (-u i j / b l) *
        ((∑ k ∈ Finset.univ.erase j, Real.exp (q k) * g i k) / (Real.exp (q j) * g i j)) =
        ∑ k ∈ Finset.univ.erase j,
          (Real.exp (-u i j / b l) *
            ((Real.exp (q k) * g i k) / (Real.exp (q j) * g i j)) : ℝ) := by
      rw [← mul_div_assoc, div_eq_mul_inv,
        Finset.mul_sum (Finset.univ.erase j) (fun k ↦ Real.exp (q k) * g i k) _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (q k - q j - u i j / b l) =
        Real.exp (-u i j / b l) * Real.exp (q k) * (Real.exp (q j))⁻¹ := by
      have harg : q k - q j - u i j / b l = (-u i j / b l) + q k + (-q j) := by ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg]
    rw [hexp]
    field_simp
  rw [hterm0, hsum, ← mul_add, ← add_div, sinr_def, inv_div]

/-- When user `i` is assigned to base station `j` ($\bar{z}_{ij} = 0$), satisfaction of the
`(MIGP)` constraint $\hat{f}_\ell(q_j, u_{ij}) \leq A_{ij\ell}$ implies
$x_{ij} B_j a_\ell S_{ij}(e^q)^{b_\ell} \geq r_i$. -/
theorem power_approx_throughput_ge_of_migpConstraintVal_le
    {etaSq : ℝ} {B : Fin N → ℝ} {r : Fin n → ℝ} {a b : Fin m → ℝ} {g : Fin n → Fin N → ℝ}
    {q : Fin N → ℝ} {u : Fin n → Fin N → ℝ} {i : Fin n} {j : Fin N} {l : Fin m}
    (heta : 0 < etaSq) (hg : ∀ k, 0 < g i k) (hB : 0 < B j) (hr : 0 < r i)
    (ha : 0 < a l) (hb : 0 < b l)
    (hcon : migpConstraintVal etaSq b g q u i j l ≤ migpRhs B r a b i j l) :
    r i ≤ Real.exp (u i j) * B j * a l *
      (sinr etaSq g (fun k ↦ Real.exp (q k)) i j) ^ (b l) := by
  set S := sinr etaSq g (fun k ↦ Real.exp (q k)) i j
  have hS : 0 < S := sinr_pos heta (fun k ↦ Real.exp_pos (q k)) hg j
  have h1 : Real.exp (migpConstraintVal etaSq b g q u i j l) ≤
      Real.exp (migpRhs B r a b i j l) := Real.exp_le_exp.mpr hcon
  rw [exp_migpConstraintVal_eq heta hg j l] at h1
  have h2 : Real.exp (migpRhs B r a b i j l) = (B j * a l / r i) ^ ((b l)⁻¹) := by
    rw [migpRhs_def, div_eq_mul_inv, Real.exp_mul, Real.exp_log (by positivity)]
  rw [h2] at h1
  have h3 : (Real.exp (-u i j / b l) * S⁻¹) ^ (b l) ≤
      ((B j * a l / r i) ^ ((b l)⁻¹)) ^ (b l) :=
    Real.rpow_le_rpow (by positivity) h1 hb.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hb.ne', Real.rpow_one,
    Real.mul_rpow (Real.exp_nonneg _) (inv_nonneg.mpr hS.le),
    ← Real.exp_mul, div_mul_cancel₀ _ hb.ne', Real.exp_neg,
    Real.inv_rpow hS.le] at h3
  have hprod_pos : 0 < Real.exp (u i j) * S ^ (b l) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hS _)
  have h4 : 1 ≤ (B j * a l / r i) * (Real.exp (u i j) * S ^ (b l)) := by
    have hmul := mul_le_mul_of_nonneg_right h3 hprod_pos.le
    have hcancel : (Real.exp (u i j))⁻¹ * (S ^ (b l))⁻¹ * (Real.exp (u i j) * S ^ (b l)) = 1 := by
      have hu0 : Real.exp (u i j) ≠ 0 := Real.exp_ne_zero _
      have hs0 : S ^ (b l) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
      field_simp
    rwa [hcancel] at hmul
  have h5 : r i ≤ B j * a l * (Real.exp (u i j) * S ^ (b l)) := by
    have hmul := mul_le_mul_of_nonneg_left h4 hr.le
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hr.ne'] at hmul
    exact hmul
  linarith [show B j * a l * (Real.exp (u i j) * S ^ (b l)) =
    Real.exp (u i j) * B j * a l * S ^ (b l) by ring]

/-- Active-link Shannon–Hartley throughput bound: if $\bar{z}_{ij} = 0$ and the `(MIGP)`
constraints hold for all $\ell \in \mathrm{Fin}\ m$, then the piecewise power lower bound on `S`
yields $x_{ij} B_j \log_2(1 + S_{ij}(e^q)) \geq r_i$. -/
theorem active_link_throughput_ge_of_migp
    {S : Set ℝ} {etaSq : ℝ} {B : Fin N → ℝ} {r : Fin n → ℝ} {a b : Fin m → ℝ}
    {g : Fin n → Fin N → ℝ} {q : Fin N → ℝ} {u : Fin n → Fin N → ℝ} {i : Fin n} {j : Fin N}
    (heta : 0 < etaSq) (hg : ∀ k, 0 < g i k) (hB : 0 < B j) (hr : 0 < r i)
    (ha : ∀ l, 0 < a l) (hb : ∀ l, 0 < b l)
    (happrox : IsPiecewisePowerLowerBound S a b)
    (hsinr_mem : sinr etaSq g (fun k ↦ Real.exp (q k)) i j ∈ S)
    (hcon : ∀ l, migpConstraintVal etaSq b g q u i j l ≤ migpRhs B r a b i j l) :
    r i ≤ Real.exp (u i j) * B j *
      Real.logb 2 (1 + sinr etaSq g (fun k ↦ Real.exp (q k)) i j) := by
  set s := sinr etaSq g (fun k ↦ Real.exp (q k)) i j
  have hs : 0 < s := sinr_pos heta (fun k ↦ Real.exp_pos (q k)) hg j
  obtain ⟨l, hl⟩ := happrox s hsinr_mem
  have hpow : s ^ (b l) ≤ (1 + s) ^ (b l) :=
    Real.rpow_le_rpow hs.le (by linarith) (hb l).le
  have h1 := power_approx_throughput_ge_of_migpConstraintVal_le
    heta hg hB hr (ha l) (hb l) (hcon l)
  have hcoeff : 0 ≤ Real.exp (u i j) * B j * a l := by
    have := Real.exp_pos (u i j)
    have := ha l
    positivity
  have h2 : Real.exp (u i j) * B j * a l * s ^ (b l) ≤
      Real.exp (u i j) * B j * Real.logb 2 (1 + s) := by
    calc Real.exp (u i j) * B j * a l * s ^ (b l)
        ≤ Real.exp (u i j) * B j * a l * (1 + s) ^ (b l) :=
          mul_le_mul_of_nonneg_left hpow hcoeff
      _ = (Real.exp (u i j) * B j) * (a l * (1 + s) ^ (b l)) := by ring
      _ ≤ (Real.exp (u i j) * B j) * Real.logb 2 (1 + s) :=
          mul_le_mul_of_nonneg_left hl (mul_nonneg (Real.exp_nonneg _) hB.le)
  exact h1.trans h2

/-- Binary complement uniqueness: if $\bar{z}_{ij} \in \{0, 1\}$ for all $j \in \mathrm{Fin}\ N$
and $\sum_{j=1}^N \bar{z}_{ij} = N - 1$, there is a unique base station $j_0 \in \mathrm{Fin}\ N$
with $\bar{z}_{ij_0} = 0$ (and $\bar{z}_{ij} = 1$ for all $j \neq j_0$). -/
theorem exists_unique_zero_of_binary_sum_eq_sub_one {w : Fin N → ℝ}
    (hbin : ∀ j, w j = 0 ∨ w j = 1) (hsum : ∑ j : Fin N, w j = (N : ℝ) - 1) :
    ∃! j0 : Fin N, w j0 = 0 ∧ ∀ j ≠ j0, w j = 1 := by
  let S0 : Finset (Fin N) := Finset.univ.filter (fun j ↦ w j = 0)
  have hsplit : ∑ j : Fin N, w j =
      ∑ j ∈ S0, w j + ∑ j ∈ Finset.univ \ S0, w j := by
    rw [← Finset.sum_union disjoint_sdiff]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.subset_univ S0)).symm
  have hsum0 : ∑ j ∈ S0, w j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hsum1 : ∑ j ∈ Finset.univ \ S0, w j = ((Finset.univ \ S0).card : ℝ) := by
    have h1 : ∀ j ∈ Finset.univ \ S0, w j = 1 := by
      intro j hj
      have hne : w j ≠ 0 := by
        intro h0
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
      exact (hbin j).resolve_left hne
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_sdiff : (Finset.univ \ S0).card = N - S0.card := by
    simp [Finset.card_sdiff, Fintype.card_fin]
  have hcard_le : S0.card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S0
  rw [hsplit, hsum0, zero_add, hsum1, hcard_sdiff, Nat.cast_sub hcard_le] at hsum
  have hcard_one : S0.card = 1 := by
    have hcast : (S0.card : ℝ) = (1 : ℕ) := by push_cast; linarith
    exact Nat.cast_injective hcast
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcard_one
  refine ⟨j0, ⟨?_, ?_⟩, ?_⟩
  · have hmem : j0 ∈ S0 := by simp [hj0]
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    have hnotmem : j ∉ S0 := by simp [hj0, hj]
    have hne : w j ≠ 0 := fun h0 ↦ hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    exact (hbin j).resolve_left hne
  · intro j' ⟨hj'0, _⟩
    have hmem : j' ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'0⟩
    rw [hj0, Finset.mem_singleton] at hmem
    exact hmem

/-- **Upper-bound feasibility of `(MIGP)` for `(non-convex-OFDMA)`**: under positive noise power,
positive channel gains, positive bandwidths and user rate demands, and a piecewise power
function lower bound on $\log_2(1 + S)$ covering the active-link SINRs, any feasible solution
$(q, u, \bar{z})$ of `(MIGP)` maps via $x_{ij} = e^{u_{ij}}$, $z_{ij} = 1 - \bar{z}_{ij}$,
$P_j = e^{q_j}$ to a feasible solution of `(non-convex-OFDMA)` with identical total base station
power. -/
theorem isNonconvexOFDMAFeasible_of_isDeterministicMIGPFeasible
    {S : Set ℝ} {etaSq bigM : ℝ} {pHat B : Fin N → ℝ} {r : Fin n → ℝ}
    {a b : Fin m → ℝ} {g : Fin n → Fin N → ℝ}
    {q : Fin N → ℝ} {u zBar : Fin n → Fin N → ℝ}
    (heta : 0 < etaSq) (hg : ∀ i k, 0 < g i k)
    (hB : ∀ j, 0 < B j) (hr : ∀ i, 0 < r i)
    (ha : ∀ l, 0 < a l) (hb : ∀ l, 0 < b l)
    (happrox : IsPiecewisePowerLowerBound S a b)
    (hsinr_mem : ∀ i j, zBar i j = 0 → sinr etaSq g (fun k ↦ Real.exp (q k)) i j ∈ S)
    (hfeas : IsDeterministicMIGPFeasible etaSq bigM pHat B r a b g q u zBar) :
    IsNonconvexOFDMAFeasible etaSq pHat B r g
      (fun i j ↦ Real.exp (u i j))
      (fun i j ↦ 1 - zBar i j)
      (fun j ↦ Real.exp (q j)) := by
  rcases hfeas with ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, hcon⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨Real.exp_nonneg (u i j), hu_le i j⟩
  · intro i j
    rcases hz_bin i j with h0 | h1
    · right; linarith
    · left; linarith
  · intro j
    exact ⟨Real.exp_nonneg (q j), hq_le j⟩
  · intro i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hz_sum i]
    ring
  · exact hu_sum
  · intro i
    obtain ⟨j0, ⟨hj0_zero, hj0_others⟩, _⟩ :=
      exists_unique_zero_of_binary_sum_eq_sub_one (hz_bin i) (hz_sum i)
    have hcon_j0 : ∀ l, migpConstraintVal etaSq b g q u i j0 l ≤ migpRhs B r a b i j0 l := by
      intro l
      have h := hcon i j0 l
      rw [hj0_zero, mul_zero, add_zero] at h
      exact h
    have hrate_j0 := active_link_throughput_ge_of_migp
      heta (hg i) (hB j0) (hr i) ha hb happrox (hsinr_mem i j0 hj0_zero) hcon_j0
    have hsum_eq : ∑ j : Fin N,
        (Real.exp (u i j) * B j *
          Real.logb 2 (1 + sinr etaSq g (fun k ↦ Real.exp (q k)) i j)) * (1 - zBar i j) =
        Real.exp (u i j0) * B j0 *
          Real.logb 2 (1 + sinr etaSq g (fun k ↦ Real.exp (q k)) i j0) := by
      rw [Finset.sum_eq_single j0]
      · simp [hj0_zero]
      · intro j _ hne
        simp [hj0_others j hne]
      · intro hnotmem
        exact False.elim (hnotmem (Finset.mem_univ j0))
    rw [hsum_eq]
    exact hrate_j0

end DeterministicMIGP

end Papers.arxiv_2411_05440
