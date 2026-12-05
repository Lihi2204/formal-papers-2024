module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_20810.DifferentialGame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Oligopoly Game of Resource Extraction, Rationalization, and Competition Index

Formalization of Sections 1, 4, and 5 of Juan Pablo Rincón-Zapatero,
*"What does a dynamic oligopoly maximize? The continuous time Markov case"*
(`arXiv:2407.20810v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_20810.oligopolyDynamics`,
  `Papers.arxiv_2407_20810.oligopolyPayoffFunctional`: stock dynamics
  $\dot{y} = -\sum_{j=1}^N u^j$ and discounted payoff $J^i(t, x, u)$.
* `Papers.arxiv_2407_20810.IsSymmetricInOthers`, `Papers.arxiv_2407_20810.partialU`,
  `Papers.arxiv_2407_20810.partialUU`, `Papers.arxiv_2407_20810.IsIncreasingConcaveInOwn`:
  competitor symmetry, partial derivatives $L^i_{u^j}$ and $L^i_{u^i u^j}$, and strict own
  concavity.
* `Papers.arxiv_2407_20810.ownRiskIndex`, `Papers.arxiv_2407_20810.externalityIndex`: indices
  $E_i(u)$ and $E_{-i}(u)$, Arrow--Pratt specialization, and externality sign characterizations.
* `Papers.arxiv_2407_20810.oligopolyMPNEPDELHS`,
  `Papers.arxiv_2407_20810.hasDerivAt_oligopolyConservativePDE`,
  `Papers.arxiv_2407_20810.symmetricOwnRiskIndex`,
  `Papers.arxiv_2407_20810.symmetricExternalityIndex`,
  `Papers.arxiv_2407_20810.oligopolyMPNEPDELHS_symmetric_iff_gamePDE`: MPNE PDE system,
  conservative derivation, and reduction along $(u, \ldots, u)$ to `\eqref{game}`.
* `Papers.arxiv_2407_20810.fictitiousMonopolyDynamics`,
  `Papers.arxiv_2407_20810.fictitiousMonopolyCostate`,
  `Papers.arxiv_2407_20810.fictitiousMonopolyPayoff`,
  `Papers.arxiv_2407_20810.fictitiousMonopolyBequestDeriv`,
  `Papers.arxiv_2407_20810.controlTerminalCondition`,
  `Papers.arxiv_2407_20810.controlTerminalCondition_fictitiousMonopoly`,
  `Papers.arxiv_2407_20810.theorem1_same_sign_C_terminal_counterexample`,
  `Papers.arxiv_2407_20810.theorem1_symmetric_oligopoly_rationalization`,
  `Papers.arxiv_2407_20810.theorem1_symmetric_oligopoly_rationalization_of_utility`,
  `Papers.arxiv_2407_20810.theorem1_rationalizes_witness`: rationalizing control problem
  $\mathrm{OC} = (\ell, \rho, f, b)$, terminal condition $\ell' + b_x f' = 0$, counterexample to
  same-sign $C$, utility-level PDE equivalence, and end-to-end 2-player CARA witness.
* `Papers.arxiv_2407_20810.monopolyExtractionRate`,
  `Papers.arxiv_2407_20810.competitionIndex`,
  `Papers.arxiv_2407_20810.competitionIndex_hara_strictMono_riskAversion`,
  `Papers.arxiv_2407_20810.competitionIndex_hara_strictAnti_elasticity`: extraction rate
  $U_{\mathrm{mon}} = -f(u)$, Competition Index $\mathrm{CI}$, and HARA / Cobb--Douglas formulas.

## Source correspondence

* Section 1 (lines 68--76): `marginalUtilityElasticity`,
  `competitionIndex_no_externality_eq_inv_elasticity`,
  `competitionIndex_hara_strictMono_riskAversion`,
  `competitionIndex_hara_strictAnti_elasticity`, `competitionIndexCobbDouglas`.
* Section 4, `\label{E-i}`
  (lines 247--274): `oligopolyPayoffFunctional`, `oligopolyDynamics`, `IsSymmetricInOthers`,
  `IsIncreasingConcaveInOwn`, `ownRiskIndex`, `externalityIndex`, `ownRiskIndex_eq_arrowPratt_inv`,
  `externalityIndex_pos_iff`, `externalityIndex_neg_iff`.
* Section 5, `\label{game}` (lines 280--310):
  `oligopolyCostate`, `oligopolyReducedHamiltonian`, `oligopolyMPNEPDELHS`,
  `hasDerivAt_oligopolyConservativePDE`, `symmetricProfile`, `symmetricOwnRiskIndex`,
  `symmetricExternalityIndex`, `oligopolyMPNEPDELHS_symmetricProfile`,
  `oligopolyMPNEPDELHS_symmetric_iff_gamePDE`.
* Section 5.1, Theorem 1, Definition 4 (lines 312--405):
  `fictitiousMonopolyDynamics`, `fictitiousMonopolyCostate`, `fictitiousMonopolyCostate_ode`,
  `fictitiousMonopolyPayoff`, `hasDerivAt_fictitiousMonopolyPayoff`,
  `hasDerivAt_fictitiousMonopolyPayoff_second_deriv`, `controlTerminalCondition`,
  `fictitiousMonopolyBequestDeriv`, `controlTerminalCondition_fictitiousMonopoly`,
  `controlTerminalCondition_fictitiousMonopoly_pos_neg`,
  `theorem1_same_sign_C_terminal_counterexample`,
  `theorem1_symmetric_oligopoly_rationalization`,
  `theorem1_symmetric_oligopoly_rationalization_of_utility`, `theorem1_rationalizes_witness`,
  `monopolyExtractionRate`, `competitionIndex`, `competitionIndex_eq`.

## Formalization Notes

* Section 5.1 (line 354) and Theorem 1 (`\label{ThMain}`, lines 377--387) of `arXiv:2407.20810v1`:
  line 354 prints $\ell'(u) - b_x(x) f'(u) = 0$, whereas `\eqref{curva}` (line 609) and Theorem 4
  (line 984) give $\ell'(u) + b_x(x) f'(u) = 0$, and integrating $\ell'(u) = -f'(u)\gamma(u)$
  gives coefficient $-C$ in `\eqref{preferencescontrol}`. Using the same nonzero $C$ in
  `\eqref{preferencescontrol}` and `\eqref{bx}` violates the terminal condition
  (`theorem1_same_sign_C_terminal_counterexample`); pairing opposite signs (`-C` in
  `fictitiousMonopolyPayoff` with `C` in `fictitiousMonopolyBequestDeriv`) satisfies both
  $-\ell'(u)/f'(u) = \gamma(u)$ and $\ell'(\varphi(x)) + b_x(x) f'(\varphi(x)) = 0$
  (`controlTerminalCondition_fictitiousMonopoly`, `theorem1_symmetric_oligopoly_rationalization`).
* Section 1 (line 72) of `arXiv:2407.20810v1`: for HARA/CRRA utility, $\varepsilon(u) =
  -u L''(u)/L'(u) = \alpha$ is relative risk aversion (elasticity of marginal utility) and
  $1/\varepsilon(u) = 1/\alpha$ is relative risk tolerance, so $\mathrm{CI} = \frac{N-1}{N}
  \frac{1}{\alpha}$ is increasing in $1/\alpha$ (`competitionIndex_hara_strictMono_riskAversion`)
  and decreasing in $\alpha$ (`competitionIndex_hara_strictAnti_elasticity`).
-/

public section

namespace Papers.arxiv_2407_20810

open Finset

/-! ### Section 4: The Oligopoly Game of Nonrenewable Resource Extraction -/

/-- The nonrenewable resource stock dynamics $\dot{y} = -\sum_{j=1}^N u^j$. -/
def oligopolyDynamics {N : ℕ} (u : Fin N → ℝ) : ℝ := - ∑ j : Fin N, u j
theorem oligopolyDynamics_def {N : ℕ} (u : Fin N → ℝ) :
    oligopolyDynamics u = - ∑ j : Fin N, u j := by rfl
@[simp, grind =]
theorem oligopolyDynamics_apply {N : ℕ} (u : Fin N → ℝ) :
    oligopolyDynamics u = - ∑ j : Fin N, u j := by rfl

/-- Decomposition $-u^i - \sum_{j \ne i} u^j = -\sum_{j=1}^N u^j$. -/
theorem oligopolyDynamics_decomp {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    - u i - ∑ j ∈ univ.erase i, u j = oligopolyDynamics u := by
  rw [oligopolyDynamics_apply, ← add_sum_erase univ u (mem_univ i)]; ring

/-- Updating player $i$'s extraction rate to $u_i$ in `oligopolyDynamics` has derivative $-1$. -/
theorem hasDerivAt_oligopolyDynamics_update {N : ℕ} (u : Fin N → ℝ) (i : Fin N) (ui : ℝ) :
    HasDerivAt (fun z ↦ oligopolyDynamics (Function.update u i z)) (-1) ui := by
  have hfun : (fun z ↦ oligopolyDynamics (Function.update u i z)) =
      fun z ↦ - z - ∑ j ∈ univ.erase i, u j := by
    ext z; rw [← oligopolyDynamics_decomp (Function.update u i z) i, Function.update_self]
    congr 1; exact sum_congr rfl fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) z u
  rw [hfun]; simpa using (hasDerivAt_id ui).neg.sub_const (∑ j ∈ univ.erase i, u j)

/-- The partial derivative $\frac{\partial F}{\partial u^i}$ of `oligopolyDynamics` is $-1$. -/
theorem deriv_oligopolyDynamics_update {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    deriv (fun z ↦ oligopolyDynamics (Function.update u i z)) (u i) = -1 :=
  (hasDerivAt_oligopolyDynamics_update u i (u i)).deriv

/-- The discounted payoff functional $J^i(t, x, u)$ over $[t, T]$. -/
noncomputable def oligopolyPayoffFunctional {N : ℕ} (r_i : ℝ) (L_i : (Fin N → ℝ) → ℝ)
    (B_i : ℝ → ℝ) (t T : ℝ) (u : ℝ → Fin N → ℝ) (yT : ℝ) : ℝ :=
  (∫ s in t..T, Real.exp (- r_i * (s - t)) * L_i (u s)) + Real.exp (- r_i * (T - t)) * B_i yT
theorem oligopolyPayoffFunctional_def {N : ℕ} (r_i : ℝ) (L_i : (Fin N → ℝ) → ℝ)
    (B_i : ℝ → ℝ) (t T : ℝ) (u : ℝ → Fin N → ℝ) (yT : ℝ) :
    oligopolyPayoffFunctional r_i L_i B_i t T u yT =
      (∫ s in t..T, Real.exp (- r_i * (s - t)) * L_i (u s)) +
        Real.exp (- r_i * (T - t)) * B_i yT := by rfl
@[simp, grind =]
theorem oligopolyPayoffFunctional_apply {N : ℕ} (r_i : ℝ) (L_i : (Fin N → ℝ) → ℝ)
    (B_i : ℝ → ℝ) (t T : ℝ) (u : ℝ → Fin N → ℝ) (yT : ℝ) :
    oligopolyPayoffFunctional r_i L_i B_i t T u yT =
      (∫ s in t..T, Real.exp (- r_i * (s - t)) * L_i (u s)) +
        Real.exp (- r_i * (T - t)) * B_i yT := by rfl

/-- When $B^i \equiv 0$, `oligopolyPayoffFunctional` reduces to the discounted utility integral. -/
theorem oligopolyPayoffFunctional_zero_bequest {N : ℕ} (r_i : ℝ) (L_i : (Fin N → ℝ) → ℝ)
    (t T : ℝ) (u : ℝ → Fin N → ℝ) (yT : ℝ) :
    oligopolyPayoffFunctional r_i L_i (fun _ ↦ 0) t T u yT =
      ∫ s in t..T, Real.exp (- r_i * (s - t)) * L_i (u s) := by simp [oligopolyPayoffFunctional]

/-- Symmetry of $L^i$ with respect to competitors' consumption $u_{-i}$. -/
def IsSymmetricInOthers {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) : Prop :=
  ∀ (u : Fin N → ℝ) (π : Equiv.Perm (Fin N)), π i = i → L_i (u ∘ π) = L_i u
theorem isSymmetricInOthers_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) :
    IsSymmetricInOthers L_i i ↔
      ∀ (u : Fin N → ℝ) (π : Equiv.Perm (Fin N)), π i = i → L_i (u ∘ π) = L_i u := by rfl
@[simp, grind =]
theorem isSymmetricInOthers_iff {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) :
    IsSymmetricInOthers L_i i ↔
      ∀ (u : Fin N → ℝ) (π : Equiv.Perm (Fin N)), π i = i → L_i (u ∘ π) = L_i u := by rfl

/-- Under `IsSymmetricInOthers L_i i`, swapping $j \ne i$ and $k \ne i$ preserves $L^i(u)$. -/
theorem IsSymmetricInOthers.comp_swap {N : ℕ} [DecidableEq (Fin N)] {L_i : (Fin N → ℝ) → ℝ}
    {i j k : Fin N} (hSym : IsSymmetricInOthers L_i i) (u : Fin N → ℝ)
    (hji : j ≠ i) (hki : k ≠ i) : L_i (u ∘ Equiv.swap j k) = L_i u :=
  hSym u (Equiv.swap j k) (Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm)

/-- First partial derivative $L^i_{u^j}(u)$ with respect to player $j$'s extraction rate. -/
@[expose]
noncomputable def partialU {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (j : Fin N) (u : Fin N → ℝ) : ℝ :=
  deriv (fun uj ↦ L_i (Function.update u j uj)) (u j)
theorem partialU_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (j : Fin N) (u : Fin N → ℝ) :
    partialU L_i j u = deriv (fun uj ↦ L_i (Function.update u j uj)) (u j) := by rfl
@[simp, grind =]
theorem partialU_apply {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (j : Fin N) (u : Fin N → ℝ) :
    partialU L_i j u = deriv (fun uj ↦ L_i (Function.update u j uj)) (u j) := by rfl

/-- Second partial derivative $L^i_{u^i u^j}(u)$ with respect to $u^i$ and $u^j$. -/
noncomputable def partialUU {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i j : Fin N) (u : Fin N → ℝ) : ℝ :=
  deriv (fun uj ↦ partialU L_i i (Function.update u j uj)) (u j)
theorem partialUU_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i j : Fin N) (u : Fin N → ℝ) :
    partialUU L_i i j u = deriv (fun uj ↦ partialU L_i i (Function.update u j uj)) (u j) := by rfl
@[simp, grind =]
theorem partialUU_apply {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i j : Fin N) (u : Fin N → ℝ) :
    partialUU L_i i j u = deriv (fun uj ↦ partialU L_i i (Function.update u j uj)) (u j) := by rfl

/-- Increasing and strictly concave in own consumption: $L^i_{u^i}(u) > 0$ and
$L^i_{u^i u^i}(u) < 0$. -/
def IsIncreasingConcaveInOwn {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) : Prop :=
  0 < partialU L_i i u ∧ partialUU L_i i i u < 0
theorem isIncreasingConcaveInOwn_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    IsIncreasingConcaveInOwn L_i i u ↔ 0 < partialU L_i i u ∧ partialUU L_i i i u < 0 := by rfl
@[simp, grind =]
theorem isIncreasingConcaveInOwn_iff {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    IsIncreasingConcaveInOwn L_i i u ↔ 0 < partialU L_i i u ∧ partialUU L_i i i u < 0 := by rfl

/-! ### Risk and Externality Indices $E_i$ and $E_{-i}$ -/

/-- Own-consumption risk tolerance index
$E_i(u) = -L^i_{u^i}(u) / \sum_{j=1}^N L^i_{u^i u^j}(u)$. -/
noncomputable def ownRiskIndex {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) : ℝ :=
  - partialU L_i i u / (∑ j : Fin N, partialUU L_i i j u)
theorem ownRiskIndex_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    ownRiskIndex L_i i u = - partialU L_i i u / (∑ j : Fin N, partialUU L_i i j u) := by rfl
@[simp, grind =]
theorem ownRiskIndex_apply {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    ownRiskIndex L_i i u = - partialU L_i i u / (∑ j : Fin N, partialUU L_i i j u) := by rfl

/-- Competitors'-consumption externality index $E_{-i}(u)$ ($0$ if $N \le 1$). -/
noncomputable def externalityIndex {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : Fin N → ℝ) : ℝ :=
  if N ≤ 1 then 0
  else - (∑ j ∈ univ.erase i, partialU L_i j u) /
    (((N : ℝ) - 1) * (∑ j : Fin N, partialUU L_i i j u))
theorem externalityIndex_def {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    externalityIndex L_i i u = if N ≤ 1 then 0
      else - (∑ j ∈ univ.erase i, partialU L_i j u) /
        (((N : ℝ) - 1) * (∑ j : Fin N, partialUU L_i i j u)) := by rfl
@[simp, grind =]
theorem externalityIndex_apply {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N) (u : Fin N → ℝ) :
    externalityIndex L_i i u = if N ≤ 1 then 0
      else - (∑ j ∈ univ.erase i, partialU L_i j u) /
        (((N : ℝ) - 1) * (∑ j : Fin N, partialUU L_i i j u)) := by rfl

/-- By definition, $E_{-i} = 0$ when $N \le 1$. -/
theorem externalityIndex_of_le_one {N : ℕ} (hN : N ≤ 1) (L_i : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : Fin N → ℝ) : externalityIndex L_i i u = 0 := by simp [externalityIndex, hN]

/-- For a single player ($N = 1$), $E_{-i} = 0$. -/
theorem externalityIndex_one (L_i : (Fin 1 → ℝ) → ℝ) (i : Fin 1) (u : Fin 1 → ℝ) :
    externalityIndex L_i i u = 0 := externalityIndex_of_le_one le_rfl L_i i u

/-- For $N > 1$,
$E_{-i}(u) = -\frac{\sum_{j \ne i} L^i_{u^j}(u)}{(N-1)\sum_{j=1}^N L^i_{u^i u^j}(u)}$. -/
theorem externalityIndex_of_gt_one {N : ℕ} (hN : 1 < N) (L_i : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : Fin N → ℝ) :
    externalityIndex L_i i u =
      - (∑ j ∈ univ.erase i, partialU L_i j u) /
        (((N : ℝ) - 1) * (∑ j : Fin N, partialUU L_i i j u)) := by
  rw [externalityIndex]; split_ifs with h <;> [omega; rfl]

/-- When cross-partials vanish ($L^i_{u^i u^j}(u) = 0$ for $j \ne i$), $E_i(u) =
-L^i_{u^i}(u) / L^i_{u^i u^i}(u)$. -/
theorem ownRiskIndex_eq_arrowPratt_inv {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : Fin N → ℝ) (hcross : ∀ j : Fin N, j ≠ i → partialUU L_i i j u = 0) :
    ownRiskIndex L_i i u = - partialU L_i i u / partialUU L_i i i u := by
  rw [ownRiskIndex_apply, ← add_sum_erase univ (fun j ↦ partialUU L_i i j u) (mem_univ i),
    sum_eq_zero fun j hj ↦ hcross j (ne_of_mem_erase hj), add_zero]

/-- When cross-partials vanish and $L^i$ is increasing and strictly concave in own consumption,
$E_i(u) > 0$. -/
theorem ownRiskIndex_pos_of_isIncreasingConcaveInOwn {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : Fin N → ℝ) (hcross : ∀ j : Fin N, j ≠ i → partialUU L_i i j u = 0)
    (hinc : IsIncreasingConcaveInOwn L_i i u) : 0 < ownRiskIndex L_i i u := by
  rw [ownRiskIndex_eq_arrowPratt_inv L_i i u hcross]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hinc.1) hinc.2

/-- When $L^i_{u^i}(u) > 0$ and $E_i(u) > 0$, $\sum_{j=1}^N L^i_{u^i u^j}(u) < 0$. -/
theorem sum_partialUU_neg_of_ownRiskIndex_pos {N : ℕ} {L_i : (Fin N → ℝ) → ℝ} {i : Fin N}
    {u : Fin N → ℝ} (hLui : 0 < partialU L_i i u) (hEi : 0 < ownRiskIndex L_i i u) :
    (∑ j : Fin N, partialUU L_i i j u) < 0 := by
  rw [ownRiskIndex_apply] at hEi; by_contra hnot; push Not at hnot
  linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLui.le) hnot]

/-- Positive externality ("keeping up with the Joneses"): $E_{-i}(u) > 0 \iff
\sum_{j \ne i} L^i_{u^j}(u) > 0$ when $N > 1$, $L^i_{u^i}(u) > 0$, and $E_i(u) > 0$. -/
theorem externalityIndex_pos_iff {N : ℕ} {L_i : (Fin N → ℝ) → ℝ} {i : Fin N} {u : Fin N → ℝ}
    (hN : 1 < N) (hLui : 0 < partialU L_i i u) (hEi : 0 < ownRiskIndex L_i i u) :
    0 < externalityIndex L_i i u ↔ 0 < ∑ j ∈ univ.erase i, partialU L_i j u := by
  rw [externalityIndex_of_gt_one hN, div_pos_iff]
  have hdenom := mul_neg_of_pos_of_neg (sub_pos.mpr (Nat.one_lt_cast.mpr hN))
    (sum_partialUU_neg_of_ownRiskIndex_pos hLui hEi)
  exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith, fun h ↦ Or.inr ⟨neg_neg_of_pos h, hdenom⟩⟩

/-- Negative externality (substitute good): $E_{-i}(u) < 0 \iff \sum_{j \ne i} L^i_{u^j}(u) < 0$
when $N > 1$, $L^i_{u^i}(u) > 0$, and $E_i(u) > 0$. -/
theorem externalityIndex_neg_iff {N : ℕ} {L_i : (Fin N → ℝ) → ℝ} {i : Fin N} {u : Fin N → ℝ}
    (hN : 1 < N) (hLui : 0 < partialU L_i i u) (hEi : 0 < ownRiskIndex L_i i u) :
    externalityIndex L_i i u < 0 ↔ (∑ j ∈ univ.erase i, partialU L_i j u) < 0 := by
  rw [externalityIndex_of_gt_one hN, div_neg_iff]
  have hdenom := mul_neg_of_pos_of_neg (sub_pos.mpr (Nat.one_lt_cast.mpr hN))
    (sum_partialUU_neg_of_ownRiskIndex_pos hLui hEi)
  exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith, fun h ↦ Or.inl ⟨neg_pos.mpr h, hdenom⟩⟩

/-- When $N > 1$, $L^i_{u^i}(u) > 0$, and $E_i(u) > 0$, $E_{-i}(u) = 0 \iff
\sum_{j \ne i} L^i_{u^j}(u) = 0$. -/
theorem externalityIndex_eq_zero_iff {N : ℕ} {L_i : (Fin N → ℝ) → ℝ} {i : Fin N} {u : Fin N → ℝ}
    (hN : 1 < N) (hLui : 0 < partialU L_i i u) (hEi : 0 < ownRiskIndex L_i i u) :
    externalityIndex L_i i u = 0 ↔ ∑ j ∈ univ.erase i, partialU L_i j u = 0 := by
  rw [externalityIndex_of_gt_one hN, div_eq_zero_iff, neg_eq_zero]
  exact or_iff_left (ne_of_lt (mul_neg_of_pos_of_neg (sub_pos.mpr (Nat.one_lt_cast.mpr hN))
    (sum_partialUU_neg_of_ownRiskIndex_pos hLui hEi)))

/-! ### Section 5: The Oligopoly MPNE PDE System and Conservative Form -/

/-- The costate proxy $\Gamma^i(u) = L^i_{u^i}(u)$ in the resource extraction oligopoly game. -/
def oligopolyCostate (L_ui : ℝ) : ℝ := L_ui
@[simp, grind =]
theorem oligopolyCostate_apply (L_ui : ℝ) : oligopolyCostate L_ui = L_ui := by rfl

/-- The reduced Hamiltonian $\mathcal{H}^i(u) = L^i(u) - (\sum_{j=1}^N u^j) L^i_{u^i}(u)$. -/
def oligopolyReducedHamiltonian {N : ℕ} (L_val L_ui : ℝ) (u : Fin N → ℝ) : ℝ :=
  L_val - (∑ j : Fin N, u j) * L_ui
theorem oligopolyReducedHamiltonian_def {N : ℕ} (L_val L_ui : ℝ) (u : Fin N → ℝ) :
    oligopolyReducedHamiltonian L_val L_ui u = L_val - (∑ j : Fin N, u j) * L_ui := by rfl
@[simp, grind =]
theorem oligopolyReducedHamiltonian_apply {N : ℕ} (L_val L_ui : ℝ) (u : Fin N → ℝ) :
    oligopolyReducedHamiltonian L_val L_ui u = L_val - (∑ j : Fin N, u j) * L_ui := by rfl

/-- Left-hand side of player $i$'s oligopoly MPNE PDE (`\eqref{PDE}`). -/
def oligopolyMPNEPDELHS {N : ℕ} (r_i : ℝ) (L_ui : ℝ) (L_uj L_ui_uj : Fin N → ℝ)
    (u u_t u_x : Fin N → ℝ) (i : Fin N) : ℝ :=
  - r_i * L_ui + (∑ j : Fin N, L_ui_uj j * u_t j) - (∑ j : Fin N, u j) * L_ui_uj i * u_x i +
    ∑ j ∈ univ.erase i, (L_uj j - L_ui - (∑ k : Fin N, u k) * L_ui_uj j) * u_x j
theorem oligopolyMPNEPDELHS_def {N : ℕ} (r_i : ℝ) (L_ui : ℝ) (L_uj L_ui_uj : Fin N → ℝ)
    (u u_t u_x : Fin N → ℝ) (i : Fin N) :
    oligopolyMPNEPDELHS r_i L_ui L_uj L_ui_uj u u_t u_x i =
      - r_i * L_ui + (∑ j : Fin N, L_ui_uj j * u_t j) - (∑ j : Fin N, u j) * L_ui_uj i * u_x i +
        ∑ j ∈ univ.erase i, (L_uj j - L_ui - (∑ k : Fin N, u k) * L_ui_uj j) * u_x j := by rfl
@[simp, grind =]
theorem oligopolyMPNEPDELHS_apply {N : ℕ} (r_i : ℝ) (L_ui : ℝ) (L_uj L_ui_uj : Fin N → ℝ)
    (u u_t u_x : Fin N → ℝ) (i : Fin N) :
    oligopolyMPNEPDELHS r_i L_ui L_uj L_ui_uj u u_t u_x i =
      - r_i * L_ui + (∑ j : Fin N, L_ui_uj j * u_t j) - (∑ j : Fin N, u j) * L_ui_uj i * u_x i +
        ∑ j ∈ univ.erase i, (L_uj j - L_ui - (∑ k : Fin N, u k) * L_ui_uj j) * u_x j := by rfl

/-- Full-sum expansion of `oligopolyMPNEPDELHS` separating the $j = i$ term. -/
theorem oligopolyMPNEPDELHS_eq_full_sum {N : ℕ} (r_i : ℝ) (L_uj L_ui_uj : Fin N → ℝ)
    (u u_t u_x : Fin N → ℝ) (i : Fin N) :
    oligopolyMPNEPDELHS r_i (L_uj i) L_uj L_ui_uj u u_t u_x i =
      - r_i * L_uj i + (∑ j : Fin N, L_ui_uj j * u_t j) +
        (∑ j : Fin N, L_uj j * u_x j - ((∑ j : Fin N, u_x j) * L_uj i +
          (∑ k : Fin N, u k) * (∑ j : Fin N, L_ui_uj j * u_x j))) := by
  rw [oligopolyMPNEPDELHS_apply]
  have hsum := add_sum_erase univ
    (fun j ↦ (L_uj j - L_uj i - (∑ k : Fin N, u k) * L_ui_uj j) * u_x j) (mem_univ i)
  have hexpand : ∑ j : Fin N, (L_uj j - L_uj i - (∑ k : Fin N, u k) * L_ui_uj j) * u_x j =
      ∑ j : Fin N, L_uj j * u_x j - ((∑ j : Fin N, u_x j) * L_uj i +
        (∑ k : Fin N, u k) * (∑ j : Fin N, L_ui_uj j * u_x j)) := by
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]; ring
  linarith

/-- Derivation of the oligopoly MPNE PDE from the conservative PDE
$\partial_t(e^{-r_i t}\Gamma^i) + \partial_x(e^{-r_i t}\mathcal{H}^i) = 0$. -/
theorem hasDerivAt_oligopolyConservativePDE {N : ℕ} (r_i t x : ℝ)
    (Γ_t : ℝ → ℝ) (L_x Γ_x : ℝ → ℝ) (u_of_x : ℝ → Fin N → ℝ)
    (L_uj L_ui_uj u_t u_x : Fin N → ℝ) (i : Fin N)
    (hΓt : HasDerivAt Γ_t (∑ j : Fin N, L_ui_uj j * u_t j) t)
    (hLx : HasDerivAt L_x (∑ j : Fin N, L_uj j * u_x j) x)
    (hΓx : HasDerivAt Γ_x (∑ j : Fin N, L_ui_uj j * u_x j) x)
    (hux : ∀ j : Fin N, HasDerivAt (fun z ↦ u_of_x z j) (u_x j) x)
    (hΓ_eq : Γ_t t = L_uj i) (hΓx_eq : Γ_x x = L_uj i) :
    HasDerivAt (fun τ ↦ Real.exp (- r_i * τ) * Γ_t τ)
        (Real.exp (- r_i * t) * (- r_i * L_uj i + ∑ j : Fin N, L_ui_uj j * u_t j)) t ∧
      HasDerivAt (fun z ↦ Real.exp (- r_i * t) *
          oligopolyReducedHamiltonian (L_x z) (Γ_x z) (u_of_x z))
        (Real.exp (- r_i * t) * (∑ j : Fin N, L_uj j * u_x j - ((∑ j : Fin N, u_x j) * L_uj i +
          (∑ k : Fin N, u_of_x x k) * (∑ j : Fin N, L_ui_uj j * u_x j)))) x ∧
      (Real.exp (- r_i * t) * (- r_i * L_uj i + ∑ j : Fin N, L_ui_uj j * u_t j) +
        Real.exp (- r_i * t) * (∑ j : Fin N, L_uj j * u_x j - ((∑ j : Fin N, u_x j) * L_uj i +
          (∑ k : Fin N, u_of_x x k) * (∑ j : Fin N, L_ui_uj j * u_x j))) =
        Real.exp (- r_i * t) *
          oligopolyMPNEPDELHS r_i (L_uj i) L_uj L_ui_uj (u_of_x x) u_t u_x i) := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (- r_i * τ)) (Real.exp (- r_i * t) * (- r_i)) t := by
    simpa using ((hasDerivAt_id t).const_mul (- r_i)).exp
  have h1 : HasDerivAt (fun τ ↦ Real.exp (- r_i * τ) * Γ_t τ)
      (Real.exp (- r_i * t) * (- r_i * L_uj i + ∑ j : Fin N, L_ui_uj j * u_t j)) t := by
    convert hexp.mul hΓt using 1; rw [hΓ_eq]; ring
  have hsum_ux : HasDerivAt (fun z ↦ ∑ j : Fin N, u_of_x z j) (∑ j : Fin N, u_x j) x := by
    convert HasDerivAt.sum (u := (univ : Finset (Fin N))) (fun j _ ↦ hux j); simp
  have hH : HasDerivAt (fun z ↦ oligopolyReducedHamiltonian (L_x z) (Γ_x z) (u_of_x z))
      (∑ j : Fin N, L_uj j * u_x j - ((∑ j : Fin N, u_x j) * L_uj i +
        (∑ k : Fin N, u_of_x x k) * (∑ j : Fin N, L_ui_uj j * u_x j))) x := by
    unfold oligopolyReducedHamiltonian; convert hLx.sub (hsum_ux.mul hΓx) using 1; rw [hΓx_eq]
  refine ⟨h1, hH.const_mul (Real.exp (- r_i * t)), ?_⟩
  rw [oligopolyMPNEPDELHS_eq_full_sum]; ring

/-! ### Section 5.1: Symmetric Oligopoly Game Reduction -/

/-- The symmetric strategy profile $(u, \ldots, u) : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def symmetricProfile (N : ℕ) (u : ℝ) : Fin N → ℝ := fun _ ↦ u
theorem symmetricProfile_def (N : ℕ) (u : ℝ) : symmetricProfile N u = fun _ ↦ u := by rfl
@[simp, grind =]
theorem symmetricProfile_apply (N : ℕ) (u : ℝ) (j : Fin N) : symmetricProfile N u j = u := by rfl

/-- Total extraction rate under $(u, \ldots, u)$ is $Nu$. -/
theorem sum_symmetricProfile (N : ℕ) (u : ℝ) :
    (∑ j : Fin N, symmetricProfile N u j) = (N : ℝ) * u := by simp [symmetricProfile]

/-- Resource stock dynamics under $(u, \ldots, u)$ is $-Nu$. -/
theorem oligopolyDynamics_symmetricProfile (N : ℕ) (u : ℝ) :
    oligopolyDynamics (symmetricProfile N u) = - (N : ℝ) * u := by simp [oligopolyDynamics]

/-- The symmetric diagonal own-risk index $e_1(u) = E_1(u, \ldots, u)$. -/
noncomputable def symmetricOwnRiskIndex (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) (u : ℝ) : ℝ :=
  ownRiskIndex L₁ i (symmetricProfile N u)
theorem symmetricOwnRiskIndex_def (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) (u : ℝ) :
    symmetricOwnRiskIndex N L₁ i u = ownRiskIndex L₁ i (symmetricProfile N u) := by rfl
@[simp, grind =]
theorem symmetricOwnRiskIndex_apply (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) (u : ℝ) :
    symmetricOwnRiskIndex N L₁ i u = ownRiskIndex L₁ i (symmetricProfile N u) := by rfl

/-- The symmetric diagonal externality index $e_{-1}(u) = E_{-1}(u, \ldots, u)$. -/
noncomputable def symmetricExternalityIndex (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N)
    (u : ℝ) : ℝ := externalityIndex L₁ i (symmetricProfile N u)
theorem symmetricExternalityIndex_def (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) (u : ℝ) :
    symmetricExternalityIndex N L₁ i u = externalityIndex L₁ i (symmetricProfile N u) := by rfl
@[simp, grind =]
theorem symmetricExternalityIndex_apply (N : ℕ) (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) (u : ℝ) :
    symmetricExternalityIndex N L₁ i u = externalityIndex L₁ i (symmetricProfile N u) := by rfl

theorem symmetricExternalityIndex_of_le_one {N : ℕ} (hN : N ≤ 1) (L₁ : (Fin N → ℝ) → ℝ)
    (i : Fin N) (u : ℝ) : symmetricExternalityIndex N L₁ i u = 0 :=
  externalityIndex_of_le_one hN L₁ i (symmetricProfile N u)

theorem symmetricExternalityIndex_one (L₁ : (Fin 1 → ℝ) → ℝ) (i : Fin 1) (u : ℝ) :
    symmetricExternalityIndex 1 L₁ i u = 0 := externalityIndex_one L₁ i (symmetricProfile 1 u)

/-- Reduction of `oligopolyMPNEPDELHS` along a symmetric profile $(u, \ldots, u)$. -/
theorem oligopolyMPNEPDELHS_symmetricProfile {N : ℕ} (r : ℝ) (n_j n_1j : Fin N → ℝ)
    (u u_t u_x : ℝ) (i : Fin N) :
    oligopolyMPNEPDELHS r (n_j i) n_j n_1j
      (symmetricProfile N u) (symmetricProfile N u_t) (symmetricProfile N u_x) i =
      (∑ j : Fin N, n_1j j) * u_t + (- (N : ℝ) * u * (∑ j : Fin N, n_1j j) +
        (∑ j ∈ univ.erase i, n_j j) - ((N : ℝ) - 1) * n_j i) * u_x - r * n_j i := by
  rw [oligopolyMPNEPDELHS_apply]
  simp only [symmetricProfile_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul]
  have hcard : ((univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hpos : 1 ≤ N := Fin.pos i
    push_cast [hpos]; rfl
  have herase : ∑ j ∈ univ.erase i, (n_j j - n_j i - (N : ℝ) * u * n_1j j) =
      (∑ j ∈ univ.erase i, n_j j) - ((N : ℝ) - 1) * n_j i -
        (N : ℝ) * u * (∑ j ∈ univ.erase i, n_1j j) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hcard]
  rw [herase, ← add_sum_erase univ n_1j (mem_univ i)]; ring

/-- Equivalence between the symmetric oligopoly PDE and the scalar game PDE `\eqref{game}`
whenever $\sum_{j=1}^N L^i_{u^i u^j}(u, \ldots, u) \ne 0$. -/
theorem oligopolyMPNEPDELHS_symmetric_iff_gamePDE {N : ℕ} (r : ℝ) (L₁ : (Fin N → ℝ) → ℝ)
    (u u_t u_x : ℝ) (i : Fin N)
    (hdenom : (∑ j : Fin N, partialUU L₁ i j (symmetricProfile N u)) ≠ 0) :
    oligopolyMPNEPDELHS r (partialU L₁ i (symmetricProfile N u))
      (fun j ↦ partialU L₁ j (symmetricProfile N u))
      (fun j ↦ partialUU L₁ i j (symmetricProfile N u))
      (symmetricProfile N u) (symmetricProfile N u_t) (symmetricProfile N u_x) i = 0 ↔
    u_t + (- (N : ℝ) * u + ((N : ℝ) - 1) * symmetricOwnRiskIndex N L₁ i u -
      ((N : ℝ) - 1) * symmetricExternalityIndex N L₁ i u) * u_x =
      - r * symmetricOwnRiskIndex N L₁ i u := by
  rw [oligopolyMPNEPDELHS_symmetricProfile r (fun j ↦ partialU L₁ j (symmetricProfile N u))
    (fun j ↦ partialUU L₁ i j (symmetricProfile N u)) u u_t u_x i]
  set D := ∑ j : Fin N, partialUU L₁ i j (symmetricProfile N u)
  set n_i := partialU L₁ i (symmetricProfile N u)
  set S_other := ∑ j ∈ univ.erase i, partialU L₁ j (symmetricProfile N u)
  have he1 : symmetricOwnRiskIndex N L₁ i u = - n_i / D := by rfl
  have he_minus : ((N : ℝ) - 1) * symmetricExternalityIndex N L₁ i u = - S_other / D := by
    rcases le_or_gt N 1 with hN1 | hNgt
    · obtain rfl : N = 1 := le_antisymm hN1 (Fin.pos i)
      have hempty : univ.erase i = ∅ := card_eq_zero.mp (by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin])
      have hS0 : S_other = 0 := by
        change ∑ j ∈ univ.erase i, partialU L₁ j (symmetricProfile 1 u) = 0; rw [hempty, sum_empty]
      rw [hS0]; norm_num
    · rw [symmetricExternalityIndex_apply, externalityIndex_of_gt_one hNgt]
      have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.one_lt_cast.mpr hNgt))
      change ((N : ℝ) - 1) * (- S_other / (((N : ℝ) - 1) * D)) = - S_other / D
      rw [mul_div_assoc', mul_div_mul_left (- S_other) D hN1_ne]
  rw [he_minus, he1]
  have hfactor : D * u_t + (- (N : ℝ) * u * D + S_other - ((N : ℝ) - 1) * n_i) * u_x - r * n_i =
      D * (u_t + (- (N : ℝ) * u + ((N : ℝ) - 1) * (- n_i / D) - - S_other / D) * u_x -
        (- r * (- n_i / D))) := by field_simp [hdenom]; ring
  rw [hfactor, mul_eq_zero, or_iff_right hdenom, sub_eq_zero]

/-! ### Section 5.1: Fictitious Monopoly Dynamics, Costate, Payoff, and Bequest (Theorem 1) -/

/-- Fictitious monopoly dynamics $f(u) = -Nu + (N - 1)(e_1(u) - e_{-1}(u))$. -/
def fictitiousMonopolyDynamics (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  - (N : ℝ) * u + ((N : ℝ) - 1) * (e₁ u - e_minus₁ u)
theorem fictitiousMonopolyDynamics_def (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyDynamics N e₁ e_minus₁ u =
      - (N : ℝ) * u + ((N : ℝ) - 1) * (e₁ u - e_minus₁ u) := by rfl
@[simp, grind =]
theorem fictitiousMonopolyDynamics_apply (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyDynamics N e₁ e_minus₁ u =
      - (N : ℝ) * u + ((N : ℝ) - 1) * (e₁ u - e_minus₁ u) := by rfl

/-- For a single player ($N = 1$), `fictitiousMonopolyDynamics` equals $-u$. -/
theorem fictitiousMonopolyDynamics_one (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyDynamics 1 e₁ e_minus₁ u = - u := by simp [fictitiousMonopolyDynamics]

/-- The fictitious monopoly costate $\gamma(u) = C e^{-\frac{\rho}{r} M(u)}$. -/
noncomputable def fictitiousMonopolyCostate (C ρ r : ℝ) (M : ℝ → ℝ) (u : ℝ) : ℝ :=
  C * Real.exp (-(ρ / r) * M u)
theorem fictitiousMonopolyCostate_def (C ρ r : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyCostate C ρ r M u = C * Real.exp (-(ρ / r) * M u) := by rfl
@[simp, grind =]
theorem fictitiousMonopolyCostate_apply (C ρ r : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyCostate C ρ r M u = C * Real.exp (-(ρ / r) * M u) := by rfl

/-- When $C \ne 0$, `fictitiousMonopolyCostate` is nonvanishing for all $u$. -/
theorem fictitiousMonopolyCostate_ne_zero {C : ℝ} (hC : C ≠ 0) (ρ r : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyCostate C ρ r M u ≠ 0 := mul_ne_zero hC (Real.exp_ne_zero _)

/-- When $C > 0$, `fictitiousMonopolyCostate` is strictly positive for all $u$. -/
theorem fictitiousMonopolyCostate_pos {C : ℝ} (hC : 0 < C) (ρ r : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    0 < fictitiousMonopolyCostate C ρ r M u := mul_pos hC (Real.exp_pos _)

/-- Derivative $\gamma'(u) = -\frac{\rho}{r e_1(u)} \gamma(u)$ when $M'(u) = 1 / e_1(u)$. -/
theorem hasDerivAt_fictitiousMonopolyCostate (C ρ r : ℝ) {M e₁ : ℝ → ℝ} {u : ℝ}
    (hM : HasDerivAt M (1 / e₁ u) u) :
    HasDerivAt (fictitiousMonopolyCostate C ρ r M)
      (-(ρ / (r * e₁ u)) * fictitiousMonopolyCostate C ρ r M u) u := by
  unfold fictitiousMonopolyCostate
  convert ((hM.const_mul (-(ρ / r))).exp).const_mul C using 1; ring

/-- Explicit formula for `deriv (fictitiousMonopolyCostate C ρ r M) u`. -/
theorem deriv_fictitiousMonopolyCostate (C ρ r : ℝ) {M e₁ : ℝ → ℝ} {u : ℝ}
    (hM : HasDerivAt M (1 / e₁ u) u) :
    deriv (fictitiousMonopolyCostate C ρ r M) u =
      -(ρ / (r * e₁ u)) * fictitiousMonopolyCostate C ρ r M u :=
  (hasDerivAt_fictitiousMonopolyCostate C ρ r hM).deriv

/-- Costate ODE $\rho \frac{\gamma(u)}{\gamma'(u)} = -r e_1(u)$. -/
theorem fictitiousMonopolyCostate_ode {C ρ r : ℝ} {M e₁ : ℝ → ℝ} {u : ℝ}
    (hC : C ≠ 0) (hρ : ρ ≠ 0) (hr : r ≠ 0) (he₁ : e₁ u ≠ 0) (hM : HasDerivAt M (1 / e₁ u) u) :
    ρ * (fictitiousMonopolyCostate C ρ r M u /
      deriv (fictitiousMonopolyCostate C ρ r M) u) = - r * e₁ u := by
  rw [deriv_fictitiousMonopolyCostate C ρ r hM]
  have hγ := fictitiousMonopolyCostate_ne_zero hC ρ r M u
  field_simp [hγ, hρ, hr, he₁]

/-- Fictitious monopoly payoff integrand
$\ell(u) = C f(u) e^{-\frac{\rho}{r} M(u)} + C \frac{\rho}{r} I(u)$. -/
noncomputable def fictitiousMonopolyPayoff (C ρ r : ℝ) (f M I : ℝ → ℝ) (u : ℝ) : ℝ :=
  C * f u * Real.exp (-(ρ / r) * M u) + C * (ρ / r) * I u
theorem fictitiousMonopolyPayoff_def (C ρ r : ℝ) (f M I : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyPayoff C ρ r f M I u =
      C * f u * Real.exp (-(ρ / r) * M u) + C * (ρ / r) * I u := by rfl
@[simp, grind =]
theorem fictitiousMonopolyPayoff_apply (C ρ r : ℝ) (f M I : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyPayoff C ρ r f M I u =
      C * f u * Real.exp (-(ρ / r) * M u) + C * (ρ / r) * I u := by rfl

/-- Definite-integral realization of `fictitiousMonopolyPayoff` with lower limit $u_0$. -/
noncomputable def fictitiousMonopolyPayoffIntegral (C ρ r u₀ : ℝ) (f e₁ M : ℝ → ℝ) (u : ℝ) : ℝ :=
  fictitiousMonopolyPayoff C ρ r f M
    (fun w ↦ ∫ z in u₀..w, (f z / e₁ z) * Real.exp (-(ρ / r) * M z)) u
theorem fictitiousMonopolyPayoffIntegral_def (C ρ r u₀ : ℝ) (f e₁ M : ℝ → ℝ) (u : ℝ) :
    fictitiousMonopolyPayoffIntegral C ρ r u₀ f e₁ M u = C * f u * Real.exp (-(ρ / r) * M u) +
      C * (ρ / r) * ∫ z in u₀..u, (f z / e₁ z) * Real.exp (-(ρ / r) * M z) := by rfl

/-- Integration-by-parts derivative identity $\ell'(u) = f'(u)\gamma(u)$. -/
theorem hasDerivAt_fictitiousMonopolyPayoff (C ρ r : ℝ) {f M I e₁ : ℝ → ℝ} {f' u : ℝ}
    (hf : HasDerivAt f f' u) (hM : HasDerivAt M (1 / e₁ u) u)
    (hI : HasDerivAt I ((f u / e₁ u) * Real.exp (-(ρ / r) * M u)) u) :
    HasDerivAt (fictitiousMonopolyPayoff C ρ r f M I)
      (f' * fictitiousMonopolyCostate C ρ r M u) u := by
  unfold fictitiousMonopolyPayoff fictitiousMonopolyCostate
  have h1' : HasDerivAt (fun z ↦ C * f z * Real.exp (-(ρ / r) * M z))
      (f' * (C * Real.exp (-(ρ / r) * M u)) +
        f u * (-(ρ / (r * e₁ u)) * (C * Real.exp (-(ρ / r) * M u)))) u := by
    convert hf.mul (hasDerivAt_fictitiousMonopolyCostate C ρ r hM) using 1
    · ext z; simp [fictitiousMonopolyCostate]; ring
    · simp [fictitiousMonopolyCostate]
  convert h1'.add (hI.const_mul (C * (ρ / r))) using 1; ring

/-- With sign convention $-C$, $\ell'(u) = -f'(u)\gamma(u)$. -/
theorem hasDerivAt_fictitiousMonopolyPayoff_neg (C ρ r : ℝ) {f M I e₁ : ℝ → ℝ} {f' u : ℝ}
    (hf : HasDerivAt f f' u) (hM : HasDerivAt M (1 / e₁ u) u)
    (hI : HasDerivAt I ((f u / e₁ u) * Real.exp (-(ρ / r) * M u)) u) :
    HasDerivAt (fictitiousMonopolyPayoff (- C) ρ r f M I)
      (- f' * fictitiousMonopolyCostate C ρ r M u) u := by
  convert hasDerivAt_fictitiousMonopolyPayoff (- C) ρ r hf hM hI using 1
  simp [fictitiousMonopolyCostate]

/-- Recovering $\gamma(u) = -\ell'(u)/f'(u)$ from `fictitiousMonopolyPayoff (-C)`. -/
theorem neg_deriv_fictitiousMonopolyPayoff_div_deriv_f (C ρ r : ℝ) {f M I e₁ : ℝ → ℝ} {f' u : ℝ}
    (hf : HasDerivAt f f' u) (hf' : f' ≠ 0) (hM : HasDerivAt M (1 / e₁ u) u)
    (hI : HasDerivAt I ((f u / e₁ u) * Real.exp (-(ρ / r) * M u)) u) :
    - deriv (fictitiousMonopolyPayoff (- C) ρ r f M I) u / deriv f u =
      fictitiousMonopolyCostate C ρ r M u := by
  rw [(hasDerivAt_fictitiousMonopolyPayoff_neg C ρ r hf hM hI).deriv, hf.deriv]; field_simp [hf']

/-- Second-derivative formula: if $\ell'(u) = -\gamma(u) f'(u)$, then
$\ell''(u) = -\gamma'(u) f'(u) - \gamma(u) f''(u)$. -/
theorem hasDerivAt_fictitiousMonopolyPayoff_second_deriv {γ f' : ℝ → ℝ} {γ' f'' u : ℝ}
    (hγ : HasDerivAt γ γ' u) (hf' : HasDerivAt f' f'' u) :
    HasDerivAt (fun z ↦ - γ z * f' z) (- γ' * f' u - γ u * f'') u := by
  have h := (hγ.mul hf').neg
  have hfun : -(γ * f') = fun z ↦ - γ z * f' z := by ext z; simp [neg_mul]
  have hderiv : -(γ' * f' u + γ u * f'') = - γ' * f' u - γ u * f'' := by ring
  rwa [hfun, hderiv] at h

/-- Terminal boundary condition $L^i_{u^i}(u(T, x)) - B^i_x(x) = 0$ for the oligopoly game. -/
def oligopolyTerminalCondition {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (B_i_x : ℝ → ℝ) (i : Fin N)
    (u_T : ℝ → Fin N → ℝ) (x : ℝ) : Prop := partialU L_i i (u_T x) - B_i_x x = 0
@[simp, grind =]
theorem oligopolyTerminalCondition_iff {N : ℕ} (L_i : (Fin N → ℝ) → ℝ) (B_i_x : ℝ → ℝ) (i : Fin N)
    (u_T : ℝ → Fin N → ℝ) (x : ℝ) :
    oligopolyTerminalCondition L_i B_i_x i u_T x ↔ partialU L_i i (u_T x) - B_i_x x = 0 := by rfl

/-- Terminal boundary condition $\ell'(\varphi(x)) + b_x(x) f'(\varphi(x)) = 0$ for the
rationalizing control problem (`\eqref{curva}` and Theorem 4). -/
def controlTerminalCondition (ℓ' f' b_x φ : ℝ → ℝ) (x : ℝ) : Prop :=
  ℓ' (φ x) + b_x x * f' (φ x) = 0
@[simp, grind =]
theorem controlTerminalCondition_iff (ℓ' f' b_x φ : ℝ → ℝ) (x : ℝ) :
    controlTerminalCondition ℓ' f' b_x φ x ↔ ℓ' (φ x) + b_x x * f' (φ x) = 0 := by rfl

/-- Change of variables $(M \circ \varphi)'(x) = \frac{\varphi_x}{e_1(\varphi(x))}$. -/
theorem hasDerivAt_antideriv_comp_terminal {M e₁ φ : ℝ → ℝ} {φ_x x : ℝ}
    (hM : HasDerivAt M (1 / e₁ (φ x)) (φ x)) (hφ : HasDerivAt φ φ_x x) :
    HasDerivAt (fun z ↦ M (φ z)) (φ_x / e₁ (φ x)) x :=
  (by ring : (1 / e₁ (φ x)) * φ_x = φ_x / e₁ (φ x)) ▸ hM.comp x hφ

/-- Marginal bequest $b_x(x) = C e^{-\frac{\rho}{r} M(\varphi(x))}$ for the fictitious monopoly. -/
noncomputable def fictitiousMonopolyBequestDeriv (C ρ r : ℝ) (M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  C * Real.exp (-(ρ / r) * M (φ x))
theorem fictitiousMonopolyBequestDeriv_def (C ρ r : ℝ) (M φ : ℝ → ℝ) (x : ℝ) :
    fictitiousMonopolyBequestDeriv C ρ r M φ x = C * Real.exp (-(ρ / r) * M (φ x)) := by rfl
@[simp, grind =]
theorem fictitiousMonopolyBequestDeriv_apply (C ρ r : ℝ) (M φ : ℝ → ℝ) (x : ℝ) :
    fictitiousMonopolyBequestDeriv C ρ r M φ x = C * Real.exp (-(ρ / r) * M (φ x)) := by rfl

/-- The marginal bequest function equals $\gamma(\varphi(x))$. -/
theorem fictitiousMonopolyBequestDeriv_eq_costate (C ρ r : ℝ) (M φ : ℝ → ℝ) (x : ℝ) :
    fictitiousMonopolyBequestDeriv C ρ r M φ x = fictitiousMonopolyCostate C ρ r M (φ x) := by rfl

/-- Definite-integral bequest $b(x) = C \int_{x_0}^x e^{-\frac{\rho}{r} M(\varphi(z))}\,dz$. -/
noncomputable def fictitiousMonopolyBequestIntegral (C ρ r x₀ : ℝ) (M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  C * ∫ z in x₀..x, Real.exp (-(ρ / r) * M (φ z))
theorem fictitiousMonopolyBequestIntegral_def (C ρ r x₀ : ℝ) (M φ : ℝ → ℝ) (x : ℝ) :
    fictitiousMonopolyBequestIntegral C ρ r x₀ M φ x =
      C * ∫ z in x₀..x, Real.exp (-(ρ / r) * M (φ z)) := by rfl

/-- Pairing `fictitiousMonopolyPayoff (-C)` with opposite-sign `fictitiousMonopolyBequestDeriv C`
satisfies $\ell'(\varphi(x)) + b_x(x) f'(\varphi(x)) = 0$. -/
theorem controlTerminalCondition_fictitiousMonopoly (C ρ r : ℝ) {f M I e₁ f' φ : ℝ → ℝ} (x : ℝ)
    (hf : HasDerivAt f (f' (φ x)) (φ x)) (hM : HasDerivAt M (1 / e₁ (φ x)) (φ x))
    (hI : HasDerivAt I ((f (φ x) / e₁ (φ x)) * Real.exp (-(ρ / r) * M (φ x))) (φ x)) :
    controlTerminalCondition (deriv (fictitiousMonopolyPayoff (- C) ρ r f M I)) f'
      (fictitiousMonopolyBequestDeriv C ρ r M φ) φ x := by
  rw [controlTerminalCondition_iff, (hasDerivAt_fictitiousMonopolyPayoff_neg C ρ r hf hM hI).deriv,
    fictitiousMonopolyBequestDeriv_eq_costate]; ring

/-- Opposite-sign companion: `fictitiousMonopolyPayoff C` paired with
`fictitiousMonopolyBequestDeriv (-C)` also satisfies `controlTerminalCondition`. -/
theorem controlTerminalCondition_fictitiousMonopoly_pos_neg (C ρ r : ℝ)
    {f M I e₁ f' φ : ℝ → ℝ} (x : ℝ) (hf : HasDerivAt f (f' (φ x)) (φ x))
    (hM : HasDerivAt M (1 / e₁ (φ x)) (φ x))
    (hI : HasDerivAt I ((f (φ x) / e₁ (φ x)) * Real.exp (-(ρ / r) * M (φ x))) (φ x)) :
    controlTerminalCondition (deriv (fictitiousMonopolyPayoff C ρ r f M I)) f'
      (fictitiousMonopolyBequestDeriv (- C) ρ r M φ) φ x := by
  simpa only [neg_neg] using controlTerminalCondition_fictitiousMonopoly (- C) ρ r x hf hM hI

/-- Counterexample showing that using the same constant $C = 1$ in `\eqref{preferencescontrol}`
and `\eqref{bx}` violates $\ell'(\varphi(x)) + b_x(x) f'(\varphi(x)) = 0$, whereas opposite
signs (`-1` and `1`) satisfy both $-\ell'(1)/f'(1) = \gamma(1)$ and `controlTerminalCondition`. -/
theorem theorem1_same_sign_C_terminal_counterexample (x : ℝ) :
    let e₁ : ℝ → ℝ := fun u ↦ u
    let e_minus₁ : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fictitiousMonopolyDynamics 2 e₁ e_minus₁
    let M : ℝ → ℝ := Real.log
    let I : ℝ → ℝ := fun u ↦ -Real.log u
    let φ : ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ → ℝ := fictitiousMonopolyCostate 1 1 1 M
    let ℓ_same : ℝ → ℝ := fictitiousMonopolyPayoff 1 1 1 f M I
    let ℓ_opp : ℝ → ℝ := fictitiousMonopolyPayoff (-1) 1 1 f M I
    let b_x : ℝ → ℝ := fictitiousMonopolyBequestDeriv 1 1 1 M φ
    (∀ u : ℝ, f u = -u) ∧
      (∀ u : ℝ, 0 < u → HasDerivAt M (1 / e₁ u) u ∧
        HasDerivAt I ((f u / e₁ u) * Real.exp (-(1 / 1) * M u)) u) ∧
      deriv ℓ_same 1 + b_x x * (-1) = -2 ∧
      ¬ controlTerminalCondition (deriv ℓ_same) (fun _ ↦ -1) b_x φ x ∧
      -deriv ℓ_opp 1 / deriv f 1 = γ 1 ∧
      controlTerminalCondition (deriv ℓ_opp) (fun _ ↦ -1) b_x φ x := by
  intro e₁ e_minus₁ f M I φ γ ℓ_same ℓ_opp b_x
  have hf_eq : ∀ u : ℝ, f u = -u := fun u ↦ by
    simp only [f, fictitiousMonopolyDynamics_apply, e₁, e_minus₁]; ring
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (-1) u := fun u ↦
    (show f = fun z ↦ -z from funext hf_eq) ▸ (hasDerivAt_id u).neg
  have hMI : ∀ u : ℝ, 0 < u → HasDerivAt M (1 / e₁ u) u ∧
      HasDerivAt I ((f u / e₁ u) * Real.exp (-(1 / 1) * M u)) u := fun u hu ↦
    ⟨by simpa [M, e₁, one_div] using Real.hasDerivAt_log hu.ne',
     (by rw [hf_eq u, div_self one_ne_zero, neg_one_mul, Real.exp_neg, Real.exp_log hu]
         dsimp only [e₁]; field_simp [hu.ne'] :
       (f u / e₁ u) * Real.exp (-(1 / 1) * M u) = -u⁻¹) ▸ (Real.hasDerivAt_log hu.ne').neg⟩
  have hℓ_same : deriv ℓ_same 1 = -1 := by
    rw [(hasDerivAt_fictitiousMonopolyPayoff 1 1 1 (hf_deriv 1)
      (hMI 1 one_pos).1 (hMI 1 one_pos).2).deriv]
    simp [fictitiousMonopolyCostate_apply, M]
  have hb_val : b_x x = 1 := by simp [b_x, fictitiousMonopolyBequestDeriv_apply, M, φ]
  refine ⟨hf_eq, hMI, by rw [hℓ_same, hb_val]; norm_num,
    by rw [controlTerminalCondition_iff]; simp only [φ]; rw [hℓ_same, hb_val]; norm_num,
    neg_deriv_fictitiousMonopolyPayoff_div_deriv_f 1 1 1 (hf_deriv 1) (by norm_num)
      (hMI 1 one_pos).1 (hMI 1 one_pos).2,
    controlTerminalCondition_fictitiousMonopoly 1 1 1 x (hf_deriv 1)
      (hMI 1 one_pos).1 (hMI 1 one_pos).2⟩

/-- Complete rationalization theorem (Theorem 1): pairing
$\ell = \mathrm{fictitiousMonopolyPayoff}\,(-C)$ with opposite-sign
$b_x = \mathrm{fictitiousMonopolyBequestDeriv}\,C$ yields $-\ell'(u)/f'(u) = \gamma(u)$,
$\rho \gamma(u)/\gamma'(u) = -r e_1(u)$, PDE equivalence, and `controlTerminalCondition`. -/
theorem theorem1_symmetric_oligopoly_rationalization (N : ℕ) {C ρ r : ℝ}
    {e₁ e_minus₁ M I f' φ : ℝ → ℝ} {u u_t u_x x : ℝ}
    (hC : C ≠ 0) (hρ : ρ ≠ 0) (hr : r ≠ 0) (he₁ : e₁ u ≠ 0) (hf'_ne : f' u ≠ 0)
    (hf : HasDerivAt (fictitiousMonopolyDynamics N e₁ e_minus₁) (f' u) u)
    (hM : HasDerivAt M (1 / e₁ u) u)
    (hI : HasDerivAt I
      ((fictitiousMonopolyDynamics N e₁ e_minus₁ u / e₁ u) * Real.exp (-(ρ / r) * M u)) u)
    (hf_T : HasDerivAt (fictitiousMonopolyDynamics N e₁ e_minus₁) (f' (φ x)) (φ x))
    (hM_T : HasDerivAt M (1 / e₁ (φ x)) (φ x))
    (hI_T : HasDerivAt I ((fictitiousMonopolyDynamics N e₁ e_minus₁ (φ x) / e₁ (φ x)) *
      Real.exp (-(ρ / r) * M (φ x))) (φ x)) :
    let f := fictitiousMonopolyDynamics N e₁ e_minus₁
    let γ := fictitiousMonopolyCostate C ρ r M
    let ℓ := fictitiousMonopolyPayoff (- C) ρ r f M I
    let b_x := fictitiousMonopolyBequestDeriv C ρ r M φ
    (- deriv ℓ u / deriv f u = γ u) ∧ (ρ * (γ u / deriv γ u) = - r * e₁ u) ∧
      (u_t + f u * u_x = ρ * (γ u / deriv γ u) ↔
        u_t + (- (N : ℝ) * u + ((N : ℝ) - 1) * e₁ u - ((N : ℝ) - 1) * e_minus₁ u) * u_x =
          - r * e₁ u) ∧
      controlTerminalCondition (deriv ℓ) f' b_x φ x := by
  dsimp only
  have hode := fictitiousMonopolyCostate_ode hC hρ hr he₁ hM
  refine ⟨neg_deriv_fictitiousMonopolyPayoff_div_deriv_f C ρ r hf hf'_ne hM hI, hode, ?_,
    controlTerminalCondition_fictitiousMonopoly C ρ r x hf_T hM_T hI_T⟩
  rw [hode, show fictitiousMonopolyDynamics N e₁ e_minus₁ u =
    - (N : ℝ) * u + ((N : ℝ) - 1) * e₁ u - ((N : ℝ) - 1) * e_minus₁ u by
      rw [fictitiousMonopolyDynamics_apply]; ring]

/-- Utility-level Theorem 1 starting from $L^1 : (\mathrm{Fin}\,N \to \mathbb{R}) \to \mathbb{R}$,
establishing full equivalence between `oligopolyMPNEPDELHS = 0` and
$u_t + f(u) u_x = \rho \gamma(u)/\gamma'(u)$ together with `controlTerminalCondition`. -/
theorem theorem1_symmetric_oligopoly_rationalization_of_utility {N : ℕ} {C ρ r : ℝ}
    (L₁ : (Fin N → ℝ) → ℝ) (i : Fin N) {M I f' φ : ℝ → ℝ} {u u_t u_x x : ℝ}
    (hdenom : (∑ j : Fin N, partialUU L₁ i j (symmetricProfile N u)) ≠ 0)
    (hC : C ≠ 0) (hρ : ρ ≠ 0) (hr : r ≠ 0)
    (he₁ : symmetricOwnRiskIndex N L₁ i u ≠ 0) (hf'_ne : f' u ≠ 0)
    (hf : HasDerivAt
      (fictitiousMonopolyDynamics N (symmetricOwnRiskIndex N L₁ i)
        (symmetricExternalityIndex N L₁ i)) (f' u) u)
    (hM : HasDerivAt M (1 / symmetricOwnRiskIndex N L₁ i u) u)
    (hI : HasDerivAt I
      ((fictitiousMonopolyDynamics N (symmetricOwnRiskIndex N L₁ i)
          (symmetricExternalityIndex N L₁ i) u / symmetricOwnRiskIndex N L₁ i u) *
        Real.exp (-(ρ / r) * M u)) u)
    (hf_T : HasDerivAt
      (fictitiousMonopolyDynamics N (symmetricOwnRiskIndex N L₁ i)
        (symmetricExternalityIndex N L₁ i)) (f' (φ x)) (φ x))
    (hM_T : HasDerivAt M (1 / symmetricOwnRiskIndex N L₁ i (φ x)) (φ x))
    (hI_T : HasDerivAt I
      ((fictitiousMonopolyDynamics N (symmetricOwnRiskIndex N L₁ i)
          (symmetricExternalityIndex N L₁ i) (φ x) / symmetricOwnRiskIndex N L₁ i (φ x)) *
        Real.exp (-(ρ / r) * M (φ x))) (φ x)) :
    let e₁ := symmetricOwnRiskIndex N L₁ i
    let e_minus₁ := symmetricExternalityIndex N L₁ i
    let f := fictitiousMonopolyDynamics N e₁ e_minus₁
    let γ := fictitiousMonopolyCostate C ρ r M
    let ℓ := fictitiousMonopolyPayoff (- C) ρ r f M I
    let b_x := fictitiousMonopolyBequestDeriv C ρ r M φ
    (- deriv ℓ u / deriv f u = γ u) ∧ (ρ * (γ u / deriv γ u) = - r * e₁ u) ∧
      (oligopolyMPNEPDELHS r (partialU L₁ i (symmetricProfile N u))
          (fun j ↦ partialU L₁ j (symmetricProfile N u))
          (fun j ↦ partialUU L₁ i j (symmetricProfile N u))
          (symmetricProfile N u) (symmetricProfile N u_t) (symmetricProfile N u_x) i = 0 ↔
        u_t + f u * u_x = ρ * (γ u / deriv γ u)) ∧
      controlTerminalCondition (deriv ℓ) f' b_x φ x := by
  dsimp only
  have h1 := theorem1_symmetric_oligopoly_rationalization N (u_t := u_t) (u_x := u_x)
    hC hρ hr he₁ hf'_ne hf hM hI hf_T hM_T hI_T
  exact ⟨h1.1, h1.2.1,
    (oligopolyMPNEPDELHS_symmetric_iff_gamePDE r L₁ u u_t u_x i hdenom).trans h1.2.2.1.symm,
    h1.2.2.2⟩

private theorem cara_hamiltonian_bound (s w : ℝ) :
    -Real.exp (-w) - w * Real.exp (s - 1) ≤
      -Real.exp (s - 1) - (1 - s) * Real.exp (s - 1) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 - s - w)) (Real.exp_nonneg (s - 1))
  rw [← Real.exp_add, show s - 1 + (1 - s - w) = -w by ring] at h; linarith

private theorem cara_partialU_self (i : Fin 2) (u : Fin 2 → ℝ) :
    partialU (fun (v : Fin 2 → ℝ) ↦ -Real.exp (-v i)) i u = Real.exp (-u i) := by
  rw [partialU_apply, show (fun z ↦ -Real.exp (-(Function.update u i z i))) =
    fun z ↦ -Real.exp (-z) from funext fun z ↦ by simp]
  exact ((by ring : -(Real.exp (-u i) * (-1)) = Real.exp (-u i)) ▸
    ((hasDerivAt_id' (u i)).neg.exp).neg).deriv

private theorem cara_partialUU_self (i : Fin 2) (u : Fin 2 → ℝ) :
    partialUU (fun (v : Fin 2 → ℝ) ↦ -Real.exp (-v i)) i i u = -Real.exp (-u i) := by
  rw [partialUU_apply, show (fun z ↦ partialU (fun (v : Fin 2 → ℝ) ↦ -Real.exp (-v i)) i
    (Function.update u i z)) = fun z ↦ Real.exp (-z) from
    funext fun z ↦ by rw [cara_partialU_self, Function.update_self]]
  exact ((by ring : Real.exp (-u i) * (-1) = -Real.exp (-u i)) ▸
    (hasDerivAt_id' (u i)).neg.exp).deriv

private theorem cara_integral_bound {k t x₀ : ℝ} (ht : t ≤ 1) {u_sum ℓ_int : ℝ → ℝ}
    (hu_cont : Continuous u_sum)
    (hL_int : IntervalIntegrable (fun s ↦ Real.exp (-1 * (s - t)) * ℓ_int s)
      MeasureTheory.volume t 1)
    (hle : ∀ s, ℓ_int s ≤ -(3 + k - 2 * s - u_sum s) * Real.exp (s - 1)) :
    let y : ℝ → ℝ := fun s ↦ x₀ + ∫ τ in t..s, (k - u_sum τ)
    (∫ s in t..(1 : ℝ), Real.exp (-1 * (s - t)) * ℓ_int s) + Real.exp (-1 * (1 - t)) * y 1 ≤
      Real.exp (t - 1) * (x₀ - (1 - t) * (2 - t)) ∧
    ((∀ s, ℓ_int s = -(3 + k - 2 * s - u_sum s) * Real.exp (s - 1)) →
      (∫ s in t..(1 : ℝ), Real.exp (-1 * (s - t)) * ℓ_int s) + Real.exp (-1 * (1 - t)) * y 1 =
        Real.exp (t - 1) * (x₀ - (1 - t) * (2 - t))) := by
  intro y
  have hexp_mul : ∀ s : ℝ, Real.exp (-1 * (s - t)) * Real.exp (s - 1) = Real.exp (t - 1) :=
    fun s ↦ by rw [← Real.exp_add]; congr 1; ring
  let dg : ℝ → ℝ := fun s ↦ Real.exp (t - 1) * (3 + k - 2 * s - u_sum s)
  have hdg_cont : Continuous dg :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).sub hu_cont)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
    (by dsimp [dg]; ring : Real.exp (t - 1) * (k - u_sum s - -(3 - 2 * s)) = dg s) ▸
      ((((intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.sub hu_cont).intervalIntegrable t s)
        (continuous_const.sub hu_cont).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_const.sub hu_cont).continuousAt).const_add x₀).sub
        ((by ring : (-1) * (2 - s) + (1 - s) * (-1) = -(3 - 2 * s)) ▸
          (((hasDerivAt_id' s).const_sub (1 : ℝ)).fun_mul
            ((hasDerivAt_id' s).const_sub (2 : ℝ))))).const_mul (Real.exp (t - 1))))
    (hdg_cont.intervalIntegrable t 1)
  have h1 : Real.exp (t - 1) * (y 1 - (1 - (1 : ℝ)) * (2 - (1 : ℝ))) =
      Real.exp (-1 * (1 - t)) * y 1 := by rw [show -1 * (1 - t) = t - 1 by ring]; ring
  have h0 : Real.exp (t - 1) * (y t - (1 - t) * (2 - t)) =
      Real.exp (t - 1) * (x₀ - (1 - t) * (2 - t)) := by simp [y]
  change (∫ s in t..1, dg s) = Real.exp (t - 1) * (y 1 - (1 - 1) * (2 - 1)) -
    Real.exp (t - 1) * (y t - (1 - t) * (2 - t)) at hFTC
  refine ⟨?_, fun heq_pt ↦ ?_⟩
  · have hmono : (∫ s in t..(1 : ℝ), Real.exp (-1 * (s - t)) * ℓ_int s) ≤
        -∫ s in t..(1 : ℝ), dg s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on ht hL_int (hdg_cont.neg.intervalIntegrable t 1)
        fun s _ ↦ by
          have hm := mul_le_mul_of_nonneg_left (hle s) (Real.exp_nonneg (-1 * (s - t)))
          dsimp [dg]; rw [← hexp_mul s]; linarith
    linarith
  · have heq : (∫ s in t..(1 : ℝ), Real.exp (-1 * (s - t)) * ℓ_int s) =
        -∫ s in t..(1 : ℝ), dg s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [heq_pt s]; dsimp [dg]; rw [← hexp_mul s]; ring
    rw [heq]; linarith

/-- Concrete end-to-end witness for Theorem 1: a 2-player CARA oligopoly
($r = \rho = 1$, $T = 1$, $L^i(u) = -e^{-u^i}$, $F(u) = -(u^0 + u^1)$, $B^i(x) = x$) with MPNE
$u^{*i}(t, x) = 1 - t$, proving `G.IsWellFormed`, `G.IsSmoothData`, `IsAdmissibleFeedbackProfile`,
`IsIncreasingConcaveInOwn`, $e_1 = 1$, $e_{-1} = 0$, agreement with `fictitiousMonopolyPayoff (-1)`
and `fictitiousMonopolyDynamics 2`, `IsMPNE`, `IsOptimalFeedbackControl`, and
`Rationalizes G OC U_adm uStar trajG trajOC`. -/
theorem theorem1_rationalizes_witness :
    let L_cara : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i u ↦ -Real.exp (-u i)
    let G : DifferentialGame 2 1 :=
      { L := fun i _ _ u ↦ -Real.exp (-(u i 0)), r := fun _ ↦ 1,
        F := fun _ _ u _ ↦ -(u 0 0 + u 1 0), B := fun _ _ x ↦ x 0,
        X := Set.univ, U := fun _ ↦ Set.univ, T := 1 }
    let OC : OptimalControlProblem 2 1 :=
      { ℓ := fun _ _ u ↦ -Real.exp (-(u 0 0)) - Real.exp (-(u 1 0)), ρ := 1,
        f := fun _ _ u _ ↦ -(u 0 0 + u 1 0) + 1, b := fun _ x ↦ x 0, T := 1 }
    let U_adm : Fin 2 → Set (ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
      fun _ ↦ {ϕ | ∃ c : ℝ → ℝ, Continuous c ∧ ϕ = fun t _ _ ↦ c t}
    let uStar : Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ t _ _ ↦ 1 - t
    let trajG : (Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) →
        ℝ → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
      fun ϕ t x s _ ↦ x 0 - ∫ τ in t..s, (ϕ 0 τ 0 0 + ϕ 1 τ 0 0)
    let trajOC : (Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) →
        ℝ → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
      fun ϕ t x s _ ↦ x 0 + ∫ τ in t..s, (1 - (ϕ 0 τ 0 0 + ϕ 1 τ 0 0))
    G.IsWellFormed ∧
      G.IsSmoothData ∧
      IsAdmissibleFeedbackProfile G uStar ∧
      (∀ i : Fin 2, ∀ u : Fin 2 → ℝ, IsIncreasingConcaveInOwn (L_cara i) i u) ∧
      (∀ u : ℝ, symmetricOwnRiskIndex 2 (L_cara 0) 0 u = 1 ∧
        symmetricExternalityIndex 2 (L_cara 0) 0 u = 0) ∧
      (∀ u : ℝ, OC.f 0 0 (fun _ _ ↦ u) 0 =
        fictitiousMonopolyDynamics 2 (symmetricOwnRiskIndex 2 (L_cara 0) 0)
          (symmetricExternalityIndex 2 (L_cara 0) 0) u) ∧
      (∀ u : ℝ, OC.ℓ 0 0 (fun _ _ ↦ u) =
        fictitiousMonopolyPayoff (-1) 1 1
          (fictitiousMonopolyDynamics 2 (fun _ ↦ 1) (fun _ ↦ 0)) id
          (fun z ↦ (2 * z + 1) * Real.exp (-z)) u) ∧
      IsMPNE G U_adm uStar trajG ∧
      IsOptimalFeedbackControl OC G.X {u | ∀ i, u i ∈ U_adm i} uStar trajOC ∧
      Rationalizes G OC U_adm uStar trajG trajOC := by
  intro L_cara G OC U_adm uStar trajG trajOC
  have huStar : ∀ i : Fin 2, uStar i ∈ U_adm i :=
    fun i ↦ ⟨fun t ↦ 1 - t, continuous_const.sub continuous_id, rfl⟩
  have hcexp : ∀ t : ℝ, Continuous (fun s ↦ Real.exp (-1 * (s - t))) :=
    fun t ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hstar_cont : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
  have hG_smooth : G.IsSmoothData := by
    have h0 : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 0 0) :=
      (contDiff_apply ℝ _ 0).comp ((contDiff_apply ℝ _ 0).comp (contDiff_snd.comp contDiff_snd))
    have h1 : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 1 0) :=
      (contDiff_apply ℝ _ 0).comp ((contDiff_apply ℝ _ 1).comp (contDiff_snd.comp contDiff_snd))
    refine (DifferentialGame.isSmoothData_iff G).mpr ⟨?_, fun i ↦ ?_, fun _ ↦ ?_⟩
    · exact (contDiff_pi.mpr fun _ ↦ (h0.add h1).neg).contDiffOn
    · have hi : ContDiff ℝ 2
          (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 i 0) :=
        (contDiff_apply ℝ _ 0).comp
          ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd))
      exact hi.neg.exp.neg.contDiffOn
    · exact ((contDiff_apply ℝ _ 0).comp contDiff_snd).contDiffOn
  have hG_adm : IsAdmissibleFeedbackProfile G uStar := by
    refine (isAdmissibleFeedbackProfile_iff G uStar).mpr
      ⟨fun i ↦ ⟨?_, fun _ _ _ _ ↦ Set.mem_univ _⟩, fun t _ x _ ↦ ⟨?_, ?_⟩⟩
    · exact (contDiff_pi.mpr fun _ ↦ (contDiff_const.sub contDiff_fst :
        ContDiff ℝ 1 (fun p : ℝ × (Fin 1 → ℝ) ↦ 1 - p.1))).contDiffOn
    · refine ⟨trajG uStar t x, (isClosedLoopTrajectoryOn_iff ..).mpr
        ⟨?_, fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, fun s _ k ↦ ?_⟩⟩
      · ext k; fin_cases k; simp [trajG]
      · fin_cases k
        have hsum_cont : Continuous (fun τ : ℝ ↦ uStar 0 τ 0 0 + uStar 1 τ 0 0) :=
          hstar_cont.add hstar_cont
        have hint : HasDerivAt
            (fun τ ↦ ∫ u in t..τ, (uStar 0 u 0 0 + uStar 1 u 0 0))
            (uStar 0 s 0 0 + uStar 1 s 0 0) s :=
          intervalIntegral.integral_hasDerivAt_right (hsum_cont.intervalIntegrable t s)
            hsum_cont.stronglyMeasurable.stronglyMeasurableAtFilter hsum_cont.continuousAt
        have hF_eq : G.F s (trajG uStar t x s) (fun j ↦ uStar j s (trajG uStar t x s)) 0 =
            -(uStar 0 s 0 0 + uStar 1 s 0 0) := by rfl
        rw [hF_eq]
        exact (hint.const_sub (x 0)).hasDerivWithinAt
    · intro y₁ y₂ hy₁ hy₂ s hs
      ext k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      have hy₁_t := ((isClosedLoopTrajectoryOn_iff ..).mp hy₁).1
      have hy₂_t := ((isClosedLoopTrajectoryOn_iff ..).mp hy₂).1
      have hy₁_d := ((isClosedLoopTrajectoryOn_iff ..).mp hy₁).2.2.2
      have hy₂_d := ((isClosedLoopTrajectoryOn_iff ..).mp hy₂).2.2.2
      let d : ℝ → ℝ := fun τ ↦ y₁ τ 0 - y₂ τ 0
      have hd_t : d t = 0 := by simp [d, hy₁_t, hy₂_t]
      have hd_d : ∀ τ ∈ Set.Icc t G.T, HasDerivWithinAt d 0 (Set.Icc t G.T) τ := by
        intro τ hτ
        have h1 : HasDerivWithinAt (fun u ↦ y₁ u 0) (-((1 - τ) + (1 - τ))) (Set.Icc t G.T) τ :=
          hy₁_d τ hτ 0
        have h2 : HasDerivWithinAt (fun u ↦ y₂ u 0) (-((1 - τ) + (1 - τ))) (Set.Icc t G.T) τ :=
          hy₂_d τ hτ 0
        rw [← sub_self (-((1 - τ) + (1 - τ)))]
        exact h1.fun_sub h2
      have h_ds : d s = 0 := by
        rcases eq_or_lt_of_le (le_trans hs.1 hs.2) with h_eq | h_lt
        · have hst : s = t := le_antisymm (hs.2.trans_eq h_eq.symm) hs.1
          rw [hst, hd_t]
        · have hdiff : DifferentiableOn ℝ d (Set.Icc t G.T) :=
            fun τ hτ ↦ (hd_d τ hτ).differentiableWithinAt
          have hderiv : ∀ τ ∈ Set.Ico t G.T, derivWithin d (Set.Icc t G.T) τ = 0 := by
            intro τ hτ
            have hτ_mem : τ ∈ Set.Icc t G.T := Set.Ico_subset_Icc_self hτ
            exact (hd_d τ hτ_mem).derivWithin ((uniqueDiffOn_Icc h_lt) τ hτ_mem)
          rw [constant_of_derivWithin_zero hdiff hderiv s hs, hd_t]
      exact sub_eq_zero.mp h_ds
  have hG_mpne : IsMPNE G U_adm uStar trajG :=
    (isMPNE_iff ..).mpr ⟨huStar, fun t ht x _ i ui hui ↦ by
    have hG_eval : ∀ (j : Fin 2) (ϕj : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)), ϕj ∈ U_adm j →
        playerPayoffAlong G j t (trajG (updateFeedbackProfile uStar j ϕj) t x)
          (updateFeedbackProfile uStar j ϕj) ≤ Real.exp (t - 1) * (x 0 - (1 - t) * (2 - t)) ∧
        ((∀ s, ϕj s 0 0 = 1 - s) → playerPayoffAlong G j t
          (trajG (updateFeedbackProfile uStar j ϕj) t x) (updateFeedbackProfile uStar j ϕj) =
            Real.exp (t - 1) * (x 0 - (1 - t) * (2 - t))) := by
      rintro j ϕj ⟨c, hc, rfl⟩
      let ϕ := updateFeedbackProfile uStar j (fun t _ _ ↦ c t)
      have hcore := cara_integral_bound (k := 0) (x₀ := x 0) ht.2 (u_sum := fun s ↦ c s + (1 - s))
        (ℓ_int := fun s ↦ -Real.exp (-c s)) (hc.add hstar_cont)
        ((hcexp t).mul (Real.continuous_exp.comp hc.neg).neg |>.intervalIntegrable t 1)
        fun s ↦ by linarith [cara_hamiltonian_bound s (c s)]
      rw [show playerPayoffAlong G j t (trajG ϕ t x) ϕ = (∫ s in t..(1 : ℝ),
          Real.exp (-1 * (s - t)) * (-Real.exp (-c s))) + Real.exp (-1 * (1 - t)) *
            (x 0 + ∫ τ in t..(1 : ℝ), (0 - (c τ + (1 - τ)))) by
        rw [playerPayoffAlong_def, show G.T = 1 from rfl, show G.r j = 1 from rfl,
          show G.B j 1 (trajG ϕ t x 1) = trajG ϕ t x 1 0 from rfl]
        simp only [trajG, sub_eq_add_neg]; congr 1
        · exact intervalIntegral.integral_congr fun s _ ↦ by fin_cases j <;> simp [G, ϕ]
        · rw [← intervalIntegral.integral_neg]; congr 2
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            fin_cases j <;> simp [ϕ, uStar] <;> ring]
      exact ⟨hcore.1, fun hcs ↦ hcore.2 fun s ↦ by
        rw [show c s = 1 - s from hcs s, show -(1 - s) = s - 1 by ring]; ring⟩
    have hstar := (hG_eval i (uStar i) (huStar i)).2 (fun _ ↦ rfl)
    simp only [updateFeedbackProfile_eq_self] at hstar; linarith [(hG_eval i ui hui).1]⟩
  have hOC_opt : IsOptimalFeedbackControl OC G.X {u | ∀ i, u i ∈ U_adm i} uStar trajOC :=
    (isOptimalFeedbackControl_iff ..).mpr ⟨huStar, fun t ht x _ u hu ↦ by
      have hOC_eval : ∀ ϕ : Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ), (∀ j, ϕ j ∈ U_adm j) →
          controlPayoffAlong OC t (trajOC ϕ t x) ϕ ≤ Real.exp (t - 1) * (x 0 - (1 - t) * (2 - t)) ∧
          ((∀ s, ϕ 0 s 0 0 = 1 - s) → (∀ s, ϕ 1 s 0 0 = 1 - s) →
            controlPayoffAlong OC t (trajOC ϕ t x) ϕ =
              Real.exp (t - 1) * (x 0 - (1 - t) * (2 - t))) := by
        intro ϕ hϕ; rcases hϕ 0 with ⟨c₀, hc₀, h0⟩; rcases hϕ 1 with ⟨c₁, hc₁, h1⟩
        have hcore := cara_integral_bound (k := 1) (x₀ := x 0) ht.2 (u_sum := fun s ↦ c₀ s + c₁ s)
          (ℓ_int := fun s ↦ -Real.exp (-c₀ s) - Real.exp (-c₁ s)) (hc₀.add hc₁)
          ((hcexp t).mul ((Real.continuous_exp.comp hc₀.neg).neg.sub
            (Real.continuous_exp.comp hc₁.neg)) |>.intervalIntegrable t 1)
          fun s ↦ by linarith [cara_hamiltonian_bound s (c₀ s), cara_hamiltonian_bound s (c₁ s)]
        rw [show controlPayoffAlong OC t (trajOC ϕ t x) ϕ = (∫ s in t..(1 : ℝ),
            Real.exp (-1 * (s - t)) * (-Real.exp (-c₀ s) - Real.exp (-c₁ s))) +
              Real.exp (-1 * (1 - t)) * (x 0 + ∫ τ in t..(1 : ℝ), (1 - (c₀ τ + c₁ τ))) by
          rw [controlPayoffAlong_def, show OC.T = 1 from rfl, show OC.ρ = 1 from rfl]
          simp only [OC, trajOC, h0, h1]]
        exact ⟨hcore.1, fun h0s h1s ↦ hcore.2 fun s ↦ by
          rw [show c₀ s = 1 - s by simpa [h0] using h0s s,
            show c₁ s = 1 - s by simpa [h1] using h1s s, show -(1 - s) = s - 1 by ring]; ring⟩
      linarith [(hOC_eval u hu).1, (hOC_eval uStar huStar).2 (fun _ ↦ rfl) (fun _ ↦ rfl)]⟩
  have hInc : ∀ i : Fin 2, ∀ u : Fin 2 → ℝ, IsIncreasingConcaveInOwn (L_cara i) i u :=
    fun i u ↦ by
      rw [isIncreasingConcaveInOwn_iff, cara_partialU_self, cara_partialUU_self]
      exact ⟨Real.exp_pos _, neg_neg_of_pos (Real.exp_pos _)⟩
  have hIndices : ∀ u : ℝ, symmetricOwnRiskIndex 2 (L_cara 0) 0 u = 1 ∧
      symmetricExternalityIndex 2 (L_cara 0) 0 u = 0 := fun u ↦ by
    have hsum : (∑ j : Fin 2, partialUU (L_cara 0) 0 j (symmetricProfile 2 u)) =
        -Real.exp (-u) := by
      rw [Fin.sum_univ_two, cara_partialUU_self, partialUU_apply,
        show (fun z ↦ partialU (L_cara 0) 0 (Function.update (symmetricProfile 2 u) 1 z)) =
          fun _ ↦ Real.exp (-u) from funext fun z ↦ by
            rw [cara_partialU_self, Function.update_of_ne (by decide), symmetricProfile_apply],
        deriv_const, add_zero, symmetricProfile_apply]
    exact ⟨by rw [symmetricOwnRiskIndex_apply, ownRiskIndex_apply, cara_partialU_self, hsum]
              simp only [symmetricProfile_apply]
              exact div_self (neg_ne_zero.mpr (Real.exp_ne_zero _)),
           by rw [symmetricExternalityIndex_apply, externalityIndex_of_gt_one (by omega : 1 < 2),
                show (univ.erase (0 : Fin 2)) = {1} from by decide, sum_singleton, partialU_apply,
                show (fun z ↦ L_cara 0 (Function.update (symmetricProfile 2 u) 1 z)) =
                  fun _ ↦ -Real.exp (-u) from funext fun z ↦ by
                    dsimp [L_cara]; rw [Function.update_of_ne (by decide), symmetricProfile_apply],
                deriv_const]; simp⟩
  exact ⟨(DifferentialGame.isWellFormed_iff G).mpr ⟨by norm_num [G], fun _ ↦ by norm_num [G]⟩,
    hG_smooth, hG_adm, hInc, hIndices,
    fun u ↦ by rw [fictitiousMonopolyDynamics_apply, (hIndices u).1,
      (hIndices u).2]; dsimp [OC]; ring,
    fun u ↦ by rw [fictitiousMonopolyPayoff_apply, fictitiousMonopolyDynamics_apply]; dsimp [OC]
               rw [show -(1 / (1 : ℝ)) * u = -u by ring]; ring,
    hG_mpne, hOC_opt, (rationalizes_iff ..).mpr ⟨rfl, by norm_num [OC], hG_mpne, hOC_opt⟩⟩

/-! ### Monopoly Extraction Rate and Competition Index -/

/-- Total resource extraction rate $U_{\mathrm{mon}}(u) \equiv -f(u) =
Nu - (N - 1)(e_1(u) - e_{-1}(u))$. -/
def monopolyExtractionRate (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  - fictitiousMonopolyDynamics N e₁ e_minus₁ u

theorem monopolyExtractionRate_def (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    monopolyExtractionRate N e₁ e_minus₁ u = - fictitiousMonopolyDynamics N e₁ e_minus₁ u := by rfl

@[simp, grind =]
theorem monopolyExtractionRate_apply (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    monopolyExtractionRate N e₁ e_minus₁ u =
      (N : ℝ) * u - ((N : ℝ) - 1) * (e₁ u - e_minus₁ u) := by
  unfold monopolyExtractionRate fictitiousMonopolyDynamics; ring

/-- Explicit expansion $U_{\mathrm{mon}}(u) = Nu - (N - 1)(e_1(u) - e_{-1}(u))$. -/
theorem monopolyExtractionRate_eq (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    monopolyExtractionRate N e₁ e_minus₁ u = (N : ℝ) * u - ((N : ℝ) - 1) * (e₁ u - e_minus₁ u) :=
  monopolyExtractionRate_apply N e₁ e_minus₁ u

/-- For $N = 1$, `monopolyExtractionRate` equals $u$. -/
theorem monopolyExtractionRate_one (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    monopolyExtractionRate 1 e₁ e_minus₁ u = u := by simp

/-- For $N \ge 2$, $U_{\mathrm{mon}}(u) < Nu \iff e_1(u) - e_{-1}(u) > 0$. -/
theorem monopolyExtractionRate_lt_totalExtraction_iff {N : ℕ} (hN : 1 < N) (e₁ e_minus₁ : ℝ → ℝ)
    (u : ℝ) : monopolyExtractionRate N e₁ e_minus₁ u < (N : ℝ) * u ↔ 0 < e₁ u - e_minus₁ u := by
  rw [monopolyExtractionRate_apply]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hN)
  exact ⟨fun h ↦ pos_of_mul_pos_right (by linarith) hN1.le,
    fun h ↦ by have := mul_pos hN1 h; linarith⟩

/-- For $N \ge 2$, if $e_1(u) > 0$ and $e_{-1}(u) < 0$, then $U_{\mathrm{mon}}(u) < Nu$. -/
theorem monopolyExtractionRate_lt_of_neg_externality {N : ℕ} (hN : 1 < N) {e₁ e_minus₁ : ℝ → ℝ}
    {u : ℝ} (he₁ : 0 < e₁ u) (he_minus₁ : e_minus₁ u < 0) :
    monopolyExtractionRate N e₁ e_minus₁ u < (N : ℝ) * u := by
  rw [monopolyExtractionRate_lt_totalExtraction_iff hN]; linarith

/-- The Competition Index $\mathrm{CI} = (Nu - U_{\mathrm{mon}}(u))/(Nu)$. -/
noncomputable def competitionIndex (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((N : ℝ) * u - monopolyExtractionRate N e₁ e_minus₁ u) / ((N : ℝ) * u)

theorem competitionIndex_def (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
  competitionIndex N e₁ e_minus₁ u =
    ((N : ℝ) * u - monopolyExtractionRate N e₁ e_minus₁ u) / ((N : ℝ) * u) := by rfl

@[simp, grind =]
theorem competitionIndex_apply (N : ℕ) (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    competitionIndex N e₁ e_minus₁ u =
      ((N : ℝ) * u - monopolyExtractionRate N e₁ e_minus₁ u) / ((N : ℝ) * u) := by rfl

/-- Formula $\mathrm{CI} = ((N - 1)/N)((e_1(u) - e_{-1}(u))/u)$ when $N \ne 0$ and $u \ne 0$. -/
theorem competitionIndex_eq {N : ℕ} (hN : N ≠ 0) (e₁ e_minus₁ : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) :
    competitionIndex N e₁ e_minus₁ u =
      (((N : ℝ) - 1) / (N : ℝ)) * ((e₁ u - e_minus₁ u) / u) := by
  rw [competitionIndex_apply, monopolyExtractionRate_apply]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hN', hu]; ring

/-- For $N = 1$, the Competition Index is zero. -/
theorem competitionIndex_one (e₁ e_minus₁ : ℝ → ℝ) (u : ℝ) :
    competitionIndex 1 e₁ e_minus₁ u = 0 := by simp [competitionIndex]

/-- The elasticity of marginal utility $\varepsilon(u) = -u L''(u) / L'(u)$. -/
noncomputable def marginalUtilityElasticity (L : ℝ → ℝ) (u : ℝ) : ℝ :=
  - u * deriv (deriv L) u / deriv L u

theorem marginalUtilityElasticity_def (L : ℝ → ℝ) (u : ℝ) :
    marginalUtilityElasticity L u = - u * deriv (deriv L) u / deriv L u := by rfl

@[simp, grind =]
theorem marginalUtilityElasticity_apply (L : ℝ → ℝ) (u : ℝ) :
    marginalUtilityElasticity L u = - u * deriv (deriv L) u / deriv L u := by rfl

/-- When $u > 0$, $L'(u) > 0$, and $L''(u) < 0$, $\varepsilon(u) > 0$. -/
theorem marginalUtilityElasticity_pos {L : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hL' : 0 < deriv L u)
    (hL'' : deriv (deriv L) u < 0) : 0 < marginalUtilityElasticity L u := by
  rw [marginalUtilityElasticity_apply]; exact div_pos (by nlinarith) hL'

/-- Without externalities ($e_{-1}(u) = 0$ and $e_1(u) = -L'(u)/L''(u)$),
$\mathrm{CI} = \frac{N - 1}{N}\frac{1}{\varepsilon(u)}$. -/
theorem competitionIndex_no_externality_eq_inv_elasticity {N : ℕ} (hN : N ≠ 0) (L : ℝ → ℝ)
    {u : ℝ} (hu : u ≠ 0) (hL'' : deriv (deriv L) u ≠ 0) :
    competitionIndex N (fun z ↦ - deriv L z / deriv (deriv L) z) (fun _ ↦ 0) u =
      (((N : ℝ) - 1) / (N : ℝ)) * (1 / marginalUtilityElasticity L u) := by
  rw [competitionIndex_eq hN _ _ hu, marginalUtilityElasticity_apply]; field_simp [hu, hL'']; ring

/-- Without externalities, when $N \ge 2$ and $\varepsilon(u) > 0$,
$\mathrm{CI} = \frac{N-1}{N}\frac{1}{\varepsilon(u)} > 0$. -/
theorem competitionIndex_no_externality_pos {N : ℕ} (hN : 1 < N) {ε : ℝ} (hε : 0 < ε) :
    0 < (((N : ℝ) - 1) / (N : ℝ)) * (1 / ε) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  positivity

/-- Without externalities and for fixed $\varepsilon(u) > 0$,
$\frac{N-1}{N}\frac{1}{\varepsilon(u)}$ is strictly increasing in $N$ for $1 \le N_1 < N_2$. -/
theorem competitionIndex_no_externality_strictMono_N {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hlt : N₁ < N₂)
    {ε : ℝ} (hε : 0 < ε) :
    (((N₁ : ℝ) - 1) / (N₁ : ℝ)) * (1 / ε) < (((N₂ : ℝ) - 1) / (N₂ : ℝ)) * (1 / ε) := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN₁)
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) :=
    Nat.cast_pos.mpr (lt_trans (lt_of_lt_of_le Nat.zero_lt_one hN₁) hlt)
  have hN_lt : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hfrac : ((N₁ : ℝ) - 1) / (N₁ : ℝ) < ((N₂ : ℝ) - 1) / (N₂ : ℝ) := by
    rw [div_lt_div_iff₀ hN₁_pos hN₂_pos]; linarith
  exact mul_lt_mul_of_pos_right hfrac (one_div_pos.mpr hε)

/-- For HARA/CRRA utility, $\varepsilon(u) = -u L''(u) / L'(u) = \alpha$ is the elasticity of
marginal utility (Arrow--Pratt index of relative risk aversion), while its reciprocal
$1 / \varepsilon(u) = 1 / \alpha$ is relative risk tolerance (inverse elasticity). For $N \ge 2$,
$\frac{N - 1}{N}\frac{1}{\alpha}$ is strictly increasing in the inverse elasticity $1 / \alpha$. -/
theorem competitionIndex_hara_strictMono_riskAversion {N : ℕ} (hN : 1 < N) {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) : (((N : ℝ) - 1) / (N : ℝ)) * r₁ < (((N : ℝ) - 1) / (N : ℝ)) * r₂ := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left hr (div_pos hN1 hN0)

/-- For HARA/CRRA utility with elasticity of marginal utility $\varepsilon(u) = \alpha > 0$,
$\frac{N - 1}{N}\frac{1}{\alpha}$ is strictly decreasing in $\alpha$ for $N \ge 2$: if
$0 < \alpha_1 < \alpha_2$, then
$\frac{N - 1}{N}\frac{1}{\alpha_2} < \frac{N - 1}{N}\frac{1}{\alpha_1}$. -/
theorem competitionIndex_hara_strictAnti_elasticity {N : ℕ} (hN : 1 < N) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    (((N : ℝ) - 1) / (N : ℝ)) * (1 / α₂) < (((N : ℝ) - 1) / (N : ℝ)) * (1 / α₁) :=
  competitionIndex_hara_strictMono_riskAversion hN (one_div_lt_one_div_of_lt hα₁ hα)

/-- The Cobb-Douglas Competition Index formula
$\mathrm{CI}_{\mathrm{CD}}(N, \alpha, \beta) =
\frac{N - 1}{N}\left(\frac{(\alpha - \beta)/(1 - \alpha)}{-\alpha + (N - 1)(1 - \beta)}\right)$. -/
noncomputable def competitionIndexCobbDouglas (N : ℕ) (α β : ℝ) : ℝ :=
  (((N : ℝ) - 1) / (N : ℝ)) * (((α - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β)))

theorem competitionIndexCobbDouglas_def (N : ℕ) (α β : ℝ) :
    competitionIndexCobbDouglas N α β =
      (((N : ℝ) - 1) / (N : ℝ)) * (((α - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))) := by rfl

@[simp, grind =]
theorem competitionIndexCobbDouglas_apply (N : ℕ) (α β : ℝ) :
    competitionIndexCobbDouglas N α β =
      (((N : ℝ) - 1) / (N : ℝ)) * (((α - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))) := by rfl

/-- With $\beta = 1$ (no externality), `competitionIndexCobbDouglas` recovers
$\mathrm{CI} = \frac{N - 1}{N} \frac{1}{\alpha}$. -/
theorem competitionIndexCobbDouglas_no_externality (N : ℕ) {α : ℝ} (hα0 : α ≠ 0) (hα1 : 1 - α ≠ 0) :
    competitionIndexCobbDouglas N α 1 = (((N : ℝ) - 1) / (N : ℝ)) * (1 / α) := by
  rw [competitionIndexCobbDouglas_apply]; field_simp [hα0, hα1]; ring

/-- When $\alpha = \beta$, `competitionIndexCobbDouglas` equals $0$. -/
theorem competitionIndexCobbDouglas_self (N : ℕ) (α : ℝ) :
    competitionIndexCobbDouglas N α α = 0 := by simp [competitionIndexCobbDouglas]

end Papers.arxiv_2407_20810
