module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Yingda Cheng, "Kraus is
   King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the
   Lindblad Master Equation", arXiv:2409.08898, https://arxiv.org/abs/2409.08898. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08898.LindbladIF
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Real.Sqrt

/-!
# Integrating Factor Runge-Kutta Scheme and Complete Positivity Preservation

Formalizes the full-rank integrating factor Runge-Kutta (IF-RK) scheme for the Lindblad master
equation on canonical `ButcherTableau`s, equivalence with the explicit RK discretization of the
integrating-factor ODE when using the exact exponential flow, complete positivity and
density-matrix preservation for non-negative Butcher tableaux under arbitrary flow propagators
(including exact exponential and $k$-th order Taylor flows), and instantiations on the classic
4-stage RK4 and 3-stage SSP-RK3 tableaux.

## Main declarations

- `Papers.arxiv_2409_08898.IsNonnegButcherTableau`,
  `Papers.arxiv_2409_08898.sum_matrix_eq_sum_lt_of_isExplicit`: non-negativity of
  Runge-Kutta weights and lower-triangular sum reduction on canonical `ButcherTableau`.
- `Papers.arxiv_2409_08898.ifRKStage`, `Papers.arxiv_2409_08898.ifRKStep`,
  `Papers.arxiv_2409_08898.ifRKSuperop`, `Papers.arxiv_2409_08898.ifRKCPTPStep`: stage
  recursion, full-step map, linear superoperator, and trace-normalized CPTP update.
- `Papers.arxiv_2409_08898.ifRKStage_integratingFactor_eq`,
  `Papers.arxiv_2409_08898.ifRKStep_integratingFactor_eq`: equivalence with explicit RK applied
  to the integrating-factor differential equation.
- `Papers.arxiv_2409_08898.IsFiniteNonnegKraus`,
  `Papers.arxiv_2409_08898.ifRKSuperop_isFiniteNonnegKraus`,
  `Papers.arxiv_2409_08898.ifRKSuperop_isCompletelyPositive`,
  `Papers.arxiv_2409_08898.ifRKStep_posSemidef`,
  `Papers.arxiv_2409_08898.ifRKCPTPStep_isDensityMatrix`: Kraus representation closure and
  complete positivity / density-matrix preservation.
- `Papers.arxiv_2409_08898.rk4Tableau`, `Papers.arxiv_2409_08898.rk4Tableau_isExplicit`,
  `Papers.arxiv_2409_08898.rk4Tableau_isNonneg`,
  `Papers.arxiv_2409_08898.rk4Tableau_isNodeConsistent`,
  `Papers.arxiv_2409_08898.rk4Tableau_isOrderOne`,
  `Papers.arxiv_2409_08898.ifRK4_isCompletelyPositive`,
  `Papers.arxiv_2409_08898.shuOsherRK3Tableau_isNonneg`,
  `Papers.arxiv_2409_08898.ifRK_shuOsherRK3_isCompletelyPositive`: classic 4-stage RK4 and
  3-stage Shu-Osher SSP-RK3 complete positivity instantiations.

## Source correspondence

Compiled source `main.tex` (`arXiv:2409.08898`):
- Lines 149–160: explicit $s$-stage Runge-Kutta Butcher tableau $(\mathsf{A}, \mathsf{b},
  \mathsf{c})$ and integrating-factor RK derivation `ifRKStage_integratingFactor_eq`,
  `ifRKStep_integratingFactor_eq`.
- Equation `\label{eq:RKCP1}` (lines 162–168): full-rank integrating factor RK scheme `ifRKStage`,
  `ifRKStep`, `ifRKSuperop`, and trace-normalized `ifRKCPTPStep`.
- Paragraph (line 169): complete positivity for non-negative Butcher tableaux
  `ifRKSuperop_isCompletelyPositive`, preservation under exact and Taylor flow propagators, and
  specialization to the classic fourth-order Runge-Kutta tableau `rk4Tableau` and the strongly
  stability preserving tableau `shuOsherRK3Tableau`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section ButcherTableau

/-- Non-negativity of all Runge-Kutta coefficients $a_{ij} \ge 0$ and $b_i \ge 0$. -/
def IsNonnegButcherTableau {s : ℕ} (T : ButcherTableau s) : Prop :=
  (∀ i j, 0 ≤ T.matrix i j) ∧ (∀ i, 0 ≤ T.weights i)

theorem isNonnegButcherTableau_def {s : ℕ} (T : ButcherTableau s) :
    IsNonnegButcherTableau T ↔ (∀ i j, 0 ≤ T.matrix i j) ∧ (∀ i, 0 ≤ T.weights i) := by
  unfold IsNonnegButcherTableau
  rfl

/-- For an explicit Butcher tableau, the full row sum $\sum_j a_{ij}$ equals the strictly lower
triangular sum $\sum_{j < i} a_{ij}$. -/
theorem sum_matrix_eq_sum_lt_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hExp : T.IsExplicit) (i : Fin s) :
    ∑ j : Fin s, T.matrix i j = ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i), T.matrix i j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [Finset.mem_filter, not_and, not_lt] at hj
  exact hExp i j (hj (Finset.mem_univ j))

end ButcherTableau

section IFScheme

variable {n : Type*} [Fintype n]

/-- Stage $i$ of the full-rank integrating factor Runge-Kutta scheme `\eqref{eq:RKCP1}`:
$\rho^{(i)} = U(c_i \Delta t) \rho_0 U(c_i \Delta t)^\dagger +
\Delta t \sum_{j < i} a_{ij} U((c_i - c_j) \Delta t) \mathcal{L}_L(\rho^{(j)})
U((c_i - c_j) \Delta t)^\dagger$. -/
def ifRKStage (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) (ρ₀ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  U (T.nodes i * Δt) * ρ₀ * (U (T.nodes i * Δt))ᴴ +
    ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j < i)).attach,
      (Δt * T.matrix i j.1) •
        (U ((T.nodes i - T.nodes j.1) * Δt) *
          ℒ_L (ifRKStage U ℒ_L T Δt j.1 ρ₀) *
          (U ((T.nodes i - T.nodes j.1) * Δt))ᴴ)
termination_by i.1
decreasing_by
  exact (Finset.mem_filter.mp j.2).2

/-- Unfolding equation for `ifRKStage`. -/
theorem ifRKStage_eq (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) (ρ₀ : Matrix n n ℂ) :
    ifRKStage U ℒ_L T Δt i ρ₀ =
      U (T.nodes i * Δt) * ρ₀ * (U (T.nodes i * Δt))ᴴ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i),
          (Δt * T.matrix i j) •
            (U ((T.nodes i - T.nodes j) * Δt) *
              ℒ_L (ifRKStage U ℒ_L T Δt j ρ₀) *
              (U ((T.nodes i - T.nodes j) * Δt))ᴴ) := by
  conv_lhs => unfold ifRKStage
  rw [Finset.sum_attach
    (Finset.univ.filter (fun j : Fin s ↦ j < i))
    (fun j ↦ (Δt * T.matrix i j) •
      (U ((T.nodes i - T.nodes j) * Δt) *
        ℒ_L (ifRKStage U ℒ_L T Δt j ρ₀) *
        (U ((T.nodes i - T.nodes j) * Δt))ᴴ))]

/-- Full-rank integrating factor Runge-Kutta update `\eqref{eq:RKCP1}`:
$\rho_1 = U(\Delta t) \rho_0 U(\Delta t)^\dagger +
\sum_{i=0}^{s-1} b_i \Delta t \, U((1 - c_i)\Delta t) \mathcal{L}_L(\rho^{(i)})
U((1 - c_i)\Delta t)^\dagger$. -/
def ifRKStep (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  U Δt * ρ₀ * (U Δt)ᴴ +
    ∑ i : Fin s,
      (T.weights i * Δt) •
        (U ((1 - T.nodes i) * Δt) *
          ℒ_L (ifRKStage U ℒ_L T Δt i ρ₀) *
          (U ((1 - T.nodes i) * Δt))ᴴ)

theorem ifRKStep_def (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) :
    ifRKStep U ℒ_L T Δt = fun ρ₀ ↦
      U Δt * ρ₀ * (U Δt)ᴴ +
        ∑ i : Fin s,
          (T.weights i * Δt) •
            (U ((1 - T.nodes i) * Δt) *
              ℒ_L (ifRKStage U ℒ_L T Δt i ρ₀) *
              (U ((1 - T.nodes i) * Δt))ᴴ) := by
  unfold ifRKStep
  rfl

theorem ifRKStep_eq (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    ifRKStep U ℒ_L T Δt ρ₀ =
      U Δt * ρ₀ * (U Δt)ᴴ +
        ∑ i : Fin s,
          (T.weights i * Δt) •
            (U ((1 - T.nodes i) * Δt) *
              ℒ_L (ifRKStage U ℒ_L T Δt i ρ₀) *
              (U ((1 - T.nodes i) * Δt))ᴴ) := by
  unfold ifRKStep
  rfl

private theorem ifRKStage_add (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) (ρ₁ ρ₂ : Matrix n n ℂ) :
    ifRKStage U ℒ_L T Δt i (ρ₁ + ρ₂) =
      ifRKStage U ℒ_L T Δt i ρ₁ + ifRKStage U ℒ_L T Δt i ρ₂ := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [ifRKStage_eq, ifRKStage_eq, ifRKStage_eq]
    have h0 : U (T.nodes i * Δt) * (ρ₁ + ρ₂) * (U (T.nodes i * Δt))ᴴ =
        U (T.nodes i * Δt) * ρ₁ * (U (T.nodes i * Δt))ᴴ +
          U (T.nodes i * Δt) * ρ₂ * (U (T.nodes i * Δt))ᴴ := by
      simp only [mul_add, add_mul]
    rw [h0]
    conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    rw [ih j.1 hjlt j rfl, map_add, mul_add, add_mul, smul_add]

private theorem ifRKStage_smul (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) (c : ℂ) (ρ₀ : Matrix n n ℂ) :
    ifRKStage U ℒ_L T Δt i (c • ρ₀) = c • ifRKStage U ℒ_L T Δt i ρ₀ := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [ifRKStage_eq, ifRKStage_eq, smul_add, Finset.smul_sum]
    have h0 : U (T.nodes i * Δt) * (c • ρ₀) * (U (T.nodes i * Δt))ᴴ =
        c • (U (T.nodes i * Δt) * ρ₀ * (U (T.nodes i * Δt))ᴴ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    rw [ih j.1 hjlt j rfl, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (Δt * T.matrix i j) c]

/-- Linear superoperator corresponding to stage $i$ of the IF-RK scheme. -/
def ifRKStageSuperop (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun := ifRKStage U ℒ_L T Δt i
  map_add' := ifRKStage_add U ℒ_L T Δt i
  map_smul' := ifRKStage_smul U ℒ_L T Δt i

theorem ifRKStageSuperop_def (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) :
    ⇑(ifRKStageSuperop U ℒ_L T Δt i) = ifRKStage U ℒ_L T Δt i := by
  unfold ifRKStageSuperop
  rfl

@[simp, grind =]
theorem ifRKStageSuperop_apply (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (i : Fin s) (ρ₀ : Matrix n n ℂ) :
    ifRKStageSuperop U ℒ_L T Δt i ρ₀ = ifRKStage U ℒ_L T Δt i ρ₀ := by
  unfold ifRKStageSuperop
  rfl

private theorem ifRKStep_add (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₁ ρ₂ : Matrix n n ℂ) :
    ifRKStep U ℒ_L T Δt (ρ₁ + ρ₂) =
      ifRKStep U ℒ_L T Δt ρ₁ + ifRKStep U ℒ_L T Δt ρ₂ := by
  rw [ifRKStep_eq, ifRKStep_eq, ifRKStep_eq]
  have h0 : U Δt * (ρ₁ + ρ₂) * (U Δt)ᴴ =
      U Δt * ρ₁ * (U Δt)ᴴ + U Δt * ρ₂ * (U Δt)ᴴ := by
    simp only [mul_add, add_mul]
  rw [h0]
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ifRKStage_add, map_add, mul_add, add_mul, smul_add]

private theorem ifRKStep_smul (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (c : ℂ) (ρ₀ : Matrix n n ℂ) :
    ifRKStep U ℒ_L T Δt (c • ρ₀) = c • ifRKStep U ℒ_L T Δt ρ₀ := by
  rw [ifRKStep_eq, ifRKStep_eq, smul_add, Finset.smul_sum]
  have h0 : U Δt * (c • ρ₀) * (U Δt)ᴴ = c • (U Δt * ρ₀ * (U Δt)ᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ifRKStage_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (T.weights i * Δt) c]

/-- Linear superoperator corresponding to one step of the full-rank IF-RK scheme. -/
def ifRKSuperop (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun := ifRKStep U ℒ_L T Δt
  map_add' := ifRKStep_add U ℒ_L T Δt
  map_smul' := ifRKStep_smul U ℒ_L T Δt

theorem ifRKSuperop_def (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) :
    ⇑(ifRKSuperop U ℒ_L T Δt) = ifRKStep U ℒ_L T Δt := by
  unfold ifRKSuperop
  rfl

@[simp, grind =]
theorem ifRKSuperop_apply (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    ifRKSuperop U ℒ_L T Δt ρ₀ = ifRKStep U ℒ_L T Δt ρ₀ := by
  unfold ifRKSuperop
  rfl

/-- Trace-normalized CPTP integrating factor Runge-Kutta update
$\rho_1 \leftarrow \rho_1 / \mathrm{Re}\,\mathrm{Tr}(\rho_1)$. -/
def ifRKCPTPStep (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  traceNormalize (ifRKStep U ℒ_L T Δt ρ₀)

theorem ifRKCPTPStep_def (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) :
    ifRKCPTPStep U ℒ_L T Δt = fun ρ₀ ↦ traceNormalize (ifRKStep U ℒ_L T Δt ρ₀) := by
  unfold ifRKCPTPStep
  rfl

@[simp, grind =]
theorem ifRKCPTPStep_apply (U : ℝ → Matrix n n ℂ) (ℒ_L : Module.End ℂ (Matrix n n ℂ))
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    ifRKCPTPStep U ℒ_L T Δt ρ₀ = traceNormalize (ifRKStep U ℒ_L T Δt ρ₀) := by
  unfold ifRKCPTPStep
  rfl

end IFScheme

section IntegratingFactorEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exactFlow_conj_shift (J : Matrix n n ℂ) (α β : ℝ) (X : Matrix n n ℂ) :
    exactFlow J α * (exactFlow J β * X * (exactFlow J β)ᴴ) * (exactFlow J α)ᴴ =
      exactFlow J (α + β) * X * (exactFlow J (α + β))ᴴ := by
  have hL : exactFlow J α * exactFlow J β = exactFlow J (α + β) :=
    (exactFlow_add J α β).symm
  have hR : (exactFlow J β)ᴴ * (exactFlow J α)ᴴ = (exactFlow J (α + β))ᴴ := by
    rw [← Matrix.conjTranspose_mul, hL]
  calc
    exactFlow J α * (exactFlow J β * X * (exactFlow J β)ᴴ) * (exactFlow J α)ᴴ
      = (exactFlow J α * exactFlow J β) * X * ((exactFlow J β)ᴴ * (exactFlow J α)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = exactFlow J (α + β) * X * (exactFlow J (α + β))ᴴ := by
        rw [hL, hR]

private theorem exactFlow_conj_cancel (J : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    exactFlow J (-t) * (exactFlow J t * X * (exactFlow J t)ᴴ) * (exactFlow J (-t))ᴴ = X := by
  rw [exactFlow_conj_shift, neg_add_cancel, exactFlow_zero, Matrix.conjTranspose_one,
    one_mul, mul_one]

/-- Exact integrating-factor stage equivalence: conjugating stage `ifRKStage (exactFlow J)` by
$U(-c_i \Delta t)$ recovers the explicit Runge-Kutta stage equation applied to
`\eqref{eq:ode_rewrite}`:
$U(-c_i \Delta t)\rho^{(i)}U(-c_i \Delta t)^\dagger =
\rho_0 + \Delta t \sum_{j < i} a_{ij} U(-c_j \Delta t)\mathcal{L}_L(\rho^{(j)})
U(-c_j \Delta t)^\dagger$. -/
theorem ifRKStage_integratingFactor_eq (J : Matrix n n ℂ)
    (ℒ_L : Module.End ℂ (Matrix n n ℂ)) {s : ℕ} (T : ButcherTableau s)
    (Δt : ℝ) (i : Fin s) (ρ₀ : Matrix n n ℂ) :
    exactFlow J (-T.nodes i * Δt) * ifRKStage (exactFlow J) ℒ_L T Δt i ρ₀ *
        (exactFlow J (-T.nodes i * Δt))ᴴ =
      ρ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i),
        (Δt * T.matrix i j) •
          (exactFlow J (-T.nodes j * Δt) *
            ℒ_L (ifRKStage (exactFlow J) ℒ_L T Δt j ρ₀) *
            (exactFlow J (-T.nodes j * Δt))ᴴ) := by
  rw [ifRKStage_eq, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  have h0 : exactFlow J (-T.nodes i * Δt) * (exactFlow J (T.nodes i * Δt) * ρ₀ *
      (exactFlow J (T.nodes i * Δt))ᴴ) * (exactFlow J (-T.nodes i * Δt))ᴴ = ρ₀ := by
    rw [neg_mul, exactFlow_conj_cancel]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have harg : -T.nodes i * Δt + (T.nodes i - T.nodes j) * Δt = -T.nodes j * Δt := by ring
  simpa only [Matrix.mul_assoc, harg] using
    exactFlow_conj_shift J (-T.nodes i * Δt) ((T.nodes i - T.nodes j) * Δt)
      (ℒ_L (ifRKStage (exactFlow J) ℒ_L T Δt j ρ₀))

/-- Exact integrating-factor full-step equivalence: conjugating `ifRKStep (exactFlow J)` by
$U(-\Delta t)$ recovers the explicit Runge-Kutta update applied to `\eqref{eq:ode_rewrite}`:
$U(-\Delta t)\rho_1 U(-\Delta t)^\dagger =
\rho_0 + \Delta t \sum_{i=0}^{s-1} b_i U(-c_i \Delta t)\mathcal{L}_L(\rho^{(i)})
U(-c_i \Delta t)^\dagger$. -/
theorem ifRKStep_integratingFactor_eq (J : Matrix n n ℂ)
    (ℒ_L : Module.End ℂ (Matrix n n ℂ)) {s : ℕ} (T : ButcherTableau s)
    (Δt : ℝ) (ρ₀ : Matrix n n ℂ) :
    exactFlow J (-Δt) * ifRKStep (exactFlow J) ℒ_L T Δt ρ₀ *
        (exactFlow J (-Δt))ᴴ =
      ρ₀ + ∑ i : Fin s,
        (Δt * T.weights i) •
          (exactFlow J (-T.nodes i * Δt) *
            ℒ_L (ifRKStage (exactFlow J) ℒ_L T Δt i ρ₀) *
            (exactFlow J (-T.nodes i * Δt))ᴴ) := by
  rw [ifRKStep_eq, mul_add, add_mul, exactFlow_conj_cancel, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_comm (T.weights i) Δt]
  congr 1
  have harg : -Δt + (1 - T.nodes i) * Δt = -T.nodes i * Δt := by ring
  simpa only [Matrix.mul_assoc, harg] using
    exactFlow_conj_shift J (-Δt) ((1 - T.nodes i) * Δt)
      (ℒ_L (ifRKStage (exactFlow J) ℒ_L T Δt i ρ₀))

end IntegratingFactorEquivalence

section CompletePositivity

variable {n : Type*} [Fintype n]

/-- Predicate asserting that a superoperator admits a finite Kraus representation
$\Phi(\rho) = \sum_{l \in \iota} K_l \rho K_l^\dagger$. -/
def IsFiniteNonnegKraus (Φ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix n n ℂ), Φ = krausMap K

theorem isFiniteNonnegKraus_def (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsFiniteNonnegKraus Φ ↔
      ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix n n ℂ), Φ = krausMap K := by
  unfold IsFiniteNonnegKraus
  rfl

/-- Any finite Kraus map indexed by an arbitrary finite type satisfies `IsFiniteNonnegKraus`. -/
theorem IsFiniteNonnegKraus.of_krausMap {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) :
    IsFiniteNonnegKraus (krausMap K) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fin (Fintype.card ι), inferInstance, fun k ↦ K (e.symm k), ?_⟩
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [krausMap_apply]
  rw [Equiv.sum_comp e.symm (fun l ↦ K l * ρ * (K l)ᴴ)]

/-- Every superoperator in finite Kraus form is completely positive. -/
theorem IsFiniteNonnegKraus.isCompletelyPositive {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsFiniteNonnegKraus Φ) : Matrix.IsCompletelyPositive Φ := by
  rcases hΦ with ⟨ι, _, K, rfl⟩
  exact krausMap_isCompletelyPositive K

/-- The zero superoperator admits an empty Kraus representation. -/
theorem isFiniteNonnegKraus_zero :
    IsFiniteNonnegKraus (0 : Module.End ℂ (Matrix n n ℂ)) := by
  refine ⟨Empty, inferInstance, Empty.elim, ?_⟩
  refine LinearMap.ext fun ρ ↦ ?_
  simp [krausMap_apply]

/-- Single-operator conjugation $\rho \mapsto U \rho U^\dagger$ satisfies `IsFiniteNonnegKraus`. -/
theorem isFiniteNonnegKraus_conjMap (U : Matrix n n ℂ) :
    IsFiniteNonnegKraus (conjMap U) :=
  ⟨Unit, inferInstance, fun _ ↦ U, rfl⟩

/-- The single-channel jump superoperator $\mathcal{L}_L(\rho) = L \rho L^\dagger$ satisfies
`IsFiniteNonnegKraus`. -/
theorem isFiniteNonnegKraus_jumpSuperop (L : Matrix n n ℂ) :
    IsFiniteNonnegKraus (jumpSuperop L) :=
  isFiniteNonnegKraus_conjMap L

/-- The multi-channel jump superoperator
$\mathcal{L}_L(\rho) = \sum_\alpha \gamma_\alpha L_\alpha \rho L_\alpha^\dagger$ with
non-negative decay rates $\gamma_\alpha \ge 0$ satisfies `IsFiniteNonnegKraus`. -/
theorem isFiniteNonnegKraus_multiJumpSuperop {ι : Type*} [Fintype ι]
    {γ : ι → ℝ} (hγ : ∀ α, 0 ≤ γ α) (L : ι → Matrix n n ℂ) :
    IsFiniteNonnegKraus (∑ α : ι, (γ α : ℂ) • jumpSuperop (L α)) := by
  have heq : (∑ α : ι, (γ α : ℂ) • jumpSuperop (L α)) =
      krausMap (fun α : ι ↦ (Real.sqrt (γ α) : ℂ) • L α) := by
    refine LinearMap.ext fun ρ ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, jumpSuperop_apply, krausMap_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hγ α)]
  rw [heq]
  exact IsFiniteNonnegKraus.of_krausMap _

/-- Composition of two superoperators in finite Kraus form is in finite Kraus form. -/
theorem IsFiniteNonnegKraus.comp {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsFiniteNonnegKraus Φ) (hΨ : IsFiniteNonnegKraus Ψ) :
    IsFiniteNonnegKraus (Φ ∘ₗ Ψ) := by
  rcases hΦ with ⟨ι₁, _, K₁, rfl⟩
  rcases hΨ with ⟨ι₂, _, K₂, rfl⟩
  refine ⟨ι₁ × ι₂, inferInstance, fun p ↦ K₁ p.1 * K₂ p.2, ?_⟩
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [LinearMap.comp_apply, krausMap_apply, Matrix.mul_sum, Matrix.sum_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Sum of two superoperators in finite Kraus form is in finite Kraus form. -/
theorem IsFiniteNonnegKraus.add {Φ Ψ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsFiniteNonnegKraus Φ) (hΨ : IsFiniteNonnegKraus Ψ) :
    IsFiniteNonnegKraus (Φ + Ψ) := by
  rcases hΦ with ⟨ι₁, _, K₁, rfl⟩
  rcases hΨ with ⟨ι₂, _, K₂, rfl⟩
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim K₁ K₂, ?_⟩
  refine LinearMap.ext fun ρ ↦ ?_
  simp [krausMap_apply, Fintype.sum_sum_type]

/-- Non-negative real scalar multiple of a finite Kraus superoperator is in finite Kraus form. -/
theorem IsFiniteNonnegKraus.smul_nonneg {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : IsFiniteNonnegKraus Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsFiniteNonnegKraus (c • Φ) := by
  rcases hΦ with ⟨ι, _, K, rfl⟩
  refine ⟨ι, inferInstance, fun l ↦ (Real.sqrt c : ℂ) • K l, ?_⟩
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [LinearMap.smul_apply, krausMap_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← IsScalarTower.algebraMap_smul ℂ c, Complex.coe_algebraMap, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

private theorem ifRKStageSuperop_eq_sum (U : ℝ → Matrix n n ℂ)
    (ℒ_L : Module.End ℂ (Matrix n n ℂ)) {s : ℕ} (T : ButcherTableau s)
    (Δt : ℝ) (i : Fin s) :
    ifRKStageSuperop U ℒ_L T Δt i =
      conjMap (U (T.nodes i * Δt)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i),
          (Δt * T.matrix i j) •
            (conjMap (U ((T.nodes i - T.nodes j) * Δt)) ∘ₗ
              ℒ_L ∘ₗ
              ifRKStageSuperop U ℒ_L T Δt j) := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [ifRKStageSuperop_apply, ifRKStage_eq]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, conjMap_apply, ifRKStageSuperop_apply]

private theorem ifRKSuperop_eq_sum (U : ℝ → Matrix n n ℂ)
    (ℒ_L : Module.End ℂ (Matrix n n ℂ)) {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) :
    ifRKSuperop U ℒ_L T Δt =
      conjMap (U Δt) +
        ∑ i : Fin s,
          (T.weights i * Δt) •
            (conjMap (U ((1 - T.nodes i) * Δt)) ∘ₗ
              ℒ_L ∘ₗ
              ifRKStageSuperop U ℒ_L T Δt i) := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [ifRKSuperop_apply, ifRKStep_eq]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, conjMap_apply, ifRKStageSuperop_apply]

/-- By strong induction on the stage index $i$, every stage superoperator of the IF-RK scheme
admits a finite Kraus representation when $\mathcal{L}_L$ is in finite Kraus form, the Butcher
tableau has non-negative entries, and $\Delta t \ge 0$. -/
theorem ifRKStageSuperop_isFiniteNonnegKraus (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (i : Fin s) :
    IsFiniteNonnegKraus (ifRKStageSuperop U ℒ_L T Δt i) := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [ifRKStageSuperop_eq_sum]
    refine (isFiniteNonnegKraus_conjMap _).add ?_
    refine Finset.sum_induction _ (fun Φ ↦ IsFiniteNonnegKraus Φ)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) isFiniteNonnegKraus_zero fun j hj ↦ ?_
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    have hstage : IsFiniteNonnegKraus (ifRKStageSuperop U ℒ_L T Δt j) := ih j.1 hjlt j rfl
    have hcomp : IsFiniteNonnegKraus
        (conjMap (U ((T.nodes i - T.nodes j) * Δt)) ∘ₗ ℒ_L ∘ₗ ifRKStageSuperop U ℒ_L T Δt j) :=
      (isFiniteNonnegKraus_conjMap _).comp (hL.comp hstage)
    exact hcomp.smul_nonneg (mul_nonneg hΔt (hT.1 i j))

/-- The full-rank IF-RK superoperator admits a finite Kraus representation whenever
$\mathcal{L}_L$ is in finite Kraus form, $a_{ij}, b_i \ge 0$, and $\Delta t \ge 0$, for any flow
propagator $U$. -/
theorem ifRKSuperop_isFiniteNonnegKraus (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsFiniteNonnegKraus (ifRKSuperop U ℒ_L T Δt) := by
  rw [ifRKSuperop_eq_sum]
  refine (isFiniteNonnegKraus_conjMap _).add ?_
  refine Finset.sum_induction _ (fun Φ ↦ IsFiniteNonnegKraus Φ)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) isFiniteNonnegKraus_zero fun i _ ↦ ?_
  have hstage := ifRKStageSuperop_isFiniteNonnegKraus U hL hT hΔt i
  have hcomp : IsFiniteNonnegKraus
      (conjMap (U ((1 - T.nodes i) * Δt)) ∘ₗ ℒ_L ∘ₗ ifRKStageSuperop U ℒ_L T Δt i) :=
    (isFiniteNonnegKraus_conjMap _).comp (hL.comp hstage)
  exact hcomp.smul_nonneg (mul_nonneg (hT.2 i) hΔt)

/-- Complete positivity of the full-rank IF-RK scheme `\eqref{eq:RKCP1}` for any flow operator
$U$, non-negative Butcher tableau $T$, finite Kraus jump superoperator $\mathcal{L}_L$, and
$\Delta t \ge 0$. -/
theorem ifRKSuperop_isCompletelyPositive (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop U ℒ_L T Δt) :=
  (ifRKSuperop_isFiniteNonnegKraus U hL hT hΔt).isCompletelyPositive

/-- Complete positivity of the IF-RK scheme using the exact matrix exponential flow
$U(\tau) = \exp(\tau J)$. -/
theorem ifRKSuperop_exactFlow_isCompletelyPositive [DecidableEq n] (J : Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop (exactFlow J) ℒ_L T Δt) :=
  ifRKSuperop_isCompletelyPositive (exactFlow J) hL hT hΔt

/-- Complete positivity of the IF-RK scheme using the $k$-th order Taylor flow approximation
$\hat{U}_k(\tau) = \sum_{m=0}^k \frac{\tau^m}{m!} J^m$. -/
theorem ifRKSuperop_taylorFlow_isCompletelyPositive [DecidableEq n] (J : Matrix n n ℂ) (k : ℕ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop (taylorFlow J k) ℒ_L T Δt) :=
  ifRKSuperop_isCompletelyPositive (taylorFlow J k) hL hT hΔt

/-- One step of the IF-RK scheme preserves positive semidefiniteness. -/
theorem ifRKStep_posSemidef (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (ifRKStep U ℒ_L T Δt ρ₀).PosSemidef := by
  rw [← ifRKSuperop_apply]
  exact (ifRKSuperop_isCompletelyPositive U hL hT hΔt).posSemidef hρ₀

/-- The trace-normalized IF-RK update maps a positive semidefinite matrix $\rho_0$ to a valid
unit-trace density matrix whenever $\mathrm{Re}\,\mathrm{Tr}(\rho_1) > 0$. -/
theorem ifRKCPTPStep_isDensityMatrix (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : 0 < (ifRKStep U ℒ_L T Δt ρ₀).trace.re) :
    (ifRKCPTPStep U ℒ_L T Δt ρ₀).IsDensityMatrix :=
  traceNormalize_isDensityMatrix (ifRKStep_posSemidef U hL hT hΔt hρ₀) htr

end CompletePositivity

section RK4AndSSP

/-- Classic 4-stage, 4th-order explicit Runge-Kutta Butcher tableau (RK4). -/
def rk4Tableau : ButcherTableau 4 where
  matrix := ![![0, 0, 0, 0], ![1 / 2, 0, 0, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1, 0]]
  weights := ![1 / 6, 1 / 3, 1 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1 / 2, 1]

/-- The classic RK4 tableau is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- All Runge-Kutta coefficients of the classic RK4 tableau are non-negative. -/
theorem rk4Tableau_isNonneg : IsNonnegButcherTableau rk4Tableau := by
  unfold rk4Tableau
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i <;> norm_num

/-- The classic RK4 tableau is node-consistent ($c_i = \sum_j a_{ij}$). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp only [Fin.sum_univ_four] <;> norm_num [rk4Tableau]

/-- The classic RK4 tableau satisfies the first-order weight normalization $\sum_i b_i = 1$. -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num [rk4Tableau]

/-- All Runge-Kutta coefficients of the 3-stage Shu-Osher SSP-RK3 tableau are non-negative. -/
theorem shuOsherRK3Tableau_isNonneg : IsNonnegButcherTableau shuOsherRK3Tableau := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp; norm_num

variable {n : Type*} [Fintype n]

/-- Complete positivity of the 4-stage IF-RK4 superoperator for any flow propagator $U$, finite
Kraus jump superoperator $\mathcal{L}_L$, and $\Delta t \ge 0$. -/
theorem ifRK4_isCompletelyPositive (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop U ℒ_L rk4Tableau Δt) :=
  ifRKSuperop_isCompletelyPositive U hL rk4Tableau_isNonneg hΔt

/-- Complete positivity of the 3-stage Shu-Osher SSP-RK3 integrating factor superoperator for any
flow propagator $U$, finite Kraus jump superoperator $\mathcal{L}_L$, and $\Delta t \ge 0$. -/
theorem ifRK_shuOsherRK3_isCompletelyPositive (U : ℝ → Matrix n n ℂ)
    {ℒ_L : Module.End ℂ (Matrix n n ℂ)} (hL : IsFiniteNonnegKraus ℒ_L)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop U ℒ_L shuOsherRK3Tableau Δt) :=
  ifRKSuperop_isCompletelyPositive U hL shuOsherRK3Tableau_isNonneg hΔt

end RK4AndSSP

end Papers.arxiv_2409_08898
