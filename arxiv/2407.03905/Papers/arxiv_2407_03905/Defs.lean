module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Core Definitions for Brain-Scale Network Protein Aggregation Models

Core mathematical definitions for the microscopic, local clearance, aging-damage, weighted
connectome network, interval-targeted clearance, and periodic dosing models studied in
Georgia S. Brennan and Alain Goriely, *A network aggregation model for the dynamics and
treatment of neurodegenerative diseases at the brain scale* (`arXiv:2407.03905v1`).

## Main declarations

- **Moments and saturation**: `satFactor`, `linearSatFactor`, `aggNumber`, `aggMass`.
- **Microscopic model (Section 2.1)**: `IsVitroMicroSol`, `IsVitroMomentSol`,
  `IsVitroLinearSol`, `tauLin`, `tauLinApprox`.
- **Local clearance and steady states (Section 2.2)**: `IsVivoLocalSol`, `IsVivoMomentSol`,
  `critClearance`, `vivoAggMassEq`, `vivoAggNumEq`, `stepFactor`, `steadyProfile`,
  `steadyMassFactor`, `SteadyCond1`, `SteadyCond2`, `SteadyCond3`.
- **Aging and damage (Section 2.3)**: `IsDynamicClearanceSol`.
- **Connectome transport (Section 2.4)**: `connectomeLaplacian`, `IsNetworkAggregationSol`.
- **Therapeutic strategies (Sections 3–4)**: `intervalClearance`, `drugClearanceProfile`.

## Source correspondence

Corresponds to `drug_model_paper.tex` (`arXiv:2407.03905v1`):
equations `\eqref{eq:vitro1}`–`\eqref{taulin2}`, `\eqref{eq:vivo4}`–`\eqref{cond3}`,
`\eqref{eq:vivo6}`, `\eqref{super_general_system}`, `\eqref{eq:vivo4_adu}`,
`\eqref{eq:cl_interval}`, and `\eqref{eq:drugprofile}`.

## Formalization notes

Recorded in `Papers/arxiv_2407_03905/README.md` (`## Formalization Notes`), including the omitted
`m^2` in `\eqref{PP1}`–`\eqref{m}`, omitted `+ 2 * kN * m0 ^ 2` in `\eqref{M}`,
quadratic-vs-linear saturation in `\eqref{eq:fp_agg2}`, factor-`2` in `\eqref{eq:Lcrit}`,
Kronecker delta in the graph Laplacian, and index typos in `\eqref{eq:vivo4Minterval}`.
-/

public section

namespace Papers.arxiv_2407_03905

/-! ### Saturation Functions and Population Moments -/

/-- Hill-type quadratic saturation factor $\sigma(x) = K / (K + x^2)$ used in secondary
nucleation (`\eqref{eq:vitro1}` and `\eqref{eqn:moments}`). -/
noncomputable def satFactor (K x : ℝ) : ℝ := K / (K + x ^ 2)

theorem satFactor_def (K x : ℝ) : satFactor K x = K / (K + x ^ 2) := by rfl

@[simp]
theorem satFactor_zero (K : ℝ) : satFactor K 0 = if K = 0 then 0 else 1 := by
  by_cases hK : K = 0
  · simp [satFactor_def, hK]
  · simp [satFactor_def, hK, div_self]

theorem satFactor_nonneg {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : 0 ≤ satFactor K x := by
  rw [satFactor_def]; positivity

theorem satFactor_pos {K : ℝ} (hK : 0 < K) (x : ℝ) : 0 < satFactor K x := by
  rw [satFactor_def]; positivity

/-- Linear saturation factor $K / (K + x)$ matching the algebraic fixed-point formula printed in
`\eqref{eq:fp_agg2}`. -/
noncomputable def linearSatFactor (K x : ℝ) : ℝ := K / (K + x)

theorem linearSatFactor_def (K x : ℝ) : linearSatFactor K x = K / (K + x) := by rfl

/-- Total aggregate number moment $P = \sum_{i=2}^{\infty} p_i$ indexed over $k = i - 2$. -/
noncomputable def aggNumber (p : ℕ → ℝ) : ℝ := ∑' k : ℕ, p (k + 2)

theorem aggNumber_def (p : ℕ → ℝ) : aggNumber p = ∑' k : ℕ, p (k + 2) := by rfl

/-- Total aggregate mass moment $M = \sum_{i=2}^{\infty} i p_i$ indexed over $k = i - 2$. -/
noncomputable def aggMass (p : ℕ → ℝ) : ℝ := ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2)

theorem aggMass_def (p : ℕ → ℝ) :
    aggMass p = ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2) := by rfl

theorem aggNumber_nonneg {p : ℕ → ℝ} (hp : ∀ i ≥ 2, 0 ≤ p i) : 0 ≤ aggNumber p := by
  rw [aggNumber_def]; exact tsum_nonneg fun k ↦ hp (k + 2) (by omega)

theorem aggMass_nonneg {p : ℕ → ℝ} (hp : ∀ i ≥ 2, 0 ≤ p i) : 0 ≤ aggMass p := by
  rw [aggMass_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hp (k + 2) (by omega))

/-- Summability of the aggregate mass series implies summability of the aggregate number series
for nonnegative profiles. -/
theorem aggNumber_summable_of_aggMass {p : ℕ → ℝ} (hp : ∀ i ≥ 2, 0 ≤ p i)
    (hm : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p (k + 2))) :
    Summable (fun k : ℕ ↦ p (k + 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ hp (k + 2) (by omega)) (fun k ↦ ?_) hm
  have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
  nlinarith [hp (k + 2) (by omega)]

/-! ### Section 2.1: Minimal Microscopic Model and Linearization -/

/-- Solution predicate for the microscopic master ODE system `\eqref{eq:vitro1}` with monomer
concentration $m(t)$ and aggregate concentrations $p_i(t)$ ($i \ge 2$). -/
def IsVitroMicroSol (kN k2 Km kPlus : ℝ) (m : ℝ → ℝ) (p : ℝ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt m (-2 * kN - 2 * kPlus * m t * aggNumber (p t) -
      2 * k2 * satFactor Km (m t) * m t ^ 2 * aggMass (p t)) t ∧
    HasDerivAt (fun s ↦ p s 2) (kN - 2 * kPlus * m t * p t 2 +
      k2 * satFactor Km (m t) * m t ^ 2 * aggMass (p t)) t ∧
    ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i) (2 * kPlus * m t * (p t (i - 1) - p t i)) t

theorem isVitroMicroSol_def (kN k2 Km kPlus : ℝ) (m : ℝ → ℝ) (p : ℝ → ℕ → ℝ) :
    IsVitroMicroSol kN k2 Km kPlus m p =
      (∀ t : ℝ,
        HasDerivAt m (-2 * kN - 2 * kPlus * m t * aggNumber (p t) -
          2 * k2 * satFactor Km (m t) * m t ^ 2 * aggMass (p t)) t ∧
        HasDerivAt (fun s ↦ p s 2) (kN - 2 * kPlus * m t * p t 2 +
          k2 * satFactor Km (m t) * m t ^ 2 * aggMass (p t)) t ∧
        ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i) (2 * kPlus * m t * (p t (i - 1) - p t i)) t) := by
  rfl

/-- Repaired closed moment ODE system corresponding to `\eqref{PP1}`–`\eqref{m}`, restoring the
missing $m^2$ factor in the secondary nucleation terms. -/
def IsVitroMomentSol (kN k2 Km kPlus : ℝ) (m P M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt P (kN + k2 * satFactor Km (m t) * m t ^ 2 * M t) t ∧
    HasDerivAt M (2 * kN + 2 * kPlus * m t * P t +
      2 * k2 * satFactor Km (m t) * m t ^ 2 * M t) t ∧
    HasDerivAt m (-2 * kN - 2 * kPlus * m t * P t -
      2 * k2 * satFactor Km (m t) * m t ^ 2 * M t) t

theorem isVitroMomentSol_def (kN k2 Km kPlus : ℝ) (m P M : ℝ → ℝ) :
    IsVitroMomentSol kN k2 Km kPlus m P M =
      (∀ t : ℝ,
        HasDerivAt P (kN + k2 * satFactor Km (m t) * m t ^ 2 * M t) t ∧
        HasDerivAt M (2 * kN + 2 * kPlus * m t * P t +
          2 * k2 * satFactor Km (m t) * m t ^ 2 * M t) t ∧
        HasDerivAt m (-2 * kN - 2 * kPlus * m t * P t -
          2 * k2 * satFactor Km (m t) * m t ^ 2 * M t) t) := by
  rfl

/-- Linearized two-moment ODE system `\eqref{M1}` with effective rates $a, b$ and nucleation
parameter $k_n$. -/
def IsVitroLinearSol (kN a b : ℝ) (P M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt P (kN + a * M t) t ∧
    HasDerivAt M (2 * kN + (b - a) * P t + 2 * a * M t) t

theorem isVitroLinearSol_def (kN a b : ℝ) (P M : ℝ → ℝ) :
    IsVitroLinearSol kN a b P M =
      (∀ t : ℝ,
        HasDerivAt P (kN + a * M t) t ∧
        HasDerivAt M (2 * kN + (b - a) * P t + 2 * a * M t) t) := by
  rfl

/-- Analytical halftime estimate $\tau_{\mathrm{lin}}$ from `\eqref{taulin}`. -/
noncomputable def tauLin (kN a b m0 : ℝ) : ℝ :=
  (1 / (a + Real.sqrt (a * b))) *
    Real.log (Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b)))

theorem tauLin_def (kN a b m0 : ℝ) :
    tauLin kN a b m0 = (1 / (a + Real.sqrt (a * b))) *
      Real.log (Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b))) := by
  rfl

/-- Simplified halftime approximation from `\eqref{taulin2}`. -/
noncomputable def tauLinApprox (kN kPlus k2 Km m0 : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * kPlus * k2 * Km * m0)) * Real.log (k2 * Km * m0 / kN + 2)

theorem tauLinApprox_def (kN kPlus k2 Km m0 : ℝ) :
    tauLinApprox kN kPlus k2 Km m0 =
      (1 / Real.sqrt (2 * kPlus * k2 * Km * m0)) *
        Real.log (k2 * Km * m0 / kN + 2) := by
  rfl

/-! ### Section 2.2: Local Clearance, Fixed Points, and Steady States -/

/-- Local aggregation ODE system `\eqref{eq:vivo4}` with constant monomer concentration $m_0$
and size-dependent clearance $\lambda_i$. -/
def IsVivoLocalSol (m0 kN k2 KM kPlus : ℝ) (lam : ℕ → ℝ) (p : ℝ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ p s 2) (-lam 2 * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
    ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i)
      (-lam i * p t i + 2 * kPlus * m0 * (p t (i - 1) - p t i)) t

theorem isVivoLocalSol_def (m0 kN k2 KM kPlus : ℝ) (lam : ℕ → ℝ) (p : ℝ → ℕ → ℝ) :
    IsVivoLocalSol m0 kN k2 KM kPlus lam p =
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ p s 2) (-lam 2 * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
          k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
        ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i)
          (-lam i * p t i + 2 * kPlus * m0 * (p t (i - 1) - p t i)) t) := by
  rfl

/-- Repaired closed moment ODE system `\eqref{eq:vivo4M}` for size-independent clearance
$\lambda$, restoring the primary-nucleation dimer mass source $+ 2 k_n m_0^2$ omitted in
printed `\eqref{M}`. -/
def IsVivoMomentSol (lam m0 kN k2 KM kPlus : ℝ) (P M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt P (-lam * P t + kN * m0 ^ 2 +
      k2 * satFactor KM (M t) * m0 ^ 2 * M t) t ∧
    HasDerivAt M (-lam * M t + 2 * kN * m0 ^ 2 + 2 * kPlus * m0 * P t +
      2 * k2 * satFactor KM (M t) * m0 ^ 2 * M t) t

theorem isVivoMomentSol_def (lam m0 kN k2 KM kPlus : ℝ) (P M : ℝ → ℝ) :
    IsVivoMomentSol lam m0 kN k2 KM kPlus P M =
      (∀ t : ℝ,
        HasDerivAt P (-lam * P t + kN * m0 ^ 2 +
          k2 * satFactor KM (M t) * m0 ^ 2 * M t) t ∧
        HasDerivAt M (-lam * M t + 2 * kN * m0 ^ 2 + 2 * kPlus * m0 * P t +
          2 * k2 * satFactor KM (M t) * m0 ^ 2 * M t) t) := by
  rfl

/-- Critical clearance rate $\lambda_{\mathrm{crit}}$ from `\eqref{eq:agg_crit_cl}`. -/
noncomputable def critClearance (k2 kPlus m0 : ℝ) : ℝ :=
  k2 * m0 ^ 2 + Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))

theorem critClearance_def (k2 kPlus m0 : ℝ) :
    critClearance k2 kPlus m0 =
      k2 * m0 ^ 2 + Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) := by
  rfl

/-- Non-trivial steady-state toxic mass $M_2$ for `\eqref{eq:vivo4M}` with quadratic saturation
$\sigma(M) = K_M / (K_M + M^2)$. -/
noncomputable def vivoAggMassEq (k2 KM kPlus m0 lam : ℝ) : ℝ :=
  Real.sqrt (KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3)) / lam

theorem vivoAggMassEq_def (k2 KM kPlus m0 lam : ℝ) :
    vivoAggMassEq k2 KM kPlus m0 lam =
      Real.sqrt (KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3)) /
        lam := by
  rfl

/-- Non-trivial steady-state aggregate number $P_2$ matching `vivoAggMassEq`. -/
noncomputable def vivoAggNumEq (k2 KM kPlus m0 lam : ℝ) : ℝ :=
  lam * vivoAggMassEq k2 KM kPlus m0 lam / (2 * (kPlus * m0 + lam))

theorem vivoAggNumEq_def (k2 KM kPlus m0 lam : ℝ) :
    vivoAggNumEq k2 KM kPlus m0 lam =
      lam * vivoAggMassEq k2 KM kPlus m0 lam / (2 * (kPlus * m0 + lam)) := by
  rfl

/-- Recursive step factor $\delta_i = 2 k_+ m_0 / (\lambda_i + 2 k_+ m_0)$ from `\eqref{fpsoln}`. -/
noncomputable def stepFactor (kPlus m0 : ℝ) (lam : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 * kPlus * m0) / (lam i + 2 * kPlus * m0)

theorem stepFactor_def (kPlus m0 : ℝ) (lam : ℕ → ℝ) (i : ℕ) :
    stepFactor kPlus m0 lam i = (2 * kPlus * m0) / (lam i + 2 * kPlus * m0) := by
  rfl

/-- Normalized equilibrium length profile $\Delta_i = \prod_{j=3}^i \delta_j$ ($i > 2$) and
$\Delta_2 = 1$ from `\eqref{analyticalp}`. -/
noncomputable def steadyProfile (kPlus m0 : ℝ) (lam : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 3 i, stepFactor kPlus m0 lam j

theorem steadyProfile_def (kPlus m0 : ℝ) (lam : ℕ → ℝ) (i : ℕ) :
    steadyProfile kPlus m0 lam i = ∏ j ∈ Finset.Icc 3 i, stepFactor kPlus m0 lam j := by
  rfl

theorem steadyProfile_le_two (kPlus m0 : ℝ) (lam : ℕ → ℝ) {i : ℕ} (hi : i ≤ 2) :
    steadyProfile kPlus m0 lam i = 1 := by
  have hIcc : Finset.Icc 3 i = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  rw [steadyProfile_def, hIcc, Finset.prod_empty]

@[simp]
theorem steadyProfile_two (kPlus m0 : ℝ) (lam : ℕ → ℝ) :
    steadyProfile kPlus m0 lam 2 = 1 :=
  steadyProfile_le_two kPlus m0 lam (le_refl 2)

theorem steadyProfile_succ (kPlus m0 : ℝ) (lam : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    steadyProfile kPlus m0 lam (i + 1) =
      stepFactor kPlus m0 lam (i + 1) * steadyProfile kPlus m0 lam i := by
  rw [steadyProfile_def, steadyProfile_def]
  have hIcc : Finset.Icc 3 (i + 1) = insert (i + 1) (Finset.Icc 3 i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]

theorem steadyProfile_nonneg {kPlus m0 : ℝ} (hk : 0 ≤ kPlus) (hm : 0 ≤ m0) {lam : ℕ → ℝ}
    (hlam : ∀ i ≥ 2, 0 ≤ lam i) (i : ℕ) : 0 ≤ steadyProfile kPlus m0 lam i := by
  rw [steadyProfile_def]
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have hj2 : 2 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
  rw [stepFactor_def]
  exact div_nonneg (by positivity) (add_nonneg (hlam j hj2) (by positivity))

theorem steadyProfile_pos {kPlus m0 : ℝ} (hk : 0 < kPlus) (hm : 0 < m0) {lam : ℕ → ℝ}
    (hlam : ∀ i ≥ 2, 0 ≤ lam i) (i : ℕ) : 0 < steadyProfile kPlus m0 lam i := by
  rw [steadyProfile_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj2 : 2 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
  rw [stepFactor_def]
  exact div_pos (by positivity) (add_pos_of_nonneg_of_pos (hlam j hj2) (by positivity))

/-- Normalized equilibrium total mass series $\Delta = \sum_{k=2}^{\infty} k \Delta_k$ from
`\eqref{Mfp}`. -/
noncomputable def steadyMassFactor (kPlus m0 : ℝ) (lam : ℕ → ℝ) : ℝ :=
  aggMass (steadyProfile kPlus m0 lam)

theorem steadyMassFactor_def (kPlus m0 : ℝ) (lam : ℕ → ℝ) :
    steadyMassFactor kPlus m0 lam = aggMass (steadyProfile kPlus m0 lam) := by
  rfl

/-- Condition (C1) `\eqref{cond1}`: $\lim_{i \to \infty} \Delta_i = 0$. -/
def SteadyCond1 (kPlus m0 : ℝ) (lam : ℕ → ℝ) : Prop :=
  Filter.Tendsto (steadyProfile kPlus m0 lam) Filter.atTop (nhds 0)

theorem steadyCond1_def (kPlus m0 : ℝ) (lam : ℕ → ℝ) :
    SteadyCond1 kPlus m0 lam =
      Filter.Tendsto (steadyProfile kPlus m0 lam) Filter.atTop (nhds 0) := by
  rfl

/-- Condition (C2) `\eqref{cond2}`: $\sum_{k=2}^{\infty} k \Delta_k$ converges. -/
def SteadyCond2 (kPlus m0 : ℝ) (lam : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (k + 2))

theorem steadyCond2_def (kPlus m0 : ℝ) (lam : ℕ → ℝ) :
    SteadyCond2 kPlus m0 lam =
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (k + 2)) := by
  rfl

/-- Condition (C3) `\eqref{cond3}`: $-\lambda_2 - 2 k_+ m_0 + k_2 m_0^2 \Delta > 0$. -/
def SteadyCond3 (k2 kPlus m0 : ℝ) (lam : ℕ → ℝ) : Prop :=
  0 < -lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam

theorem steadyCond3_def (k2 kPlus m0 : ℝ) (lam : ℕ → ℝ) :
    SteadyCond3 k2 kPlus m0 lam =
      (0 < -lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam) := by
  rfl

/-! ### Section 2.3: Dynamic Clearance with Aging and Damage -/

/-- Local ODE system `\eqref{eq:vivo6}` with dynamically decaying clearance rates
$\mathrm{d}\lambda_i/\mathrm{d}t = \beta_i M (\mu_i - \lambda_i)$. -/
def IsDynamicClearanceSol (m0 kN k2 KM kPlus : ℝ) (beta mu : ℕ → ℝ)
    (p lam : ℝ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ p s 2) (-lam t 2 * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
    (∀ i ≥ 3, HasDerivAt (fun s ↦ p s i)
      (-lam t i * p t i + 2 * kPlus * m0 * (p t (i - 1) - p t i)) t) ∧
    ∀ i ≥ 2, HasDerivAt (fun s ↦ lam s i) (beta i * aggMass (p t) * (mu i - lam t i)) t

theorem isDynamicClearanceSol_def (m0 kN k2 KM kPlus : ℝ) (beta mu : ℕ → ℝ)
    (p lam : ℝ → ℕ → ℝ) :
    IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam =
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ p s 2) (-lam t 2 * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
          k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
        (∀ i ≥ 3, HasDerivAt (fun s ↦ p s i)
          (-lam t i * p t i + 2 * kPlus * m0 * (p t (i - 1) - p t i)) t) ∧
        ∀ i ≥ 2, HasDerivAt (fun s ↦ lam s i)
          (beta i * aggMass (p t) * (mu i - lam t i)) t) := by
  rfl

/-! ### Section 2.4: Connectome Graph Laplacian and Network Aggregation Model -/

/-- Weighted graph Laplacian matrix $L_{ij} = \delta_{ij} \sum_k A_{ik} - A_{ij}$ on a finite
connectome vertex set $V$. -/
def connectomeLaplacian {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ (if i = j then ∑ k : V, A i k else 0) - A i j

theorem connectomeLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℝ) :
    connectomeLaplacian A =
      Matrix.of fun i j ↦ (if i = j then ∑ k : V, A i k else 0) - A i j := by
  rfl

@[simp]
theorem connectomeLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (i j : V) :
    connectomeLaplacian A i j = (if i = j then ∑ k : V, A i k else 0) - A i j := by
  rw [connectomeLaplacian_def, Matrix.of_apply]

/-- Matrix-vector multiplication by `connectomeLaplacian A` agrees with
`WeightedGraph.formalLaplacian A`. -/
theorem connectomeLaplacian_mulVec_eq_formalLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (v : V → ℝ) (i : V) :
    (connectomeLaplacian A).mulVec v i = WeightedGraph.formalLaplacian A v i := by
  rw [Matrix.mulVec, dotProduct, WeightedGraph.formalLaplacian_def, tsum_fintype]
  have h1 : (∑ j : V, (connectomeLaplacian A i j) * v j) =
      (∑ j : V, if i = j then (∑ k : V, A i k) * v j else 0) - ∑ j : V, A i j * v j := by
    simp only [connectomeLaplacian_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [h1, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix-vector multiplication by `connectomeLaplacian A` equals
`-WeightedGraph.graphLaplacian A`. -/
theorem connectomeLaplacian_mulVec_eq_neg_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (v : V → ℝ) (i : V) :
    (connectomeLaplacian A).mulVec v i = -WeightedGraph.graphLaplacian A v i := by
  rw [connectomeLaplacian_mulVec_eq_formalLaplacian,
    WeightedGraph.graphLaplacian_eq_neg_formalLaplacian, neg_neg]

/-- Network diffusion-aggregation-clearance ODE system `\eqref{super_general_system}` across
connectome nodes $j \in V$ and aggregate sizes $i \ge 2$ with fixed clearance $\lambda_{i,j}$. -/
def IsNetworkAggregationSol {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℝ)
    (rho : ℕ → ℝ) (kN k2 KM kPlus : ℝ) (lam : ℕ → V → ℝ) (m : ℝ → V → ℝ)
    (p : ℝ → ℕ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : V,
    HasDerivAt (fun s ↦ m s j) (-rho 1 * (connectomeLaplacian A).mulVec (m t) j) t ∧
    HasDerivAt (fun s ↦ p s 2 j) (-rho 2 * (connectomeLaplacian A).mulVec (p t 2) j -
      lam 2 j * p t 2 j + kN * m t j ^ 2 - 2 * kPlus * m t j * p t 2 j +
      k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
        aggMass (fun i ↦ p t i j)) t ∧
    ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i j)
      (-rho i * (connectomeLaplacian A).mulVec (p t i) j - lam i j * p t i j +
        2 * kPlus * m t j * (p t (i - 1) j - p t i j)) t

theorem isNetworkAggregationSol_def {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℝ)
    (rho : ℕ → ℝ) (kN k2 KM kPlus : ℝ) (lam : ℕ → V → ℝ) (m : ℝ → V → ℝ)
    (p : ℝ → ℕ → V → ℝ) :
    IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p =
      (∀ t : ℝ, ∀ j : V,
        HasDerivAt (fun s ↦ m s j) (-rho 1 * (connectomeLaplacian A).mulVec (m t) j) t ∧
        HasDerivAt (fun s ↦ p s 2 j) (-rho 2 * (connectomeLaplacian A).mulVec (p t 2) j -
          lam 2 j * p t 2 j + kN * m t j ^ 2 - 2 * kPlus * m t j * p t 2 j +
          k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
            aggMass (fun i ↦ p t i j)) t ∧
        ∀ i ≥ 3, HasDerivAt (fun s ↦ p s i j)
          (-rho i * (connectomeLaplacian A).mulVec (p t i) j - lam i j * p t i j +
            2 * kPlus * m t j * (p t (i - 1) j - p t i j)) t) := by
  rfl

/-! ### Sections 4.1 and 4.2: Size-Interval Clearance and Periodic Dosing -/

/-- Interval-boosted clearance profile `\eqref{eq:cl_interval}` elevating background clearance
$\lambda_a$ by $\lambda_{\mathrm{drug}}$ on aggregate sizes $n_0 \le i \le n_1$. -/
def intervalClearance (lamA lamDrug : ℝ) (n0 n1 i : ℕ) : ℝ :=
  if n0 ≤ i ∧ i ≤ n1 then lamA + lamDrug else lamA

theorem intervalClearance_def (lamA lamDrug : ℝ) (n0 n1 i : ℕ) :
    intervalClearance lamA lamDrug n0 n1 i =
      if n0 ≤ i ∧ i ≤ n1 then lamA + lamDrug else lamA := by
  rfl

@[simp]
theorem intervalClearance_of_mem {lamA lamDrug : ℝ} {n0 n1 i : ℕ}
    (h : n0 ≤ i ∧ i ≤ n1) :
    intervalClearance lamA lamDrug n0 n1 i = lamA + lamDrug := by
  simp [intervalClearance_def, h]

@[simp]
theorem intervalClearance_of_not_mem {lamA lamDrug : ℝ} {n0 n1 i : ℕ}
    (h : ¬ (n0 ≤ i ∧ i ≤ n1)) :
    intervalClearance lamA lamDrug n0 n1 i = lamA := by
  simp [intervalClearance_def, h]

/-- Periodic exponential drug-induced clearance profile `\eqref{eq:drugprofile}` with period
$B > 0$, decay rate $A$, peak increment $\lambda_{\mathrm{drug}}$, and background clearance
$\lambda_a$. -/
noncomputable def drugClearanceProfile (lamDrug A B lamA t : ℝ) : ℝ :=
  lamDrug * Real.exp (-A * (B * Int.fract (t / B))) + lamA

theorem drugClearanceProfile_def (lamDrug A B lamA t : ℝ) :
    drugClearanceProfile lamDrug A B lamA t =
      lamDrug * Real.exp (-A * (B * Int.fract (t / B))) + lamA := by
  rfl

end Papers.arxiv_2407_03905
