module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maaike B. Elgersma, Germán
   Morales-España, Karen I. Aardal, Niina Helistö, Juha Kiviluoma, and Mathijs M. de Weerdt,
   "Tight MIP Formulations for Optimal Operation and Investment of Storage Including
   Reserves", arXiv:2411.17484v3, https://arxiv.org/abs/2411.17484. Original paper copyright
   (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DisjunctiveHull

import Mathlib.Tactic.Positivity

/-!
# Tight MIP Formulations for Storage Operation

This module formalizes the basic and tighter mixed-integer linear programming (MIP) formulations
for optimal energy storage operation, their linear programming (LP) relaxations, the single-period
Balas disjunctive convex hull derivation via Fourier–Motzkin elimination, the multi-period
extensions, and the concrete one- and two-period numerical examples.

## Main declarations

- **Parameters & validity**: `Papers.arxiv_2411_17484.StorageOperationParams`,
  `Papers.arxiv_2411_17484.StorageOperationParams.IsValid`.
- **Single-period models**: `Papers.arxiv_2411_17484.mkOpVec`, `Papers.arxiv_2411_17484.mkOpPoint`,
  `Papers.arxiv_2411_17484.boMIPSet`, `Papers.arxiv_2411_17484.boLPSet`,
  `Papers.arxiv_2411_17484.toMIPSet`, `Papers.arxiv_2411_17484.toLPSet`,
  `Papers.arxiv_2411_17484.boLP_delta_bounds_of_pos`.
- **Disjunctive decomposition & convex hull**: `Papers.arxiv_2411_17484.boDischargingSlice`,
  `Papers.arxiv_2411_17484.boChargingSlice`, `Papers.arxiv_2411_17484.boBalasLiftedSet`,
  `Papers.arxiv_2411_17484.boMIPSet_eq_binaryDisjunction`,
  `Papers.arxiv_2411_17484.boBalasLiftedSet_eq_toLPSet`,
  `Papers.arxiv_2411_17484.convexHull_boMIPSet_eq_toLPSet`,
  `Papers.arxiv_2411_17484.isTightFormulation_boMIPSet_toLPSet`,
  `Papers.arxiv_2411_17484.toMIPSet_eq_boMIPSet`,
  `Papers.arxiv_2411_17484.toLPSet_subset_boLPSet`,
  `Papers.arxiv_2411_17484.isTighterFormulation_toLPSet_boLPSet`,
  `Papers.arxiv_2411_17484.exists_delta_bounds_iff`.
- **Multi-period models**: `Papers.arxiv_2411_17484.OpTrajectory`,
  `Papers.arxiv_2411_17484.boMultiMIPSet`, `Papers.arxiv_2411_17484.boMultiLPSet`,
  `Papers.arxiv_2411_17484.toMultiMIPSet`, `Papers.arxiv_2411_17484.toMultiLPSet`,
  `Papers.arxiv_2411_17484.toMultiMIPSet_eq_boMultiMIPSet`,
  `Papers.arxiv_2411_17484.toMultiLPSet_subset_boMultiLPSet`,
  `Papers.arxiv_2411_17484.isTighterFormulation_toMultiLPSet_boMultiLPSet`.
- **Numerical examples & multi-period gap**: `Papers.arxiv_2411_17484.example1Params`,
  `Papers.arxiv_2411_17484.example1Params_isValid`,
  `Papers.arxiv_2411_17484.example1_mem_boLPSet_and_notMem_toLPSet`,
  `Papers.arxiv_2411_17484.example2_twoPeriod_cutoffs`,
  `Papers.arxiv_2411_17484.convexHull_boMultiMIPSet_ssubset_toMultiLPSet_two`.

## Source correspondence

Corresponds to `arXiv:2411.17484v3`:

- Section II-A, Eq. (1) (`BO-MIP`): `StorageOperationParams`, `boMIPSet`, `boLPSet`,
  `boLP_delta_bounds_of_pos`, `boMultiMIPSet`, `boMultiLPSet`.
- Example 1: `example1Params`, `example1Params_isValid`,
  `example1_mem_boLPSet_and_notMem_toLPSet`.
- Section III-A (standing parameter assumptions): `StorageOperationParams.IsValid`.
- Section III-B, Eq. (4) (`TO-MIP`), Theorem 1: `toMIPSet`, `toLPSet`,
  `convexHull_boMIPSet_eq_toLPSet`, `isTightFormulation_boMIPSet_toLPSet`, `toMIPSet_eq_boMIPSet`,
  `toLPSet_subset_boLPSet`, `isTighterFormulation_toLPSet_boLPSet`, `exists_delta_bounds_iff`,
  `toMultiMIPSet`, `toMultiLPSet`, `toMultiMIPSet_eq_boMultiMIPSet`,
  `toMultiLPSet_subset_boMultiLPSet`, `isTighterFormulation_toMultiLPSet_boMultiLPSet`.
- Example 2: `example1_mem_boLPSet_and_notMem_toLPSet`, `example2_twoPeriod_cutoffs`.
- Section V: `convexHull_boMultiMIPSet_ssubset_toMultiLPSet_two`.
- Appendix A, Eq. (7)–(10): `boDischargingSlice`, `boChargingSlice`,
  `boMIPSet_eq_binaryDisjunction`, `boBalasLiftedSet`, `boBalasLiftedSet_eq_toLPSet`.

## Formalization notes

In Section III-B, the narrative remark following Theorem 1 prints
$p^{\mathrm{C}}_t / \overline{P^{\mathrm{C}}} + p^{\mathrm{C}}_t / \overline{P^{\mathrm{C}}} \le 1$
where the second term is intended to be $p^{\mathrm{D}}_t / \overline{P^{\mathrm{D}}}$;
`exists_delta_bounds_iff` formalizes the mathematically intended projection
$p^{\mathrm{C}}_t / \overline{P^{\mathrm{C}}} + p^{\mathrm{D}}_t / \overline{P^{\mathrm{D}}} \le 1$.
-/

@[expose] public section

namespace Optimization
end Optimization

open Optimization

namespace Papers.arxiv_2411_17484

/-! ### Storage operation parameters -/

/-- Parameters of a single storage unit for the basic and tighter operation models. -/
@[ext]
structure StorageOperationParams where
  /-- Minimum storage capacity $\underline{E}$. -/
  elow : ℝ
  /-- Maximum storage capacity $\overline{E}$. -/
  eup : ℝ
  /-- Maximum charging capacity $\overline{P^{\mathrm{C}}}$. -/
  pcMax : ℝ
  /-- Maximum discharging capacity $\overline{P^{\mathrm{D}}}$. -/
  pdMax : ℝ
  /-- Charging efficiency $\eta^{\mathrm{C}}$. -/
  ηc : ℝ
  /-- Discharging efficiency $\eta^{\mathrm{D}}$. -/
  ηd : ℝ
  /-- Duration $\Delta$ of one time period. -/
  Δ : ℝ

/-- Standing parameter validity requirements under which the single-period tighter operation LP
relaxation equals the convex hull of the basic operation MIP set. -/
def StorageOperationParams.IsValid (P : StorageOperationParams) : Prop :=
  0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
    0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
    P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
    P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ

/-- Definitional equality for `StorageOperationParams.IsValid`. -/
lemma StorageOperationParams.isValid_def (P : StorageOperationParams) :
    P.IsValid =
      (0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
        0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ) :=
  rfl

/-- Characterization of `StorageOperationParams.IsValid`. -/
@[simp, grind =]
lemma StorageOperationParams.isValid_iff (P : StorageOperationParams) :
    P.IsValid ↔
      0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
        0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ :=
  Iff.rfl

private lemma StorageOperationParams.IsValid.mul_pcMax_le {P : StorageOperationParams}
    (hP : P.IsValid) : P.ηc * P.pcMax * P.Δ ≤ P.eup - P.elow := by
  rcases hP with ⟨_, _, _, _, hηc, _, _, _, hΔ, hpc, _⟩
  have hpos : 0 < P.ηc * P.Δ := mul_pos hηc hΔ
  have h1 := (le_div_iff₀ hpos).mp hpc
  linarith

private lemma StorageOperationParams.IsValid.div_pdMax_le {P : StorageOperationParams}
    (hP : P.IsValid) : (1 / P.ηd) * P.pdMax * P.Δ ≤ P.eup - P.elow := by
  rcases hP with ⟨_, _, _, _, _, _, hηd, _, hΔ, _, hpd⟩
  have h1 := (le_div_iff₀ hΔ).mp hpd
  have h2 : P.pdMax * P.Δ / P.ηd ≤ P.eup - P.elow := by
    rw [div_le_iff₀ hηd]
    linarith
  have h3 : (1 / P.ηd) * P.pdMax * P.Δ = P.pdMax * P.Δ / P.ηd := by ring
  linarith

/-! ### Single-period storage operation models -/

/-- Continuous variable vector `(e_{t-1}, e_t, p^C_t, p^D_t)` in `Fin 4 → ℝ` for one period. -/
def mkOpVec (e₀ e₁ pc pd : ℝ) : Fin 4 → ℝ :=
  ![e₀, e₁, pc, pd]

/-- Definitional equality for `mkOpVec`. -/
lemma mkOpVec_def (e₀ e₁ pc pd : ℝ) :
    mkOpVec e₀ e₁ pc pd = ![e₀, e₁, pc, pd] :=
  rfl

@[simp, grind =]
lemma mkOpVec_zero (e₀ e₁ pc pd : ℝ) : mkOpVec e₀ e₁ pc pd 0 = e₀ := rfl

@[simp, grind =]
lemma mkOpVec_one (e₀ e₁ pc pd : ℝ) : mkOpVec e₀ e₁ pc pd 1 = e₁ := rfl

@[simp, grind =]
lemma mkOpVec_two (e₀ e₁ pc pd : ℝ) : mkOpVec e₀ e₁ pc pd 2 = pc := rfl

@[simp, grind =]
lemma mkOpVec_three (e₀ e₁ pc pd : ℝ) : mkOpVec e₀ e₁ pc pd 3 = pd := rfl

/-- Single-period operation point `((e_{t-1}, e_t, p^C_t, p^D_t), δ_t)` in `(Fin 4 → ℝ) × ℝ`. -/
def mkOpPoint (e₀ e₁ pc pd δ : ℝ) : (Fin 4 → ℝ) × ℝ :=
  (mkOpVec e₀ e₁ pc pd, δ)

/-- Definitional equality for `mkOpPoint`. -/
lemma mkOpPoint_def (e₀ e₁ pc pd δ : ℝ) :
    mkOpPoint e₀ e₁ pc pd δ = (mkOpVec e₀ e₁ pc pd, δ) :=
  rfl

@[simp, grind =]
lemma mkOpPoint_fst (e₀ e₁ pc pd δ : ℝ) :
    (mkOpPoint e₀ e₁ pc pd δ).1 = mkOpVec e₀ e₁ pc pd :=
  rfl

@[simp, grind =]
lemma mkOpPoint_snd (e₀ e₁ pc pd δ : ℝ) : (mkOpPoint e₀ e₁ pc pd δ).2 = δ := rfl

/-- Feasible set of the single-period Basic Operation MIP (BO-MIP) model. -/
def boMIPSet (P : StorageOperationParams) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
    P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
    p.1 2 ≤ P.pcMax * p.2 ∧
    p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
    IsBinary p.2}

/-- Definitional equality for `boMIPSet`. -/
lemma boMIPSet_def (P : StorageOperationParams) :
    boMIPSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
        P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
        p.1 2 ≤ P.pcMax * p.2 ∧
        p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
        IsBinary p.2} :=
  rfl

/-- Membership characterization for `boMIPSet`. -/
@[simp, grind =]
lemma mem_boMIPSet_iff {P : StorageOperationParams} {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ boMIPSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
      P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
      p.1 2 ≤ P.pcMax * p.2 ∧
      p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the single-period Basic Operation LP relaxation (BO-LP). -/
def boLPSet (P : StorageOperationParams) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
    P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
    p.1 2 ≤ P.pcMax * p.2 ∧
    p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
    0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional equality for `boLPSet`. -/
lemma boLPSet_def (P : StorageOperationParams) :
    boLPSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
        P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
        p.1 2 ≤ P.pcMax * p.2 ∧
        p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
        0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

/-- Membership characterization for `boLPSet`. -/
@[simp, grind =]
lemma mem_boLPSet_iff {P : StorageOperationParams} {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ boLPSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
      P.elow ≤ p.1 1 ∧ p.1 1 ≤ P.eup ∧
      p.1 2 ≤ P.pcMax * p.2 ∧
      p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-- When the maximum charge and discharge capacities are strictly positive, the nonnegativity and
capacity constraints automatically force `0 ≤ δ ≤ 1` in the LP relaxation. -/
theorem boLP_delta_bounds_of_pos {P : StorageOperationParams}
    (hpcMax : 0 < P.pcMax) (hpdMax : 0 < P.pdMax) {pc pd δ : ℝ}
    (hpc0 : 0 ≤ pc) (hpc : pc ≤ P.pcMax * δ) (hpd0 : 0 ≤ pd) (hpd : pd ≤ P.pdMax * (1 - δ)) :
    0 ≤ δ ∧ δ ≤ 1 := by
  have h1 : 0 ≤ P.pcMax * δ := hpc0.trans hpc
  have h2 : 0 ≤ P.pdMax * (1 - δ) := hpd0.trans hpd
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right h1 hpcMax
  have h1mδ : 0 ≤ 1 - δ := nonneg_of_mul_nonneg_right h2 hpdMax
  exact ⟨hδ0, by linarith⟩

/-- Feasible set of the single-period Tighter Operation MIP (TO-MIP) model. -/
def toMIPSet (P : StorageOperationParams) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
    p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
    p.1 2 ≤ P.pcMax * p.2 ∧
    p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
    IsBinary p.2}

/-- Definitional equality for `toMIPSet`. -/
lemma toMIPSet_def (P : StorageOperationParams) :
    toMIPSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
        p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
        p.1 2 ≤ P.pcMax * p.2 ∧
        p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
        IsBinary p.2} :=
  rfl

/-- Membership characterization for `toMIPSet`. -/
@[simp, grind =]
lemma mem_toMIPSet_iff {P : StorageOperationParams} {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ toMIPSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
      p.1 2 ≤ P.pcMax * p.2 ∧
      p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the single-period Tighter Operation LP relaxation (TO-LP). -/
def toLPSet (P : StorageOperationParams) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
    p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
    p.1 2 ≤ P.pcMax * p.2 ∧
    p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
    0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional equality for `toLPSet`. -/
lemma toLPSet_def (P : StorageOperationParams) :
    toLPSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
        p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
        p.1 2 ≤ P.pcMax * p.2 ∧
        p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
        0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

/-- Membership characterization for `toLPSet`. -/
@[simp, grind =]
lemma mem_toLPSet_iff {P : StorageOperationParams} {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ toLPSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ ∧
      p.1 2 ≤ P.pcMax * p.2 ∧
      p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-! ### Disjunctive slices, Balas lifting, and single-period convex hull -/

/-- Discharging disjunct (`δ = 0`, `p^C = 0`) of the single-period basic operation MIP set. -/
def boDischargingSlice (P : StorageOperationParams) : Set (Fin 4 → ℝ) :=
  {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
    x 2 = 0 ∧
    P.elow + (1 / P.ηd) * x 3 * P.Δ ≤ x 0 ∧
    x 0 ≤ P.eup ∧
    0 ≤ x 3 ∧ x 3 ≤ P.pdMax}

/-- Definitional equality for `boDischargingSlice`. -/
lemma boDischargingSlice_def (P : StorageOperationParams) :
    boDischargingSlice P =
      {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
        x 2 = 0 ∧
        P.elow + (1 / P.ηd) * x 3 * P.Δ ≤ x 0 ∧
        x 0 ≤ P.eup ∧
        0 ≤ x 3 ∧ x 3 ≤ P.pdMax} :=
  rfl

/-- Membership characterization for `boDischargingSlice`. -/
@[simp, grind =]
lemma mem_boDischargingSlice_iff {P : StorageOperationParams} {x : Fin 4 → ℝ} :
    x ∈ boDischargingSlice P ↔
      x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
      x 2 = 0 ∧
      P.elow + (1 / P.ηd) * x 3 * P.Δ ≤ x 0 ∧
      x 0 ≤ P.eup ∧
      0 ≤ x 3 ∧ x 3 ≤ P.pdMax :=
  Iff.rfl

/-- Charging disjunct (`δ = 1`, `p^D = 0`) of the single-period basic operation MIP set. -/
def boChargingSlice (P : StorageOperationParams) : Set (Fin 4 → ℝ) :=
  {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
    x 3 = 0 ∧
    P.elow ≤ x 0 ∧
    x 0 + P.ηc * x 2 * P.Δ ≤ P.eup ∧
    0 ≤ x 2 ∧ x 2 ≤ P.pcMax}

/-- Definitional equality for `boChargingSlice`. -/
lemma boChargingSlice_def (P : StorageOperationParams) :
    boChargingSlice P =
      {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
        x 3 = 0 ∧
        P.elow ≤ x 0 ∧
        x 0 + P.ηc * x 2 * P.Δ ≤ P.eup ∧
        0 ≤ x 2 ∧ x 2 ≤ P.pcMax} :=
  rfl

/-- Membership characterization for `boChargingSlice`. -/
@[simp, grind =]
lemma mem_boChargingSlice_iff {P : StorageOperationParams} {x : Fin 4 → ℝ} :
    x ∈ boChargingSlice P ↔
      x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
      x 3 = 0 ∧
      P.elow ≤ x 0 ∧
      x 0 + P.ηc * x 2 * P.Δ ≤ P.eup ∧
      0 ≤ x 2 ∧ x 2 ≤ P.pcMax :=
  Iff.rfl

/-- The single-period basic operation MIP set decomposes as the binary disjunction of its
discharging and charging slices. -/
theorem boMIPSet_eq_binaryDisjunction {P : StorageOperationParams}
    (helow : 0 ≤ P.elow) (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    boMIPSet P = binaryDisjunction (boDischargingSlice P) (boChargingSlice P) := by
  ext p
  rw [mem_boMIPSet_iff, mem_binaryDisjunction_iff, mem_boDischargingSlice_iff,
    mem_boChargingSlice_iff]
  constructor
  · rintro ⟨heq, he0l, he0u, he1l, he1u, hpc, hpd, _, _, hpc0, hpd0, hbin⟩
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · left
      have hpc_zero : p.1 2 = 0 := by linarith [show p.1 2 ≤ 0 by simpa [h0] using hpc]
      refine ⟨⟨?_, hpc_zero, ?_, he0u, hpd0, by simpa [h0] using hpd⟩, h0⟩
      · rw [heq, hpc_zero]; ring
      · linarith [show p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ by rw [heq, hpc_zero]; ring]
    · right
      have hpd_zero : p.1 3 = 0 := by linarith [show p.1 3 ≤ 0 by simpa [h1] using hpd]
      refine ⟨⟨?_, hpd_zero, he0l, ?_, hpc0, by simpa [h1] using hpc⟩, h1⟩
      · rw [heq, hpd_zero]; ring
      · linarith [show p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ by rw [heq, hpd_zero]; ring]
  · rintro (⟨⟨heq, hpc_zero, hlo, hhi, hpd0, hpd⟩, h0⟩ |
      ⟨⟨heq, hpd_zero, hlo, hhi, hpc0, hpc⟩, h1⟩)
    · have hterm : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
      refine ⟨?_, by linarith, hhi, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
        by linarith, hpd0, (isBinary_iff p.2).mpr (Or.inl h0)⟩
      · rw [heq, hpc_zero]; ring
      · simp [h0, hpc_zero]
      · simpa [h0] using hpd
    · have hterm : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
      refine ⟨?_, hlo, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
        hpc0, by linarith, (isBinary_iff p.2).mpr (Or.inr h1)⟩
      · rw [heq, hpd_zero]; ring
      · simpa [h1] using hpc
      · simp [h1, hpd_zero]

/-- Extended Balas lifted projection set with auxiliary charging-mode initial state of charge
`e¹`, obtained before eliminating `e¹` via Fourier–Motzkin elimination. -/
def boBalasLiftedSet (P : StorageOperationParams) : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    0 ≤ p.1 2 ∧ p.1 2 ≤ P.pcMax * p.2 ∧
    0 ≤ p.1 3 ∧ p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ∃ e₁ : ℝ, P.elow * p.2 ≤ e₁ ∧
      p.1 0 - P.eup * (1 - p.2) ≤ e₁ ∧
      e₁ ≤ P.eup * p.2 - P.ηc * p.1 2 * P.Δ ∧
      e₁ ≤ p.1 0 - P.elow * (1 - p.2) - (1 / P.ηd) * p.1 3 * P.Δ}

/-- Definitional equality for `boBalasLiftedSet`. -/
lemma boBalasLiftedSet_def (P : StorageOperationParams) :
    boBalasLiftedSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        0 ≤ p.1 2 ∧ p.1 2 ≤ P.pcMax * p.2 ∧
        0 ≤ p.1 3 ∧ p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ∃ e₁ : ℝ, P.elow * p.2 ≤ e₁ ∧
          p.1 0 - P.eup * (1 - p.2) ≤ e₁ ∧
          e₁ ≤ P.eup * p.2 - P.ηc * p.1 2 * P.Δ ∧
          e₁ ≤ p.1 0 - P.elow * (1 - p.2) - (1 / P.ηd) * p.1 3 * P.Δ} :=
  rfl

/-- Membership characterization for `boBalasLiftedSet`. -/
@[simp, grind =]
lemma mem_boBalasLiftedSet_iff {P : StorageOperationParams} {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ boBalasLiftedSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      0 ≤ p.1 2 ∧ p.1 2 ≤ P.pcMax * p.2 ∧
      0 ≤ p.1 3 ∧ p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧
      ∃ e₁ : ℝ, P.elow * p.2 ≤ e₁ ∧
        p.1 0 - P.eup * (1 - p.2) ≤ e₁ ∧
        e₁ ≤ P.eup * p.2 - P.ηc * p.1 2 * P.Δ ∧
        e₁ ≤ p.1 0 - P.elow * (1 - p.2) - (1 / P.ηd) * p.1 3 * P.Δ :=
  Iff.rfl

/-- Under valid storage operation parameters, eliminating the auxiliary variable `e¹` from the
Balas lifted system via Fourier–Motzkin elimination yields `toLPSet P` exactly. -/
theorem boBalasLiftedSet_eq_toLPSet {P : StorageOperationParams} (hP : P.IsValid) :
    boBalasLiftedSet P = toLPSet P := by
  have hpc_cap := hP.mul_pcMax_le
  have hpd_cap := hP.div_pdMax_le
  rcases hP with ⟨helow, _, _, _, hηc, _, hηd, _, hΔ, _, _⟩
  ext p
  rw [mem_boBalasLiftedSet_iff, mem_toLPSet_iff, exists_between_pair_iff]
  constructor
  · rintro ⟨heq, hpc0, hpc, hpd0, hpd, hδ0, hδ1, _, h12, h21, _⟩
    have hlo : P.elow + (1 / P.ηd) * p.1 3 * P.Δ ≤ p.1 0 := by linarith
    have hhi : p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ := by linarith
    have ht1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
    have ht2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
    exact ⟨heq, hlo, hhi, hpc, hpd, by linarith, by linarith, hpc0, hpd0, hδ0, hδ1⟩
  · rintro ⟨heq, hlo, hhi, hpc, hpd, _, _, hpc0, hpd0, hδ0, hδ1⟩
    have h11 : P.ηc * p.1 2 * P.Δ ≤ (P.eup - P.elow) * p.2 := by
      have hm : P.ηc * p.1 2 * P.Δ ≤ (P.ηc * P.pcMax * P.Δ) * p.2 := by
        have hpos : 0 ≤ P.ηc * P.Δ := by positivity
        nlinarith
      nlinarith
    have h22 : (1 / P.ηd) * p.1 3 * P.Δ ≤ (P.eup - P.elow) * (1 - p.2) := by
      have hm : (1 / P.ηd) * p.1 3 * P.Δ ≤ ((1 / P.ηd) * P.pdMax * P.Δ) * (1 - p.2) := by
        have hpos : 0 ≤ (1 / P.ηd) * P.Δ := by positivity
        nlinarith
      nlinarith
    exact ⟨heq, hpc0, hpc, hpd0, hpd, hδ0, hδ1, by linarith, by linarith, by linarith, by linarith⟩

private lemma convex_comb_le {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ u) (hy : y ≤ v) : a * x + b * y ≤ a * u + b * v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_boDischargingSlice (P : StorageOperationParams) :
    Convex ℝ (boDischargingSlice P) := by
  rintro x ⟨hx1, hx2, hxlo, hxhi, hxd0, hxd⟩ y ⟨hy1, hy2, hylo, hyhi, hyd0, hyd⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) - (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 2 + b * y 2 = 0
    rw [hx2, hy2]; ring
  · change P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ ≤ a * x 0 + b * y 0
    have h := convex_comb_le ha hb hxlo hylo
    have hid : P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ =
        a * (P.elow + (1 / P.ηd) * x 3 * P.Δ) + b * (P.elow + (1 / P.ηd) * y 3 * P.Δ) := by
      calc
        P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ
          = (a + b) * P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.elow + (1 / P.ηd) * x 3 * P.Δ) + b * (P.elow + (1 / P.ηd) * y 3 * P.Δ) := by
          ring
    linarith
  · change a * x 0 + b * y 0 ≤ P.eup
    have h := convex_comb_le ha hb hxhi hyhi
    have hid : a * P.eup + b * P.eup = P.eup := by rw [← add_mul, hab, one_mul]
    linarith
  · change 0 ≤ a * x 3 + b * y 3
    positivity
  · change a * x 3 + b * y 3 ≤ P.pdMax
    have h := convex_comb_le ha hb hxd hyd
    have hid : a * P.pdMax + b * P.pdMax = P.pdMax := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_boChargingSlice (P : StorageOperationParams) :
    Convex ℝ (boChargingSlice P) := by
  rintro x ⟨hx1, hx3, hxlo, hxhi, hxc0, hxc⟩ y ⟨hy1, hy3, hylo, hyhi, hyc0, hyc⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 3 + b * y 3 = 0
    rw [hx3, hy3]; ring
  · change P.elow ≤ a * x 0 + b * y 0
    have h := convex_comb_le ha hb hxlo hylo
    have hid : a * P.elow + b * P.elow = P.elow := by rw [← add_mul, hab, one_mul]
    linarith
  · change (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ ≤ P.eup
    have h := convex_comb_le ha hb hxhi hyhi
    have hid1 : (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ =
        a * (x 0 + P.ηc * x 2 * P.Δ) + b * (y 0 + P.ηc * y 2 * P.Δ) := by ring
    have hid2 : a * P.eup + b * P.eup = P.eup := by rw [← add_mul, hab, one_mul]
    linarith
  · change 0 ≤ a * x 2 + b * y 2
    positivity
  · change a * x 2 + b * y 2 ≤ P.pcMax
    have h := convex_comb_le ha hb hxc hyc
    have hid : a * P.pcMax + b * P.pcMax = P.pcMax := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_toLPSet (P : StorageOperationParams) : Convex ℝ (toLPSet P) := by
  rintro p ⟨hp1, hplo, hphi, hpc, hpd, hpe0, hpe1, hpc0, hpd0, hpδ0, hpδ1⟩
    q ⟨hq1, hqlo, hqhi, hqc, hqd, hqe0, hqe1, hqc0, hqd0, hqδ0, hqδ1⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * p.1 1 + b * q.1 1 =
      (a * p.1 0 + b * q.1 0) + P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ -
        (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ
    rw [hp1, hq1]; ring
  · change P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ ≤ a * p.1 0 + b * q.1 0
    have h := convex_comb_le ha hb hplo hqlo
    have hid : P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ =
        a * (P.elow + (1 / P.ηd) * p.1 3 * P.Δ) + b * (P.elow + (1 / P.ηd) * q.1 3 * P.Δ) := by
      calc
        P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ
          = (a + b) * P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.elow + (1 / P.ηd) * p.1 3 * P.Δ) + b * (P.elow + (1 / P.ηd) * q.1 3 * P.Δ) :=
          by ring
    linarith
  · change a * p.1 0 + b * q.1 0 ≤ P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ
    have h := convex_comb_le ha hb hphi hqhi
    have hid : P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ =
        a * (P.eup - P.ηc * p.1 2 * P.Δ) + b * (P.eup - P.ηc * q.1 2 * P.Δ) := by
      calc
        P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ
          = (a + b) * P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.eup - P.ηc * p.1 2 * P.Δ) + b * (P.eup - P.ηc * q.1 2 * P.Δ) := by ring
    linarith
  · change a * p.1 2 + b * q.1 2 ≤ P.pcMax * (a * p.2 + b * q.2)
    have h := convex_comb_le ha hb hpc hqc
    have hid : P.pcMax * (a * p.2 + b * q.2) = a * (P.pcMax * p.2) + b * (P.pcMax * q.2) := by ring
    linarith
  · change a * p.1 3 + b * q.1 3 ≤ P.pdMax * (1 - (a * p.2 + b * q.2))
    have h := convex_comb_le ha hb hpd hqd
    have hid : P.pdMax * (1 - (a * p.2 + b * q.2)) =
        a * (P.pdMax * (1 - p.2)) + b * (P.pdMax * (1 - q.2)) := by
      calc
        P.pdMax * (1 - (a * p.2 + b * q.2))
          = P.pdMax * ((a + b) - (a * p.2 + b * q.2)) := by rw [hab]
        _ = a * (P.pdMax * (1 - p.2)) + b * (P.pdMax * (1 - q.2)) := by ring
    linarith
  · change 0 ≤ a * p.1 0 + b * q.1 0; positivity
  · change 0 ≤ a * p.1 1 + b * q.1 1; positivity
  · change 0 ≤ a * p.1 2 + b * q.1 2; positivity
  · change 0 ≤ a * p.1 3 + b * q.1 3; positivity
  · change 0 ≤ a * p.2 + b * q.2; positivity
  · change a * p.2 + b * q.2 ≤ 1; nlinarith

/-- For valid storage operation parameters, the single-period Tighter Operation LP relaxation
equals the convex hull of the single-period Basic Operation MIP feasible set. -/
theorem convexHull_boMIPSet_eq_toLPSet {P : StorageOperationParams} (hP : P.IsValid) :
    convexHull ℝ (boMIPSet P) = toLPSet P := by
  have hP' := hP
  rcases hP with ⟨helow, heul, hpcMax, hpdMax, hηc, _, hηd, _, hΔ, _, _⟩
  rw [boMIPSet_eq_binaryDisjunction helow hηc hηd hΔ]
  have hne₀ : (boDischargingSlice P).Nonempty := by
    refine ⟨mkOpVec P.elow P.elow 0 0, ?_⟩
    simp [heul.le, hpdMax]
  have hne₁ : (boChargingSlice P).Nonempty := by
    refine ⟨mkOpVec P.elow P.elow 0 0, ?_⟩
    simp [heul.le, hpcMax]
  refine convexHull_binaryDisjunction_eq_of_scaled_decomp
    (convex_boDischargingSlice P) (convex_boChargingSlice P) hne₀ hne₁
    (convex_toLPSet P) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, t⟩ ⟨hx, ht0⟩
    rw [Set.mem_singleton_iff] at ht0
    subst ht0
    dsimp only at hx
    rcases mem_boDischargingSlice_iff.mp hx with ⟨hx1, hx2, hxlo, hxhi, hxd0, hxd⟩
    have hterm : 0 ≤ (1 / P.ηd) * x 3 * P.Δ := by positivity
    refine mem_toLPSet_iff.mpr ⟨?_, hxlo, ?_, ?_, ?_, by linarith, by linarith, by linarith,
      hxd0, le_rfl, zero_le_one⟩
    · dsimp only; rw [hx1, hx2]; ring
    · dsimp only; simp [hx2, hxhi]
    · dsimp only; simp [hx2]
    · dsimp only; simpa using hxd
  · rintro ⟨x, t⟩ ⟨hx, ht1⟩
    rw [Set.mem_singleton_iff] at ht1
    subst ht1
    dsimp only at hx
    rcases mem_boChargingSlice_iff.mp hx with ⟨hx1, hx3, hxlo, hxhi, hxc0, hxc⟩
    have hterm : 0 ≤ P.ηc * x 2 * P.Δ := by positivity
    refine mem_toLPSet_iff.mpr ⟨?_, ?_, by linarith, ?_, ?_, by linarith, by linarith, hxc0,
      by linarith, zero_le_one, le_rfl⟩
    · dsimp only; rw [hx1, hx3]; ring
    · dsimp only; simp [hx3, hxlo]
    · dsimp only; simpa using hxc
    · dsimp only; simp [hx3]
  · intro p hp
    rcases mem_toLPSet_iff.mp hp with ⟨_, _, _, _, _, _, _, _, _, hδ0, hδ1⟩
    exact ⟨hδ0, hδ1⟩
  · intro p hp h0
    rcases mem_toLPSet_iff.mp hp with ⟨heq, hlo, hhi, hpc, hpd, _, _, hpc0, hpd0, _, _⟩
    have hpc_zero : p.1 2 = 0 := by linarith [show p.1 2 ≤ 0 by simpa [h0] using hpc]
    refine mem_boDischargingSlice_iff.mpr ⟨?_, hpc_zero, hlo, ?_, hpd0, by simpa [h0] using hpd⟩
    · rw [heq, hpc_zero]; ring
    · simpa [hpc_zero] using hhi
  · intro p hp h1
    rcases mem_toLPSet_iff.mp hp with ⟨heq, hlo, hhi, hpc, hpd, _, _, hpc0, hpd0, _, _⟩
    have hpd_zero : p.1 3 = 0 := by linarith [show p.1 3 ≤ 0 by simpa [h1] using hpd]
    refine mem_boChargingSlice_iff.mpr ⟨?_, hpd_zero, ?_, by linarith, hpc0,
      by simpa [h1] using hpc⟩
    · rw [heq, hpd_zero]; ring
    · simpa [hpd_zero] using hlo
  · intro p hp hδ0 hδ1
    have hpL : p ∈ boBalasLiftedSet P := by rwa [boBalasLiftedSet_eq_toLPSet hP']
    rcases mem_boBalasLiftedSet_iff.mp hpL with
      ⟨heq, hpc0, hpc, hpd0, hpd, _, _, e₁, he1a, he1b, he1c, he1d⟩
    let y₀ : Fin 4 → ℝ :=
      mkOpVec (p.1 0 - e₁) ((p.1 0 - e₁) - (1 / P.ηd) * p.1 3 * P.Δ) 0 (p.1 3)
    let y₁ : Fin 4 → ℝ :=
      mkOpVec e₁ (e₁ + P.ηc * p.1 2 * P.Δ) (p.1 2) 0
    have h1mδ : 0 < 1 - p.2 := sub_pos.mpr hδ1
    refine ⟨y₀, y₁, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [y₀, y₁]
      · simp [y₀, y₁, heq]; ring
      · simp [y₀, y₁]
      · simp [y₀, y₁]
    · refine mem_boDischargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkOpVec_one, mkOpVec_zero, mkOpVec_three]
        ring
      · simp [y₀]
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkOpVec_zero, mkOpVec_three]
        have hmul : (1 - p.2)⁻¹ * (P.elow * (1 - p.2) + (1 / P.ηd) * p.1 3 * P.Δ) ≤
            (1 - p.2)⁻¹ * (p.1 0 - e₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1mδ.le)
        have hcalc : (1 - p.2)⁻¹ * (P.elow * (1 - p.2) + (1 / P.ηd) * p.1 3 * P.Δ) =
            P.elow + (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 3) * P.Δ := by
          field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkOpVec_zero]
        have hmul : (1 - p.2)⁻¹ * (p.1 0 - e₁) ≤ (1 - p.2)⁻¹ * (P.eup * (1 - p.2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1mδ.le)
        have hcalc : (1 - p.2)⁻¹ * (P.eup * (1 - p.2)) = P.eup := by
          field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkOpVec_three]
        exact mul_nonneg (inv_nonneg.mpr h1mδ.le) hpd0
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkOpVec_three]
        have hmul : (1 - p.2)⁻¹ * p.1 3 ≤ (1 - p.2)⁻¹ * (P.pdMax * (1 - p.2)) :=
          mul_le_mul_of_nonneg_left hpd (inv_nonneg.mpr h1mδ.le)
        have hcalc : (1 - p.2)⁻¹ * (P.pdMax * (1 - p.2)) = P.pdMax := by
          field_simp [h1mδ.ne']
        linarith
    · refine mem_boChargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkOpVec_one, mkOpVec_zero, mkOpVec_two]
        ring
      · simp [y₁]
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkOpVec_zero]
        have hmul : p.2⁻¹ * (P.elow * p.2) ≤ p.2⁻¹ * e₁ :=
          mul_le_mul_of_nonneg_left he1a (inv_nonneg.mpr hδ0.le)
        have hcalc : p.2⁻¹ * (P.elow * p.2) = P.elow := by
          field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkOpVec_zero, mkOpVec_two]
        have hmul : p.2⁻¹ * (e₁ + P.ηc * p.1 2 * P.Δ) ≤ p.2⁻¹ * (P.eup * p.2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδ0.le)
        have hcalc1 : p.2⁻¹ * (e₁ + P.ηc * p.1 2 * P.Δ) =
            p.2⁻¹ * e₁ + P.ηc * (p.2⁻¹ * p.1 2) * P.Δ := by ring
        have hcalc2 : p.2⁻¹ * (P.eup * p.2) = P.eup := by
          field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkOpVec_two]
        exact mul_nonneg (inv_nonneg.mpr hδ0.le) hpc0
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkOpVec_two]
        have hmul : p.2⁻¹ * p.1 2 ≤ p.2⁻¹ * (P.pcMax * p.2) :=
          mul_le_mul_of_nonneg_left hpc (inv_nonneg.mpr hδ0.le)
        have hcalc : p.2⁻¹ * (P.pcMax * p.2) = P.pcMax := by
          field_simp [hδ0.ne']
        linarith

/-- For valid storage operation parameters, `toLPSet P` is a tight formulation of `boMIPSet P`. -/
theorem isTightFormulation_boMIPSet_toLPSet {P : StorageOperationParams} (hP : P.IsValid) :
    IsTightFormulation (boMIPSet P) (toLPSet P) :=
  isTightFormulation_iff.mpr (convexHull_boMIPSet_eq_toLPSet hP)

/-- The single-period TO-MIP and BO-MIP models have the exact same mixed-integer feasible set. -/
theorem toMIPSet_eq_boMIPSet {P : StorageOperationParams}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    toMIPSet P = boMIPSet P := by
  ext p
  rw [mem_toMIPSet_iff, mem_boMIPSet_iff]
  constructor
  · rintro ⟨heq, hlo, hhi, hpc, hpd, he0, he1, hpc0, hpd0, hbin⟩
    have ht1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
    have ht2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
    exact ⟨heq, by linarith, by linarith, by linarith, by linarith, hpc, hpd, he0, he1, hpc0, hpd0,
      hbin⟩
  · rintro ⟨heq, he0l, he0u, he1l, he1u, hpc, hpd, he0, he1, hpc0, hpd0, hbin⟩
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · have hpc_zero : p.1 2 = 0 := by linarith [show p.1 2 ≤ 0 by simpa [h0] using hpc]
      refine ⟨heq, ?_, ?_, hpc, hpd, he0, he1, hpc0, hpd0, hbin⟩
      · have heq' : p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ := by rw [heq, hpc_zero]; ring
        linarith
      · simp [hpc_zero, he0u]
    · have hpd_zero : p.1 3 = 0 := by linarith [show p.1 3 ≤ 0 by simpa [h1] using hpd]
      refine ⟨heq, ?_, ?_, hpc, hpd, he0, he1, hpc0, hpd0, hbin⟩
      · simp [hpd_zero, he0l]
      · have heq' : p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ := by rw [heq, hpd_zero]; ring
        linarith

/-- The single-period TO-LP relaxation is contained in the BO-LP relaxation. -/
theorem toLPSet_subset_boLPSet {P : StorageOperationParams}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    toLPSet P ⊆ boLPSet P := by
  intro p hp
  rcases mem_toLPSet_iff.mp hp with ⟨heq, hlo, hhi, hpc, hpd, he0, he1, hpc0, hpd0, hδ0, hδ1⟩
  have ht1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
  have ht2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
  exact mem_boLPSet_iff.mpr ⟨heq, by linarith, by linarith, by linarith, by linarith, hpc, hpd,
    he0, he1, hpc0, hpd0, hδ0, hδ1⟩

/-- For valid parameters with positive maximum charging and discharging capacities, TO-LP is
strictly tighter than BO-LP. -/
theorem isTighterFormulation_toLPSet_boLPSet {P : StorageOperationParams}
    (hP : P.IsValid) (hpcMax : 0 < P.pcMax) (hpdMax : 0 < P.pdMax) :
    IsTighterFormulation (toLPSet P) (boLPSet P) := by
  rcases hP with ⟨helow, heul, _, _, hηc, _, hηd, _, hΔ, _, _⟩
  refine isTighterFormulation_iff.mpr ⟨toLPSet_subset_boLPSet hηc hηd hΔ, fun hsub ↦ ?_⟩
  let α : ℝ := min (P.ηc * P.pcMax * P.Δ) ((1 / P.ηd) * P.pdMax * P.Δ) / 2
  have hα_pos : 0 < α := by
    have h1 : 0 < P.ηc * P.pcMax * P.Δ := by positivity
    have h2 : 0 < (1 / P.ηd) * P.pdMax * P.Δ := by positivity
    exact half_pos (lt_min h1 h2)
  let pc : ℝ := α / (P.ηc * P.Δ)
  let pd : ℝ := α * P.ηd / P.Δ
  have hpc_eq : P.ηc * pc * P.Δ = α := by
    dsimp [pc]
    field_simp [hηc.ne', hΔ.ne']
  have hpd_eq : (1 / P.ηd) * pd * P.Δ = α := by
    dsimp [pd]
    field_simp [hηd.ne', hΔ.ne']
  have hpc_le : pc ≤ P.pcMax * (1 / 2) := by
    have h1 : α ≤ (P.ηc * P.pcMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hpos : 0 < P.ηc * P.Δ := mul_pos hηc hΔ
    dsimp [pc]
    rw [div_le_iff₀ hpos]
    linarith
  have hpd_le : pd ≤ P.pdMax * (1 - 1 / 2) := by
    have h1 : α ≤ ((1 / P.ηd) * P.pdMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h1' : α * P.ηd ≤ (P.pdMax * P.Δ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hηd.le
      have hc : (1 / P.ηd) * P.pdMax * P.Δ / 2 * P.ηd = P.pdMax * P.Δ / 2 := by
        field_simp [hηd.ne']
      linarith
    dsimp [pd]
    rw [div_le_iff₀ hΔ]
    linarith
  have hmem : mkOpPoint P.eup P.eup pc pd (1 / 2) ∈ boLPSet P := by
    refine mem_boLPSet_iff.mpr ?_
    simp only [mkOpPoint_fst, mkOpPoint_snd, mkOpVec_zero, mkOpVec_one, mkOpVec_two, mkOpVec_three]
    refine ⟨by linarith, heul.le, le_rfl, heul.le, le_rfl, hpc_le, hpd_le, by linarith,
      by linarith, by positivity, by positivity, by norm_num, by norm_num⟩
  have hto := mem_toLPSet_iff.mp (hsub hmem)
  simp only [mkOpPoint_fst, mkOpVec_zero, mkOpVec_two] at hto
  linarith [hto.2.2.1, hpc_eq]

/-- Projecting out the relaxed binary indicator `δ ∈ [0, 1]` from the charging and discharging
capacity bounds yields the combined normalized capacity inequality `pc / pcMax + pd / pdMax ≤ 1`.
-/
theorem exists_delta_bounds_iff {P : StorageOperationParams}
    (hpcMax : 0 < P.pcMax) (hpdMax : 0 < P.pdMax) {pc pd : ℝ} (hpc0 : 0 ≤ pc) (hpd0 : 0 ≤ pd) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ pc ≤ P.pcMax * δ ∧ pd ≤ P.pdMax * (1 - δ)) ↔
      pc / P.pcMax + pd / P.pdMax ≤ 1 := by
  have hiff : (∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ pc ≤ P.pcMax * δ ∧ pd ≤ P.pdMax * (1 - δ)) ↔
      ∃ δ : ℝ, 0 ≤ δ ∧ pc / P.pcMax ≤ δ ∧ δ ≤ 1 ∧ δ ≤ 1 - pd / P.pdMax := by
    constructor <;> rintro ⟨δ, h1, h2, h3, h4⟩
    · refine ⟨δ, h1, (div_le_iff₀ hpcMax).mpr (by linarith), h2, ?_⟩
      have h4' : pd / P.pdMax ≤ 1 - δ := (div_le_iff₀ hpdMax).mpr (by linarith)
      linarith
    · refine ⟨δ, h1, h3, ?_, ?_⟩
      · have h2' := (div_le_iff₀ hpcMax).mp h2
        linarith
      · have h4' : pd / P.pdMax ≤ 1 - δ := by linarith
        have h4'' := (div_le_iff₀ hpdMax).mp h4'
        linarith
  rw [hiff, exists_between_pair_iff]
  have hpc_div : 0 ≤ pc / P.pcMax := div_nonneg hpc0 hpcMax.le
  have hpd_div : 0 ≤ pd / P.pdMax := div_nonneg hpd0 hpdMax.le
  constructor
  · rintro ⟨_, _, _, h22⟩
    linarith
  · intro hsum
    exact ⟨zero_le_one, by linarith, by linarith, by linarith⟩

/-! ### Multi-period storage operation models -/

/-- State and control trajectory `(e, p^C, p^D, δ)` over `T` time periods. -/
abbrev OpTrajectory (T : ℕ) :=
  (Fin (T + 1) → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)

/-- Feasible set of the `T`-period Basic Operation MIP (BO-MIP) model. -/
def boMultiMIPSet (P : StorageOperationParams) (T : ℕ) : Set (OpTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
    ∀ t : Fin T,
      x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
      P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
      x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
      x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
      0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
      IsBinary (x.2.2.2 t)}

/-- Definitional equality for `boMultiMIPSet`. -/
lemma boMultiMIPSet_def (P : StorageOperationParams) (T : ℕ) :
    boMultiMIPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
        ∀ t : Fin T,
          x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
          P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
          x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
          x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
          0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
          IsBinary (x.2.2.2 t)} :=
  rfl

/-- Membership characterization for `boMultiMIPSet`. -/
@[simp, grind =]
lemma mem_boMultiMIPSet_iff {P : StorageOperationParams} {T : ℕ} {x : OpTrajectory T} :
    x ∈ boMultiMIPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
      ∀ t : Fin T,
        x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
        P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
        x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
        x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
        0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
        IsBinary (x.2.2.2 t) :=
  Iff.rfl

/-- Feasible set of the `T`-period Basic Operation LP relaxation (BO-LP). -/
def boMultiLPSet (P : StorageOperationParams) (T : ℕ) : Set (OpTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
    ∀ t : Fin T,
      x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
      P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
      x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
      x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
      0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
      0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1}

/-- Definitional equality for `boMultiLPSet`. -/
lemma boMultiLPSet_def (P : StorageOperationParams) (T : ℕ) :
    boMultiLPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
        ∀ t : Fin T,
          x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
          P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
          x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
          x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
          0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
          0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1} :=
  rfl

/-- Membership characterization for `boMultiLPSet`. -/
@[simp, grind =]
lemma mem_boMultiLPSet_iff {P : StorageOperationParams} {T : ℕ} {x : OpTrajectory T} :
    x ∈ boMultiLPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
      ∀ t : Fin T,
        x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
        P.elow ≤ x.1 t.succ ∧ x.1 t.succ ≤ P.eup ∧
        x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
        x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
        0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
        0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1 :=
  Iff.rfl

/-- Feasible set of the `T`-period Tighter Operation MIP (TO-MIP) model. -/
def toMultiMIPSet (P : StorageOperationParams) (T : ℕ) : Set (OpTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
    ∀ t : Fin T,
      x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
      P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
      x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
      x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
      x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
      0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
      IsBinary (x.2.2.2 t)}

/-- Definitional equality for `toMultiMIPSet`. -/
lemma toMultiMIPSet_def (P : StorageOperationParams) (T : ℕ) :
    toMultiMIPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
        ∀ t : Fin T,
          x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
          P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
          x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
          x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
          x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
          0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
          IsBinary (x.2.2.2 t)} :=
  rfl

/-- Membership characterization for `toMultiMIPSet`. -/
@[simp, grind =]
lemma mem_toMultiMIPSet_iff {P : StorageOperationParams} {T : ℕ} {x : OpTrajectory T} :
    x ∈ toMultiMIPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
      ∀ t : Fin T,
        x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
        P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
        x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
        x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
        x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
        0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
        IsBinary (x.2.2.2 t) :=
  Iff.rfl

/-- Feasible set of the `T`-period Tighter Operation LP relaxation (TO-LP). -/
def toMultiLPSet (P : StorageOperationParams) (T : ℕ) : Set (OpTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
    ∀ t : Fin T,
      x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
      P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
      x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
      x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
      x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
      0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
      0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1}

/-- Definitional equality for `toMultiLPSet`. -/
lemma toMultiLPSet_def (P : StorageOperationParams) (T : ℕ) :
    toMultiLPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
        ∀ t : Fin T,
          x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
          P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
          x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
          x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
          x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
          0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
          0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1} :=
  rfl

/-- Membership characterization for `toMultiLPSet`. -/
@[simp, grind =]
lemma mem_toMultiLPSet_iff {P : StorageOperationParams} {T : ℕ} {x : OpTrajectory T} :
    x ∈ toMultiLPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ 0 ≤ x.1 0 ∧
      ∀ t : Fin T,
        x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ - (1 / P.ηd) * x.2.2.1 t * P.Δ ∧
        P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ ≤ x.1 t.castSucc ∧
        x.1 t.castSucc ≤ P.eup - P.ηc * x.2.1 t * P.Δ ∧
        x.2.1 t ≤ P.pcMax * x.2.2.2 t ∧
        x.2.2.1 t ≤ P.pdMax * (1 - x.2.2.2 t) ∧
        0 ≤ x.1 t.succ ∧ 0 ≤ x.2.1 t ∧ 0 ≤ x.2.2.1 t ∧
        0 ≤ x.2.2.2 t ∧ x.2.2.2 t ≤ 1 :=
  Iff.rfl

/-- The multi-period TO-MIP and BO-MIP models have the exact same feasible set. -/
theorem toMultiMIPSet_eq_boMultiMIPSet {P : StorageOperationParams} {T : ℕ}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    toMultiMIPSet P T = boMultiMIPSet P T := by
  ext x
  rw [mem_toMultiMIPSet_iff, mem_boMultiMIPSet_iff]
  constructor
  · rintro ⟨he0l, he0u, he0, ht⟩
    refine ⟨he0l, he0u, he0, fun t ↦ ?_⟩
    rcases ht t with ⟨heq, hlo, hhi, hpc, hpd, he1, hpc0, hpd0, hbin⟩
    have ht1 : 0 ≤ P.ηc * x.2.1 t * P.Δ := by positivity
    have ht2 : 0 ≤ (1 / P.ηd) * x.2.2.1 t * P.Δ := by positivity
    exact ⟨heq, by linarith, by linarith, hpc, hpd, he1, hpc0, hpd0, hbin⟩
  · rintro ⟨he0l, he0u, he0, ht⟩
    have hprev : ∀ t : Fin T, P.elow ≤ x.1 t.castSucc ∧ x.1 t.castSucc ≤ P.eup := by
      intro t
      rcases t with ⟨k, hk⟩
      cases k with
      | zero => exact ⟨he0l, he0u⟩
      | succ m =>
        have hs := ht ⟨m, Nat.lt_of_succ_lt hk⟩
        exact ⟨hs.2.1, hs.2.2.1⟩
    refine ⟨he0l, he0u, he0, fun t ↦ ?_⟩
    rcases ht t with ⟨heq, he1l, he1u, hpc, hpd, he1, hpc0, hpd0, hbin⟩
    rcases hprev t with ⟨hpl, hpu⟩
    rcases (isBinary_iff (x.2.2.2 t)).mp hbin with h0 | h1
    · have hpc_zero : x.2.1 t = 0 := by linarith [show x.2.1 t ≤ 0 by simpa [h0] using hpc]
      have heq' : x.1 t.succ = x.1 t.castSucc - (1 / P.ηd) * x.2.2.1 t * P.Δ := by
        rw [heq, hpc_zero]; ring
      exact ⟨heq, by linarith, by simp [hpc_zero, hpu], hpc, hpd, he1, hpc0, hpd0, hbin⟩
    · have hpd_zero : x.2.2.1 t = 0 := by linarith [show x.2.2.1 t ≤ 0 by simpa [h1] using hpd]
      have heq' : x.1 t.succ = x.1 t.castSucc + P.ηc * x.2.1 t * P.Δ := by
        rw [heq, hpd_zero]; ring
      exact ⟨heq, by simp [hpd_zero, hpl], by linarith, hpc, hpd, he1, hpc0, hpd0, hbin⟩

/-- The multi-period TO-LP relaxation is contained in the multi-period BO-LP relaxation. -/
theorem toMultiLPSet_subset_boMultiLPSet {P : StorageOperationParams} {T : ℕ}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    toMultiLPSet P T ⊆ boMultiLPSet P T := by
  intro x hx
  rcases mem_toMultiLPSet_iff.mp hx with ⟨he0l, he0u, he0, ht⟩
  refine mem_boMultiLPSet_iff.mpr ⟨he0l, he0u, he0, fun t ↦ ?_⟩
  rcases ht t with ⟨heq, hlo, hhi, hpc, hpd, he1, hpc0, hpd0, hδ0, hδ1⟩
  have ht1 : 0 ≤ P.ηc * x.2.1 t * P.Δ := by positivity
  have ht2 : 0 ≤ (1 / P.ηd) * x.2.2.1 t * P.Δ := by positivity
  exact ⟨heq, by linarith, by linarith, hpc, hpd, he1, hpc0, hpd0, hδ0, hδ1⟩

/-- For any positive horizon `T > 0` and valid parameters with positive maximum charging and
discharging capacities, the multi-period TO-LP relaxation is strictly tighter than BO-LP. -/
theorem isTighterFormulation_toMultiLPSet_boMultiLPSet {P : StorageOperationParams} {T : ℕ}
    (hT : 0 < T) (hP : P.IsValid) (hpcMax : 0 < P.pcMax) (hpdMax : 0 < P.pdMax) :
    IsTighterFormulation (toMultiLPSet P T) (boMultiLPSet P T) := by
  rcases hP with ⟨helow, heul, _, _, hηc, _, hηd, _, hΔ, _, _⟩
  refine isTighterFormulation_iff.mpr ⟨toMultiLPSet_subset_boMultiLPSet hηc hηd hΔ, fun hsub ↦ ?_⟩
  let α : ℝ := min (P.ηc * P.pcMax * P.Δ) ((1 / P.ηd) * P.pdMax * P.Δ) / 2
  have hα_pos : 0 < α := half_pos (lt_min (by positivity) (by positivity))
  let pc : ℝ := α / (P.ηc * P.Δ)
  let pd : ℝ := α * P.ηd / P.Δ
  have hpc_eq : P.ηc * pc * P.Δ = α := by dsimp [pc]; field_simp [hηc.ne', hΔ.ne']
  have hpd_eq : (1 / P.ηd) * pd * P.Δ = α := by dsimp [pd]; field_simp [hηd.ne', hΔ.ne']
  have hpc_le : pc ≤ P.pcMax * (1 / 2) := by
    have h1 : α ≤ (P.ηc * P.pcMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [pc]
    rw [div_le_iff₀ (mul_pos hηc hΔ)]
    linarith
  have hpd_le : pd ≤ P.pdMax * (1 - 1 / 2) := by
    have h1 : α ≤ ((1 / P.ηd) * P.pdMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h1' : α * P.ηd ≤ (P.pdMax * P.Δ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hηd.le
      have hc : (1 / P.ηd) * P.pdMax * P.Δ / 2 * P.ηd = P.pdMax * P.Δ / 2 := by
        field_simp [hηd.ne']
      linarith
    dsimp [pd]
    rw [div_le_iff₀ hΔ]
    linarith
  let traj : OpTrajectory T :=
    (fun _ ↦ P.eup, fun _ ↦ pc, fun _ ↦ pd, fun _ ↦ 1 / 2)
  have hmem : traj ∈ boMultiLPSet P T := by
    refine mem_boMultiLPSet_iff.mpr ⟨heul.le, le_rfl, by linarith, fun _ ↦ ?_⟩
    exact ⟨by linarith, heul.le, le_rfl, hpc_le, hpd_le, by linarith, by positivity, by positivity,
      by norm_num, by norm_num⟩
  have hto := (mem_toMultiLPSet_iff.mp (hsub hmem)).2.2.2 ⟨0, hT⟩
  linarith [hto.2.2.1, hpc_eq]

/-! ### Illustrative numerical examples and two-period convex-hull gap -/

/-- Parameter set for the illustrative storage operation examples: `elow = 5`, `eup = 50`,
`pcMax = pdMax = 10`, `ηc = ηd = 1/2`, `Δ = 1`. -/
noncomputable def example1Params : StorageOperationParams :=
  ⟨5, 50, 10, 10, 1 / 2, 1 / 2, 1⟩

/-- Definitional equality for `example1Params`. -/
lemma example1Params_def :
    example1Params = ⟨5, 50, 10, 10, 1 / 2, 1 / 2, 1⟩ :=
  rfl

/-- The illustrative example parameters satisfy all standing validity requirements. -/
theorem example1Params_isValid : example1Params.IsValid := by
  rw [StorageOperationParams.isValid_iff, example1Params_def]
  norm_num

/-- In the single-period numerical example, the simultaneous charging-and-discharging point
`(50, 50, 8, 2, 4/5)` is feasible for BO-LP but is cut off by TO-LP. -/
theorem example1_mem_boLPSet_and_notMem_toLPSet :
    mkOpPoint 50 50 8 2 (4 / 5) ∈ boLPSet example1Params ∧
      mkOpPoint 50 50 8 2 (4 / 5) ∉ toLPSet example1Params := by
  constructor
  · rw [mem_boLPSet_iff, example1Params_def]
    norm_num
  · rw [mem_toLPSet_iff, example1Params_def]
    norm_num

/-- In the two-period numerical example, all three simultaneous charging-and-discharging schedules
`((50, 50, 50), (8, 0), (2, 0), (4/5, 0))`, `((50, 50, 50), (8, 8), (2, 2), (4/5, 4/5))`, and
`((45, 50, 50), (10, 8), (0, 2), (1, 4/5))` belong to the two-period BO-LP relaxation and are cut
off by the two-period TO-LP relaxation. -/
theorem example2_twoPeriod_cutoffs :
    let x₁ : OpTrajectory 2 := (![50, 50, 50], ![8, 0], ![2, 0], ![4 / 5, 0])
    let x₂ : OpTrajectory 2 := (![50, 50, 50], ![8, 8], ![2, 2], ![4 / 5, 4 / 5])
    let x₃ : OpTrajectory 2 := (![45, 50, 50], ![10, 8], ![0, 2], ![1, 4 / 5])
    (x₁ ∈ boMultiLPSet example1Params 2 ∧ x₁ ∉ toMultiLPSet example1Params 2) ∧
      (x₂ ∈ boMultiLPSet example1Params 2 ∧ x₂ ∉ toMultiLPSet example1Params 2) ∧
      (x₃ ∈ boMultiLPSet example1Params 2 ∧ x₃ ∉ toMultiLPSet example1Params 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine mem_boMultiLPSet_iff.mpr ⟨by norm_num [example1Params_def],
      by norm_num [example1Params_def], by norm_num, fun t ↦ ?_⟩
    fin_cases t <;> simp [example1Params_def] <;> norm_num
  · intro h
    have h0 := (mem_toMultiLPSet_iff.mp h).2.2.2 0
    simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, example1Params_def] at h0
    norm_num at h0
  · refine mem_boMultiLPSet_iff.mpr ⟨by norm_num [example1Params_def],
      by norm_num [example1Params_def], by norm_num, fun t ↦ ?_⟩
    fin_cases t <;> simp [example1Params_def] <;> norm_num
  · intro h
    have h0 := (mem_toMultiLPSet_iff.mp h).2.2.2 0
    simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, example1Params_def] at h0
    norm_num at h0
  · refine mem_boMultiLPSet_iff.mpr ⟨by norm_num [example1Params_def],
      by norm_num [example1Params_def], by norm_num, fun t ↦ ?_⟩
    fin_cases t <;> simp [example1Params_def] <;> norm_num
  · intro h
    have h1 := (mem_toMultiLPSet_iff.mp h).2.2.2 1
    simp only [Fin.isValue, Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      example1Params_def] at h1
    norm_num at h1

private lemma convex_toMultiLPSet (P : StorageOperationParams) (T : ℕ) :
    Convex ℝ (toMultiLPSet P T) := by
  rintro x ⟨hx0l, hx0u, hx0, hxt⟩ y ⟨hy0l, hy0u, hy0, hyt⟩ a b ha hb hab
  refine mem_toMultiLPSet_iff.mpr ⟨?_, ?_, ?_, fun t ↦ ?_⟩
  · change P.elow ≤ a * x.1 0 + b * y.1 0
    have h := convex_comb_le ha hb hx0l hy0l
    have hid : a * P.elow + b * P.elow = P.elow := by rw [← add_mul, hab, one_mul]
    linarith
  · change a * x.1 0 + b * y.1 0 ≤ P.eup
    have h := convex_comb_le ha hb hx0u hy0u
    have hid : a * P.eup + b * P.eup = P.eup := by rw [← add_mul, hab, one_mul]
    linarith
  · change 0 ≤ a * x.1 0 + b * y.1 0; positivity
  · rcases hxt t with ⟨hx1, hxlo, hxhi, hxc, hxd, hxe1, hxc0, hxd0, hxδ0, hxδ1⟩
    rcases hyt t with ⟨hy1, hylo, hyhi, hyc, hyd, hye1, hyc0, hyd0, hyδ0, hyδ1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change a * x.1 t.succ + b * y.1 t.succ =
        (a * x.1 t.castSucc + b * y.1 t.castSucc) + P.ηc * (a * x.2.1 t + b * y.2.1 t) * P.Δ -
          (1 / P.ηd) * (a * x.2.2.1 t + b * y.2.2.1 t) * P.Δ
      rw [hx1, hy1]; ring
    · change P.elow + (1 / P.ηd) * (a * x.2.2.1 t + b * y.2.2.1 t) * P.Δ ≤
        a * x.1 t.castSucc + b * y.1 t.castSucc
      have h := convex_comb_le ha hb hxlo hylo
      have hid : P.elow + (1 / P.ηd) * (a * x.2.2.1 t + b * y.2.2.1 t) * P.Δ =
          a * (P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ) +
            b * (P.elow + (1 / P.ηd) * y.2.2.1 t * P.Δ) := by
        calc
          P.elow + (1 / P.ηd) * (a * x.2.2.1 t + b * y.2.2.1 t) * P.Δ
            = (a + b) * P.elow + (1 / P.ηd) * (a * x.2.2.1 t + b * y.2.2.1 t) * P.Δ := by
              rw [hab, one_mul]
          _ = a * (P.elow + (1 / P.ηd) * x.2.2.1 t * P.Δ) +
                b * (P.elow + (1 / P.ηd) * y.2.2.1 t * P.Δ) := by ring
      linarith
    · change a * x.1 t.castSucc + b * y.1 t.castSucc ≤
        P.eup - P.ηc * (a * x.2.1 t + b * y.2.1 t) * P.Δ
      have h := convex_comb_le ha hb hxhi hyhi
      have hid : P.eup - P.ηc * (a * x.2.1 t + b * y.2.1 t) * P.Δ =
          a * (P.eup - P.ηc * x.2.1 t * P.Δ) + b * (P.eup - P.ηc * y.2.1 t * P.Δ) := by
        calc
          P.eup - P.ηc * (a * x.2.1 t + b * y.2.1 t) * P.Δ
            = (a + b) * P.eup - P.ηc * (a * x.2.1 t + b * y.2.1 t) * P.Δ := by rw [hab, one_mul]
          _ = a * (P.eup - P.ηc * x.2.1 t * P.Δ) + b * (P.eup - P.ηc * y.2.1 t * P.Δ) := by ring
      linarith
    · change a * x.2.1 t + b * y.2.1 t ≤ P.pcMax * (a * x.2.2.2 t + b * y.2.2.2 t)
      have h := convex_comb_le ha hb hxc hyc
      have hid : P.pcMax * (a * x.2.2.2 t + b * y.2.2.2 t) =
          a * (P.pcMax * x.2.2.2 t) + b * (P.pcMax * y.2.2.2 t) := by ring
      linarith
    · change a * x.2.2.1 t + b * y.2.2.1 t ≤ P.pdMax * (1 - (a * x.2.2.2 t + b * y.2.2.2 t))
      have h := convex_comb_le ha hb hxd hyd
      have hid : P.pdMax * (1 - (a * x.2.2.2 t + b * y.2.2.2 t)) =
          a * (P.pdMax * (1 - x.2.2.2 t)) + b * (P.pdMax * (1 - y.2.2.2 t)) := by
        calc
          P.pdMax * (1 - (a * x.2.2.2 t + b * y.2.2.2 t))
            = P.pdMax * ((a + b) - (a * x.2.2.2 t + b * y.2.2.2 t)) := by rw [hab]
          _ = a * (P.pdMax * (1 - x.2.2.2 t)) + b * (P.pdMax * (1 - y.2.2.2 t)) := by ring
      linarith
    · change 0 ≤ a * x.1 t.succ + b * y.1 t.succ; positivity
    · change 0 ≤ a * x.2.1 t + b * y.2.1 t; positivity
    · change 0 ≤ a * x.2.2.1 t + b * y.2.2.1 t; positivity
    · change 0 ≤ a * x.2.2.2 t + b * y.2.2.2 t; positivity
    · change a * x.2.2.2 t + b * y.2.2.2 t ≤ 1; nlinarith

/-- For two time periods on `example1Params`, the convex hull of the multi-period BO-MIP feasible
set is strictly contained in the multi-period TO-LP relaxation. -/
theorem convexHull_boMultiMIPSet_ssubset_toMultiLPSet_two :
    convexHull ℝ (boMultiMIPSet example1Params 2) ⊂ toMultiLPSet example1Params 2 := by
  have hsub_mip : boMultiMIPSet example1Params 2 ⊆ toMultiLPSet example1Params 2 := by
    intro x hx
    have hto : x ∈ toMultiMIPSet example1Params 2 := by
      rwa [toMultiMIPSet_eq_boMultiMIPSet (by norm_num [example1Params_def])
        (by norm_num [example1Params_def]) (by norm_num [example1Params_def])]
    rcases mem_toMultiMIPSet_iff.mp hto with ⟨h1, h2, h3, ht⟩
    refine mem_toMultiLPSet_iff.mpr ⟨h1, h2, h3, fun t ↦ ?_⟩
    rcases ht t with ⟨a1, a2, a3, a4, a5, a6, a7, a8, hbin⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, hbin.nonneg, hbin.le_one⟩
  have hsub : convexHull ℝ (boMultiMIPSet example1Params 2) ⊆ toMultiLPSet example1Params 2 :=
    convexHull_min hsub_mip (convex_toMultiLPSet example1Params 2)
  refine ⟨hsub, fun hrev ↦ ?_⟩
  let H : Set (OpTrajectory 2) :=
    {x | x.1 0 + (1 / 2) * x.2.1 0 + (1 / 2) * x.2.1 1 ≤ 50 + 5 * (1 - x.2.2.2 0)}
  have hH_conv : Convex ℝ H := by
    rintro x hx y hy a b ha hb hab
    change (a * x.1 0 + b * y.1 0) + (1 / 2) * (a * x.2.1 0 + b * y.2.1 0) +
        (1 / 2) * (a * x.2.1 1 + b * y.2.1 1) ≤
      50 + 5 * (1 - (a * x.2.2.2 0 + b * y.2.2.2 0))
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    nlinarith
  have hH_sub : boMultiMIPSet example1Params 2 ⊆ H := by
    intro x hx
    rcases mem_boMultiMIPSet_iff.mp hx with ⟨_, he0u, _, ht⟩
    have ht0 := ht 0
    have ht1 := ht 1
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two, example1Params_def] at he0u ht0 ht1
    rcases (isBinary_iff (x.2.2.2 0)).mp ht0.2.2.2.2.2.2.2.2 with hδ0 | hδ0
    · have hpc0 : x.2.1 0 = 0 := by linarith [ht0.2.2.2.1, ht0.2.2.2.2.2.2.1, hδ0]
      have hδ1_le : x.2.2.2 1 ≤ 1 := ht1.2.2.2.2.2.2.2.2.le_one
      have hpc1 : x.2.1 1 ≤ 10 := by linarith [ht1.2.2.2.1, hδ1_le]
      change x.1 0 + (1 / 2) * x.2.1 0 + (1 / 2) * x.2.1 1 ≤ 50 + 5 * (1 - x.2.2.2 0)
      linarith
    · have hpd0 : x.2.2.1 0 = 0 := by linarith [ht0.2.2.2.2.1, ht0.2.2.2.2.2.2.2.1, hδ0]
      have he1_eq : x.1 1 = x.1 0 + (1 / 2) * x.2.1 0 := by linarith [ht0.1, hpd0]
      rcases (isBinary_iff (x.2.2.2 1)).mp ht1.2.2.2.2.2.2.2.2 with hδ1 | hδ1
      · have hpc1 : x.2.1 1 = 0 := by linarith [ht1.2.2.2.1, ht1.2.2.2.2.2.2.1, hδ1]
        change x.1 0 + (1 / 2) * x.2.1 0 + (1 / 2) * x.2.1 1 ≤ 50 + 5 * (1 - x.2.2.2 0)
        linarith [ht0.2.2.1]
      · have hpd1 : x.2.2.1 1 = 0 := by linarith [ht1.2.2.2.2.1, ht1.2.2.2.2.2.2.2.1, hδ1]
        have he2_eq : x.1 2 = x.1 1 + (1 / 2) * x.2.1 1 := by linarith [ht1.1, hpd1]
        change x.1 0 + (1 / 2) * x.2.1 0 + (1 / 2) * x.2.1 1 ≤ 50 + 5 * (1 - x.2.2.2 0)
        linarith [ht1.2.2.1]
  have hch_sub : convexHull ℝ (boMultiMIPSet example1Params 2) ⊆ H := convexHull_min hH_sub hH_conv
  let w : OpTrajectory 2 := (![185 / 4, 45, 50], ![15 / 2, 10], ![5 / 2, 0], ![3 / 4, 1])
  have hw : w ∈ toMultiLPSet example1Params 2 := by
    refine mem_toMultiLPSet_iff.mpr ⟨by norm_num [w, example1Params_def],
      by norm_num [w, example1Params_def], by norm_num [w], fun t ↦ ?_⟩
    fin_cases t <;> simp [w, example1Params_def] <;> norm_num
  have hwH : w ∈ H := hch_sub (hrev hw)
  simp only [H, Set.mem_ofPred_eq, w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hwH
  norm_num at hwH

end Papers.arxiv_2411_17484
