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
# Tight MIP Formulations for Storage Investment and Operation Including Reserves

This module formalizes the basic and tighter mixed-integer linear programming (MIP) formulations
for joint storage capacity investment and operation including limited up/down reserves, their
linear programming (LP) relaxations, the single-period Balas–Fourier–Motzkin convex hull theorem,
Greenfield agreement (`eup₀ = 0`), multi-period extensions, and concrete standing-assumption
counterexamples separating the literally printed inequalities Eq. (6e)–(6f) from the exact
single-period convex hull when `eup₀ > 0`.

## Main declarations

- **Parameters & validity**: `Papers.arxiv_2411_17484.StorageInvestmentParams`,
  `Papers.arxiv_2411_17484.StorageInvestmentParams.IsValid`.
- **Single-period investment models (repaired and literally printed)**:
  `Papers.arxiv_2411_17484.mkInvVec`, `Papers.arxiv_2411_17484.mkInvPoint`,
  `Papers.arxiv_2411_17484.birMIPSet`, `Papers.arxiv_2411_17484.birLPSet`,
  `Papers.arxiv_2411_17484.tirMIPSet`, `Papers.arxiv_2411_17484.tirLPSet`,
  `Papers.arxiv_2411_17484.tirPrintedMIPSet`, `Papers.arxiv_2411_17484.tirPrintedLPSet`,
  `Papers.arxiv_2411_17484.birDischargingSlice`, `Papers.arxiv_2411_17484.birChargingSlice`.
- **Repaired single-period convex hull, tightening & Greenfield equivalence**:
  `Papers.arxiv_2411_17484.birMIPSet_eq_binaryDisjunction`,
  `Papers.arxiv_2411_17484.convexHull_birMIPSet_eq_tirLPSet`,
  `Papers.arxiv_2411_17484.isTightFormulation_birMIPSet_tirLPSet`,
  `Papers.arxiv_2411_17484.tirMIPSet_eq_birMIPSet`,
  `Papers.arxiv_2411_17484.tirLPSet_subset_birLPSet`,
  `Papers.arxiv_2411_17484.isTighterFormulation_tirLPSet_birLPSet`,
  `Papers.arxiv_2411_17484.tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero`,
  `Papers.arxiv_2411_17484.convexHull_birMIPSet_eq_tirPrintedLPSet_of_eup0_eq_zero`.
- **Multi-period investment models**: `Papers.arxiv_2411_17484.InvTrajectory`,
  `Papers.arxiv_2411_17484.birMultiMIPSet`, `Papers.arxiv_2411_17484.birMultiLPSet`,
  `Papers.arxiv_2411_17484.tirMultiMIPSet`, `Papers.arxiv_2411_17484.tirMultiLPSet`,
  `Papers.arxiv_2411_17484.tirMultiMIPSet_eq_birMultiMIPSet`,
  `Papers.arxiv_2411_17484.tirMultiLPSet_subset_birMultiLPSet`.
- **Counterexamples for the literally printed formulation (`eup₀ > 0`)**:
  `Papers.arxiv_2411_17484.invCounterexampleParams`,
  `Papers.arxiv_2411_17484.invCounterexampleParams_isValid`,
  `Papers.arxiv_2411_17484.not_birMIPSet_subset_tirPrintedLPSet`,
  `Papers.arxiv_2411_17484.convexHull_birMIPSet_ne_tirPrintedLPSet`,
  `Papers.arxiv_2411_17484.exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet`.

## Source correspondence

Corresponds to `arXiv:2411.17484v3`:

- Section II-C, Eq. (3) (`BIR-MIP`): `StorageInvestmentParams`, `birMIPSet`, `birLPSet`,
  `birMultiMIPSet`, `birMultiLPSet`.
- Section III-A (standing parameter assumptions): `StorageInvestmentParams.IsValid`.
- Section III-D, Eq. (6) (`TIR-MIP`), Theorem 3: `tirMIPSet`, `tirLPSet`, `tirPrintedMIPSet`,
  `tirPrintedLPSet`, `birDischargingSlice`, `birChargingSlice`, `birMIPSet_eq_binaryDisjunction`,
  `convexHull_birMIPSet_eq_tirLPSet`, `isTightFormulation_birMIPSet_tirLPSet`,
  `tirMIPSet_eq_birMIPSet`, `tirLPSet_subset_birLPSet`,
  `isTighterFormulation_tirLPSet_birLPSet`, `tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero`,
  `convexHull_birMIPSet_eq_tirPrintedLPSet_of_eup0_eq_zero`, `tirMultiMIPSet`, `tirMultiLPSet`,
  `tirMultiMIPSet_eq_birMultiMIPSet`, `tirMultiLPSet_subset_birMultiLPSet`,
  `invCounterexampleParams`, `invCounterexampleParams_isValid`,
  `not_birMIPSet_subset_tirPrintedLPSet`, `convexHull_birMIPSet_ne_tirPrintedLPSet`,
  `exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet`.

## Formalization notes

1. In Section III-A (parameter assumptions for investments), the minimum-to-maximum storage
   capacity ratio is written once as $\phi$ ($1 - \phi$, $0 \le \phi < 1$) and once as $\theta$
   ($1 - \theta$); `StorageInvestmentParams.IsValid` uses the single ratio parameter `θ` from the
   Nomenclature, Eq. (3), and Eq. (6).
2. In Eq. (6e) and Eq. (6f) of the printed `TIR-MIP` model, the preprint writes
   $\eta^{\mathrm{C}} p^{\mathrm{C}}_t \Delta \le (1 - \theta)(\overline{E}_0 \delta_t +
   \overline{e})$ and $(1 / \eta^{\mathrm{D}}) p^{\mathrm{D}}_t \Delta \le
   (1 - \theta)(\overline{E}_0 \delta_t + \overline{e})$. When $\overline{E}_0 > 0$:
   - Eq. (6f) uses $\delta_t$ instead of $1 - \delta_t$, which cuts off valid discharging
     (`δ_t = 0`) solutions of `BIR-MIP` (`not_birMIPSet_subset_tirPrintedLPSet`,
     `convexHull_birMIPSet_ne_tirPrintedLPSet`);
   - Eq. (6e) omits $r^{\mathrm{C}-}_t$ and Eq. (6f) omits $r^{\mathrm{D}+}_t$, strictly
     enlarging the LP relaxation beyond the convex hull even after replacing $\delta_t$ by
     $1 - \delta_t$ in Eq. (6f) (`exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet`).
   In the Greenfield setting $\overline{E}_0 = 0$ (used in the paper's Section IV-B case study),
   both constraints are redundant consequences of Eq. (6a) and Eq. (6b), so the printed and
   repaired LP relaxations coincide (`tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero`). For general
   $\overline{E}_0 \ge 0$, the exact Balas–Fourier–Motzkin facets are
   $\eta^{\mathrm{C}} (p^{\mathrm{C}}_t + r^{\mathrm{C}-}_t) \Delta \le
   (1 - \theta)(\overline{E}_0 \delta_t + \overline{e})$ and
   $(1 / \eta^{\mathrm{D}}) (p^{\mathrm{D}}_t + r^{\mathrm{D}+}_t) \Delta \le
   (1 - \theta)(\overline{E}_0 (1 - \delta_t) + \overline{e})$, formalized in `tirMIPSet` and
   `tirLPSet` and proved exact in `convexHull_birMIPSet_eq_tirLPSet`.
-/

@[expose] public section

namespace Optimization
end Optimization

open Optimization

namespace Papers.arxiv_2411_17484

/-! ### Storage investment parameters -/

/-- Parameters of a single storage unit for joint capacity investment and operation models
including up and down reserves. -/
@[ext]
structure StorageInvestmentParams where
  /-- Initially installed maximum storage capacity $\overline{E}_0$. -/
  eup₀ : ℝ
  /-- Maximum additional storage capacity investment $E$. -/
  eInvMax : ℝ
  /-- Initially installed charging capacity $\overline{P^{\mathrm{C}}_0}$. -/
  pc₀ : ℝ
  /-- Maximum additional charging capacity investment $C$. -/
  cInvMax : ℝ
  /-- Initially installed discharging capacity $\overline{P^{\mathrm{D}}_0}$. -/
  pd₀ : ℝ
  /-- Maximum additional discharging capacity investment $D$. -/
  dInvMax : ℝ
  /-- Ratio $\theta$ between minimum and maximum storage capacity. -/
  θ : ℝ
  /-- Charging efficiency $\eta^{\mathrm{C}}$. -/
  ηc : ℝ
  /-- Discharging efficiency $\eta^{\mathrm{D}}$. -/
  ηd : ℝ
  /-- Duration $\Delta$ of one time period. -/
  Δ : ℝ

/-- Standing parameter validity requirements for the storage investment and operation models. -/
def StorageInvestmentParams.IsValid (P : StorageInvestmentParams) : Prop :=
  0 ≤ P.eup₀ ∧ 0 ≤ P.eInvMax ∧ 0 ≤ P.pc₀ ∧ 0 ≤ P.cInvMax ∧ 0 ≤ P.pd₀ ∧ 0 ≤ P.dInvMax ∧
    0 ≤ P.θ ∧ P.θ < 1 ∧ 0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
    P.pc₀ + P.cInvMax ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) / (P.ηc * P.Δ) ∧
    P.pd₀ + P.dInvMax ≤ P.ηd * (P.eup₀ + P.eInvMax) * (1 - P.θ) / P.Δ

/-- Definitional equality for `StorageInvestmentParams.IsValid`. -/
lemma StorageInvestmentParams.isValid_def (P : StorageInvestmentParams) :
    P.IsValid =
      (0 ≤ P.eup₀ ∧ 0 ≤ P.eInvMax ∧ 0 ≤ P.pc₀ ∧ 0 ≤ P.cInvMax ∧ 0 ≤ P.pd₀ ∧ 0 ≤ P.dInvMax ∧
        0 ≤ P.θ ∧ P.θ < 1 ∧ 0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pc₀ + P.cInvMax ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) / (P.ηc * P.Δ) ∧
        P.pd₀ + P.dInvMax ≤ P.ηd * (P.eup₀ + P.eInvMax) * (1 - P.θ) / P.Δ) :=
  rfl

/-- Characterization of `StorageInvestmentParams.IsValid`. -/
@[simp, grind =]
lemma StorageInvestmentParams.isValid_iff (P : StorageInvestmentParams) :
    P.IsValid ↔
      0 ≤ P.eup₀ ∧ 0 ≤ P.eInvMax ∧ 0 ≤ P.pc₀ ∧ 0 ≤ P.cInvMax ∧ 0 ≤ P.pd₀ ∧ 0 ≤ P.dInvMax ∧
        0 ≤ P.θ ∧ P.θ < 1 ∧ 0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pc₀ + P.cInvMax ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) / (P.ηc * P.Δ) ∧
        P.pd₀ + P.dInvMax ≤ P.ηd * (P.eup₀ + P.eInvMax) * (1 - P.θ) / P.Δ :=
  Iff.rfl

private lemma StorageInvestmentParams.IsValid.mul_pc_le {P : StorageInvestmentParams}
    (hP : P.IsValid) :
    P.ηc * (P.pc₀ + P.cInvMax) * P.Δ ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) := by
  rcases hP with ⟨_, _, _, _, _, _, _, _, hηc, _, _, _, hΔ, hpc, _⟩
  have h1 := (le_div_iff₀ (mul_pos hηc hΔ)).mp hpc
  linarith

private lemma StorageInvestmentParams.IsValid.div_pd_le {P : StorageInvestmentParams}
    (hP : P.IsValid) :
    (1 / P.ηd) * (P.pd₀ + P.dInvMax) * P.Δ ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) := by
  rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, hηd, _, hΔ, _, hpd⟩
  have h1 := (le_div_iff₀ hΔ).mp hpd
  have h2 : (P.pd₀ + P.dInvMax) * P.Δ / P.ηd ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) := by
    rw [div_le_iff₀ hηd]; linarith
  have h3 : (1 / P.ηd) * (P.pd₀ + P.dInvMax) * P.Δ = (P.pd₀ + P.dInvMax) * P.Δ / P.ηd := by ring
  linarith

/-! ### Single-period storage investment models -/

/-- Continuous variable vector
`(e_{t-1}, e_t, p^C_t, p^D_t, r^{C+}_t, r^{C-}_t, r^{D+}_t, r^{D-}_t, c̄, d̄, ē)` in `Fin 11 → ℝ`
for one period. -/
def mkInvVec (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) : Fin 11 → ℝ :=
  ![e₀, e₁, pc, pd, rcp, rcm, rdp, rdm, cInv, dInv, eInv]

lemma mkInvVec_def (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv =
      ![e₀, e₁, pc, pd, rcp, rcm, rdp, rdm, cInv, dInv, eInv] :=
  rfl

@[simp, grind =] lemma mkInvVec_0 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 0 = e₀ := rfl
@[simp, grind =] lemma mkInvVec_1 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 1 = e₁ := rfl
@[simp, grind =] lemma mkInvVec_2 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 2 = pc := rfl
@[simp, grind =] lemma mkInvVec_3 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 3 = pd := rfl
@[simp, grind =] lemma mkInvVec_4 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 4 = rcp := rfl
@[simp, grind =] lemma mkInvVec_5 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 5 = rcm := rfl
@[simp, grind =] lemma mkInvVec_6 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 6 = rdp := rfl
@[simp, grind =] lemma mkInvVec_7 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 7 = rdm := rfl
@[simp, grind =] lemma mkInvVec_8 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 8 = cInv := rfl
@[simp, grind =] lemma mkInvVec_9 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 9 = dInv := rfl
@[simp, grind =] lemma mkInvVec_10 (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv : ℝ) :
    mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv 10 = eInv := rfl

/-- Single-period investment and operation point in `(Fin 11 → ℝ) × ℝ`. -/
def mkInvPoint (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ : ℝ) : (Fin 11 → ℝ) × ℝ :=
  (mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv, δ)

lemma mkInvPoint_def (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ : ℝ) :
    mkInvPoint e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ =
      (mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv, δ) :=
  rfl

@[simp, grind =]
lemma mkInvPoint_fst (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ : ℝ) :
    (mkInvPoint e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ).1 =
      mkInvVec e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv :=
  rfl

@[simp, grind =]
lemma mkInvPoint_snd (e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ : ℝ) :
    (mkInvPoint e₀ e₁ pc pd rcp rcm rdp rdm cInv dInv eInv δ).2 = δ :=
  rfl

/-- Shared continuous linear constraints of the single-period Basic Investment and operation incl.
Reserves (BIR) model, excluding the domain constraint on `δ`. -/
def birCorePred (P : StorageInvestmentParams) (p : (Fin 11 → ℝ) × ℝ) : Prop :=
  p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
  P.θ * (P.eup₀ + p.1 10) ≤ p.1 0 ∧ p.1 0 ≤ P.eup₀ + p.1 10 ∧
  P.θ * (P.eup₀ + p.1 10) + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
  p.1 1 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
  p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ + p.1 8 ∧
  p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ + p.1 9 ∧
  0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
  p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
  0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
  0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10

lemma birCorePred_def (P : StorageInvestmentParams) (p : (Fin 11 → ℝ) × ℝ) :
    birCorePred P p =
      (p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.θ * (P.eup₀ + p.1 10) ≤ p.1 0 ∧ p.1 0 ≤ P.eup₀ + p.1 10 ∧
      P.θ * (P.eup₀ + p.1 10) + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
      p.1 1 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
      p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ + p.1 8 ∧
      p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ + p.1 9 ∧
      0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
      0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10) :=
  rfl

@[simp, grind =]
lemma birCorePred_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    birCorePred P p ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.θ * (P.eup₀ + p.1 10) ≤ p.1 0 ∧ p.1 0 ≤ P.eup₀ + p.1 10 ∧
      P.θ * (P.eup₀ + p.1 10) + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
      p.1 1 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
      p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ + p.1 8 ∧
      p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ + p.1 9 ∧
      0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
      0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10 :=
  Iff.rfl

/-- Feasible set of the single-period Basic Investment and operation incl. Reserves MIP (BIR-MIP)
model. -/
def birMIPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | birCorePred P p ∧ IsBinary p.2}

lemma birMIPSet_def (P : StorageInvestmentParams) :
    birMIPSet P = {p | birCorePred P p ∧ IsBinary p.2} := rfl

@[simp, grind =]
lemma mem_birMIPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ birMIPSet P ↔ birCorePred P p ∧ IsBinary p.2 := Iff.rfl

/-- Feasible set of the single-period Basic Investment and operation incl. Reserves LP relaxation
(BIR-LP). -/
def birLPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | birCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

lemma birLPSet_def (P : StorageInvestmentParams) :
    birLPSet P = {p | birCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := rfl

@[simp, grind =]
lemma mem_birLPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ birLPSet P ↔ birCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- Shared continuous linear constraints of the Tighter Investment and operation incl. Reserves
(TIR) models, common to both the repaired and literally printed models. -/
def tirBasePred (P : StorageInvestmentParams) (p : (Fin 11 → ℝ) × ℝ) : Prop :=
  p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
  P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
  p.1 0 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
  p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ * p.2 + p.1 8 ∧
  p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ * (1 - p.2) + p.1 9 ∧
  0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
  p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
  0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
  0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10

lemma tirBasePred_def (P : StorageInvestmentParams) (p : (Fin 11 → ℝ) × ℝ) :
    tirBasePred P p =
      (p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
      p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ * p.2 + p.1 8 ∧
      p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ * (1 - p.2) + p.1 9 ∧
      0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
      0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10) :=
  rfl

@[simp, grind =]
lemma tirBasePred_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    tirBasePred P p ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
      p.1 2 + p.1 5 ≤ (P.pc₀ + P.cInvMax) * p.2 ∧ p.1 2 + p.1 5 ≤ P.pc₀ * p.2 + p.1 8 ∧
      p.1 3 + p.1 6 ≤ (P.pd₀ + P.dInvMax) * (1 - p.2) ∧ p.1 3 + p.1 6 ≤ P.pd₀ * (1 - p.2) + p.1 9 ∧
      0 ≤ p.1 2 - p.1 4 ∧ 0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 ≤ P.cInvMax ∧ p.1 9 ≤ P.dInvMax ∧ p.1 10 ≤ P.eInvMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
      0 ≤ p.1 6 ∧ 0 ≤ p.1 7 ∧ 0 ≤ p.1 8 ∧ 0 ≤ p.1 9 ∧ 0 ≤ p.1 10 :=
  Iff.rfl

/-- Feasible set of the repaired single-period Tighter Investment and operation incl. Reserves MIP
(TIR-MIP) model, with exact Balas–Fourier–Motzkin facets
`ηc * (pc + rcm) * Δ ≤ (1 - θ) * (eup₀ * δ + ē)` and
`(1 / ηd) * (pd + rdp) * Δ ≤ (1 - θ) * (eup₀ * (1 - δ) + ē)`. -/
def tirMIPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | tirBasePred P p ∧
    P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
    IsBinary p.2}

lemma tirMIPSet_def (P : StorageInvestmentParams) :
    tirMIPSet P =
      {p | tirBasePred P p ∧
        P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
        IsBinary p.2} :=
  rfl

@[simp, grind =]
lemma mem_tirMIPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ tirMIPSet P ↔
      tirBasePred P p ∧
      P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
      IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the repaired single-period Tighter Investment and operation incl. Reserves LP
relaxation (TIR-LP). -/
def tirLPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | tirBasePred P p ∧
    P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
    0 ≤ p.2 ∧ p.2 ≤ 1}

lemma tirLPSet_def (P : StorageInvestmentParams) :
    tirLPSet P =
      {p | tirBasePred P p ∧
        P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
        0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_tirLPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ tirLPSet P ↔
      tirBasePred P p ∧
      P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-- Feasible set of the literally printed single-period TIR-MIP model, transcribing
`ηc * pc * Δ ≤ (1 - θ) * (eup₀ * δ + ē)` and `(1 / ηd) * pd * Δ ≤ (1 - θ) * (eup₀ * δ + ē)`
verbatim. -/
def tirPrintedMIPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | tirBasePred P p ∧
    P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    IsBinary p.2}

lemma tirPrintedMIPSet_def (P : StorageInvestmentParams) :
    tirPrintedMIPSet P =
      {p | tirBasePred P p ∧
        P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        IsBinary p.2} :=
  rfl

@[simp, grind =]
lemma mem_tirPrintedMIPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ tirPrintedMIPSet P ↔
      tirBasePred P p ∧
      P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the literally printed single-period TIR-LP relaxation. -/
def tirPrintedLPSet (P : StorageInvestmentParams) : Set ((Fin 11 → ℝ) × ℝ) :=
  {p | tirBasePred P p ∧
    P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
    0 ≤ p.2 ∧ p.2 ≤ 1}

lemma tirPrintedLPSet_def (P : StorageInvestmentParams) :
    tirPrintedLPSet P =
      {p | tirBasePred P p ∧
        P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
        0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_tirPrintedLPSet_iff {P : StorageInvestmentParams} {p : (Fin 11 → ℝ) × ℝ} :
    p ∈ tirPrintedLPSet P ↔
      tirBasePred P p ∧
      P.ηc * p.1 2 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-! ### Disjunctive slices and repaired single-period convex hull for investments -/

/-- Discharging disjunct (`δ = 0`) of the single-period BIR-MIP set. -/
def birDischargingSlice (P : StorageInvestmentParams) : Set (Fin 11 → ℝ) :=
  {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
    x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
    P.θ * (P.eup₀ + x 10) + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
    x 0 ≤ P.eup₀ + x 10 ∧
    x 3 + x 6 ≤ P.pd₀ + P.dInvMax ∧ x 3 + x 6 ≤ P.pd₀ + x 9 ∧ x 7 ≤ x 3 ∧
    x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
    0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10}

lemma birDischargingSlice_def (P : StorageInvestmentParams) :
    birDischargingSlice P =
      {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
        x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
        P.θ * (P.eup₀ + x 10) + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
        x 0 ≤ P.eup₀ + x 10 ∧
        x 3 + x 6 ≤ P.pd₀ + P.dInvMax ∧ x 3 + x 6 ≤ P.pd₀ + x 9 ∧ x 7 ≤ x 3 ∧
        x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
        0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10} :=
  rfl

@[simp, grind =]
lemma mem_birDischargingSlice_iff {P : StorageInvestmentParams} {x : Fin 11 → ℝ} :
    x ∈ birDischargingSlice P ↔
      x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
      x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
      P.θ * (P.eup₀ + x 10) + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
      x 0 ≤ P.eup₀ + x 10 ∧
      x 3 + x 6 ≤ P.pd₀ + P.dInvMax ∧ x 3 + x 6 ≤ P.pd₀ + x 9 ∧ x 7 ≤ x 3 ∧
      x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
      0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10 :=
  Iff.rfl

/-- Charging disjunct (`δ = 1`) of the single-period BIR-MIP set. -/
def birChargingSlice (P : StorageInvestmentParams) : Set (Fin 11 → ℝ) :=
  {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
    x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
    P.θ * (P.eup₀ + x 10) ≤ x 0 ∧
    x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup₀ + x 10 ∧
    x 2 + x 5 ≤ P.pc₀ + P.cInvMax ∧ x 2 + x 5 ≤ P.pc₀ + x 8 ∧ x 4 ≤ x 2 ∧
    x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
    0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10}

lemma birChargingSlice_def (P : StorageInvestmentParams) :
    birChargingSlice P =
      {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
        x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
        P.θ * (P.eup₀ + x 10) ≤ x 0 ∧
        x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup₀ + x 10 ∧
        x 2 + x 5 ≤ P.pc₀ + P.cInvMax ∧ x 2 + x 5 ≤ P.pc₀ + x 8 ∧ x 4 ≤ x 2 ∧
        x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
        0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10} :=
  rfl

@[simp, grind =]
lemma mem_birChargingSlice_iff {P : StorageInvestmentParams} {x : Fin 11 → ℝ} :
    x ∈ birChargingSlice P ↔
      x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
      x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
      P.θ * (P.eup₀ + x 10) ≤ x 0 ∧
      x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup₀ + x 10 ∧
      x 2 + x 5 ≤ P.pc₀ + P.cInvMax ∧ x 2 + x 5 ≤ P.pc₀ + x 8 ∧ x 4 ≤ x 2 ∧
      x 8 ≤ P.cInvMax ∧ x 9 ≤ P.dInvMax ∧ x 10 ≤ P.eInvMax ∧
      0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 ∧ 0 ≤ x 8 ∧ 0 ≤ x 9 ∧ 0 ≤ x 10 :=
  Iff.rfl

/-- The single-period BIR-MIP set decomposes as the binary disjunction of its discharging and
charging slices. -/
theorem birMIPSet_eq_binaryDisjunction {P : StorageInvestmentParams}
    (heup₀ : 0 ≤ P.eup₀) (hpc₀ : 0 ≤ P.pc₀) (hpd₀ : 0 ≤ P.pd₀) (hθ : 0 ≤ P.θ)
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    birMIPSet P = binaryDisjunction (birDischargingSlice P) (birChargingSlice P) := by
  ext p
  rw [mem_birMIPSet_iff, birCorePred_iff, mem_binaryDisjunction_iff,
    mem_birDischargingSlice_iff, mem_birChargingSlice_iff]
  constructor
  · rintro ⟨⟨heq, he0l, he0u, he1l, he1u, hpc_m, hpc_c, hpd_m, hpd_d, hrcp_le, hrdm_le,
      hc_u, hd_u, he_u, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, hbin⟩
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · left
      have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpc_m
      have hpc_z : p.1 2 = 0 := by linarith
      have hrcm_z : p.1 5 = 0 := by linarith
      have hrcp_z : p.1 4 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ := by rw [heq, hpc_z]; ring
      have he1l' : P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 := by
        simpa [hrcp_z] using he1l
      refine ⟨⟨heq', hpc_z, hrcp_z, hrcm_z, by linarith, he0u, by simpa [h0] using hpd_m, hpd_d,
        by linarith, hc_u, hd_u, he_u, hpd0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, h0⟩
    · right
      have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpd_m
      have hpd_z : p.1 3 = 0 := by linarith
      have hrdp_z : p.1 6 = 0 := by linarith
      have hrdm_z : p.1 7 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ := by rw [heq, hpd_z]; ring
      have he1u' : p.1 1 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 5 * P.Δ := by simpa [hrdm_z] using he1u
      refine ⟨⟨heq', hpd_z, hrdp_z, hrdm_z, he0l, by linarith, by simpa [h1] using hpc_m, hpc_c,
        by linarith, hc_u, hd_u, he_u, hpc0, hrcp0, hrcm0, hc0, hd0, heinv0⟩, h1⟩
  · rintro (⟨⟨heq, hpc_z, hrcp_z, hrcm_z, hlo, hhi, hpd_m, hpd_d, hrdm_le,
      hc_u, hd_u, he_u, hpd0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, h0⟩ |
      ⟨⟨heq, hpd_z, hrdp_z, hrdm_z, hlo, hhi, hpc_m, hpc_c, hrcp_le,
      hc_u, hd_u, he_u, hpc0, hrcp0, hrcm0, hc0, hd0, heinv0⟩, h1⟩)
    · have hθ_nn : 0 ≤ P.θ * (P.eup₀ + p.1 10) := mul_nonneg hθ (add_nonneg heup₀ heinv0)
      have ht_pd : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
      have ht_rdp : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
      have ht_rdm : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrdm_le (by positivity)) hΔ.le
      refine ⟨⟨?_, by linarith, hhi, ?_, ?_, ?_, ?_, ?_, hpd_d, by linarith, by linarith,
        hc_u, hd_u, he_u, by linarith, by linarith, by linarith, hpd0, by linarith, by linarith,
        hrdp0, hrdm0, hc0, hd0, heinv0⟩, (isBinary_iff p.2).mpr (Or.inl h0)⟩
      · rw [heq, hpc_z]; ring
      · rw [heq, hrcp_z]; linarith
      · rw [heq, hrcm_z]; linarith
      · simp [h0, hpc_z, hrcm_z]
      · simp [hpc_z, hrcm_z]; linarith
      · simpa [h0] using hpd_m
    · have hθ_nn : 0 ≤ P.θ * (P.eup₀ + p.1 10) := mul_nonneg hθ (add_nonneg heup₀ heinv0)
      have ht_pc : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
      have ht_rcm : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
      have ht_rcp : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrcp_le hηc.le) hΔ.le
      refine ⟨⟨?_, hlo, by linarith, ?_, ?_, ?_, hpc_c, ?_, ?_, by linarith, by linarith,
        hc_u, hd_u, he_u, by linarith, by linarith, hpc0, by linarith, hrcp0, hrcm0,
        by linarith, by linarith, hc0, hd0, heinv0⟩, (isBinary_iff p.2).mpr (Or.inr h1)⟩
      · rw [heq, hpd_z]; ring
      · rw [heq, hrdp_z]; linarith
      · rw [heq, hrdm_z]; linarith
      · simpa [h1] using hpc_m
      · simp [h1, hpd_z, hrdp_z]
      · simp [hpd_z, hrdp_z]; linarith

private lemma convex_comb_le {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ u) (hy : y ≤ v) : a * x + b * y ≤ a * u + b * v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_le_const {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  have h := convex_comb_le ha hb hx hy
  have hid : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_comb_add_const {a b c x y : ℝ} (hab : a + b = 1) :
    a * (c + x) + b * (c + y) = c + (a * x + b * y) := by
  calc
    a * (c + x) + b * (c + y) = (a + b) * c + (a * x + b * y) := by ring
    _ = c + (a * x + b * y) := by rw [hab, one_mul]

private lemma convex_birDischargingSlice (P : StorageInvestmentParams) :
    Convex ℝ (birDischargingSlice P) := by
  rintro x ⟨hx1, hx2, hx4, hx5, hxlo, hxhi, hxpdm, hxpdd, hxrdm, hxcu, hxdu, hxeu,
    hxd0, hx60, hx70, hx80, hx90, hx100⟩
    y ⟨hy1, hy2, hy4, hy5, hylo, hyhi, hypdm, hypdd, hyrdm, hycu, hydu, hyeu,
    hyd0, hy60, hy70, hy80, hy90, hy100⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) - (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 2 + b * y 2 = 0; rw [hx2, hy2]; ring
  · change a * x 4 + b * y 4 = 0; rw [hx4, hy4]; ring
  · change a * x 5 + b * y 5 = 0; rw [hx5, hy5]; ring
  · change P.θ * (P.eup₀ + (a * x 10 + b * y 10)) + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ +
      (1 / P.ηd) * (a * x 6 + b * y 6) * P.Δ ≤ a * x 0 + b * y 0
    have h := convex_comb_le ha hb hxlo hylo
    rw [← convex_comb_add_const hab]; linarith
  · change a * x 0 + b * y 0 ≤ P.eup₀ + (a * x 10 + b * y 10)
    have h := convex_comb_le ha hb hxhi hyhi
    rw [← convex_comb_add_const hab]; linarith
  · change (a * x 3 + b * y 3) + (a * x 6 + b * y 6) ≤ P.pd₀ + P.dInvMax
    have h := convex_comb_le_const ha hb hab hxpdm hypdm; linarith
  · change (a * x 3 + b * y 3) + (a * x 6 + b * y 6) ≤ P.pd₀ + (a * x 9 + b * y 9)
    have h := convex_comb_le ha hb hxpdd hypdd
    rw [convex_comb_add_const hab] at h; linarith
  · change a * x 7 + b * y 7 ≤ a * x 3 + b * y 3; exact convex_comb_le ha hb hxrdm hyrdm
  · change a * x 8 + b * y 8 ≤ P.cInvMax; exact convex_comb_le_const ha hb hab hxcu hycu
  · change a * x 9 + b * y 9 ≤ P.dInvMax; exact convex_comb_le_const ha hb hab hxdu hydu
  · change a * x 10 + b * y 10 ≤ P.eInvMax; exact convex_comb_le_const ha hb hab hxeu hyeu
  · change 0 ≤ a * x 3 + b * y 3; positivity
  · change 0 ≤ a * x 6 + b * y 6; positivity
  · change 0 ≤ a * x 7 + b * y 7; positivity
  · change 0 ≤ a * x 8 + b * y 8; positivity
  · change 0 ≤ a * x 9 + b * y 9; positivity
  · change 0 ≤ a * x 10 + b * y 10; positivity

private lemma convex_birChargingSlice (P : StorageInvestmentParams) :
    Convex ℝ (birChargingSlice P) := by
  rintro x ⟨hx1, hx3, hx6, hx7, hxlo, hxhi, hxpcm, hxpcc, hxrcp, hxcu, hxdu, hxeu,
    hxc0, hx40, hx50, hx80, hx90, hx100⟩
    y ⟨hy1, hy3, hy6, hy7, hylo, hyhi, hypcm, hypcc, hyrcp, hycu, hydu, hyeu,
    hyc0, hy40, hy50, hy80, hy90, hy100⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 3 + b * y 3 = 0; rw [hx3, hy3]; ring
  · change a * x 6 + b * y 6 = 0; rw [hx6, hy6]; ring
  · change a * x 7 + b * y 7 = 0; rw [hx7, hy7]; ring
  · change P.θ * (P.eup₀ + (a * x 10 + b * y 10)) ≤ a * x 0 + b * y 0
    have h := convex_comb_le ha hb hxlo hylo
    rw [← convex_comb_add_const hab]; linarith
  · change (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ +
      P.ηc * (a * x 5 + b * y 5) * P.Δ ≤ P.eup₀ + (a * x 10 + b * y 10)
    have h := convex_comb_le ha hb hxhi hyhi
    rw [← convex_comb_add_const hab]; linarith
  · change (a * x 2 + b * y 2) + (a * x 5 + b * y 5) ≤ P.pc₀ + P.cInvMax
    have h := convex_comb_le_const ha hb hab hxpcm hypcm; linarith
  · change (a * x 2 + b * y 2) + (a * x 5 + b * y 5) ≤ P.pc₀ + (a * x 8 + b * y 8)
    have h := convex_comb_le ha hb hxpcc hypcc
    rw [convex_comb_add_const hab] at h; linarith
  · change a * x 4 + b * y 4 ≤ a * x 2 + b * y 2; exact convex_comb_le ha hb hxrcp hyrcp
  · change a * x 8 + b * y 8 ≤ P.cInvMax; exact convex_comb_le_const ha hb hab hxcu hycu
  · change a * x 9 + b * y 9 ≤ P.dInvMax; exact convex_comb_le_const ha hb hab hxdu hydu
  · change a * x 10 + b * y 10 ≤ P.eInvMax; exact convex_comb_le_const ha hb hab hxeu hyeu
  · change 0 ≤ a * x 2 + b * y 2; positivity
  · change 0 ≤ a * x 4 + b * y 4; positivity
  · change 0 ≤ a * x 5 + b * y 5; positivity
  · change 0 ≤ a * x 8 + b * y 8; positivity
  · change 0 ≤ a * x 9 + b * y 9; positivity
  · change 0 ≤ a * x 10 + b * y 10; positivity

private lemma convex_tirLPSet (P : StorageInvestmentParams) : Convex ℝ (tirLPSet P) := by
  rintro p ⟨⟨hp1, hplo, hphi, hpcm, hpcc, hpdm, hpdd, hprcp, hprdm, hpcu, hpdu, hpeu,
    hp0, hp1n, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10⟩, hpfe, hpff, hpδ0, hpδ1⟩
    q ⟨⟨hq1, hqlo, hqhi, hqcm, hqcc, hqdm, hqdd, hqrcp, hqrdm, hqcu, hqdu, hqeu,
    hq0, hq1n, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10⟩, hqfe, hqff, hqδ0, hqδ1⟩
    a b ha hb hab
  have h1m : 1 - (a * p.2 + b * q.2) = a * (1 - p.2) + b * (1 - q.2) := by
    calc
      1 - (a * p.2 + b * q.2) = (a + b) - (a * p.2 + b * q.2) := by rw [hab]
      _ = a * (1 - p.2) + b * (1 - q.2) := by ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change a * p.1 1 + b * q.1 1 =
      (a * p.1 0 + b * q.1 0) + P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ -
        (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ
    rw [hp1, hq1]; ring
  · change P.θ * (P.eup₀ + (a * p.1 10 + b * q.1 10)) +
      (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ +
      (1 / P.ηd) * (a * p.1 6 + b * q.1 6) * P.Δ ≤ a * p.1 0 + b * q.1 0
    have h := convex_comb_le ha hb hplo hqlo
    rw [← convex_comb_add_const hab]; linarith
  · change a * p.1 0 + b * q.1 0 ≤ P.eup₀ + (a * p.1 10 + b * q.1 10) -
      P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ - P.ηc * (a * p.1 5 + b * q.1 5) * P.Δ
    have h := convex_comb_le ha hb hphi hqhi
    rw [← convex_comb_add_const hab]; linarith
  · change (a * p.1 2 + b * q.1 2) + (a * p.1 5 + b * q.1 5) ≤
      (P.pc₀ + P.cInvMax) * (a * p.2 + b * q.2)
    have h := convex_comb_le ha hb hpcm hqcm; linarith
  · change (a * p.1 2 + b * q.1 2) + (a * p.1 5 + b * q.1 5) ≤
      P.pc₀ * (a * p.2 + b * q.2) + (a * p.1 8 + b * q.1 8)
    have h := convex_comb_le ha hb hpcc hqcc; linarith
  · change (a * p.1 3 + b * q.1 3) + (a * p.1 6 + b * q.1 6) ≤
      (P.pd₀ + P.dInvMax) * (1 - (a * p.2 + b * q.2))
    have h := convex_comb_le ha hb hpdm hqdm; rw [h1m]; linarith
  · change (a * p.1 3 + b * q.1 3) + (a * p.1 6 + b * q.1 6) ≤
      P.pd₀ * (1 - (a * p.2 + b * q.2)) + (a * p.1 9 + b * q.1 9)
    have h := convex_comb_le ha hb hpdd hqdd; rw [h1m]; linarith
  · change 0 ≤ (a * p.1 2 + b * q.1 2) - (a * p.1 4 + b * q.1 4)
    have h := convex_comb_le ha hb hprcp hqrcp; linarith
  · change 0 ≤ (a * p.1 3 + b * q.1 3) - (a * p.1 7 + b * q.1 7)
    have h := convex_comb_le ha hb hprdm hqrdm; linarith
  · change a * p.1 8 + b * q.1 8 ≤ P.cInvMax; exact convex_comb_le_const ha hb hab hpcu hqcu
  · change a * p.1 9 + b * q.1 9 ≤ P.dInvMax; exact convex_comb_le_const ha hb hab hpdu hqdu
  · change a * p.1 10 + b * q.1 10 ≤ P.eInvMax; exact convex_comb_le_const ha hb hab hpeu hqeu
  · change 0 ≤ a * p.1 0 + b * q.1 0; positivity
  · change 0 ≤ a * p.1 1 + b * q.1 1; positivity
  · change 0 ≤ a * p.1 2 + b * q.1 2; positivity
  · change 0 ≤ a * p.1 3 + b * q.1 3; positivity
  · change 0 ≤ a * p.1 4 + b * q.1 4; positivity
  · change 0 ≤ a * p.1 5 + b * q.1 5; positivity
  · change 0 ≤ a * p.1 6 + b * q.1 6; positivity
  · change 0 ≤ a * p.1 7 + b * q.1 7; positivity
  · change 0 ≤ a * p.1 8 + b * q.1 8; positivity
  · change 0 ≤ a * p.1 9 + b * q.1 9; positivity
  · change 0 ≤ a * p.1 10 + b * q.1 10; positivity
  · change P.ηc * ((a * p.1 2 + b * q.1 2) + (a * p.1 5 + b * q.1 5)) * P.Δ ≤
      (1 - P.θ) * (P.eup₀ * (a * p.2 + b * q.2) + (a * p.1 10 + b * q.1 10))
    have h := convex_comb_le ha hb hpfe hqfe; linarith
  · change (1 / P.ηd) * ((a * p.1 3 + b * q.1 3) + (a * p.1 6 + b * q.1 6)) * P.Δ ≤
      (1 - P.θ) * (P.eup₀ * (1 - (a * p.2 + b * q.2)) + (a * p.1 10 + b * q.1 10))
    have h := convex_comb_le ha hb hpff hqff; rw [h1m]; linarith
  · change 0 ≤ a * p.2 + b * q.2; positivity
  · change a * p.2 + b * q.2 ≤ 1; exact convex_comb_le_const ha hb hab hpδ1 hqδ1

private lemma tirLP_scaled_decomp {P : StorageInvestmentParams} (hP : P.IsValid)
    {p : (Fin 11 → ℝ) × ℝ} (hp : p ∈ tirLPSet P) (hδ0 : 0 < p.2) (hδ1 : p.2 < 1) :
    ∃ y₀ y₁ : Fin 11 → ℝ, y₀ + y₁ = p.1 ∧
      (1 - p.2)⁻¹ • y₀ ∈ birDischargingSlice P ∧ p.2⁻¹ • y₁ ∈ birChargingSlice P := by
  have hpc_cap := hP.mul_pc_le
  have hpd_cap := hP.div_pd_le
  rcases hP with ⟨heup₀, heInv, hpc₀, hcInv, hpd₀, hdInv, _, hθ1, hηc, _, hηd, _, hΔ, _, _⟩
  have h1mθ : 0 < 1 - P.θ := sub_pos.mpr hθ1
  have h1mδ : 0 < 1 - p.2 := sub_pos.mpr hδ1
  rcases mem_tirLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le,
    hc_u, hd_u, he_u, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩,
    hfe, hff, _, _⟩
  have hc_ex : ∃ c₁ : ℝ,
      0 ≤ c₁ ∧ p.1 8 - P.cInvMax * (1 - p.2) ≤ c₁ ∧ p.1 2 + p.1 5 - P.pc₀ * p.2 ≤ c₁ ∧
      c₁ ≤ P.cInvMax * p.2 ∧ c₁ ≤ p.1 8 ∧ c₁ ≤ p.1 8 := by
    rw [exists_between_triple_iff]
    have h1 : 0 ≤ P.cInvMax * p.2 := mul_nonneg hcInv hδ0.le
    have h3 : 0 ≤ P.cInvMax * (1 - p.2) := mul_nonneg hcInv h1mδ.le
    exact ⟨⟨h1, hc0, hc0⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩⟩
  rcases hc_ex with ⟨c₁, hc1_0, hc1_lb, hc1_cap, hc1_ub, hc1_le, _⟩
  have hd_ex : ∃ d₀ : ℝ,
      0 ≤ d₀ ∧ p.1 9 - P.dInvMax * p.2 ≤ d₀ ∧ p.1 3 + p.1 6 - P.pd₀ * (1 - p.2) ≤ d₀ ∧
      d₀ ≤ P.dInvMax * (1 - p.2) ∧ d₀ ≤ p.1 9 ∧ d₀ ≤ p.1 9 := by
    rw [exists_between_triple_iff]
    have h1 : 0 ≤ P.dInvMax * (1 - p.2) := mul_nonneg hdInv h1mδ.le
    have h3 : 0 ≤ P.dInvMax * p.2 := mul_nonneg hdInv hδ0.le
    exact ⟨⟨h1, hd0, hd0⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩⟩
  rcases hd_ex with ⟨d₀, hd0_0, hd0_lb, hd0_cap, hd0_ub, hd0_le, _⟩
  have hpc_scaled : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) * p.2 := by
    have hm1 := mul_le_mul_of_nonneg_left hpcm (show 0 ≤ P.ηc * P.Δ by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hpc_cap hδ0.le
    linarith
  have hpd_scaled :
      (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (P.eup₀ + P.eInvMax) * (1 - P.θ) * (1 - p.2) := by
    have hm1 := mul_le_mul_of_nonneg_left hpdm (show 0 ≤ (1 / P.ηd) * P.Δ by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hpd_cap h1mδ.le
    linarith
  have hsum_cd : P.ηc * (p.1 2 + p.1 5) * P.Δ + (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤
      (1 - P.θ) * (P.eup₀ + p.1 10) := by linarith [hlo.trans hhi]
  have hev_ex : ∃ ev₁ : ℝ,
      0 ≤ ev₁ ∧ p.1 10 - P.eInvMax * (1 - p.2) ≤ ev₁ ∧
      (P.ηc * (p.1 2 + p.1 5) * P.Δ) / (1 - P.θ) - P.eup₀ * p.2 ≤ ev₁ ∧
      ev₁ ≤ P.eInvMax * p.2 ∧ ev₁ ≤ p.1 10 ∧
      ev₁ ≤ p.1 10 + P.eup₀ * (1 - p.2) -
        ((1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) / (1 - P.θ) := by
    rw [exists_between_triple_iff]
    have hu1 : 0 ≤ P.eInvMax * p.2 := mul_nonneg heInv hδ0.le
    have h_ff_div : ((1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) / (1 - P.θ) ≤
        P.eup₀ * (1 - p.2) + p.1 10 := by rw [div_le_iff₀ h1mθ]; linarith
    have h_fe_div : (P.ηc * (p.1 2 + p.1 5) * P.Δ) / (1 - P.θ) ≤
        P.eup₀ * p.2 + p.1 10 := by rw [div_le_iff₀ h1mθ]; linarith
    have h_pc_div : (P.ηc * (p.1 2 + p.1 5) * P.Δ) / (1 - P.θ) ≤
        (P.eup₀ + P.eInvMax) * p.2 := by rw [div_le_iff₀ h1mθ]; linarith
    have h_pd_div : ((1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) / (1 - P.θ) ≤
        (P.eup₀ + P.eInvMax) * (1 - p.2) := by rw [div_le_iff₀ h1mθ]; linarith
    have h_cd_div : (P.ηc * (p.1 2 + p.1 5) * P.Δ) / (1 - P.θ) +
        ((1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) / (1 - P.θ) ≤ P.eup₀ + p.1 10 := by
      rw [← add_div, div_le_iff₀ h1mθ]; linarith
    have heInv_m : 0 ≤ P.eInvMax * (1 - p.2) := mul_nonneg heInv h1mδ.le
    exact ⟨⟨hu1, heinv0, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩⟩
  rcases hev_ex with ⟨ev₁, hev0, hev_lb, hev_pc, hev_ub, hev_le, hev_pd⟩
  have hpc_ev : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + ev₁) := by
    have hm := (div_le_iff₀ h1mθ).mp (show (P.ηc * (p.1 2 + p.1 5) * P.Δ) / (1 - P.θ) ≤
      P.eup₀ * p.2 + ev₁ by linarith)
    linarith
  have hpd_ev : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤
      (1 - P.θ) * (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) := by
    have hm := (div_le_iff₀ h1mθ).mp (show ((1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) / (1 - P.θ) ≤
      P.eup₀ * (1 - p.2) + (p.1 10 - ev₁) by linarith)
    linarith
  have he1_ex : ∃ e₁ : ℝ,
      P.θ * (P.eup₀ * p.2 + ev₁) ≤ e₁ ∧
      p.1 0 - (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) ≤ e₁ ∧
      e₁ ≤ P.eup₀ * p.2 + ev₁ - P.ηc * (p.1 2 + p.1 5) * P.Δ ∧
      e₁ ≤ p.1 0 - P.θ * (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) -
        (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ := by
    rw [exists_between_pair_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases he1_ex with ⟨e₁, he1a, he1b, he1c, he1d⟩
  let y₀ : Fin 11 → ℝ :=
    mkInvVec (p.1 0 - e₁) ((p.1 0 - e₁) - (1 / P.ηd) * p.1 3 * P.Δ)
      0 (p.1 3) 0 0 (p.1 6) (p.1 7) (p.1 8 - c₁) d₀ (p.1 10 - ev₁)
  let y₁ : Fin 11 → ℝ :=
    mkInvVec e₁ (e₁ + P.ηc * p.1 2 * P.Δ)
      (p.1 2) 0 (p.1 4) (p.1 5) 0 0 c₁ (p.1 9 - d₀) ev₁
  refine ⟨y₀, y₁, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (p.1 0 - e₁) + e₁ = p.1 0; ring
    · change ((p.1 0 - e₁) - (1 / P.ηd) * p.1 3 * P.Δ) + (e₁ + P.ηc * p.1 2 * P.Δ) = p.1 1
      rw [heq]; ring
    · change 0 + p.1 2 = p.1 2; ring
    · change p.1 3 + 0 = p.1 3; ring
    · change 0 + p.1 4 = p.1 4; ring
    · change 0 + p.1 5 = p.1 5; ring
    · change p.1 6 + 0 = p.1 6; ring
    · change p.1 7 + 0 = p.1 7; ring
    · change (p.1 8 - c₁) + c₁ = p.1 8; ring
    · change d₀ + (p.1 9 - d₀) = p.1 9; ring
    · change (p.1 10 - ev₁) + ev₁ = p.1 10; ring
  · have hinv0 : 0 ≤ (1 - p.2)⁻¹ := inv_nonneg.mpr h1mδ.le
    have hmul_cancel (c : ℝ) : (1 - p.2)⁻¹ * (c * (1 - p.2)) = c := by field_simp [h1mδ.ne']
    refine mem_birDischargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 - p.2)⁻¹ * ((p.1 0 - e₁) - (1 / P.ηd) * p.1 3 * P.Δ) =
        (1 - p.2)⁻¹ * (p.1 0 - e₁) - (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 3) * P.Δ; ring
    · change (1 - p.2)⁻¹ * 0 = 0; ring
    · change (1 - p.2)⁻¹ * 0 = 0; ring
    · change (1 - p.2)⁻¹ * 0 = 0; ring
    · change P.θ * (P.eup₀ + (1 - p.2)⁻¹ * (p.1 10 - ev₁)) +
        (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 3) * P.Δ + (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 6) * P.Δ ≤
        (1 - p.2)⁻¹ * (p.1 0 - e₁)
      have hm := mul_le_mul_of_nonneg_left
        (show P.θ * (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) +
            (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ p.1 0 - e₁ by linarith) hinv0
      have hc : (1 - p.2)⁻¹ * (P.θ * (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) +
          (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ) =
          P.θ * (P.eup₀ + (1 - p.2)⁻¹ * (p.1 10 - ev₁)) +
            (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 3) * P.Δ +
            (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 6) * P.Δ := by
        field_simp [h1mδ.ne']; ring
      linarith
    · change (1 - p.2)⁻¹ * (p.1 0 - e₁) ≤ P.eup₀ + (1 - p.2)⁻¹ * (p.1 10 - ev₁)
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 0 - e₁ ≤ P.eup₀ * (1 - p.2) + (p.1 10 - ev₁) by linarith) hinv0
      have hc : (1 - p.2)⁻¹ * (P.eup₀ * (1 - p.2) + (p.1 10 - ev₁)) =
          P.eup₀ + (1 - p.2)⁻¹ * (p.1 10 - ev₁) := by field_simp [h1mδ.ne']
      linarith
    · change (1 - p.2)⁻¹ * p.1 3 + (1 - p.2)⁻¹ * p.1 6 ≤ P.pd₀ + P.dInvMax
      have hm := mul_le_mul_of_nonneg_left hpdm hinv0
      rw [hmul_cancel] at hm; linarith
    · change (1 - p.2)⁻¹ * p.1 3 + (1 - p.2)⁻¹ * p.1 6 ≤ P.pd₀ + (1 - p.2)⁻¹ * d₀
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 3 + p.1 6 ≤ P.pd₀ * (1 - p.2) + d₀ by linarith) hinv0
      have hc : (1 - p.2)⁻¹ * (P.pd₀ * (1 - p.2) + d₀) = P.pd₀ + (1 - p.2)⁻¹ * d₀ := by
        field_simp [h1mδ.ne']
      linarith
    · change (1 - p.2)⁻¹ * p.1 7 ≤ (1 - p.2)⁻¹ * p.1 3
      exact mul_le_mul_of_nonneg_left (by linarith) hinv0
    · change (1 - p.2)⁻¹ * (p.1 8 - c₁) ≤ P.cInvMax
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 8 - c₁ ≤ P.cInvMax * (1 - p.2) by linarith) hinv0
      rw [hmul_cancel] at hm; linarith
    · change (1 - p.2)⁻¹ * d₀ ≤ P.dInvMax
      have hm := mul_le_mul_of_nonneg_left hd0_ub hinv0
      rw [hmul_cancel] at hm; linarith
    · change (1 - p.2)⁻¹ * (p.1 10 - ev₁) ≤ P.eInvMax
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 10 - ev₁ ≤ P.eInvMax * (1 - p.2) by linarith) hinv0
      rw [hmul_cancel] at hm; linarith
    · change 0 ≤ (1 - p.2)⁻¹ * p.1 3; exact mul_nonneg hinv0 hpd0
    · change 0 ≤ (1 - p.2)⁻¹ * p.1 6; exact mul_nonneg hinv0 hrdp0
    · change 0 ≤ (1 - p.2)⁻¹ * p.1 7; exact mul_nonneg hinv0 hrdm0
    · change 0 ≤ (1 - p.2)⁻¹ * (p.1 8 - c₁); exact mul_nonneg hinv0 (sub_nonneg.mpr hc1_le)
    · change 0 ≤ (1 - p.2)⁻¹ * d₀; exact mul_nonneg hinv0 hd0_0
    · change 0 ≤ (1 - p.2)⁻¹ * (p.1 10 - ev₁); exact mul_nonneg hinv0 (sub_nonneg.mpr hev_le)
  · have hinv1 : 0 ≤ p.2⁻¹ := inv_nonneg.mpr hδ0.le
    have hmul_cancel (c : ℝ) : p.2⁻¹ * (c * p.2) = c := by field_simp [hδ0.ne']
    refine mem_birChargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change p.2⁻¹ * (e₁ + P.ηc * p.1 2 * P.Δ) =
        p.2⁻¹ * e₁ + P.ηc * (p.2⁻¹ * p.1 2) * P.Δ; ring
    · change p.2⁻¹ * 0 = 0; ring
    · change p.2⁻¹ * 0 = 0; ring
    · change p.2⁻¹ * 0 = 0; ring
    · change P.θ * (P.eup₀ + p.2⁻¹ * ev₁) ≤ p.2⁻¹ * e₁
      have hm := mul_le_mul_of_nonneg_left he1a hinv1
      have hc : p.2⁻¹ * (P.θ * (P.eup₀ * p.2 + ev₁)) = P.θ * (P.eup₀ + p.2⁻¹ * ev₁) := by
        field_simp [hδ0.ne']
      linarith
    · change p.2⁻¹ * e₁ + P.ηc * (p.2⁻¹ * p.1 2) * P.Δ + P.ηc * (p.2⁻¹ * p.1 5) * P.Δ ≤
        P.eup₀ + p.2⁻¹ * ev₁
      have hm := mul_le_mul_of_nonneg_left
        (show e₁ + P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ P.eup₀ * p.2 + ev₁ by linarith) hinv1
      have hc2 : p.2⁻¹ * (P.eup₀ * p.2 + ev₁) = P.eup₀ + p.2⁻¹ * ev₁ := by field_simp [hδ0.ne']
      linarith
    · change p.2⁻¹ * p.1 2 + p.2⁻¹ * p.1 5 ≤ P.pc₀ + P.cInvMax
      have hm := mul_le_mul_of_nonneg_left hpcm hinv1
      rw [hmul_cancel] at hm; linarith
    · change p.2⁻¹ * p.1 2 + p.2⁻¹ * p.1 5 ≤ P.pc₀ + p.2⁻¹ * c₁
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 2 + p.1 5 ≤ P.pc₀ * p.2 + c₁ by linarith) hinv1
      have hc : p.2⁻¹ * (P.pc₀ * p.2 + c₁) = P.pc₀ + p.2⁻¹ * c₁ := by field_simp [hδ0.ne']
      linarith
    · change p.2⁻¹ * p.1 4 ≤ p.2⁻¹ * p.1 2
      exact mul_le_mul_of_nonneg_left (by linarith) hinv1
    · change p.2⁻¹ * c₁ ≤ P.cInvMax
      have hm := mul_le_mul_of_nonneg_left hc1_ub hinv1
      rw [hmul_cancel] at hm; linarith
    · change p.2⁻¹ * (p.1 9 - d₀) ≤ P.dInvMax
      have hm := mul_le_mul_of_nonneg_left
        (show p.1 9 - d₀ ≤ P.dInvMax * p.2 by linarith) hinv1
      rw [hmul_cancel] at hm; linarith
    · change p.2⁻¹ * ev₁ ≤ P.eInvMax
      have hm := mul_le_mul_of_nonneg_left hev_ub hinv1
      rw [hmul_cancel] at hm; linarith
    · change 0 ≤ p.2⁻¹ * p.1 2; exact mul_nonneg hinv1 hpc0
    · change 0 ≤ p.2⁻¹ * p.1 4; exact mul_nonneg hinv1 hrcp0
    · change 0 ≤ p.2⁻¹ * p.1 5; exact mul_nonneg hinv1 hrcm0
    · change 0 ≤ p.2⁻¹ * c₁; exact mul_nonneg hinv1 hc1_0
    · change 0 ≤ p.2⁻¹ * (p.1 9 - d₀); exact mul_nonneg hinv1 (sub_nonneg.mpr hd0_le)
    · change 0 ≤ p.2⁻¹ * ev₁; exact mul_nonneg hinv1 hev0

/-- For valid storage investment parameters, the single-period repaired Tighter Investment and
operation incl. Reserves LP relaxation equals the convex hull of the single-period BIR-MIP feasible
set. -/
theorem convexHull_birMIPSet_eq_tirLPSet {P : StorageInvestmentParams} (hP : P.IsValid) :
    convexHull ℝ (birMIPSet P) = tirLPSet P := by
  have hP' := hP
  rcases hP with ⟨heup₀, heInv, hpc₀, hcInv, hpd₀, hdInv, hθ0, hθ1, hηc, _, hηd, _, hΔ, _, _⟩
  have h1mθ : 0 < 1 - P.θ := sub_pos.mpr hθ1
  rw [birMIPSet_eq_binaryDisjunction heup₀ hpc₀ hpd₀ hθ0 hηc hηd hΔ]
  have hθ_le : P.θ * P.eup₀ ≤ P.eup₀ := by
    have hm := mul_le_mul_of_nonneg_right hθ1.le heup₀; linarith
  have hne₀ : (birDischargingSlice P).Nonempty := by
    refine ⟨mkInvVec (P.θ * P.eup₀) (P.θ * P.eup₀) 0 0 0 0 0 0 0 0 0, ?_⟩
    simp [hθ_le, add_nonneg hpd₀ hdInv, hpd₀, hcInv, hdInv, heInv]
  have hne₁ : (birChargingSlice P).Nonempty := by
    refine ⟨mkInvVec (P.θ * P.eup₀) (P.θ * P.eup₀) 0 0 0 0 0 0 0 0 0, ?_⟩
    simp [hθ_le, add_nonneg hpc₀ hcInv, hpc₀, hcInv, hdInv, heInv]
  refine convexHull_binaryDisjunction_eq_of_scaled_decomp
    (convex_birDischargingSlice P) (convex_birChargingSlice P) hne₀ hne₁
    (convex_tirLPSet P) ?_ ?_ ?_ ?_ ?_ (fun _ hp hδ0 hδ1 ↦ tirLP_scaled_decomp hP' hp hδ0 hδ1)
  · rintro ⟨x, t⟩ ⟨hx, ht0⟩
    rw [Set.mem_singleton_iff] at ht0
    subst ht0
    dsimp only at hx
    rcases mem_birDischargingSlice_iff.mp hx with
      ⟨hx1, hx2, hx4, hx5, hxlo, hxhi, hxpdm, hxpdd, hxrdm, hxcu, hxdu, hxeu,
        hxd0, hx60, hx70, hx80, hx90, hx100⟩
    have hθ_nn : 0 ≤ P.θ * (P.eup₀ + x 10) := mul_nonneg hθ0 (add_nonneg heup₀ hx100)
    have ht_pd : 0 ≤ (1 / P.ηd) * x 3 * P.Δ := by positivity
    have ht_rdp : 0 ≤ (1 / P.ηd) * x 6 * P.Δ := by positivity
    refine mem_tirLPSet_iff.mpr ⟨⟨?_, hxlo, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith,
      hxcu, hxdu, hxeu, by linarith, by linarith, by linarith, hxd0, by linarith, by linarith,
      hx60, hx70, hx80, hx90, hx100⟩, ?_, ?_, le_rfl, zero_le_one⟩
    · dsimp only; rw [hx1, hx2]; ring
    · dsimp only; simp [hx2, hx5, hxhi]
    · dsimp only; simp [hx2, hx5]
    · dsimp only; simp [hx2, hx5, hx80]
    · dsimp only; simpa using hxpdm
    · dsimp only; simpa using hxpdd
    · dsimp only; rw [hx2, hx5]
      have hprod : 0 ≤ (1 - P.θ) * (P.eup₀ * 0 + x 10) := mul_nonneg h1mθ.le (by linarith)
      linarith
    · dsimp only
      have hsum : (1 / P.ηd) * (x 3 + x 6) * P.Δ =
          (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ := by ring
      have hrhs : (1 - P.θ) * (P.eup₀ * (1 - 0) + x 10) =
          (P.eup₀ + x 10) - P.θ * (P.eup₀ + x 10) := by ring
      linarith
  · rintro ⟨x, t⟩ ⟨hx, ht1⟩
    rw [Set.mem_singleton_iff] at ht1
    subst ht1
    dsimp only at hx
    rcases mem_birChargingSlice_iff.mp hx with
      ⟨hx1, hx3, hx6, hx7, hxlo, hxhi, hxpcm, hxpcc, hxrcp, hxcu, hxdu, hxeu,
        hxc0, hx40, hx50, hx80, hx90, hx100⟩
    have hθ_nn : 0 ≤ P.θ * (P.eup₀ + x 10) := mul_nonneg hθ0 (add_nonneg heup₀ hx100)
    have ht_pc : 0 ≤ P.ηc * x 2 * P.Δ := by positivity
    refine mem_tirLPSet_iff.mpr ⟨⟨?_, ?_, by linarith, ?_, ?_, ?_, ?_, by linarith, by linarith,
      hxcu, hxdu, hxeu, by linarith, by linarith, hxc0, by linarith, hx40, hx50,
      by linarith, by linarith, hx80, hx90, hx100⟩, ?_, ?_, zero_le_one, le_rfl⟩
    · dsimp only; rw [hx1, hx3]; ring
    · dsimp only; simp [hx3, hx6, hxlo]
    · dsimp only; simpa using hxpcm
    · dsimp only; simpa using hxpcc
    · dsimp only; simp [hx3, hx6]
    · dsimp only; simp [hx3, hx6, hx90]
    · dsimp only
      have hsum : P.ηc * (x 2 + x 5) * P.Δ = P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ := by ring
      have hrhs : (1 - P.θ) * (P.eup₀ * 1 + x 10) =
          (P.eup₀ + x 10) - P.θ * (P.eup₀ + x 10) := by ring
      linarith
    · dsimp only; rw [hx3, hx6]
      have hprod : 0 ≤ (1 - P.θ) * (P.eup₀ * (1 - 1) + x 10) := mul_nonneg h1mθ.le (by linarith)
      linarith
  · intro p hp; exact (mem_tirLPSet_iff.mp hp).2.2.2
  · intro p hp h0
    rcases mem_tirLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le,
      hc_u, hd_u, he_u, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩,
      _, _, _, _⟩
    have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpcm
    have hpc_z : p.1 2 = 0 := by linarith
    have hrcm_z : p.1 5 = 0 := by linarith
    have hrcp_z : p.1 4 = 0 := by linarith
    refine mem_birDischargingSlice_iff.mpr ⟨?_, hpc_z, hrcp_z, hrcm_z, hlo, ?_,
      by simpa [h0] using hpdm, by simpa [h0] using hpdd, by linarith, hc_u, hd_u, he_u,
      hpd0, hrdp0, hrdm0, hc0, hd0, heinv0⟩
    · rw [heq, hpc_z]; ring
    · simpa [hpc_z, hrcm_z] using hhi
  · intro p hp h1
    rcases mem_tirLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le,
      hc_u, hd_u, he_u, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩,
      _, _, _, _⟩
    have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpdm
    have hpd_z : p.1 3 = 0 := by linarith
    have hrdp_z : p.1 6 = 0 := by linarith
    have hrdm_z : p.1 7 = 0 := by linarith
    refine mem_birChargingSlice_iff.mpr ⟨?_, hpd_z, hrdp_z, hrdm_z, ?_, by linarith,
      by simpa [h1] using hpcm, by simpa [h1] using hpcc, by linarith, hc_u, hd_u, he_u,
      hpc0, hrcp0, hrcm0, hc0, hd0, heinv0⟩
    · rw [heq, hpd_z]; ring
    · simpa [hpd_z, hrdp_z] using hlo

/-- For valid storage investment parameters, `tirLPSet P` is a tight formulation of `birMIPSet P`.
-/
theorem isTightFormulation_birMIPSet_tirLPSet {P : StorageInvestmentParams} (hP : P.IsValid) :
    IsTightFormulation (birMIPSet P) (tirLPSet P) :=
  isTightFormulation_iff.mpr (convexHull_birMIPSet_eq_tirLPSet hP)

/-- The single-period repaired TIR-MIP and BIR-MIP models have the exact same feasible set. -/
theorem tirMIPSet_eq_birMIPSet {P : StorageInvestmentParams}
    (hpc₀ : 0 ≤ P.pc₀) (hpd₀ : 0 ≤ P.pd₀) (hθ : P.θ < 1)
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    tirMIPSet P = birMIPSet P := by
  ext p
  rw [mem_tirMIPSet_iff, mem_birMIPSet_iff, tirBasePred_iff, birCorePred_iff]
  constructor
  · rintro ⟨⟨heq, hlo, hhi, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le, hc_u, hd_u, he_u,
      he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, _, _, hbin⟩
    have hδ1 : p.2 ≤ 1 := hbin.le_one
    have hδ0 : 0 ≤ p.2 := hbin.nonneg
    have h1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
    have h2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
    have h3 : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
    have h4 : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
    have h5 : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hηc.le) hΔ.le
    have h6 : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΔ.le
    have hpcc' : p.1 2 + p.1 5 ≤ P.pc₀ + p.1 8 := by
      have hm := mul_le_mul_of_nonneg_left hδ1 hpc₀; linarith
    have hpdd' : p.1 3 + p.1 6 ≤ P.pd₀ + p.1 9 := by
      have hm := mul_le_mul_of_nonneg_left (show 1 - p.2 ≤ 1 by linarith) hpd₀; linarith
    exact ⟨⟨heq, by linarith, by linarith, by linarith, by linarith, hpcm, hpcc', hpdm, hpdd',
      hrcp_le, hrdm_le, hc_u, hd_u, he_u, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0,
      hc0, hd0, heinv0⟩, hbin⟩
  · rintro ⟨⟨heq, he0l, he0u, he1l, he1u, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le,
      hc_u, hd_u, he_u, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, hbin⟩
    have h1mθ : 0 < 1 - P.θ := sub_pos.mpr hθ
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpcm
      have hpc_z : p.1 2 = 0 := by linarith
      have hrcm_z : p.1 5 = 0 := by linarith
      have hrcp_z : p.1 4 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ := by rw [heq, hpc_z]; ring
      have he1l' : P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 := by
        simpa [hrcp_z] using he1l
      have hlo' : P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 3 * P.Δ +
          (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 := by linarith
      have hfe' : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) := by
        rw [hpc_z, hrcm_z, h0]
        have hnn : 0 ≤ (1 - P.θ) * (P.eup₀ * 0 + p.1 10) := mul_nonneg h1mθ.le (by linarith)
        linarith
      have hff' : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤
          (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) := by
        rw [h0]
        have hs : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ =
            (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ := by ring
        have hr : (1 - P.θ) * (P.eup₀ * (1 - 0) + p.1 10) =
            (P.eup₀ + p.1 10) - P.θ * (P.eup₀ + p.1 10) := by ring
        linarith
      exact ⟨⟨heq, hlo', by simp [hpc_z, hrcm_z, he0u], hpcm, by simp [h0, hpc_z, hrcm_z, hc0],
        hpdm, by simpa [h0] using hpdd, hrcp_le, hrdm_le, hc_u, hd_u, he_u, he0, he1, hpc0, hpd0,
        hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, hfe', hff', hbin⟩
    · have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpdm
      have hpd_z : p.1 3 = 0 := by linarith
      have hrdp_z : p.1 6 = 0 := by linarith
      have hrdm_z : p.1 7 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ := by rw [heq, hpd_z]; ring
      have he1u' : p.1 1 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 5 * P.Δ := by simpa [hrdm_z] using he1u
      have hhi' : p.1 0 ≤ P.eup₀ + p.1 10 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ := by linarith
      have hfe' : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (1 - P.θ) * (P.eup₀ * p.2 + p.1 10) := by
        rw [h1]
        have hs : P.ηc * (p.1 2 + p.1 5) * P.Δ = P.ηc * p.1 2 * P.Δ + P.ηc * p.1 5 * P.Δ := by ring
        have hr : (1 - P.θ) * (P.eup₀ * 1 + p.1 10) =
            (P.eup₀ + p.1 10) - P.θ * (P.eup₀ + p.1 10) := by ring
        linarith
      have hff' : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤
          (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) := by
        rw [hpd_z, hrdp_z, h1]
        have hnn : 0 ≤ (1 - P.θ) * (P.eup₀ * (1 - 1) + p.1 10) :=
          mul_nonneg h1mθ.le (by linarith)
        linarith
      exact ⟨⟨heq, by simp [hpd_z, hrdp_z, he0l], hhi', hpcm, by simpa [h1] using hpcc,
        hpdm, by simp [h1, hpd_z, hrdp_z, hd0], hrcp_le, hrdm_le, hc_u, hd_u, he_u, he0, he1,
        hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, hfe', hff', hbin⟩

/-- The single-period repaired TIR-LP relaxation is contained in the BIR-LP relaxation. -/
theorem tirLPSet_subset_birLPSet {P : StorageInvestmentParams}
    (hpc₀ : 0 ≤ P.pc₀) (hpd₀ : 0 ≤ P.pd₀) (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    tirLPSet P ⊆ birLPSet P := by
  intro p hp
  rcases mem_tirLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpcm, hpcc, hpdm, hpdd, hrcp_le, hrdm_le,
    hc_u, hd_u, he_u, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩,
    _, _, hδ0, hδ1⟩
  have h1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
  have h2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
  have h3 : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
  have h4 : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
  have h5 : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hηc.le) hΔ.le
  have h6 : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΔ.le
  have hpcc' : p.1 2 + p.1 5 ≤ P.pc₀ + p.1 8 := by
    have hm := mul_le_mul_of_nonneg_left hδ1 hpc₀; linarith
  have hpdd' : p.1 3 + p.1 6 ≤ P.pd₀ + p.1 9 := by
    have hm := mul_le_mul_of_nonneg_left (show 1 - p.2 ≤ 1 by linarith) hpd₀; linarith
  exact mem_birLPSet_iff.mpr ⟨⟨heq, by linarith, by linarith, by linarith, by linarith,
    hpcm, hpcc', hpdm, hpdd', hrcp_le, hrdm_le, hc_u, hd_u, he_u, he0, he1, hpc0, hpd0,
    hrcp0, hrcm0, hrdp0, hrdm0, hc0, hd0, heinv0⟩, hδ0, hδ1⟩

/-- For valid investment parameters with positive maximum total charging and discharging
capacities, the repaired TIR-LP relaxation is strictly tighter than BIR-LP. -/
theorem isTighterFormulation_tirLPSet_birLPSet {P : StorageInvestmentParams}
    (hP : P.IsValid) (hpc : 0 < P.pc₀ + P.cInvMax) (hpd : 0 < P.pd₀ + P.dInvMax) :
    IsTighterFormulation (tirLPSet P) (birLPSet P) := by
  rcases hP with ⟨heup₀, heInv, hpc₀, hcInv, hpd₀, hdInv, _, hθ1, hηc, _, hηd, _, hΔ, _, _⟩
  refine isTighterFormulation_iff.mpr
    ⟨tirLPSet_subset_birLPSet hpc₀ hpd₀ hηc hηd hΔ, fun hsub ↦ ?_⟩
  let α : ℝ := min (P.ηc * (P.pc₀ + P.cInvMax) * P.Δ) ((1 / P.ηd) * (P.pd₀ + P.dInvMax) * P.Δ) / 2
  have hα_pos : 0 < α := half_pos (lt_min (by positivity) (by positivity))
  let pc : ℝ := α / (P.ηc * P.Δ)
  let pd : ℝ := α * P.ηd / P.Δ
  have hpc_nn : 0 ≤ pc := by dsimp [pc]; positivity
  have hpd_nn : 0 ≤ pd := by dsimp [pd]; positivity
  have hpc_eq : P.ηc * pc * P.Δ = α := by dsimp [pc]; field_simp [hηc.ne', hΔ.ne']
  have hpd_eq : (1 / P.ηd) * pd * P.Δ = α := by dsimp [pd]; field_simp [hηd.ne', hΔ.ne']
  have hpc_le : pc ≤ (P.pc₀ + P.cInvMax) * (1 / 2) := by
    have h1 : α ≤ (P.ηc * (P.pc₀ + P.cInvMax) * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [pc]; rw [div_le_iff₀ (mul_pos hηc hΔ)]; linarith
  have hpd_le : pd ≤ (P.pd₀ + P.dInvMax) * (1 - 1 / 2) := by
    have h1 : α ≤ ((1 / P.ηd) * (P.pd₀ + P.dInvMax) * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h1' : α * P.ηd ≤ ((P.pd₀ + P.dInvMax) * P.Δ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hηd.le
      have hc : (1 / P.ηd) * (P.pd₀ + P.dInvMax) * P.Δ / 2 * P.ηd =
          (P.pd₀ + P.dInvMax) * P.Δ / 2 := by field_simp [hηd.ne']
      linarith
    dsimp [pd]; rw [div_le_iff₀ hΔ]; linarith
  let emax : ℝ := P.eup₀ + P.eInvMax
  have hemax_nn : 0 ≤ emax := add_nonneg heup₀ heInv
  have hθ_emax : P.θ * emax ≤ emax := by
    have hm := mul_le_mul_of_nonneg_right hθ1.le hemax_nn; linarith
  have hmem : mkInvPoint emax emax pc pd 0 0 0 0 P.cInvMax P.dInvMax P.eInvMax (1 / 2) ∈
      birLPSet P := by
    refine mem_birLPSet_iff.mpr ⟨?_, by norm_num, by norm_num⟩
    simp only [birCorePred_iff, mkInvPoint_fst, mkInvPoint_snd, mkInvVec_0, mkInvVec_1,
      mkInvVec_2, mkInvVec_3, mkInvVec_4, mkInvVec_5, mkInvVec_6, mkInvVec_7, mkInvVec_8,
      mkInvVec_9, mkInvVec_10]
    refine ⟨by linarith, hθ_emax, le_rfl, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, le_rfl, le_rfl, le_rfl, hemax_nn,
      hemax_nn, hpc_nn, hpd_nn, le_rfl, le_rfl, le_rfl, le_rfl, hcInv, hdInv, heInv⟩
  have htir := (mem_tirLPSet_iff.mp (hsub hmem)).1
  simp only [tirBasePred_iff, mkInvPoint_fst, mkInvVec_0, mkInvVec_2, mkInvVec_5,
    mkInvVec_10] at htir
  linarith [htir.2.2.1, hpc_eq]

/-! ### Greenfield agreement (`eup₀ = 0`) -/

/-- In the Greenfield setting `P.eup₀ = 0`, both the printed and repaired versions of Eq. (6e) and
Eq. (6f) are redundant consequences of Eq. (6a) and Eq. (6b), so `tirPrintedLPSet P` coincides with
`tirLPSet P`. -/
theorem tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero {P : StorageInvestmentParams}
    (heup₀ : P.eup₀ = 0) (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    tirPrintedLPSet P = tirLPSet P := by
  ext p
  rw [mem_tirPrintedLPSet_iff, mem_tirLPSet_iff]
  constructor
  · rintro ⟨hbase, _, _, hδ0, hδ1⟩
    rcases tirBasePred_iff.mp hbase with ⟨_, hlo, hhi, _, _, _, _, _, _, _, _, _, _, _,
      hpc0, hpd0, _, hrcm0, hrdp0, _, _, _, _⟩
    have ht_pc : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
    have ht_rcm : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
    have ht_pd : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
    have ht_rdp : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
    have hcomb : P.θ * (P.eup₀ + p.1 10) + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤
        P.eup₀ + p.1 10 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ := hlo.trans hhi
    rw [heup₀] at hcomb ⊢
    have hs1 : P.ηc * (p.1 2 + p.1 5) * P.Δ = P.ηc * p.1 2 * P.Δ + P.ηc * p.1 5 * P.Δ := by ring
    have hs2 : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ =
        (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ := by ring
    have hr1 : (1 - P.θ) * (0 * p.2 + p.1 10) = p.1 10 - P.θ * (0 + p.1 10) := by ring
    have hr2 : (1 - P.θ) * (0 * (1 - p.2) + p.1 10) = p.1 10 - P.θ * (0 + p.1 10) := by ring
    exact ⟨hbase, by linarith, by linarith, hδ0, hδ1⟩
  · rintro ⟨hbase, hfe, hff, hδ0, hδ1⟩
    rcases tirBasePred_iff.mp hbase with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrcm0, hrdp0, _, _, _, _⟩
    have ht_rcm : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
    have ht_rdp : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
    rw [heup₀] at hfe hff ⊢
    have hs1 : P.ηc * (p.1 2 + p.1 5) * P.Δ = P.ηc * p.1 2 * P.Δ + P.ηc * p.1 5 * P.Δ := by ring
    have hs2 : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ =
        (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ := by ring
    have hr : (1 - P.θ) * (0 * (1 - p.2) + p.1 10) = (1 - P.θ) * (0 * p.2 + p.1 10) := by ring
    exact ⟨hbase, by linarith, by linarith, hδ0, hδ1⟩

/-- In the Greenfield setting `P.eup₀ = 0` under valid parameters, the literally printed TIR-LP
relaxation equals `convexHull ℝ (birMIPSet P)`. -/
theorem convexHull_birMIPSet_eq_tirPrintedLPSet_of_eup0_eq_zero {P : StorageInvestmentParams}
    (hP : P.IsValid) (heup₀ : P.eup₀ = 0) :
    convexHull ℝ (birMIPSet P) = tirPrintedLPSet P := by
  have hP' := hP
  rcases hP with ⟨_, _, _, _, _, _, _, _, hηc, _, hηd, _, hΔ, _, _⟩
  rw [tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero heup₀ hηc hηd hΔ]
  exact convexHull_birMIPSet_eq_tirLPSet hP'

/-! ### Multi-period storage investment models -/

/-- State, operational, static investment `(c̄, d̄, ē)`, and indicator trajectory over `T` time
periods. -/
abbrev InvTrajectory (T : ℕ) :=
  (Fin (T + 1) → ℝ) × (Fin T → Fin 6 → ℝ) × (Fin 3 → ℝ) × (Fin T → ℝ)

/-- Extracts the single-period 11-vector and indicator for period `t` of an investment trajectory.
-/
def InvTrajectory.periodPoint {T : ℕ} (x : InvTrajectory T) (t : Fin T) : (Fin 11 → ℝ) × ℝ :=
  mkInvPoint (x.1 t.castSucc) (x.1 t.succ)
    (x.2.1 t 0) (x.2.1 t 1) (x.2.1 t 2) (x.2.1 t 3) (x.2.1 t 4) (x.2.1 t 5)
    (x.2.2.1 0) (x.2.2.1 1) (x.2.2.1 2) (x.2.2.2 t)

lemma InvTrajectory.periodPoint_def {T : ℕ} (x : InvTrajectory T) (t : Fin T) :
    x.periodPoint t =
      mkInvPoint (x.1 t.castSucc) (x.1 t.succ)
        (x.2.1 t 0) (x.2.1 t 1) (x.2.1 t 2) (x.2.1 t 3) (x.2.1 t 4) (x.2.1 t 5)
        (x.2.2.1 0) (x.2.2.1 1) (x.2.2.1 2) (x.2.2.2 t) :=
  rfl

/-- Shared initial-state and investment-capacity bounds for multi-period investment models. -/
def invInitBounds (P : StorageInvestmentParams) {T : ℕ} (x : InvTrajectory T) : Prop :=
  P.θ * (P.eup₀ + x.2.2.1 2) ≤ x.1 0 ∧ x.1 0 ≤ P.eup₀ + x.2.2.1 2 ∧
  0 ≤ x.2.2.1 0 ∧ x.2.2.1 0 ≤ P.cInvMax ∧
  0 ≤ x.2.2.1 1 ∧ x.2.2.1 1 ≤ P.dInvMax ∧
  0 ≤ x.2.2.1 2 ∧ x.2.2.1 2 ≤ P.eInvMax

lemma invInitBounds_def (P : StorageInvestmentParams) {T : ℕ} (x : InvTrajectory T) :
    invInitBounds P x =
      (P.θ * (P.eup₀ + x.2.2.1 2) ≤ x.1 0 ∧ x.1 0 ≤ P.eup₀ + x.2.2.1 2 ∧
      0 ≤ x.2.2.1 0 ∧ x.2.2.1 0 ≤ P.cInvMax ∧
      0 ≤ x.2.2.1 1 ∧ x.2.2.1 1 ≤ P.dInvMax ∧
      0 ≤ x.2.2.1 2 ∧ x.2.2.1 2 ≤ P.eInvMax) :=
  rfl

@[simp, grind =]
lemma invInitBounds_iff {P : StorageInvestmentParams} {T : ℕ} {x : InvTrajectory T} :
    invInitBounds P x ↔
      P.θ * (P.eup₀ + x.2.2.1 2) ≤ x.1 0 ∧ x.1 0 ≤ P.eup₀ + x.2.2.1 2 ∧
      0 ≤ x.2.2.1 0 ∧ x.2.2.1 0 ≤ P.cInvMax ∧
      0 ≤ x.2.2.1 1 ∧ x.2.2.1 1 ≤ P.dInvMax ∧
      0 ≤ x.2.2.1 2 ∧ x.2.2.1 2 ≤ P.eInvMax :=
  Iff.rfl

/-- Feasible set of the `T`-period Basic Investment and operation incl. Reserves MIP (BIR-MIP)
model. -/
def birMultiMIPSet (P : StorageInvestmentParams) (T : ℕ) : Set (InvTrajectory T) :=
  {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birMIPSet P}

lemma birMultiMIPSet_def (P : StorageInvestmentParams) (T : ℕ) :
    birMultiMIPSet P T = {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birMIPSet P} :=
  rfl

@[simp, grind =]
lemma mem_birMultiMIPSet_iff {P : StorageInvestmentParams} {T : ℕ} {x : InvTrajectory T} :
    x ∈ birMultiMIPSet P T ↔ invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birMIPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period Basic Investment and operation incl. Reserves LP relaxation
(BIR-LP). -/
def birMultiLPSet (P : StorageInvestmentParams) (T : ℕ) : Set (InvTrajectory T) :=
  {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birLPSet P}

lemma birMultiLPSet_def (P : StorageInvestmentParams) (T : ℕ) :
    birMultiLPSet P T = {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birLPSet P} :=
  rfl

@[simp, grind =]
lemma mem_birMultiLPSet_iff {P : StorageInvestmentParams} {T : ℕ} {x : InvTrajectory T} :
    x ∈ birMultiLPSet P T ↔ invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ birLPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period repaired Tighter Investment and operation incl. Reserves MIP
(TIR-MIP) model. -/
def tirMultiMIPSet (P : StorageInvestmentParams) (T : ℕ) : Set (InvTrajectory T) :=
  {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirMIPSet P}

lemma tirMultiMIPSet_def (P : StorageInvestmentParams) (T : ℕ) :
    tirMultiMIPSet P T = {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirMIPSet P} :=
  rfl

@[simp, grind =]
lemma mem_tirMultiMIPSet_iff {P : StorageInvestmentParams} {T : ℕ} {x : InvTrajectory T} :
    x ∈ tirMultiMIPSet P T ↔ invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirMIPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period repaired Tighter Investment and operation incl. Reserves LP
relaxation (TIR-LP). -/
def tirMultiLPSet (P : StorageInvestmentParams) (T : ℕ) : Set (InvTrajectory T) :=
  {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirLPSet P}

lemma tirMultiLPSet_def (P : StorageInvestmentParams) (T : ℕ) :
    tirMultiLPSet P T = {x | invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirLPSet P} :=
  rfl

@[simp, grind =]
lemma mem_tirMultiLPSet_iff {P : StorageInvestmentParams} {T : ℕ} {x : InvTrajectory T} :
    x ∈ tirMultiLPSet P T ↔ invInitBounds P x ∧ ∀ t : Fin T, x.periodPoint t ∈ tirLPSet P :=
  Iff.rfl

/-- The multi-period repaired TIR-MIP and BIR-MIP models have the exact same feasible set. -/
theorem tirMultiMIPSet_eq_birMultiMIPSet {P : StorageInvestmentParams} {T : ℕ}
    (hpc₀ : 0 ≤ P.pc₀) (hpd₀ : 0 ≤ P.pd₀) (hθ : P.θ < 1)
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    tirMultiMIPSet P T = birMultiMIPSet P T := by
  ext x
  simp [tirMIPSet_eq_birMIPSet hpc₀ hpd₀ hθ hηc hηd hΔ]

/-- The multi-period repaired TIR-LP relaxation is contained in the multi-period BIR-LP
relaxation. -/
theorem tirMultiLPSet_subset_birMultiLPSet {P : StorageInvestmentParams} {T : ℕ}
    (hpc₀ : 0 ≤ P.pc₀) (hpd₀ : 0 ≤ P.pd₀) (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    tirMultiLPSet P T ⊆ birMultiLPSet P T := by
  intro x hx
  rcases mem_tirMultiLPSet_iff.mp hx with ⟨hi, ht⟩
  exact mem_birMultiLPSet_iff.mpr ⟨hi, fun t ↦ tirLPSet_subset_birLPSet hpc₀ hpd₀ hηc hηd hΔ (ht t)⟩

/-! ### Standing-assumption counterexamples to the literally printed Eq. (6e)–(6f) -/

/-- Non-degenerate standing-assumption-compliant parameter set with positive initial capacity
`eup₀ = 2`: `eInvMax = 10`, `pc₀ = 1`, `cInvMax = 5`, `pd₀ = 1`, `dInvMax = 5`, `θ = 1/4`,
`ηc = ηd = Δ = 1`. -/
noncomputable def invCounterexampleParams : StorageInvestmentParams :=
  ⟨2, 10, 1, 5, 1, 5, 1 / 4, 1, 1, 1⟩

lemma invCounterexampleParams_def :
    invCounterexampleParams = ⟨2, 10, 1, 5, 1, 5, 1 / 4, 1, 1, 1⟩ := rfl

/-- `invCounterexampleParams` satisfies all standing parameter validity requirements. -/
theorem invCounterexampleParams_isValid : invCounterexampleParams.IsValid := by
  rw [StorageInvestmentParams.isValid_iff, invCounterexampleParams_def]
  norm_num

/-- Discrepancy 1 (`δ_t` vs `1 - δ_t` in Eq. (6f)): on `invCounterexampleParams`, the binary
discharging solution `mkInvPoint 2 1 0 1 0 0 0 0 0 1 0 0` belongs to `birMIPSet` (and hence to
`convexHull ℝ (birMIPSet invCounterexampleParams)`), yet is excluded from both
`tirPrintedMIPSet` and `tirPrintedLPSet`. -/
theorem not_birMIPSet_subset_tirPrintedLPSet :
    let p := mkInvPoint 2 1 0 1 0 0 0 0 0 1 0 0
    p ∈ birMIPSet invCounterexampleParams ∧
      p ∉ tirPrintedMIPSet invCounterexampleParams ∧
      p ∉ tirPrintedLPSet invCounterexampleParams := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_birMIPSet_iff, birCorePred_iff, invCounterexampleParams_def, isBinary_iff]
    norm_num
  · rw [mem_tirPrintedMIPSet_iff, tirBasePred_iff, invCounterexampleParams_def, isBinary_iff]
    norm_num
  · rw [mem_tirPrintedLPSet_iff, tirBasePred_iff, invCounterexampleParams_def]
    norm_num

/-- On `invCounterexampleParams`, `convexHull ℝ (birMIPSet invCounterexampleParams)` does not equal
the literally printed `tirPrintedLPSet invCounterexampleParams`. -/
theorem convexHull_birMIPSet_ne_tirPrintedLPSet :
    convexHull ℝ (birMIPSet invCounterexampleParams) ≠
      tirPrintedLPSet invCounterexampleParams := by
  intro heq
  rcases not_birMIPSet_subset_tirPrintedLPSet with ⟨hmem, _, hnot⟩
  exact hnot (heq ▸ subset_convexHull ℝ (birMIPSet invCounterexampleParams) hmem)

/-- Discrepancy 2 (omission of reserve terms `r^{C-}_t` and `r^{D+}_t` in Eq. (6e)–(6f)): on
`invCounterexampleParams`, the fractional reserve schedule
`mkInvPoint 1 1 0 0 0 1 0 0 1 0 0 (1/2)` belongs to `tirPrintedLPSet` (and also satisfies the
`1 - δ_t` variant `(1 / ηd) * pd * Δ ≤ (1 - θ) * (eup₀ * (1 - δ) + ē)`), yet lies strictly outside
`convexHull ℝ (birMIPSet invCounterexampleParams)`. -/
theorem exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet :
    let P := invCounterexampleParams
    let p := mkInvPoint 1 1 0 0 0 1 0 0 1 0 0 (1 / 2)
    p ∈ tirPrintedLPSet P ∧
      (1 / P.ηd) * p.1 3 * P.Δ ≤ (1 - P.θ) * (P.eup₀ * (1 - p.2) + p.1 10) ∧
      p ∉ convexHull ℝ (birMIPSet P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_tirPrintedLPSet_iff, tirBasePred_iff, invCounterexampleParams_def]
    norm_num
  · simp [invCounterexampleParams_def]
    norm_num
  · rw [convexHull_birMIPSet_eq_tirLPSet invCounterexampleParams_isValid]
    rw [mem_tirLPSet_iff, tirBasePred_iff, invCounterexampleParams_def]
    norm_num

end Papers.arxiv_2411_17484
