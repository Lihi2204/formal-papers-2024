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
# Tight MIP Formulations for Storage Operation Including Reserves

This module formalizes the basic and tighter mixed-integer linear programming (MIP) formulations
for optimal energy storage operation including limited up/down spinning reserves, their linear
programming (LP) relaxations, the single-period convex hull theorem via Balas disjunctive
programming and Fourier–Motzkin elimination, the multi-period extensions, and the flexible-reserve
comparison and efficiency-mismatch counterexamples.

## Main declarations

- **Parameters & validity**: `Papers.arxiv_2411_17484.StorageReserveParams`,
  `Papers.arxiv_2411_17484.StorageReserveParams.IsValid`.
- **Single-period limited-reserve models**: `Papers.arxiv_2411_17484.mkResVec`,
  `Papers.arxiv_2411_17484.mkResPoint`, `Papers.arxiv_2411_17484.borMIPSet`,
  `Papers.arxiv_2411_17484.borLPSet`, `Papers.arxiv_2411_17484.torMIPSet`,
  `Papers.arxiv_2411_17484.torLPSet`, `Papers.arxiv_2411_17484.borDischargingSlice`,
  `Papers.arxiv_2411_17484.borChargingSlice`.
- **Convex hull & tightening**: `Papers.arxiv_2411_17484.borMIPSet_eq_binaryDisjunction`,
  `Papers.arxiv_2411_17484.convexHull_borMIPSet_eq_torLPSet`,
  `Papers.arxiv_2411_17484.isTightFormulation_borMIPSet_torLPSet`,
  `Papers.arxiv_2411_17484.torMIPSet_eq_borMIPSet`,
  `Papers.arxiv_2411_17484.torLPSet_subset_borLPSet`,
  `Papers.arxiv_2411_17484.isTighterFormulation_torLPSet_borLPSet`.
- **Multi-period limited-reserve models**: `Papers.arxiv_2411_17484.ResTrajectory`,
  `Papers.arxiv_2411_17484.borMultiMIPSet`, `Papers.arxiv_2411_17484.borMultiLPSet`,
  `Papers.arxiv_2411_17484.torMultiMIPSet`, `Papers.arxiv_2411_17484.torMultiLPSet`,
  `Papers.arxiv_2411_17484.torMultiMIPSet_eq_borMultiMIPSet`,
  `Papers.arxiv_2411_17484.torMultiLPSet_subset_borMultiLPSet`.
- **Flexible-reserve model & comparison examples**: `Papers.arxiv_2411_17484.mkFlexResVec`,
  `Papers.arxiv_2411_17484.mkFlexResPoint`, `Papers.arxiv_2411_17484.bofMIPSet`,
  `Papers.arxiv_2411_17484.borMIP_discharging_reserve_bounds`,
  `Papers.arxiv_2411_17484.bofMIP_admits_flexible_down_reserve`,
  `Papers.arxiv_2411_17484.bofMIP_overestimates_down_reserve`.

## Source correspondence

Corresponds to `arXiv:2411.17484v3`:

- Section II-B, Eq. (2) (`BOR-MIP`): `StorageReserveParams`, `borMIPSet`, `borLPSet`,
  `borMultiMIPSet`, `borMultiLPSet`.
- Section III-A (standing parameter assumptions): `StorageReserveParams.IsValid`.
- Section III-C, Eq. (5) (`TOR-MIP`), Theorem 2: `torMIPSet`, `torLPSet`, `borDischargingSlice`,
  `borChargingSlice`, `borMIPSet_eq_binaryDisjunction`, `convexHull_borMIPSet_eq_torLPSet`,
  `isTightFormulation_borMIPSet_torLPSet`, `torMIPSet_eq_borMIPSet`, `torLPSet_subset_borLPSet`,
  `isTighterFormulation_torLPSet_borLPSet`, `torMultiMIPSet`, `torMultiLPSet`,
  `torMultiMIPSet_eq_borMultiMIPSet`, `torMultiLPSet_subset_borMultiLPSet`.
- Appendix C (`BOF-MIP` and reserve-flexibility examples): `bofMIPSet`,
  `borMIP_discharging_reserve_bounds`, `bofMIP_admits_flexible_down_reserve`,
  `bofMIP_overestimates_down_reserve`.
-/

@[expose] public section

namespace Optimization
end Optimization

open Optimization

namespace Papers.arxiv_2411_17484

/-! ### Storage reserve parameters -/

/-- Parameters of a single storage unit for operation models including up and down reserves. -/
@[ext]
structure StorageReserveParams where
  /-- Minimum storage capacity $\underline{E}$. -/
  elow : ℝ
  /-- Maximum storage capacity $\overline{E}$. -/
  eup : ℝ
  /-- Maximum charging capacity $\overline{P^{\mathrm{C}}}$. -/
  pcMax : ℝ
  /-- Maximum discharging capacity $\overline{P^{\mathrm{D}}}$. -/
  pdMax : ℝ
  /-- Maximum up-reserve capacity $R^+$. -/
  rPlusMax : ℝ
  /-- Maximum down-reserve capacity $R^-$. -/
  rMinusMax : ℝ
  /-- Charging efficiency $\eta^{\mathrm{C}}$. -/
  ηc : ℝ
  /-- Discharging efficiency $\eta^{\mathrm{D}}$. -/
  ηd : ℝ
  /-- Duration $\Delta$ of one time period. -/
  Δ : ℝ

/-- Standing parameter validity requirements under which the single-period tighter reserve LP
relaxation equals the convex hull of the basic reserve MIP set. -/
def StorageReserveParams.IsValid (P : StorageReserveParams) : Prop :=
  0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
    0 ≤ P.rPlusMax ∧ 0 ≤ P.rMinusMax ∧
    0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
    P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
    P.rMinusMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
    P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ ∧
    P.rPlusMax ≤ P.ηd * (P.eup - P.elow) / P.Δ

/-- Definitional equality for `StorageReserveParams.IsValid`. -/
lemma StorageReserveParams.isValid_def (P : StorageReserveParams) :
    P.IsValid =
      (0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
        0 ≤ P.rPlusMax ∧ 0 ≤ P.rMinusMax ∧
        0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.rMinusMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ ∧
        P.rPlusMax ≤ P.ηd * (P.eup - P.elow) / P.Δ) :=
  rfl

/-- Characterization of `StorageReserveParams.IsValid`. -/
@[simp, grind =]
lemma StorageReserveParams.isValid_iff (P : StorageReserveParams) :
    P.IsValid ↔
      0 ≤ P.elow ∧ P.elow < P.eup ∧ 0 ≤ P.pcMax ∧ 0 ≤ P.pdMax ∧
        0 ≤ P.rPlusMax ∧ 0 ≤ P.rMinusMax ∧
        0 < P.ηc ∧ P.ηc ≤ 1 ∧ 0 < P.ηd ∧ P.ηd ≤ 1 ∧ 0 < P.Δ ∧
        P.pcMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.rMinusMax ≤ (P.eup - P.elow) / (P.ηc * P.Δ) ∧
        P.pdMax ≤ P.ηd * (P.eup - P.elow) / P.Δ ∧
        P.rPlusMax ≤ P.ηd * (P.eup - P.elow) / P.Δ :=
  Iff.rfl

private lemma StorageReserveParams.IsValid.mul_pcMax_le {P : StorageReserveParams}
    (hP : P.IsValid) : P.ηc * P.pcMax * P.Δ ≤ P.eup - P.elow := by
  rcases hP with ⟨_, _, _, _, _, _, hηc, _, _, _, hΔ, hpc, _, _, _⟩
  have h1 := (le_div_iff₀ (mul_pos hηc hΔ)).mp hpc
  linarith

private lemma StorageReserveParams.IsValid.div_pdMax_le {P : StorageReserveParams}
    (hP : P.IsValid) : (1 / P.ηd) * P.pdMax * P.Δ ≤ P.eup - P.elow := by
  rcases hP with ⟨_, _, _, _, _, _, _, _, hηd, _, hΔ, _, _, hpd, _⟩
  have h1 := (le_div_iff₀ hΔ).mp hpd
  have h2 : P.pdMax * P.Δ / P.ηd ≤ P.eup - P.elow := by
    rw [div_le_iff₀ hηd]
    linarith
  have h3 : (1 / P.ηd) * P.pdMax * P.Δ = P.pdMax * P.Δ / P.ηd := by ring
  linarith

/-! ### Single-period limited-reserve storage models -/

/-- Continuous variable vector
`(e_{t-1}, e_t, p^C_t, p^D_t, r^{C+}_t, r^{C-}_t, r^{D+}_t, r^{D-}_t, r^-_t, r^+_t)` in
`Fin 10 → ℝ` for one period. -/
def mkResVec (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) : Fin 10 → ℝ :=
  ![e₀, e₁, pc, pd, rcp, rcm, rdp, rdm, rm, rp]

/-- Definitional equality for `mkResVec`. -/
lemma mkResVec_def (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp =
      ![e₀, e₁, pc, pd, rcp, rcm, rdp, rdm, rm, rp] :=
  rfl

@[simp, grind =] lemma mkResVec_0 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 0 = e₀ := rfl
@[simp, grind =] lemma mkResVec_1 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 1 = e₁ := rfl
@[simp, grind =] lemma mkResVec_2 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 2 = pc := rfl
@[simp, grind =] lemma mkResVec_3 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 3 = pd := rfl
@[simp, grind =] lemma mkResVec_4 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 4 = rcp := rfl
@[simp, grind =] lemma mkResVec_5 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 5 = rcm := rfl
@[simp, grind =] lemma mkResVec_6 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 6 = rdp := rfl
@[simp, grind =] lemma mkResVec_7 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 7 = rdm := rfl
@[simp, grind =] lemma mkResVec_8 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 8 = rm := rfl
@[simp, grind =] lemma mkResVec_9 (e₀ e₁ pc pd rcp rcm rdp rdm rm rp : ℝ) :
    mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp 9 = rp := rfl

/-- Single-period reserve operation point in `(Fin 10 → ℝ) × ℝ`. -/
def mkResPoint (e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ : ℝ) : (Fin 10 → ℝ) × ℝ :=
  (mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp, δ)

/-- Definitional equality for `mkResPoint`. -/
lemma mkResPoint_def (e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ : ℝ) :
    mkResPoint e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ =
      (mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp, δ) :=
  rfl

@[simp, grind =]
lemma mkResPoint_fst (e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ : ℝ) :
    (mkResPoint e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ).1 =
      mkResVec e₀ e₁ pc pd rcp rcm rdp rdm rm rp :=
  rfl

@[simp, grind =]
lemma mkResPoint_snd (e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ : ℝ) :
    (mkResPoint e₀ e₁ pc pd rcp rcm rdp rdm rm rp δ).2 = δ :=
  rfl

/-- Shared continuous linear constraints of the single-period Basic Operation incl. Reserves
(BOR) model, excluding the domain constraint on `δ`. -/
def borCorePred (P : StorageReserveParams) (p : (Fin 10 → ℝ) × ℝ) : Prop :=
  p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
  P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
  P.elow + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
  p.1 1 ≤ P.eup - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
  p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
  p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
  0 ≤ p.1 2 - p.1 4 ∧
  0 ≤ p.1 3 - p.1 7 ∧
  p.1 8 = p.1 5 + p.1 7 ∧ p.1 8 ≤ P.rMinusMax ∧
  p.1 9 = p.1 4 + p.1 6 ∧ p.1 9 ≤ P.rPlusMax ∧
  0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
  0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7

/-- Definitional equality for `borCorePred`. -/
lemma borCorePred_def (P : StorageReserveParams) (p : (Fin 10 → ℝ) × ℝ) :
    borCorePred P p =
      (p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
      P.elow + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
      p.1 1 ≤ P.eup - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
      p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
      p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 2 - p.1 4 ∧
      0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 = p.1 5 + p.1 7 ∧ p.1 8 ≤ P.rMinusMax ∧
      p.1 9 = p.1 4 + p.1 6 ∧ p.1 9 ≤ P.rPlusMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7) :=
  rfl

/-- Characterization of `borCorePred`. -/
@[simp, grind =]
lemma borCorePred_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    borCorePred P p ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
      P.elow + P.ηc * p.1 4 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 ∧
      p.1 1 ≤ P.eup - P.ηc * p.1 5 * P.Δ - (1 / P.ηd) * p.1 7 * P.Δ ∧
      p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
      p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 2 - p.1 4 ∧
      0 ≤ p.1 3 - p.1 7 ∧
      p.1 8 = p.1 5 + p.1 7 ∧ p.1 8 ≤ P.rMinusMax ∧
      p.1 9 = p.1 4 + p.1 6 ∧ p.1 9 ≤ P.rPlusMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7 :=
  Iff.rfl

/-- Feasible set of the single-period Basic Operation incl. Reserves MIP (BOR-MIP) model. -/
def borMIPSet (P : StorageReserveParams) : Set ((Fin 10 → ℝ) × ℝ) :=
  {p | borCorePred P p ∧ IsBinary p.2}

/-- Definitional equality for `borMIPSet`. -/
lemma borMIPSet_def (P : StorageReserveParams) :
    borMIPSet P = {p | borCorePred P p ∧ IsBinary p.2} :=
  rfl

/-- Membership characterization for `borMIPSet`. -/
@[simp, grind =]
lemma mem_borMIPSet_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    p ∈ borMIPSet P ↔ borCorePred P p ∧ IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the single-period Basic Operation incl. Reserves LP relaxation (BOR-LP). -/
def borLPSet (P : StorageReserveParams) : Set ((Fin 10 → ℝ) × ℝ) :=
  {p | borCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional equality for `borLPSet`. -/
lemma borLPSet_def (P : StorageReserveParams) :
    borLPSet P = {p | borCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

/-- Membership characterization for `borLPSet`. -/
@[simp, grind =]
lemma mem_borLPSet_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    p ∈ borLPSet P ↔ borCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-- Shared continuous linear constraints of the single-period Tighter Operation incl. Reserves
(TOR) model, excluding the domain constraint on `δ`. -/
def torCorePred (P : StorageReserveParams) (p : (Fin 10 → ℝ) × ℝ) : Prop :=
  p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
  P.elow + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
  p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
  p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
  p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
  0 ≤ p.1 2 - p.1 4 ∧
  0 ≤ p.1 3 - p.1 7 ∧
  p.1 5 ≤ P.rMinusMax * p.2 ∧
  p.1 7 ≤ P.rMinusMax * (1 - p.2) ∧
  p.1 4 ≤ P.rPlusMax * p.2 ∧
  p.1 6 ≤ P.rPlusMax * (1 - p.2) ∧
  p.1 8 = p.1 5 + p.1 7 ∧
  p.1 9 = p.1 4 + p.1 6 ∧
  0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
  0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7

/-- Definitional equality for `torCorePred`. -/
lemma torCorePred_def (P : StorageReserveParams) (p : (Fin 10 → ℝ) × ℝ) :
    torCorePred P p =
      (p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
      p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
      p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 2 - p.1 4 ∧
      0 ≤ p.1 3 - p.1 7 ∧
      p.1 5 ≤ P.rMinusMax * p.2 ∧
      p.1 7 ≤ P.rMinusMax * (1 - p.2) ∧
      p.1 4 ≤ P.rPlusMax * p.2 ∧
      p.1 6 ≤ P.rPlusMax * (1 - p.2) ∧
      p.1 8 = p.1 5 + p.1 7 ∧
      p.1 9 = p.1 4 + p.1 6 ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7) :=
  rfl

/-- Characterization of `torCorePred`. -/
@[simp, grind =]
lemma torCorePred_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    torCorePred P p ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 0 ∧
      p.1 0 ≤ P.eup - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
      p.1 2 + p.1 5 ≤ P.pcMax * p.2 ∧
      p.1 3 + p.1 6 ≤ P.pdMax * (1 - p.2) ∧
      0 ≤ p.1 2 - p.1 4 ∧
      0 ≤ p.1 3 - p.1 7 ∧
      p.1 5 ≤ P.rMinusMax * p.2 ∧
      p.1 7 ≤ P.rMinusMax * (1 - p.2) ∧
      p.1 4 ≤ P.rPlusMax * p.2 ∧
      p.1 6 ≤ P.rPlusMax * (1 - p.2) ∧
      p.1 8 = p.1 5 + p.1 7 ∧
      p.1 9 = p.1 4 + p.1 6 ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧
      0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧ 0 ≤ p.1 6 ∧ 0 ≤ p.1 7 :=
  Iff.rfl

/-- Feasible set of the single-period Tighter Operation incl. Reserves MIP (TOR-MIP) model. -/
def torMIPSet (P : StorageReserveParams) : Set ((Fin 10 → ℝ) × ℝ) :=
  {p | torCorePred P p ∧ IsBinary p.2}

/-- Definitional equality for `torMIPSet`. -/
lemma torMIPSet_def (P : StorageReserveParams) :
    torMIPSet P = {p | torCorePred P p ∧ IsBinary p.2} :=
  rfl

/-- Membership characterization for `torMIPSet`. -/
@[simp, grind =]
lemma mem_torMIPSet_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    p ∈ torMIPSet P ↔ torCorePred P p ∧ IsBinary p.2 :=
  Iff.rfl

/-- Feasible set of the single-period Tighter Operation incl. Reserves LP relaxation (TOR-LP). -/
def torLPSet (P : StorageReserveParams) : Set ((Fin 10 → ℝ) × ℝ) :=
  {p | torCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional equality for `torLPSet`. -/
lemma torLPSet_def (P : StorageReserveParams) :
    torLPSet P = {p | torCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} :=
  rfl

/-- Membership characterization for `torLPSet`. -/
@[simp, grind =]
lemma mem_torLPSet_iff {P : StorageReserveParams} {p : (Fin 10 → ℝ) × ℝ} :
    p ∈ torLPSet P ↔ torCorePred P p ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

/-! ### Disjunctive slices and single-period convex hull for reserves -/

/-- Discharging disjunct (`δ = 0`) of the single-period BOR-MIP set. -/
def borDischargingSlice (P : StorageReserveParams) : Set (Fin 10 → ℝ) :=
  {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
    x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
    P.elow + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
    x 0 ≤ P.eup ∧
    x 3 + x 6 ≤ P.pdMax ∧
    x 7 ≤ x 3 ∧
    x 8 = x 7 ∧ x 7 ≤ P.rMinusMax ∧
    x 9 = x 6 ∧ x 6 ≤ P.rPlusMax ∧
    0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7}

/-- Definitional equality for `borDischargingSlice`. -/
lemma borDischargingSlice_def (P : StorageReserveParams) :
    borDischargingSlice P =
      {x | x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
        x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
        P.elow + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
        x 0 ≤ P.eup ∧
        x 3 + x 6 ≤ P.pdMax ∧
        x 7 ≤ x 3 ∧
        x 8 = x 7 ∧ x 7 ≤ P.rMinusMax ∧
        x 9 = x 6 ∧ x 6 ≤ P.rPlusMax ∧
        0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7} :=
  rfl

/-- Membership characterization for `borDischargingSlice`. -/
@[simp, grind =]
lemma mem_borDischargingSlice_iff {P : StorageReserveParams} {x : Fin 10 → ℝ} :
    x ∈ borDischargingSlice P ↔
      x 1 = x 0 - (1 / P.ηd) * x 3 * P.Δ ∧
      x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
      P.elow + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ ≤ x 0 ∧
      x 0 ≤ P.eup ∧
      x 3 + x 6 ≤ P.pdMax ∧
      x 7 ≤ x 3 ∧
      x 8 = x 7 ∧ x 7 ≤ P.rMinusMax ∧
      x 9 = x 6 ∧ x 6 ≤ P.rPlusMax ∧
      0 ≤ x 3 ∧ 0 ≤ x 6 ∧ 0 ≤ x 7 :=
  Iff.rfl

/-- Charging disjunct (`δ = 1`) of the single-period BOR-MIP set. -/
def borChargingSlice (P : StorageReserveParams) : Set (Fin 10 → ℝ) :=
  {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
    x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
    P.elow ≤ x 0 ∧
    x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup ∧
    x 2 + x 5 ≤ P.pcMax ∧
    x 4 ≤ x 2 ∧
    x 8 = x 5 ∧ x 5 ≤ P.rMinusMax ∧
    x 9 = x 4 ∧ x 4 ≤ P.rPlusMax ∧
    0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5}

/-- Definitional equality for `borChargingSlice`. -/
lemma borChargingSlice_def (P : StorageReserveParams) :
    borChargingSlice P =
      {x | x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
        x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
        P.elow ≤ x 0 ∧
        x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup ∧
        x 2 + x 5 ≤ P.pcMax ∧
        x 4 ≤ x 2 ∧
        x 8 = x 5 ∧ x 5 ≤ P.rMinusMax ∧
        x 9 = x 4 ∧ x 4 ≤ P.rPlusMax ∧
        0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5} :=
  rfl

/-- Membership characterization for `borChargingSlice`. -/
@[simp, grind =]
lemma mem_borChargingSlice_iff {P : StorageReserveParams} {x : Fin 10 → ℝ} :
    x ∈ borChargingSlice P ↔
      x 1 = x 0 + P.ηc * x 2 * P.Δ ∧
      x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
      P.elow ≤ x 0 ∧
      x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ ≤ P.eup ∧
      x 2 + x 5 ≤ P.pcMax ∧
      x 4 ≤ x 2 ∧
      x 8 = x 5 ∧ x 5 ≤ P.rMinusMax ∧
      x 9 = x 4 ∧ x 4 ≤ P.rPlusMax ∧
      0 ≤ x 2 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 :=
  Iff.rfl

/-- The single-period BOR-MIP set decomposes as the binary disjunction of its discharging and
charging slices. -/
theorem borMIPSet_eq_binaryDisjunction {P : StorageReserveParams}
    (helow : 0 ≤ P.elow) (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    borMIPSet P = binaryDisjunction (borDischargingSlice P) (borChargingSlice P) := by
  ext p
  rw [mem_borMIPSet_iff, borCorePred_iff, mem_binaryDisjunction_iff,
    mem_borDischargingSlice_iff, mem_borChargingSlice_iff]
  constructor
  · rintro ⟨⟨heq, he0l, he0u, he1l, he1u, hpc, hpd, hrcp_le, hrdm_le, hrm_eq, hrm_le,
      hrp_eq, hrp_le, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hbin⟩
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · left
      have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpc
      have hpc_z : p.1 2 = 0 := by linarith
      have hrcm_z : p.1 5 = 0 := by linarith
      have hrcp_z : p.1 4 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ := by rw [heq, hpc_z]; ring
      have he1l' : P.elow + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 := by
        simpa [hrcp_z] using he1l
      refine ⟨⟨heq', hpc_z, hrcp_z, hrcm_z, by linarith, he0u, by simpa [h0] using hpd,
        by linarith, by linarith, by linarith, by linarith, by linarith, hpd0, hrdp0, hrdm0⟩, h0⟩
    · right
      have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpd
      have hpd_z : p.1 3 = 0 := by linarith
      have hrdp_z : p.1 6 = 0 := by linarith
      have hrdm_z : p.1 7 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ := by rw [heq, hpd_z]; ring
      have he1u' : p.1 1 ≤ P.eup - P.ηc * p.1 5 * P.Δ := by
        simpa [hrdm_z] using he1u
      refine ⟨⟨heq', hpd_z, hrdp_z, hrdm_z, he0l, by linarith, by simpa [h1] using hpc,
        by linarith, by linarith, by linarith, by linarith, by linarith, hpc0, hrcp0, hrcm0⟩, h1⟩
  · rintro (⟨⟨heq, hpc_z, hrcp_z, hrcm_z, hlo, hhi, hpd_le, hrdm_le, hrm_eq, hrm_le,
      hrp_eq, hrp_le, hpd0, hrdp0, hrdm0⟩, h0⟩ |
      ⟨⟨heq, hpd_z, hrdp_z, hrdm_z, hlo, hhi, hpc_le, hrcp_le, hrm_eq, hrm_le,
      hrp_eq, hrp_le, hpc0, hrcp0, hrcm0⟩, h1⟩)
    · have ht_pd : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
      have ht_rdp : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
      have ht_rdm : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ := by
        have hpos : 0 ≤ (1 / P.ηd) * P.Δ := by positivity
        nlinarith
      refine ⟨⟨?_, by linarith, hhi, ?_, ?_, ?_, ?_, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, hpd0, by linarith, by linarith, hrdp0, hrdm0⟩,
        (isBinary_iff p.2).mpr (Or.inl h0)⟩
      · rw [heq, hpc_z]; ring
      · rw [heq, hrcp_z]; linarith
      · rw [heq, hrcm_z]; linarith
      · simp [h0, hpc_z, hrcm_z]
      · simpa [h0] using hpd_le
    · have ht_pc : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
      have ht_rcm : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
      have ht_rcp : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ := by
        have hpos : 0 ≤ P.ηc * P.Δ := by positivity
        nlinarith
      refine ⟨⟨?_, hlo, by linarith, ?_, ?_, ?_, ?_, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        hpc0, by linarith, hrcp0, hrcm0, by linarith, by linarith⟩,
        (isBinary_iff p.2).mpr (Or.inr h1)⟩
      · rw [heq, hpd_z]; ring
      · rw [heq, hrdp_z]; linarith
      · rw [heq, hrdm_z]; linarith
      · simpa [h1] using hpc_le
      · simp [h1, hpd_z, hrdp_z]

private lemma convex_comb_le {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ u) (hy : y ≤ v) : a * x + b * y ≤ a * u + b * v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_le_const {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  have h := convex_comb_le ha hb hx hy
  have hid : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_const_le_comb {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : c ≤ x) (hy : c ≤ y) : c ≤ a * x + b * y := by
  have h := convex_comb_le ha hb hx hy
  have hid : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_borDischargingSlice (P : StorageReserveParams) :
    Convex ℝ (borDischargingSlice P) := by
  rintro x ⟨hx1, hx2, hx4, hx5, hxlo, hxhi, hxpd, hxrdm, hxrm, hxrmu, hxrp, hxrpu,
    hxd0, hx60, hx70⟩
    y ⟨hy1, hy2, hy4, hy5, hylo, hyhi, hypd, hyrdm, hyrm, hyrmu, hyrp, hyrpu,
    hyd0, hy60, hy70⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) - (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 2 + b * y 2 = 0; rw [hx2, hy2]; ring
  · change a * x 4 + b * y 4 = 0; rw [hx4, hy4]; ring
  · change a * x 5 + b * y 5 = 0; rw [hx5, hy5]; ring
  · change P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ +
      (1 / P.ηd) * (a * x 6 + b * y 6) * P.Δ ≤ a * x 0 + b * y 0
    have h := convex_comb_le ha hb hxlo hylo
    have hid : P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ +
        (1 / P.ηd) * (a * x 6 + b * y 6) * P.Δ =
        a * (P.elow + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ) +
          b * (P.elow + (1 / P.ηd) * y 3 * P.Δ + (1 / P.ηd) * y 6 * P.Δ) := by
      calc
        P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ + (1 / P.ηd) * (a * x 6 + b * y 6) * P.Δ
          = (a + b) * P.elow + (1 / P.ηd) * (a * x 3 + b * y 3) * P.Δ +
              (1 / P.ηd) * (a * x 6 + b * y 6) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.elow + (1 / P.ηd) * x 3 * P.Δ + (1 / P.ηd) * x 6 * P.Δ) +
              b * (P.elow + (1 / P.ηd) * y 3 * P.Δ + (1 / P.ηd) * y 6 * P.Δ) := by ring
    linarith
  · change a * x 0 + b * y 0 ≤ P.eup
    exact convex_comb_le_const ha hb hab hxhi hyhi
  · change (a * x 3 + b * y 3) + (a * x 6 + b * y 6) ≤ P.pdMax
    have h := convex_comb_le_const ha hb hab hxpd hypd
    linarith
  · change a * x 7 + b * y 7 ≤ a * x 3 + b * y 3
    exact convex_comb_le ha hb hxrdm hyrdm
  · change a * x 8 + b * y 8 = a * x 7 + b * y 7; rw [hxrm, hyrm]
  · change a * x 7 + b * y 7 ≤ P.rMinusMax
    exact convex_comb_le_const ha hb hab hxrmu hyrmu
  · change a * x 9 + b * y 9 = a * x 6 + b * y 6; rw [hxrp, hyrp]
  · change a * x 6 + b * y 6 ≤ P.rPlusMax
    exact convex_comb_le_const ha hb hab hxrpu hyrpu
  · change 0 ≤ a * x 3 + b * y 3; positivity
  · change 0 ≤ a * x 6 + b * y 6; positivity
  · change 0 ≤ a * x 7 + b * y 7; positivity

private lemma convex_borChargingSlice (P : StorageReserveParams) :
    Convex ℝ (borChargingSlice P) := by
  rintro x ⟨hx1, hx3, hx6, hx7, hxlo, hxhi, hxpc, hxrcp, hxrm, hxrmu, hxrp, hxrpu,
    hxc0, hx40, hx50⟩
    y ⟨hy1, hy3, hy6, hy7, hylo, hyhi, hypc, hyrcp, hyrm, hyrmu, hyrp, hyrpu,
    hyc0, hy40, hy50⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a * x 1 + b * y 1 = (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ
    rw [hx1, hy1]; ring
  · change a * x 3 + b * y 3 = 0; rw [hx3, hy3]; ring
  · change a * x 6 + b * y 6 = 0; rw [hx6, hy6]; ring
  · change a * x 7 + b * y 7 = 0; rw [hx7, hy7]; ring
  · change P.elow ≤ a * x 0 + b * y 0
    exact convex_const_le_comb ha hb hab hxlo hylo
  · change (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ +
      P.ηc * (a * x 5 + b * y 5) * P.Δ ≤ P.eup
    have h := convex_comb_le_const ha hb hab hxhi hyhi
    have hid : (a * x 0 + b * y 0) + P.ηc * (a * x 2 + b * y 2) * P.Δ +
        P.ηc * (a * x 5 + b * y 5) * P.Δ =
        a * (x 0 + P.ηc * x 2 * P.Δ + P.ηc * x 5 * P.Δ) +
          b * (y 0 + P.ηc * y 2 * P.Δ + P.ηc * y 5 * P.Δ) := by ring
    linarith
  · change (a * x 2 + b * y 2) + (a * x 5 + b * y 5) ≤ P.pcMax
    have h := convex_comb_le_const ha hb hab hxpc hypc
    linarith
  · change a * x 4 + b * y 4 ≤ a * x 2 + b * y 2
    exact convex_comb_le ha hb hxrcp hyrcp
  · change a * x 8 + b * y 8 = a * x 5 + b * y 5; rw [hxrm, hyrm]
  · change a * x 5 + b * y 5 ≤ P.rMinusMax
    exact convex_comb_le_const ha hb hab hxrmu hyrmu
  · change a * x 9 + b * y 9 = a * x 4 + b * y 4; rw [hxrp, hyrp]
  · change a * x 4 + b * y 4 ≤ P.rPlusMax
    exact convex_comb_le_const ha hb hab hxrpu hyrpu
  · change 0 ≤ a * x 2 + b * y 2; positivity
  · change 0 ≤ a * x 4 + b * y 4; positivity
  · change 0 ≤ a * x 5 + b * y 5; positivity

private lemma convex_torLPSet (P : StorageReserveParams) : Convex ℝ (torLPSet P) := by
  rintro p ⟨⟨hp1, hplo, hphi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u, hrdm_u, hrcp_u, hrdp_u,
    hrm_eq, hrp_eq, hp0, hp1n, hp2, hp3, hp4, hp5, hp6, hp7⟩, hpδ0, hpδ1⟩
    q ⟨⟨hq1, hqlo, hqhi, hqc, hqd, hqrcp_le, hqrdm_le, hqrcm_u, hqrdm_u, hqrcp_u, hqrdp_u,
    hqrm_eq, hqrp_eq, hq0, hq1n, hq2, hq3, hq4, hq5, hq6, hq7⟩, hqδ0, hqδ1⟩
    a b ha hb hab
  have h1m : 1 - (a * p.2 + b * q.2) = a * (1 - p.2) + b * (1 - q.2) := by
    calc
      1 - (a * p.2 + b * q.2) = (a + b) - (a * p.2 + b * q.2) := by rw [hab]
      _ = a * (1 - p.2) + b * (1 - q.2) := by ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · change a * p.1 1 + b * q.1 1 =
      (a * p.1 0 + b * q.1 0) + P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ -
        (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ
    rw [hp1, hq1]; ring
  · change P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ +
      (1 / P.ηd) * (a * p.1 6 + b * q.1 6) * P.Δ ≤ a * p.1 0 + b * q.1 0
    have h := convex_comb_le ha hb hplo hqlo
    have hid : P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ +
        (1 / P.ηd) * (a * p.1 6 + b * q.1 6) * P.Δ =
        a * (P.elow + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ) +
          b * (P.elow + (1 / P.ηd) * q.1 3 * P.Δ + (1 / P.ηd) * q.1 6 * P.Δ) := by
      calc
        P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ +
            (1 / P.ηd) * (a * p.1 6 + b * q.1 6) * P.Δ
          = (a + b) * P.elow + (1 / P.ηd) * (a * p.1 3 + b * q.1 3) * P.Δ +
              (1 / P.ηd) * (a * p.1 6 + b * q.1 6) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.elow + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ) +
              b * (P.elow + (1 / P.ηd) * q.1 3 * P.Δ + (1 / P.ηd) * q.1 6 * P.Δ) := by ring
    linarith
  · change a * p.1 0 + b * q.1 0 ≤
      P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ - P.ηc * (a * p.1 5 + b * q.1 5) * P.Δ
    have h := convex_comb_le ha hb hphi hqhi
    have hid : P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ -
        P.ηc * (a * p.1 5 + b * q.1 5) * P.Δ =
        a * (P.eup - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ) +
          b * (P.eup - P.ηc * q.1 2 * P.Δ - P.ηc * q.1 5 * P.Δ) := by
      calc
        P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ - P.ηc * (a * p.1 5 + b * q.1 5) * P.Δ
          = (a + b) * P.eup - P.ηc * (a * p.1 2 + b * q.1 2) * P.Δ -
              P.ηc * (a * p.1 5 + b * q.1 5) * P.Δ := by rw [hab, one_mul]
        _ = a * (P.eup - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ) +
              b * (P.eup - P.ηc * q.1 2 * P.Δ - P.ηc * q.1 5 * P.Δ) := by ring
    linarith
  · change (a * p.1 2 + b * q.1 2) + (a * p.1 5 + b * q.1 5) ≤ P.pcMax * (a * p.2 + b * q.2)
    have h := convex_comb_le ha hb hpc hqc
    linarith
  · change (a * p.1 3 + b * q.1 3) + (a * p.1 6 + b * q.1 6) ≤
      P.pdMax * (1 - (a * p.2 + b * q.2))
    have h := convex_comb_le ha hb hpd hqd
    rw [h1m]
    linarith
  · change 0 ≤ (a * p.1 2 + b * q.1 2) - (a * p.1 4 + b * q.1 4)
    have h := convex_comb_le ha hb hrcp_le hqrcp_le
    linarith
  · change 0 ≤ (a * p.1 3 + b * q.1 3) - (a * p.1 7 + b * q.1 7)
    have h := convex_comb_le ha hb hrdm_le hqrdm_le
    linarith
  · change a * p.1 5 + b * q.1 5 ≤ P.rMinusMax * (a * p.2 + b * q.2)
    have h := convex_comb_le ha hb hrcm_u hqrcm_u
    linarith
  · change a * p.1 7 + b * q.1 7 ≤ P.rMinusMax * (1 - (a * p.2 + b * q.2))
    have h := convex_comb_le ha hb hrdm_u hqrdm_u
    rw [h1m]
    linarith
  · change a * p.1 4 + b * q.1 4 ≤ P.rPlusMax * (a * p.2 + b * q.2)
    have h := convex_comb_le ha hb hrcp_u hqrcp_u
    linarith
  · change a * p.1 6 + b * q.1 6 ≤ P.rPlusMax * (1 - (a * p.2 + b * q.2))
    have h := convex_comb_le ha hb hrdp_u hqrdp_u
    rw [h1m]
    linarith
  · change a * p.1 8 + b * q.1 8 = (a * p.1 5 + b * q.1 5) + (a * p.1 7 + b * q.1 7)
    rw [hrm_eq, hqrm_eq]; ring
  · change a * p.1 9 + b * q.1 9 = (a * p.1 4 + b * q.1 4) + (a * p.1 6 + b * q.1 6)
    rw [hrp_eq, hqrp_eq]; ring
  · change 0 ≤ a * p.1 0 + b * q.1 0; positivity
  · change 0 ≤ a * p.1 1 + b * q.1 1; positivity
  · change 0 ≤ a * p.1 2 + b * q.1 2; positivity
  · change 0 ≤ a * p.1 3 + b * q.1 3; positivity
  · change 0 ≤ a * p.1 4 + b * q.1 4; positivity
  · change 0 ≤ a * p.1 5 + b * q.1 5; positivity
  · change 0 ≤ a * p.1 6 + b * q.1 6; positivity
  · change 0 ≤ a * p.1 7 + b * q.1 7; positivity
  · change 0 ≤ a * p.2 + b * q.2; positivity
  · change a * p.2 + b * q.2 ≤ 1
    exact convex_comb_le_const ha hb hab hpδ1 hqδ1

/-- For valid storage reserve parameters, the single-period Tighter Operation incl. Reserves LP
relaxation equals the convex hull of the single-period BOR-MIP feasible set. -/
theorem convexHull_borMIPSet_eq_torLPSet {P : StorageReserveParams} (hP : P.IsValid) :
    convexHull ℝ (borMIPSet P) = torLPSet P := by
  have hpc_cap := hP.mul_pcMax_le
  have hpd_cap := hP.div_pdMax_le
  rcases hP with ⟨helow, heul, hpcMax, hpdMax, hrpMax, hrmMax, hηc, _, hηd, _, hΔ, _, _, _, _⟩
  rw [borMIPSet_eq_binaryDisjunction helow hηc hηd hΔ]
  have hne₀ : (borDischargingSlice P).Nonempty := by
    refine ⟨mkResVec P.elow P.elow 0 0 0 0 0 0 0 0, ?_⟩
    simp [heul.le, hpdMax, hrmMax, hrpMax]
  have hne₁ : (borChargingSlice P).Nonempty := by
    refine ⟨mkResVec P.elow P.elow 0 0 0 0 0 0 0 0, ?_⟩
    simp [heul.le, hpcMax, hrmMax, hrpMax]
  refine convexHull_binaryDisjunction_eq_of_scaled_decomp
    (convex_borDischargingSlice P) (convex_borChargingSlice P) hne₀ hne₁
    (convex_torLPSet P) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, t⟩ ⟨hx, ht0⟩
    rw [Set.mem_singleton_iff] at ht0
    subst ht0
    dsimp only at hx
    rcases mem_borDischargingSlice_iff.mp hx with
      ⟨hx1, hx2, hx4, hx5, hxlo, hxhi, hxpd, hxrdm, hxrm, hxrmu, hxrp, hxrpu, hxd0, hx60, hx70⟩
    have ht_pd : 0 ≤ (1 / P.ηd) * x 3 * P.Δ := by positivity
    have ht_rdp : 0 ≤ (1 / P.ηd) * x 6 * P.Δ := by positivity
    refine mem_torLPSet_iff.mpr ⟨⟨?_, hxlo, ?_, ?_, ?_, by linarith, by linarith,
      ?_, ?_, ?_, ?_, by linarith, by linarith, by linarith, by linarith, by linarith, hxd0,
      by linarith, by linarith, hx60, hx70⟩, le_rfl, zero_le_one⟩
    · dsimp only; rw [hx1, hx2]; ring
    · dsimp only; simp [hx2, hx5, hxhi]
    · dsimp only; simp [hx2, hx5]
    · dsimp only; simpa using hxpd
    · dsimp only; simp [hx5]
    · dsimp only; simpa using hxrmu
    · dsimp only; simp [hx4]
    · dsimp only; simpa using hxrpu
  · rintro ⟨x, t⟩ ⟨hx, ht1⟩
    rw [Set.mem_singleton_iff] at ht1
    subst ht1
    dsimp only at hx
    rcases mem_borChargingSlice_iff.mp hx with
      ⟨hx1, hx3, hx6, hx7, hxlo, hxhi, hxpc, hxrcp, hxrm, hxrmu, hxrp, hxrpu, hxc0, hx40, hx50⟩
    have ht_pc : 0 ≤ P.ηc * x 2 * P.Δ := by positivity
    refine mem_torLPSet_iff.mpr ⟨⟨?_, ?_, by linarith, ?_, ?_, by linarith, by linarith,
      ?_, ?_, ?_, ?_, by linarith, by linarith, by linarith, by linarith, hxc0, by linarith,
      hx40, hx50, by linarith, by linarith⟩, zero_le_one, le_rfl⟩
    · dsimp only; rw [hx1, hx3]; ring
    · dsimp only; simp [hx3, hx6, hxlo]
    · dsimp only; simpa using hxpc
    · dsimp only; simp [hx3, hx6]
    · dsimp only; simpa using hxrmu
    · dsimp only; simp [hx7]
    · dsimp only; simpa using hxrpu
    · dsimp only; simp [hx6]
  · intro p hp
    exact (mem_torLPSet_iff.mp hp).2
  · intro p hp h0
    rcases mem_torLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u,
      hrdm_u, hrcp_u, hrdp_u, hrm_eq, hrp_eq, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩,
      _, _⟩
    have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpc
    have hpc_z : p.1 2 = 0 := by linarith
    have hrcm_z : p.1 5 = 0 := by linarith
    have hrcp_z : p.1 4 = 0 := by linarith
    refine mem_borDischargingSlice_iff.mpr ⟨?_, hpc_z, hrcp_z, hrcm_z, hlo, ?_,
      by simpa [h0] using hpd, by linarith, by linarith, by simpa [h0] using hrdm_u,
      by linarith, by simpa [h0] using hrdp_u, hpd0, hrdp0, hrdm0⟩
    · rw [heq, hpc_z]; ring
    · simpa [hpc_z, hrcm_z] using hhi
  · intro p hp h1
    rcases mem_torLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u,
      hrdm_u, hrcp_u, hrdp_u, hrm_eq, hrp_eq, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩,
      _, _⟩
    have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpd
    have hpd_z : p.1 3 = 0 := by linarith
    have hrdp_z : p.1 6 = 0 := by linarith
    have hrdm_z : p.1 7 = 0 := by linarith
    refine mem_borChargingSlice_iff.mpr ⟨?_, hpd_z, hrdp_z, hrdm_z, ?_, by linarith,
      by simpa [h1] using hpc, by linarith, by linarith, by simpa [h1] using hrcm_u,
      by linarith, by simpa [h1] using hrcp_u, hpc0, hrcp0, hrcm0⟩
    · rw [heq, hpd_z]; ring
    · simpa [hpd_z, hrdp_z] using hlo
  · intro p hp hδ0 hδ1
    rcases mem_torLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u,
      hrdm_u, hrcp_u, hrdp_u, hrm_eq, hrp_eq, _, _, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩,
      _, _⟩
    have h1mδ : 0 < 1 - p.2 := sub_pos.mpr hδ1
    have h11 : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ (P.eup - P.elow) * p.2 := by
      have hm1 : P.ηc * (p.1 2 + p.1 5) * P.Δ ≤ P.ηc * (P.pcMax * p.2) * P.Δ := by
        have hpos : 0 ≤ P.ηc * P.Δ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hpc hpos
        linarith
      have hm2 : (P.ηc * P.pcMax * P.Δ) * p.2 ≤ (P.eup - P.elow) * p.2 :=
        mul_le_mul_of_nonneg_right hpc_cap hδ0.le
      linarith
    have h22 : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤ (P.eup - P.elow) * (1 - p.2) := by
      have hm1 : (1 / P.ηd) * (p.1 3 + p.1 6) * P.Δ ≤
          (1 / P.ηd) * (P.pdMax * (1 - p.2)) * P.Δ := by
        have hpos : 0 ≤ (1 / P.ηd) * P.Δ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hpd hpos
        linarith
      have hm2 : ((1 / P.ηd) * P.pdMax * P.Δ) * (1 - p.2) ≤ (P.eup - P.elow) * (1 - p.2) :=
        mul_le_mul_of_nonneg_right hpd_cap h1mδ.le
      linarith
    have he1_ex : ∃ e₁ : ℝ,
        P.elow * p.2 ≤ e₁ ∧
        p.1 0 - P.eup * (1 - p.2) ≤ e₁ ∧
        e₁ ≤ P.eup * p.2 - P.ηc * p.1 2 * P.Δ - P.ηc * p.1 5 * P.Δ ∧
        e₁ ≤ p.1 0 - P.elow * (1 - p.2) - (1 / P.ηd) * p.1 3 * P.Δ - (1 / P.ηd) * p.1 6 * P.Δ := by
      rw [exists_between_pair_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rcases he1_ex with ⟨e₁, he1a, he1b, he1c, he1d⟩
    let y₀ : Fin 10 → ℝ :=
      mkResVec (p.1 0 - e₁) ((p.1 0 - e₁) - (1 / P.ηd) * p.1 3 * P.Δ)
        0 (p.1 3) 0 0 (p.1 6) (p.1 7) (p.1 7) (p.1 6)
    let y₁ : Fin 10 → ℝ :=
      mkResVec e₁ (e₁ + P.ηc * p.1 2 * P.Δ)
        (p.1 2) 0 (p.1 4) (p.1 5) 0 0 (p.1 5) (p.1 4)
    refine ⟨y₀, y₁, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [y₀, y₁]
      · simp [y₀, y₁, heq]; ring
      · simp [y₀, y₁]
      · simp [y₀, y₁]
      · simp [y₀, y₁]
      · simp [y₀, y₁]
      · simp [y₀, y₁]
      · simp [y₀, y₁]
      · simp [y₀, y₁, hrm_eq]; ring
      · simp [y₀, y₁, hrp_eq]; ring
    · have hinv0 : 0 ≤ (1 - p.2)⁻¹ := inv_nonneg.mpr h1mδ.le
      refine mem_borDischargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_1, mkResVec_0, mkResVec_3]; ring
      · simp [y₀]
      · simp [y₀]
      · simp [y₀]
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_0, mkResVec_3, mkResVec_6]
        have hm := mul_le_mul_of_nonneg_left
          (show P.elow * (1 - p.2) + (1 / P.ηd) * p.1 3 * P.Δ + (1 / P.ηd) * p.1 6 * P.Δ ≤
            p.1 0 - e₁ by linarith) hinv0
        have hc : (1 - p.2)⁻¹ * (P.elow * (1 - p.2) + (1 / P.ηd) * p.1 3 * P.Δ +
            (1 / P.ηd) * p.1 6 * P.Δ) =
            P.elow + (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 3) * P.Δ +
              (1 / P.ηd) * ((1 - p.2)⁻¹ * p.1 6) * P.Δ := by
          field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_0]
        have hm := mul_le_mul_of_nonneg_left (show p.1 0 - e₁ ≤ P.eup * (1 - p.2) by linarith)
          hinv0
        have hc : (1 - p.2)⁻¹ * (P.eup * (1 - p.2)) = P.eup := by field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_3, mkResVec_6]
        have hm := mul_le_mul_of_nonneg_left hpd hinv0
        have hc : (1 - p.2)⁻¹ * (P.pdMax * (1 - p.2)) = P.pdMax := by field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_7, mkResVec_3]
        exact mul_le_mul_of_nonneg_left (by linarith) hinv0
      · simp [y₀]
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_7]
        have hm := mul_le_mul_of_nonneg_left hrdm_u hinv0
        have hc : (1 - p.2)⁻¹ * (P.rMinusMax * (1 - p.2)) = P.rMinusMax := by
          field_simp [h1mδ.ne']
        linarith
      · simp [y₀]
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_6]
        have hm := mul_le_mul_of_nonneg_left hrdp_u hinv0
        have hc : (1 - p.2)⁻¹ * (P.rPlusMax * (1 - p.2)) = P.rPlusMax := by
          field_simp [h1mδ.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_3]; exact mul_nonneg hinv0 hpd0
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_6]; exact mul_nonneg hinv0 hrdp0
      · simp only [Pi.smul_apply, smul_eq_mul, y₀, mkResVec_7]; exact mul_nonneg hinv0 hrdm0
    · have hinv1 : 0 ≤ p.2⁻¹ := inv_nonneg.mpr hδ0.le
      refine mem_borChargingSlice_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_1, mkResVec_0, mkResVec_2]; ring
      · simp [y₁]
      · simp [y₁]
      · simp [y₁]
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_0]
        have hm := mul_le_mul_of_nonneg_left he1a hinv1
        have hc : p.2⁻¹ * (P.elow * p.2) = P.elow := by field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_0, mkResVec_2, mkResVec_5]
        have hm := mul_le_mul_of_nonneg_left
          (show e₁ + P.ηc * p.1 2 * P.Δ + P.ηc * p.1 5 * P.Δ ≤ P.eup * p.2 by linarith) hinv1
        have hc1 : p.2⁻¹ * (e₁ + P.ηc * p.1 2 * P.Δ + P.ηc * p.1 5 * P.Δ) =
            p.2⁻¹ * e₁ + P.ηc * (p.2⁻¹ * p.1 2) * P.Δ + P.ηc * (p.2⁻¹ * p.1 5) * P.Δ := by ring
        have hc2 : p.2⁻¹ * (P.eup * p.2) = P.eup := by field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_2, mkResVec_5]
        have hm := mul_le_mul_of_nonneg_left hpc hinv1
        have hc : p.2⁻¹ * (P.pcMax * p.2) = P.pcMax := by field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_4, mkResVec_2]
        exact mul_le_mul_of_nonneg_left (by linarith) hinv1
      · simp [y₁]
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_5]
        have hm := mul_le_mul_of_nonneg_left hrcm_u hinv1
        have hc : p.2⁻¹ * (P.rMinusMax * p.2) = P.rMinusMax := by field_simp [hδ0.ne']
        linarith
      · simp [y₁]
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_4]
        have hm := mul_le_mul_of_nonneg_left hrcp_u hinv1
        have hc : p.2⁻¹ * (P.rPlusMax * p.2) = P.rPlusMax := by field_simp [hδ0.ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_2]; exact mul_nonneg hinv1 hpc0
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_4]; exact mul_nonneg hinv1 hrcp0
      · simp only [Pi.smul_apply, smul_eq_mul, y₁, mkResVec_5]; exact mul_nonneg hinv1 hrcm0

/-- For valid storage reserve parameters, `torLPSet P` is a tight formulation of `borMIPSet P`. -/
theorem isTightFormulation_borMIPSet_torLPSet {P : StorageReserveParams} (hP : P.IsValid) :
    IsTightFormulation (borMIPSet P) (torLPSet P) :=
  isTightFormulation_iff.mpr (convexHull_borMIPSet_eq_torLPSet hP)

/-- The single-period TOR-MIP and BOR-MIP models have the exact same feasible set. -/
theorem torMIPSet_eq_borMIPSet {P : StorageReserveParams}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    torMIPSet P = borMIPSet P := by
  ext p
  rw [mem_torMIPSet_iff, mem_borMIPSet_iff, torCorePred_iff, borCorePred_iff]
  constructor
  · rintro ⟨⟨heq, hlo, hhi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u, hrdm_u, hrcp_u, hrdp_u,
      hrm_eq, hrp_eq, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hbin⟩
    have hδ0 : 0 ≤ p.2 := hbin.nonneg
    have hδ1 : p.2 ≤ 1 := hbin.le_one
    have h1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
    have h2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
    have h3 : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
    have h4 : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
    have h5 : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hηc.le) hΔ.le
    have h6 : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΔ.le
    exact ⟨⟨heq, by linarith, by linarith, by linarith, by linarith, hpc, hpd, hrcp_le, hrdm_le,
      hrm_eq, by linarith, hrp_eq, by linarith, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩,
      hbin⟩
  · rintro ⟨⟨heq, he0l, he0u, he1l, he1u, hpc, hpd, hrcp_le, hrdm_le, hrm_eq, hrm_le,
      hrp_eq, hrp_le, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hbin⟩
    rcases (isBinary_iff p.2).mp hbin with h0 | h1
    · have hpc_sum : p.1 2 + p.1 5 ≤ 0 := by simpa [h0] using hpc
      have hpc_z : p.1 2 = 0 := by linarith
      have hrcm_z : p.1 5 = 0 := by linarith
      have hrcp_z : p.1 4 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 - (1 / P.ηd) * p.1 3 * P.Δ := by rw [heq, hpc_z]; ring
      have he1l' : P.elow + (1 / P.ηd) * p.1 6 * P.Δ ≤ p.1 1 := by simpa [hrcp_z] using he1l
      refine ⟨⟨heq, by linarith, by simp [hpc_z, hrcm_z, he0u], hpc, hpd, hrcp_le, hrdm_le,
        by simp [h0, hrcm_z], by simpa [h0] using (show p.1 7 ≤ P.rMinusMax by linarith),
        by simp [h0, hrcp_z], by simpa [h0] using (show p.1 6 ≤ P.rPlusMax by linarith),
        hrm_eq, hrp_eq, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hbin⟩
    · have hpd_sum : p.1 3 + p.1 6 ≤ 0 := by simpa [h1] using hpd
      have hpd_z : p.1 3 = 0 := by linarith
      have hrdp_z : p.1 6 = 0 := by linarith
      have hrdm_z : p.1 7 = 0 := by linarith
      have heq' : p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ := by rw [heq, hpd_z]; ring
      have he1u' : p.1 1 ≤ P.eup - P.ηc * p.1 5 * P.Δ := by simpa [hrdm_z] using he1u
      refine ⟨⟨heq, by simp [hpd_z, hrdp_z, he0l], by linarith, hpc, hpd, hrcp_le, hrdm_le,
        by simpa [h1] using (show p.1 5 ≤ P.rMinusMax by linarith), by simp [h1, hrdm_z],
        by simpa [h1] using (show p.1 4 ≤ P.rPlusMax by linarith), by simp [h1, hrdp_z],
        hrm_eq, hrp_eq, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hbin⟩

/-- The single-period TOR-LP relaxation is contained in the BOR-LP relaxation. -/
theorem torLPSet_subset_borLPSet {P : StorageReserveParams}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    torLPSet P ⊆ borLPSet P := by
  intro p hp
  rcases mem_torLPSet_iff.mp hp with ⟨⟨heq, hlo, hhi, hpc, hpd, hrcp_le, hrdm_le, hrcm_u, hrdm_u,
    hrcp_u, hrdp_u, hrm_eq, hrp_eq, he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hδ0, hδ1⟩
  have h1 : 0 ≤ P.ηc * p.1 2 * P.Δ := by positivity
  have h2 : 0 ≤ (1 / P.ηd) * p.1 3 * P.Δ := by positivity
  have h3 : 0 ≤ P.ηc * p.1 5 * P.Δ := by positivity
  have h4 : 0 ≤ (1 / P.ηd) * p.1 6 * P.Δ := by positivity
  have h5 : P.ηc * p.1 4 * P.Δ ≤ P.ηc * p.1 2 * P.Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hηc.le) hΔ.le
  have h6 : (1 / P.ηd) * p.1 7 * P.Δ ≤ (1 / P.ηd) * p.1 3 * P.Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΔ.le
  exact mem_borLPSet_iff.mpr ⟨⟨heq, by linarith, by linarith, by linarith, by linarith,
    hpc, hpd, hrcp_le, hrdm_le, hrm_eq, by linarith, hrp_eq, by linarith,
    he0, he1, hpc0, hpd0, hrcp0, hrcm0, hrdp0, hrdm0⟩, hδ0, hδ1⟩

/-- For valid reserve parameters with positive maximum charging and discharging capacities, TOR-LP
is strictly tighter than BOR-LP. -/
theorem isTighterFormulation_torLPSet_borLPSet {P : StorageReserveParams}
    (hP : P.IsValid) (hpcMax : 0 < P.pcMax) (hpdMax : 0 < P.pdMax) :
    IsTighterFormulation (torLPSet P) (borLPSet P) := by
  rcases hP with ⟨helow, heul, _, _, hrpMax, hrmMax, hηc, _, hηd, _, hΔ, _, _, _, _⟩
  refine isTighterFormulation_iff.mpr ⟨torLPSet_subset_borLPSet hηc hηd hΔ, fun hsub ↦ ?_⟩
  let α : ℝ := min (P.ηc * P.pcMax * P.Δ) ((1 / P.ηd) * P.pdMax * P.Δ) / 2
  have hα_pos : 0 < α := half_pos (lt_min (by positivity) (by positivity))
  let pc : ℝ := α / (P.ηc * P.Δ)
  let pd : ℝ := α * P.ηd / P.Δ
  have hpc_eq : P.ηc * pc * P.Δ = α := by dsimp [pc]; field_simp [hηc.ne', hΔ.ne']
  have hpd_eq : (1 / P.ηd) * pd * P.Δ = α := by dsimp [pd]; field_simp [hηd.ne', hΔ.ne']
  have hpc_le : pc ≤ P.pcMax * (1 / 2) := by
    have h1 : α ≤ (P.ηc * P.pcMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [pc]; rw [div_le_iff₀ (mul_pos hηc hΔ)]; linarith
  have hpd_le : pd ≤ P.pdMax * (1 - 1 / 2) := by
    have h1 : α ≤ ((1 / P.ηd) * P.pdMax * P.Δ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h1' : α * P.ηd ≤ (P.pdMax * P.Δ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hηd.le
      have hc : (1 / P.ηd) * P.pdMax * P.Δ / 2 * P.ηd = P.pdMax * P.Δ / 2 := by
        field_simp [hηd.ne']
      linarith
    dsimp [pd]; rw [div_le_iff₀ hΔ]; linarith
  have hpc_nn : 0 ≤ pc := by dsimp [pc]; positivity
  have hpd_nn : 0 ≤ pd := by dsimp [pd]; positivity
  have hmem : mkResPoint P.eup P.eup pc pd 0 0 0 0 0 0 (1 / 2) ∈ borLPSet P := by
    refine mem_borLPSet_iff.mpr ⟨?_, by norm_num, by norm_num⟩
    simp only [borCorePred_iff, mkResPoint_fst, mkResPoint_snd, mkResVec_0, mkResVec_1,
      mkResVec_2, mkResVec_3, mkResVec_4, mkResVec_5, mkResVec_6, mkResVec_7, mkResVec_8,
      mkResVec_9]
    refine ⟨by linarith, heul.le, le_rfl, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by norm_num, hrmMax, by norm_num, hrpMax,
      by linarith, by linarith, hpc_nn, hpd_nn, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have htor := (mem_torLPSet_iff.mp (hsub hmem)).1
  simp only [torCorePred_iff, mkResPoint_fst, mkResVec_0, mkResVec_2, mkResVec_5] at htor
  linarith [htor.2.2.1, hpc_eq]

/-! ### Multi-period storage reserve models -/

/-- State, power, reserve, and indicator trajectory over `T` time periods. -/
abbrev ResTrajectory (T : ℕ) :=
  (Fin (T + 1) → ℝ) × (Fin T → Fin 8 → ℝ) × (Fin T → ℝ)

/-- Extracts the single-period 10-vector and indicator for period `t` of a reserve trajectory. -/
def ResTrajectory.periodPoint {T : ℕ} (x : ResTrajectory T) (t : Fin T) : (Fin 10 → ℝ) × ℝ :=
  mkResPoint (x.1 t.castSucc) (x.1 t.succ) (x.2.1 t 0) (x.2.1 t 1)
    (x.2.1 t 2) (x.2.1 t 3) (x.2.1 t 4) (x.2.1 t 5) (x.2.1 t 6) (x.2.1 t 7) (x.2.2 t)

/-- Definitional equality for `ResTrajectory.periodPoint`. -/
lemma ResTrajectory.periodPoint_def {T : ℕ} (x : ResTrajectory T) (t : Fin T) :
    x.periodPoint t =
      mkResPoint (x.1 t.castSucc) (x.1 t.succ) (x.2.1 t 0) (x.2.1 t 1)
        (x.2.1 t 2) (x.2.1 t 3) (x.2.1 t 4) (x.2.1 t 5) (x.2.1 t 6) (x.2.1 t 7) (x.2.2 t) :=
  rfl

/-- Feasible set of the `T`-period Basic Operation incl. Reserves MIP (BOR-MIP) model. -/
def borMultiMIPSet (P : StorageReserveParams) (T : ℕ) : Set (ResTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borMIPSet P}

/-- Definitional equality for `borMultiMIPSet`. -/
lemma borMultiMIPSet_def (P : StorageReserveParams) (T : ℕ) :
    borMultiMIPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borMIPSet P} :=
  rfl

/-- Membership characterization for `borMultiMIPSet`. -/
@[simp, grind =]
lemma mem_borMultiMIPSet_iff {P : StorageReserveParams} {T : ℕ} {x : ResTrajectory T} :
    x ∈ borMultiMIPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borMIPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period Basic Operation incl. Reserves LP relaxation (BOR-LP). -/
def borMultiLPSet (P : StorageReserveParams) (T : ℕ) : Set (ResTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borLPSet P}

/-- Definitional equality for `borMultiLPSet`. -/
lemma borMultiLPSet_def (P : StorageReserveParams) (T : ℕ) :
    borMultiLPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borLPSet P} :=
  rfl

/-- Membership characterization for `borMultiLPSet`. -/
@[simp, grind =]
lemma mem_borMultiLPSet_iff {P : StorageReserveParams} {T : ℕ} {x : ResTrajectory T} :
    x ∈ borMultiLPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ borLPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period Tighter Operation incl. Reserves MIP (TOR-MIP) model. -/
def torMultiMIPSet (P : StorageReserveParams) (T : ℕ) : Set (ResTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torMIPSet P}

/-- Definitional equality for `torMultiMIPSet`. -/
lemma torMultiMIPSet_def (P : StorageReserveParams) (T : ℕ) :
    torMultiMIPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torMIPSet P} :=
  rfl

/-- Membership characterization for `torMultiMIPSet`. -/
@[simp, grind =]
lemma mem_torMultiMIPSet_iff {P : StorageReserveParams} {T : ℕ} {x : ResTrajectory T} :
    x ∈ torMultiMIPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torMIPSet P :=
  Iff.rfl

/-- Feasible set of the `T`-period Tighter Operation incl. Reserves LP relaxation (TOR-LP). -/
def torMultiLPSet (P : StorageReserveParams) (T : ℕ) : Set (ResTrajectory T) :=
  {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torLPSet P}

/-- Definitional equality for `torMultiLPSet`. -/
lemma torMultiLPSet_def (P : StorageReserveParams) (T : ℕ) :
    torMultiLPSet P T =
      {x | P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torLPSet P} :=
  rfl

/-- Membership characterization for `torMultiLPSet`. -/
@[simp, grind =]
lemma mem_torMultiLPSet_iff {P : StorageReserveParams} {T : ℕ} {x : ResTrajectory T} :
    x ∈ torMultiLPSet P T ↔
      P.elow ≤ x.1 0 ∧ x.1 0 ≤ P.eup ∧ ∀ t : Fin T, x.periodPoint t ∈ torLPSet P :=
  Iff.rfl

/-- The multi-period TOR-MIP and BOR-MIP models have the exact same feasible set. -/
theorem torMultiMIPSet_eq_borMultiMIPSet {P : StorageReserveParams} {T : ℕ}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    torMultiMIPSet P T = borMultiMIPSet P T := by
  ext x
  simp [torMIPSet_eq_borMIPSet hηc hηd hΔ]

/-- The multi-period TOR-LP relaxation is contained in the multi-period BOR-LP relaxation. -/
theorem torMultiLPSet_subset_borMultiLPSet {P : StorageReserveParams} {T : ℕ}
    (hηc : 0 < P.ηc) (hηd : 0 < P.ηd) (hΔ : 0 < P.Δ) :
    torMultiLPSet P T ⊆ borMultiLPSet P T := by
  intro x hx
  rcases mem_torMultiLPSet_iff.mp hx with ⟨h0, h1, ht⟩
  exact mem_borMultiLPSet_iff.mpr ⟨h0, h1, fun t ↦ torLPSet_subset_borLPSet hηc hηd hΔ (ht t)⟩

/-! ### Flexible-reserve model (BOF-MIP) and reserve-modeling limitations -/

/-- Continuous variable vector `(e_{t-1}, e_t, p^C_t, p^D_t, r^-_t, r^+_t)` in `Fin 6 → ℝ` for the
Basic Operation with Flexible Reserves (BOF-MIP) model. -/
def mkFlexResVec (e₀ e₁ pc pd rm rp : ℝ) : Fin 6 → ℝ :=
  ![e₀, e₁, pc, pd, rm, rp]

/-- Definitional equality for `mkFlexResVec`. -/
lemma mkFlexResVec_def (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp = ![e₀, e₁, pc, pd, rm, rp] :=
  rfl

@[simp, grind =] lemma mkFlexResVec_0 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 0 = e₀ := rfl
@[simp, grind =] lemma mkFlexResVec_1 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 1 = e₁ := rfl
@[simp, grind =] lemma mkFlexResVec_2 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 2 = pc := rfl
@[simp, grind =] lemma mkFlexResVec_3 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 3 = pd := rfl
@[simp, grind =] lemma mkFlexResVec_4 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 4 = rm := rfl
@[simp, grind =] lemma mkFlexResVec_5 (e₀ e₁ pc pd rm rp : ℝ) :
    mkFlexResVec e₀ e₁ pc pd rm rp 5 = rp := rfl

/-- Single-period flexible-reserve point in `(Fin 6 → ℝ) × ℝ`. -/
def mkFlexResPoint (e₀ e₁ pc pd rm rp δ : ℝ) : (Fin 6 → ℝ) × ℝ :=
  (mkFlexResVec e₀ e₁ pc pd rm rp, δ)

/-- Definitional equality for `mkFlexResPoint`. -/
lemma mkFlexResPoint_def (e₀ e₁ pc pd rm rp δ : ℝ) :
    mkFlexResPoint e₀ e₁ pc pd rm rp δ = (mkFlexResVec e₀ e₁ pc pd rm rp, δ) :=
  rfl

@[simp, grind =]
lemma mkFlexResPoint_fst (e₀ e₁ pc pd rm rp δ : ℝ) :
    (mkFlexResPoint e₀ e₁ pc pd rm rp δ).1 = mkFlexResVec e₀ e₁ pc pd rm rp :=
  rfl

@[simp, grind =]
lemma mkFlexResPoint_snd (e₀ e₁ pc pd rm rp δ : ℝ) :
    (mkFlexResPoint e₀ e₁ pc pd rm rp δ).2 = δ :=
  rfl

/-- Feasible set of the single-period Basic Operation with Flexible Reserves MIP (BOF-MIP)
model. -/
def bofMIPSet (P : StorageReserveParams) : Set ((Fin 6 → ℝ) × ℝ) :=
  {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
    P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
    P.elow + (1 / P.ηd) * p.1 5 * P.Δ ≤ p.1 1 ∧
    p.1 1 ≤ P.eup - P.ηc * p.1 4 * P.Δ ∧
    p.1 2 ≤ P.pcMax * p.2 ∧
    p.1 3 ≤ P.pdMax * (1 - p.2) ∧
    p.1 2 - p.1 3 + p.1 4 ≤ P.pcMax ∧
    -p.1 2 + p.1 3 + p.1 5 ≤ P.pdMax ∧
    p.1 5 ≤ P.rPlusMax ∧
    p.1 4 ≤ P.rMinusMax ∧
    0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
    IsBinary p.2}

/-- Definitional equality for `bofMIPSet`. -/
lemma bofMIPSet_def (P : StorageReserveParams) :
    bofMIPSet P =
      {p | p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
        P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
        P.elow + (1 / P.ηd) * p.1 5 * P.Δ ≤ p.1 1 ∧
        p.1 1 ≤ P.eup - P.ηc * p.1 4 * P.Δ ∧
        p.1 2 ≤ P.pcMax * p.2 ∧
        p.1 3 ≤ P.pdMax * (1 - p.2) ∧
        p.1 2 - p.1 3 + p.1 4 ≤ P.pcMax ∧
        -p.1 2 + p.1 3 + p.1 5 ≤ P.pdMax ∧
        p.1 5 ≤ P.rPlusMax ∧
        p.1 4 ≤ P.rMinusMax ∧
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
        IsBinary p.2} :=
  rfl

/-- Membership characterization for `bofMIPSet`. -/
@[simp, grind =]
lemma mem_bofMIPSet_iff {P : StorageReserveParams} {p : (Fin 6 → ℝ) × ℝ} :
    p ∈ bofMIPSet P ↔
      p.1 1 = p.1 0 + P.ηc * p.1 2 * P.Δ - (1 / P.ηd) * p.1 3 * P.Δ ∧
      P.elow ≤ p.1 0 ∧ p.1 0 ≤ P.eup ∧
      P.elow + (1 / P.ηd) * p.1 5 * P.Δ ≤ p.1 1 ∧
      p.1 1 ≤ P.eup - P.ηc * p.1 4 * P.Δ ∧
      p.1 2 ≤ P.pcMax * p.2 ∧
      p.1 3 ≤ P.pdMax * (1 - p.2) ∧
      p.1 2 - p.1 3 + p.1 4 ≤ P.pcMax ∧
      -p.1 2 + p.1 3 + p.1 5 ≤ P.pdMax ∧
      p.1 5 ≤ P.rPlusMax ∧
      p.1 4 ≤ P.rMinusMax ∧
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ 0 ≤ p.1 3 ∧ 0 ≤ p.1 4 ∧ 0 ≤ p.1 5 ∧
      IsBinary p.2 :=
  Iff.rfl

/-- In the BOR-MIP model with `pcMax = pdMax = 10`, whenever the unit is scheduled to discharge
`8` MW (`δ = 0`, `p^D = 8`), its total down reserve is restricted to at most `8` MW and its total
up reserve is restricted to at most `2` MW. -/
theorem borMIP_discharging_reserve_bounds {P : StorageReserveParams}
    (hpc : P.pcMax = 10) (hpd : P.pdMax = 10) {p : (Fin 10 → ℝ) × ℝ}
    (hp : p ∈ borMIPSet P) (hδ : p.2 = 0) (hpd_val : p.1 3 = 8) :
    p.1 8 ≤ 8 ∧ p.1 9 ≤ 2 := by
  rcases (mem_borMIPSet_iff.mp hp).1 with
    ⟨_, _, _, _, _, hpc_le, hpd_le, hrcp_le, hrdm_le, hrm_eq, _, hrp_eq, _,
      _, _, hpc0, _, hrcp0, hrcm0, _, _⟩
  rw [hδ] at hpc_le hpd_le
  rw [hpc] at hpc_le
  rw [hpd, hpd_val] at hpd_le
  have hpc_z : p.1 2 = 0 := by linarith
  have hrcm_z : p.1 5 = 0 := by linarith
  have hrcp_z : p.1 4 = 0 := by linarith
  exact ⟨by linarith, by linarith⟩

/-- In contrast to BOR-MIP, the flexible-reserve BOF-MIP model with `pcMax = pdMax = 10` admits a
discharging schedule with `p^D = 8` MW and full down reserve `r^- = 18` MW. -/
theorem bofMIP_admits_flexible_down_reserve :
    let P : StorageReserveParams := ⟨0, 100, 10, 10, 20, 20, 1, 1, 1⟩
    mkFlexResPoint 50 42 0 8 18 2 0 ∈ bofMIPSet P := by
  rw [mem_bofMIPSet_iff]
  simp only [mkFlexResPoint_fst, mkFlexResPoint_snd, mkFlexResVec_0, mkFlexResVec_1,
    mkFlexResVec_2, mkFlexResVec_3, mkFlexResVec_4, mkFlexResVec_5, isBinary_iff]
  norm_num

/-- Efficiency-mismatch overestimation in BOF-MIP: for a storage unit with `elow = 0`, `eup = 10`,
`pcMax = pdMax = 10`, `ηc = 1/2`, `ηd = 1`, `Δ = 1`, initially full at `e₀ = 10` and scheduled to
discharge `p^D = 8` (`e₁ = 2`), BOF-MIP admits a down reserve of `16` MW, whereas every physically
executable mutually exclusive post-activation operating point `(pc', pd')` delivering down reserve
`rm'` without exceeding `eup = 10` satisfies `rm' ≤ 8`. -/
theorem bofMIP_overestimates_down_reserve :
    let P : StorageReserveParams := ⟨0, 10, 10, 10, 20, 20, 1 / 2, 1, 1⟩
    mkFlexResPoint 10 2 0 8 16 0 0 ∈ bofMIPSet P ∧
      ∀ pc' pd' rm' : ℝ,
        0 ≤ pc' → 0 ≤ pd' → pc' * pd' = 0 →
        pd' - pc' = 8 - rm' →
        10 + P.ηc * pc' * P.Δ - (1 / P.ηd) * pd' * P.Δ ≤ P.eup →
        rm' ≤ 8 := by
  refine ⟨?_, ?_⟩
  · rw [mem_bofMIPSet_iff]
    simp only [mkFlexResPoint_fst, mkFlexResPoint_snd, mkFlexResVec_0, mkFlexResVec_1,
      mkFlexResVec_2, mkFlexResVec_3, mkFlexResVec_4, mkFlexResVec_5, isBinary_iff]
    norm_num
  · intro pc' pd' rm' hpc' hpd' hmul hnet hsoc
    rcases mul_eq_zero.mp hmul with hpc0 | hpd0
    · linarith
    · rw [hpd0] at hnet hsoc
      norm_num at hsoc
      linarith

end Papers.arxiv_2411_17484
