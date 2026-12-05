module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.CapillaryDiffusion
public import Papers.arxiv_2412_04439.IdentitySurface
public import Papers.arxiv_2412_04439.TransitionalRarefaction

import Mathlib.Tactic.FieldSimp

/-!
# Undercompressive Surface Boundaries and Transitional Compatibility (`B(U) = I`)

Formalizes the boundary classification, gap claim, and mixed-contact compatibility remark of Section
6 of `arXiv:2412.04439` (*Structure of undercompressive shock
waves in three-phase flow in porous media* by L. F. Lozano, I. Ledoino, B. J. Plohr, and D.
Marchesin):

1. **Undercompressive boundaries (`Def:TranBoun`)**: defines invariant-line boundaries `invSCB`,
   `invFCB`, `invUCB`, `invGUB` as restrictions of `generalSCB`, `generalFCB`, `generalUCB`,
   `generalGUB` (`B = I`) along `[Γ, B]`, together with their `(U⁻, σ)` and `(U⁺, σ)` projections
   `inv{SCB,FCB,UCB,GUB}{Minus,Plus}`.
2. **Parameter-regime classifications**: proves `lem_transnu4bondaries` (`1 < ν_Γ ≤ 8`),
   `lem_transnu3bondariesmayor8` (`ν_Γ > 8`, repairing line 1113 for `GUB^+`),
   `lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic`, and `lem_transnu3bondariesmenor1`
   (`0 < ν_Γ ≤ 1`), with exact endpoint evaluations and one-sided limits.
3. **The `(U, B_0]` gap and transitional compatibility (`Claim`, `rem:transitionalBY1`)**:
   proves `identitySurface_gap_before_D0` (linking `invSurfacePlus` exclusion to `thm_transRaref`)
   and `rem_transitionalBY1` (characterizing `X^Γ` existence via `(ν_Γ^-)^2 / ν_Γ ≤ 8` in
   `InFlankingTypeIIRegion`).

## Main declarations

* `invSCB`, `invFCB`, `invUCB`, `invGUB`, `invSCBMinus`, `invSCBPlus`, `invFCBMinus`, `invFCBPlus`,
  `invUCBMinus`, `invUCBPlus`, `invGUBMinus`, `invGUBPlus`.
* `lem_transnu4bondaries`, `lem_transnu3bondariesmayor8`,
  `lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic`, `lem_transnu3bondariesmenor1`.
* `identitySurface_gap_before_D0`, `rem_transitionalBY1`.

## Source correspondence

* `main.tex` Section 6 (`Definition \ref{Def:TranBoun}`,
  `Remark` line 1079, `Lemma \ref{lem:transnu4bondaries}`,
  `Lemma \ref{lem:transnu3bondariesmayor8}`, `Lemma \ref{lem:transnu3bondariesmenor1}`,
  `Remark` line 1139, `Claim` line 1145, `Remark \ref{rem:transitionalBY1}`).

## Formalization Notes

* In `main.tex` line 1113 (`Lemma \ref{lem:transnu3bondariesmayor8}` item 3), `GUB^+` is printed
  as connecting `\widehat{D}` and `\widehat{\mathcal{U}}`. Along `GUB^+`, every point has right
  state `D = invOpposite Γ ∈ ∂Ω` (`s = 1`) and speed in `(σ(D₁; D), σ(D₂^*; D)) = (σ(D₁; D), 2)`;
  the upper endpoint is `\widecheck{D} = (D, 2)` rather than `\widehat{\mathcal{U}} = (U_umb, 2)`
  (proved in `lem_transnu3bondariesmayor8` and refuted for `\widehat{U}` in
  `lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Undercompressive Boundaries (`Def:TranBoun`) and Parametric Descriptions -/

section InvariantBoundaries

/-- Slow characteristic boundary triples `(U⁻, U⁺, σ)` along `[Γ, B]` (`Def:TranBoun` (1)):
points of `generalSCB ... (fun _ ↦ 1)` with `U⁻ ∈ invState Γ '' [0, s_U)` and
`U⁺ ∈ invState Γ '' (s_U, 1]`. -/
def invSCB (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p ∈ generalSCB μw μo μg (fun _ ↦ 1) |
    (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
    (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM)}

/-- Fast characteristic boundary triples `(U⁻, U⁺, σ)` along `[Γ, B]` (`Def:TranBoun` (2)):
points of `generalFCB ... (fun _ ↦ 1)` with `U⁻ ∈ invState Γ '' [0, s_U)` and
`U⁺ ∈ invState Γ '' (s_U, 1]`. -/
def invFCB (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p ∈ generalFCB μw μo μg (fun _ ↦ 1) |
    (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
    (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM)}

/-- Undercompressive characteristic boundary triples `(U⁻, U⁺, σ)` along `[Γ, B]`
(`Def:TranBoun` (3)): points of `generalUCB ... (fun _ ↦ 1)` with `U⁻ ∈ invState Γ '' [0, s_U)`
and `U⁺ ∈ invState Γ '' (s_U, 1]`. -/
def invUCB (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p ∈ generalUCB μw μo μg (fun _ ↦ 1) |
    (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
    (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM)}

/-- Genuine undercompressive boundary triples `(U⁻, U⁺, σ)` along `[Γ, B]` (`Def:TranBoun` (4)):
points of `generalGUB ... (fun _ ↦ 1)` with `U⁻ ∈ invState Γ '' [0, s_U)` and
`U⁺ ∈ invState Γ '' (s_U, 1]`. -/
def invGUB (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p ∈ generalGUB μw μo μg (fun _ ↦ 1) |
    (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
    (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM)}

/-- Left `(U⁻, σ)`-projection `SCB^- ⊆ T^-` along `[Γ, B]`. -/
def invSCBMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.1, p.2.2)) '' invSCB μw μo μg Γ

/-- Right `(U⁺, σ)`-projection `SCB^+ ⊆ T^+` along `[Γ, B]`. -/
def invSCBPlus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.2.1, p.2.2)) '' invSCB μw μo μg Γ

/-- Left `(U⁻, σ)`-projection `FCB^- ⊆ T^-` along `[Γ, B]`. -/
def invFCBMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.1, p.2.2)) '' invFCB μw μo μg Γ

/-- Right `(U⁺, σ)`-projection `FCB^+ ⊆ T^+` along `[Γ, B]`. -/
def invFCBPlus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.2.1, p.2.2)) '' invFCB μw μo μg Γ

/-- Left `(U⁻, σ)`-projection `UCB^- ⊆ T^-` along `[Γ, B]`. -/
def invUCBMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.1, p.2.2)) '' invUCB μw μo μg Γ

/-- Right `(U⁺, σ)`-projection `UCB^+ ⊆ T^+` along `[Γ, B]`. -/
def invUCBPlus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.2.1, p.2.2)) '' invUCB μw μo μg Γ

/-- Left `(U⁻, σ)`-projection `GUB^- ⊆ T^-` along `[Γ, B]`. -/
def invGUBMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.1, p.2.2)) '' invGUB μw μo μg Γ

/-- Right `(U⁺, σ)`-projection `GUB^+ ⊆ T^+` along `[Γ, B]`. -/
def invGUBPlus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.2.1, p.2.2)) '' invGUB μw μo μg Γ

@[simp] lemma mem_invSCB_iff {μw μo μg : ℝ} {Γ : InvariantVertex}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invSCB μw μo μg Γ ↔
      p ∈ generalSCB μw μo μg (fun _ ↦ 1) ∧
        (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
        (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM) :=
  (Iff.rfl)

@[simp] lemma mem_invFCB_iff {μw μo μg : ℝ} {Γ : InvariantVertex}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invFCB μw μo μg Γ ↔
      p ∈ generalFCB μw μo μg (fun _ ↦ 1) ∧
        (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
        (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM) :=
  (Iff.rfl)

@[simp] lemma mem_invUCB_iff {μw μo μg : ℝ} {Γ : InvariantVertex}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invUCB μw μo μg Γ ↔
      p ∈ generalUCB μw μo μg (fun _ ↦ 1) ∧
        (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
        (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM) :=
  (Iff.rfl)

@[simp] lemma mem_invGUB_iff {μw μo μg : ℝ} {Γ : InvariantVertex}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invGUB μw μo μg Γ ↔
      p ∈ generalGUB μw μo μg (fun _ ↦ 1) ∧
        (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)), p.1 = invState μw μo μg Γ sL) ∧
        (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM) :=
  (Iff.rfl)

private lemma invOpposite_mem_boundarySatTriangle {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    invOpposite μw μo μg Γ ∈ boundarySatTriangle := by
  rw [mem_boundarySatTriangle_iff]
  refine ⟨invOpposite_mem_satTriangle hμw hμo hμg Γ, ?_⟩
  cases Γ
  · right; right
    simp only [satGas_apply, invOpposite_gas, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(by linarith : μw + μo ≠ 0)]; ring
  · left; simp [invOpposite_water]
  · right; left; simp [invOpposite_oil]

private lemma exists_invTriple_unpack {μw μo μg : ℝ} {Γ : InvariantVertex}
    {P : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ → Prop} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : P p ∧ (∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)),
        p.1 = invState μw μo μg Γ sL) ∧
      (∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1, p.2.1 = invState μw μo μg Γ sM)) :
    ∃ sL ∈ Ico (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)),
      ∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1,
        ∃ σ : ℝ, p = (invState μw μo μg Γ sL, invState μw μo μg Γ sM, σ) ∧
          P (invState μw μo μg Γ sL, invState μw μo μg Γ sM, σ) := by
  rcases p with ⟨U1, U2, σ⟩
  rcases hp with ⟨hpP, ⟨sL, hsL, hp1⟩, ⟨sM, hsM, hp2⟩⟩
  dsimp only at hp1 hp2
  subst hp1 hp2
  exact ⟨sL, hsL, sM, hsM, σ, rfl, hpP⟩

private lemma invSCB_param_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invSCB μw μo μg Γ ↔
      ∃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        p = (invState μw μo μg Γ (sSState (viscRatio μw μo μg Γ) sM),
          invState μw μo μg Γ sM,
          invShockSpeed (viscRatio μw μo μg Γ) (sSState (viscRatio μw μo μg Γ) sM) sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · intro hp
    obtain ⟨sL, hsL, sM, hsM, σ, rfl, hpG⟩ := exists_invTriple_unpack hp
    rw [mem_generalSCB_iff, isLeftCharSShock_iff] at hpG
    dsimp only at hpG
    have hL_eq : sL = sSState ν sM := by
      have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hpG.2.2.1.1
      have hσ := invShockSpeed_eq_of_rh hν (hsL.2.trans hsM.1).ne hRH
      have hspL := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsL.2.le).1
      have heq := invShockSpeed_sub_lambdaA_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      rw [← hσ, hpG.2.2.1.2.2.1, hspL, sub_self, zero_mul, zero_mul] at heq
      have hsub := (mul_eq_zero.mp heq.symm).resolve_left (sSState_den_pos hν sM).ne'
      linarith
    subst hL_eq
    have hsM_half : 1 / 2 < sM := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · rw [sSState_half hν.ne'] at hsL
        exact (lt_irrefl _) hsL.2
      · have := sUmbilic_lt_sSState hν hsM.1 hlt
        linarith [hsL.2]
    have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ (sSState ν sM) sM).mp
      hpG.2.2.1.1
    have hσ := invShockSpeed_eq_of_rh hν (hsL.2.trans hsM.1).ne hRH
    exact ⟨sM, ⟨max_lt hsM_half hsM.1, hsM.2⟩, by simp [hσ]⟩
  · rintro ⟨sM, hsM, rfl⟩
    have hsMU : sUmbilic ν < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    have hS0 := sSState_pos hν (hU.1.trans hsMU)
    have hSU := sSState_lt_sUmbilic hν hsMU hsM_half
    have hS1 := hSU.le.trans hU.2.le
    have hS_char := leftCharSShock_sSState hμw hμo hμg Γ hsMU hsM_half hsM.2
    refine ⟨mem_generalSCB_iff.mpr ⟨invState_mem_satTriangle hμw hμo hμg Γ ⟨hS0.le, hS1⟩,
      invState_mem_satTriangle hμw hμo hμg Γ ⟨hU.1.le.trans hsMU.le, hsM.2⟩, hS_char⟩,
      ⟨sSState ν sM, ⟨hS0.le, hSU⟩, rfl⟩, ⟨sM, ⟨hsMU, hsM.2⟩, rfl⟩⟩

private lemma polyB_at_double_sFA_root (ν sM : ℝ) (hsM : sM ≠ 0) (h1 : 1 + ν ≠ 0) :
    16 * sM ^ 2 * (1 + ν) * polyB ν sM ((2 * sM + 1) * ν / (4 * sM * (1 + ν))) =
      ν * (1 - 2 * sM) * polyQ ν sM := by
  rw [polyB_apply, polyQ_apply]
  field_simp [hsM, h1]
  ring

private lemma invFCB_param_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invFCB μw μo μg Γ ↔
      ∃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        polyQ (viscRatio μw μo μg Γ) sM < 0 ∧
        p = (invState μw μo μg Γ (sFAState (viscRatio μw μo μg Γ) sM),
          invState μw μo μg Γ sM,
          invShockSpeed (viscRatio μw μo μg Γ) (sFAState (viscRatio μw μo μg Γ) sM) sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · intro hp
    obtain ⟨sL, hsL, sM, hsM, σ, rfl, hpG⟩ := exists_invTriple_unpack hp
    rw [mem_generalFCB_iff, isRightCharFShock_iff] at hpG
    dsimp only at hpG
    have hne : sL ≠ sM := (hsL.2.trans hsM.1).ne
    have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hpG.2.2.1.1
    have hσ := invShockSpeed_eq_of_rh hν hne hRH
    have hspL := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsL.2.le
    have hspM := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsM.1.le
    have hpolyA : polyA ν sM sL = 0 := by
      have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      rw [← hσ, ← hspM.2, hpG.2.2.1.2.1, sub_self, zero_mul, zero_mul] at heq
      exact heq.symm
    have hsM_pos : 0 < sM := hU.1.trans hsM.1
    have hQ : polyQ ν sM ≤ 0 := by
      by_contra hgt
      linarith [polyA_pos_of_polyQ_pos hν hsM_pos (not_le.mp hgt) sL]
    have hroot := polyA_eq_factor hν hsM_pos hQ (s := sL)
    rw [hpolyA, eq_comm, mul_eq_zero] at hroot
    have hL_root : sL = sFAStateMinus ν sM ∨ sL = sFAState ν sM := by
      rcases hroot with h1 | h2
      · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by positivity))
      · right; exact sub_eq_zero.mp h2
    have hlamB_lt : σ < lambdaB μw μo μg Γ sL := by
      rw [← hspL.2]; exact hpG.2.2.1.2.2.1
    have hpolyB_neg : polyB ν sM sL < 0 := by
      have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      have hmul : ν * (sM - sL) * polyB ν sM sL < 0 := by
        rw [← heq, ← hσ]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (sub_neg.mpr hlamB_lt) (sq_pos_of_pos (reducedDenom_pos hν sL)))
          (reducedDenom_pos hν sM)
      exact neg_of_mul_neg_right hmul (mul_pos hν (sub_pos.mpr (hsL.2.trans hsM.1))).le
    have hsM_half : 1 / 2 < sM := by
      by_contra hle
      exact absurd hpolyB_neg (not_lt.mpr (polyB_pos_of_le_half_lt_sUmbilic hν hsM.1
        (not_lt.mp hle) hsL.1 hsL.2).le)
    have hQ_lt : polyQ ν sM < 0 := by
      refine lt_of_le_of_ne hQ fun hQ0 ↦ ?_
      have hL_mid : sL = (2 * sM + 1) * ν / (4 * sM * (1 + ν)) := by
        rcases hL_root with rfl | rfl
        · rw [sFAStateMinus_apply, hQ0, mul_zero, Real.sqrt_zero, sub_zero]
        · rw [sFAState_apply, hQ0, mul_zero, Real.sqrt_zero, add_zero]
      have hmul0 : 16 * sM ^ 2 * (1 + ν) * polyB ν sM sL = 0 := by
        rw [hL_mid, polyB_at_double_sFA_root ν sM hsM_pos.ne' (by linarith), hQ0, mul_zero]
      have hpos : 0 < 16 * sM ^ 2 * (1 + ν) := by positivity
      linarith [mul_neg_of_pos_of_neg hpos hpolyB_neg]
    have hL_eq : sL = sFAState ν sM := by
      rcases hL_root with hM | hP
      · have hFB_lt := (polyB_neg_iff hν hsM_half (hsL.2.le.trans hU.2.le)).mp hpolyB_neg
        have hM_le_FB := (sFBState_lt_sFAState hν hsM.1 hsM_half hsM.2 hQ_lt).2
        linarith
      · exact hP
    subst hL_eq
    exact ⟨sM, ⟨max_lt hsM_half hsM.1, hsM.2⟩, hQ_lt, by simp [hσ]⟩
  · rintro ⟨sM, hsM, hQ_lt, rfl⟩
    have hsMU : sUmbilic ν < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    have hFA0 := sFAState_pos hν (hU.1.trans hsMU)
    have hFAU := sFAState_lt_sUmbilic hν hsMU hsM_half hQ_lt.le
    have hF_char := rightCharFShock_sFAState hμw hμo hμg Γ hsMU hsM_half hsM.2 hQ_lt.le
    refine ⟨mem_generalFCB_iff.mpr
        ⟨invState_mem_satTriangle hμw hμo hμg Γ ⟨hFA0.le, hFAU.le.trans hU.2.le⟩,
        invState_mem_satTriangle hμw hμo hμg Γ ⟨hU.1.le.trans hsMU.le, hsM.2⟩,
        hF_char.2.2.2.1 hQ_lt, hF_char.2.2.2.2⟩,
      ⟨sFAState ν sM, ⟨hFA0.le, hFAU⟩, rfl⟩, ⟨sM, ⟨hsMU, hsM.2⟩, rfl⟩⟩

private lemma invUCB_param_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invUCB μw μo μg Γ ↔
      ∃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        0 < polyQ (viscRatio μw μo μg Γ) sM ∧
        p = (invState μw μo μg Γ (sFBState (viscRatio μw μo μg Γ) sM),
          invState μw μo μg Γ sM,
          invShockSpeed (viscRatio μw μo μg Γ) (sFBState (viscRatio μw μo μg Γ) sM) sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · intro hp
    obtain ⟨sL, hsL, sM, hsM, σ, rfl, hpG⟩ := exists_invTriple_unpack hp
    rw [mem_generalUCB_iff, isLeftCharUShock_iff] at hpG
    dsimp only at hpG
    have hne : sL ≠ sM := (hsL.2.trans hsM.1).ne
    have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ sL sM).mp hpG.2.2.1.1
    have hσ := invShockSpeed_eq_of_rh hν hne hRH
    have hspL := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsL.2.le
    have hspM := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsM.1.le
    have hpolyB : polyB ν sM sL = 0 := by
      have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sL sM
      dsimp only at heq
      rw [← hσ, hpG.2.2.1.2.2.1, ← hspL.2, sub_self, zero_mul, zero_mul] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero hν.ne' (sub_ne_zero.mpr hne.symm))
    have hsM_half : 1 / 2 < sM := by
      by_contra hle
      exact (polyB_pos_of_le_half_lt_sUmbilic hν hsM.1 (not_lt.mp hle) hsL.1 hsL.2).ne' hpolyB
    have hL_eq : sL = sFBState ν sM :=
      le_antisymm
        (not_lt.mp fun hlt ↦ ((polyB_neg_iff hν hsM_half (hsL.2.le.trans hU.2.le)).mpr hlt).ne
          hpolyB)
        ((polyB_nonpos_iff hν hsM_half (hsL.2.le.trans hU.2.le)).mp hpolyB.le)
    subst hL_eq
    have hlamA_M : invShockSpeed ν (sFBState ν sM) sM < lambdaA μw μo μg Γ sM := by
      rw [← hσ, ← hspM.2]; exact hpG.2.2.1.2.2.2.2
    have hpolyA_pos : 0 < polyA ν sM (sFBState ν sM) := by
      have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ (sFBState ν sM) sM
      dsimp only at heq
      rw [← heq]
      exact mul_pos (mul_pos (sub_pos.mpr hlamA_M) (reducedDenom_pos hν _)) (reducedDenom_pos hν _)
    have hQ_pos : 0 < polyQ ν sM := by
      by_contra hle
      have hQ := not_lt.mp hle
      have hbt := sFBState_le_sFAState hν hsM.1 hsM_half hsM.2 hQ
      linarith [polyA_nonpos_of_between_roots hν (hU.1.trans hsM.1) hQ hbt.2 hbt.1]
    exact ⟨sM, ⟨max_lt hsM_half hsM.1, hsM.2⟩, hQ_pos, by simp [hσ]⟩
  · rintro ⟨sM, hsM, hQ_pos, rfl⟩
    have hsMU : sUmbilic ν < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    have hFB0 := sFBState_pos hν (hU.1.trans hsMU).le
    have hFBU := sFBState_lt_sUmbilic hν hsM_half
    have hF_char := leftCharUShock_sFBState hμw hμo hμg Γ hsMU hsM_half hsM.2 hQ_pos
    refine ⟨mem_generalUCB_iff.mpr
        ⟨invState_mem_satTriangle hμw hμo hμg Γ ⟨hFB0.le, hFBU.le.trans hU.2.le⟩,
        invState_mem_satTriangle hμw hμo hμg Γ ⟨hU.1.le.trans hsMU.le, hsM.2⟩, hF_char⟩,
      ⟨sFBState ν sM, ⟨hFB0.le, hFBU⟩, rfl⟩, ⟨sM, ⟨hsMU, hsM.2⟩, rfl⟩⟩

private lemma invGUB_param_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invGUB μw μo μg Γ ↔
      ∃ s ∈ Ioo (sFState (viscRatio μw μo μg Γ) 1) (sB1 (viscRatio μw μo μg Γ)),
        p = (invState μw μo μg Γ s, invOpposite μw μo μg Γ,
          invShockSpeed (viscRatio μw μo μg Γ) s 1) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · intro hp
    obtain ⟨sL, hsL, sM, hsM, σ, rfl, hpG⟩ := exists_invTriple_unpack hp
    rw [mem_generalGUB_iff] at hpG
    dsimp only at hpG
    have hsM1 : sM = 1 := by
      by_contra hne
      have hsM_oo : sM ∈ Ioo (0 : ℝ) 1 :=
        ⟨hU.1.trans hsM.1, lt_of_le_of_ne hsM.2 hne⟩
      have hint := invState_mem_satTriangleInterior hμw hμo hμg Γ hsM_oo
      have hbd := hpG.2
      rw [boundarySatTriangle_eq_frontier, frontier, isClosed_satTriangle.closure_eq,
        ← satTriangleInterior_eq_interior] at hbd
      exact hbd.2 hint
    subst hsM1
    have hadm := (admissibleUndercompressive_invState_iff hμw hμo hμg Γ
      ⟨hsL.1, hsL.2.le.trans hU.2.le⟩ hsM (hsL.2.trans hsM.1).ne).mp hpG.1
    refine ⟨sL, ⟨?_, ?_⟩, ?_⟩
    · by_cases hQ : polyQ ν 1 ≤ 0
      · rw [sFState_eq_sFAState hQ]; exact hadm.2.2.2.1 hQ
      · rw [sFState_eq_sFBState (not_le.mp hQ)]; exact hadm.2.2.2.2 (not_le.mp hQ)
    · rw [← sSState_one ν]; exact hadm.2.2.1
    · rw [invState_one, hadm.1]
  · rintro ⟨s, hs, rfl⟩
    have h1U : sUmbilic ν < 1 := hU.2
    have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hF0 := sFState_pos hν zero_lt_one
    have hB1U := (sB2_lt_sB1_lt_sUmbilic hν).2.2.1
    have hs0 : 0 ≤ s := hF0.le.trans hs.1.le
    have hsU : s < sUmbilic ν := hs.2.trans hB1U
    have hs1 : s ≤ 1 := hsU.le.trans hU.2.le
    have hadm : IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
        (invShockSpeed ν s 1) (invState μw μo μg Γ s) (invOpposite μw μo μg Γ) := by
      rw [← invState_one μw μo μg Γ]
      refine (admissibleUndercompressive_invState_iff hμw hμo hμg Γ ⟨hs0, hs1⟩ ⟨h1U, le_rfl⟩
        (hsU.trans h1U).ne).mpr ⟨rfl, hhalf1, by rw [sSState_one]; exact hs.2,
          fun hQ ↦ ?_, fun hQ ↦ ?_⟩
      · have hL := hs.1; rwa [sFState_eq_sFAState hQ] at hL
      · have hL := hs.1; rwa [sFState_eq_sFBState hQ] at hL
    exact ⟨mem_generalGUB_iff.mpr ⟨hadm, invOpposite_mem_boundarySatTriangle hμw hμo hμg Γ⟩,
      ⟨s, ⟨hs0, hsU⟩, rfl⟩, ⟨1, ⟨h1U, le_rfl⟩, (invState_one μw μo μg Γ).symm⟩⟩

end InvariantBoundaries

/-! ### 2. Boundary Characterization Lemmas (`lem:transnu4bondaries`–`menor1`) -/

section BoundaryRegimes

private lemma image_left_of_param_iff {α β γ : Type*}
    {S : Set (α × β × γ)} {P : ℝ → Prop} {f : ℝ → α} {g : ℝ → β} {h : ℝ → γ}
    (hS : ∀ p, p ∈ S ↔ ∃ s, P s ∧ p = (f s, g s, h s)) :
    (fun p : α × β × γ ↦ (p.1, p.2.2)) '' S = (fun s ↦ (f s, h s)) '' {s | P s} := by
  ext q
  simp only [mem_image, hS, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩

private lemma image_right_of_param_iff {α β γ : Type*}
    {S : Set (α × β × γ)} {P : ℝ → Prop} {f : ℝ → α} {g : ℝ → β} {h : ℝ → γ}
    (hS : ∀ p, p ∈ S ↔ ∃ s, P s ∧ p = (f s, g s, h s)) :
    (fun p : α × β × γ ↦ (p.2.1, p.2.2)) '' S = (fun s ↦ (g s, h s)) '' {s | P s} := by
  ext q
  simp only [mem_image, hS, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩

private lemma invGUBPlus_eq_Ioo {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    let ν := viscRatio μw μo μg Γ
    invGUBPlus μw μo μg Γ = {p | p.1 = invOpposite μw μo μg Γ ∧
      p.2 ∈ Ioo (invShockSpeed ν (sB1 ν) 1) (invShockSpeed ν (sFState ν 1) 1)} := by
  set ν := viscRatio μw μo μg Γ
  have hν := viscRatio_pos hμw hμo hμg Γ
  have heqPlus : invGUBPlus μw μo μg Γ = invCurvePlusOpen μw μo μg Γ 1 := by
    ext q
    rw [mem_invCurvePlusOpen_iff_exists hμw hμo hμg Γ (sUmbilic_mem_Ioo hν).2 (by norm_num) le_rfl]
    simp only [invGUBPlus, mem_image, invGUB_param_iff hμw hμo hμg Γ, sSState_one, invState_one]
    constructor
    · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rw [heqPlus]
  ext q
  simp only [mem_invCurvePlusOpen_iff, invState_one, sSState_one, mem_ofPred_eq]
  rfl

private lemma tendsto_invCurve_comp {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {g : ℝ → ℝ} (a b c : ℝ) (hg : ContinuousAt g a) (hgb : g a = b)
    (hs : invShockSpeed (viscRatio μw μo μg Γ) b a = c) (S : Set ℝ) :
    Tendsto (fun sM ↦ (invState μw μo μg Γ (g sM),
        invShockSpeed (viscRatio μw μo μg Γ) (g sM) sM)) (𝓝[S] a)
        (𝓝 (invState μw μo μg Γ b, c)) ∧
      Tendsto (fun sM ↦ (invState μw μo μg Γ sM,
        invShockSpeed (viscRatio μw μo μg Γ) (g sM) sM)) (𝓝[S] a)
        (𝓝 (invState μw μo μg Γ a, c)) := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hcontPair : ContinuousAt (fun sM ↦ (g sM, sM)) a := hg.prodMk continuousAt_id
  have hcontSp : ContinuousAt (fun sM ↦ invShockSpeed (viscRatio μw μo μg Γ) (g sM) sM) a :=
    (continuousAt_invShockSpeed hν (g a) a).comp_of_eq hcontPair rfl
  have hsp_eq : invShockSpeed (viscRatio μw μo μg Γ) (g a) a = c := by rw [hgb, hs]
  exact ⟨tendsto_pair_right_of_continuousAt a
      ((continuous_invState μw μo μg Γ).continuousAt.comp hg)
      (congrArg (invState μw μo μg Γ) hgb) hcontSp hsp_eq S,
    tendsto_pair_right_of_continuousAt a (continuous_invState μw μo μg Γ).continuousAt
      rfl hcontSp hsp_eq S⟩

private lemma polyQ_sFastDoubleRight {ν : ℝ} (h1 : 1 < ν) :
    polyQ ν (sFastDoubleRight ν) = 0 := by
  have hν : 0 < ν := by linarith
  set r := Real.sqrt (2 * ν * (ν + 1))
  have hr_sq : r ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  rw [polyQ_apply, sFastDoubleRight_apply]
  change (4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
    4 * ν * ((ν + r) / (2 * (ν + 2))) - ν = 0
  have hmul : ((4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
      4 * ν * ((ν + r) / (2 * (ν + 2))) - ν) * (ν + 2) =
      r ^ 2 - 2 * ν * (ν + 1) := by
    field_simp [(by linarith : ν + 2 ≠ 0)]; ring
  rw [hr_sq, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (by linarith)

/-- **Lemma (`lem:transnu4bondaries`)**: for `1 < ν_Γ ≤ 8`, the undercompressive surface
associated with `[Γ, B]` has all four boundary types `SCB`, `FCB`, `UCB`, and `GUB`, connecting
respectively:
1. `SCB^-` between `\widehat{B_1}` and `\widehat{U}`, `SCB^+` between `\widehat{U}` and
   `\widehat{B}`;
2. `FCB^-` between `\widehat{Y_L^Γ}` and `\widehat{U}`, `FCB^+` between `\widehat{U}` and
   `\widehat{Y_R^Γ}`;
3. `UCB^-` between `\widehat{B_2}` and `\widehat{Y_L^Γ}`, `UCB^+` between `\widecheck{B}` and
   `\widehat{Y_R^Γ}`;
4. `GUB^-` between `\widehat{B_2}` and `\widehat{B_1}`, `GUB^+` between `\widecheck{B}` and
   `\widehat{B}`. -/
theorem lem_transnu4bondaries {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h1 : 1 < viscRatio μw μo μg Γ) (h8 : viscRatio μw μo μg Γ ≤ 8) :
    let ν := viscRatio μw μo μg Γ
    let inv := invState μw μo μg Γ
    let sU := sUmbilic ν
    let sYL := sFastDoubleLeft ν
    let sYR := sFastDoubleRight ν
    let B := invOpposite μw μo μg Γ
    let Umb := umbilicPoint μw μo μg
    let B1Hat := (inv (sB1 ν), invShockSpeed ν (sB1 ν) 1)
    let BHat := (B, invShockSpeed ν (sB1 ν) 1)
    let B2Hat := (inv (sB2 ν), invShockSpeed ν (sB2 ν) 1)
    let BCheck := (B, invShockSpeed ν (sB2 ν) 1)
    let YLHat := (inv sYL, invShockSpeed ν sYL sYR)
    let YRHat := (inv sYR, invShockSpeed ν sYL sYR)
    let UHat := (Umb, (2 : ℝ))
    (invSCBMinus μw μo μg Γ = (fun sM ↦ (inv (sSState ν sM),
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sU 1 ∧
      invSCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sU 1 ∧
      (inv (sSState ν 1), invShockSpeed ν (sSState ν 1) 1) = B1Hat ∧
      (inv 1, invShockSpeed ν (sSState ν 1) 1) = BHat ∧
      Tendsto (fun sM ↦ (inv (sSState ν sM), invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat)) ∧
    (invFCBMinus μw μo μg Γ = (fun sM ↦ (inv (sFAState ν sM),
        invShockSpeed ν (sFAState ν sM) sM)) '' Ioo sU sYR ∧
      invFCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sFAState ν sM) sM)) '' Ioo sU sYR ∧
      Tendsto (fun sM ↦ (inv (sFAState ν sM), invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv (sFAState ν sM), invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[<] sYR) (𝓝 YLHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[<] sYR) (𝓝 YRHat)) ∧
    (invUCBMinus μw μo μg Γ = (fun sM ↦ (inv (sFBState ν sM),
        invShockSpeed ν (sFBState ν sM) sM)) '' Ioc sYR 1 ∧
      invUCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sFBState ν sM) sM)) '' Ioc sYR 1 ∧
      (inv (sFBState ν 1), invShockSpeed ν (sFBState ν 1) 1) = B2Hat ∧
      (inv 1, invShockSpeed ν (sFBState ν 1) 1) = BCheck ∧
      Tendsto (fun sM ↦ (inv (sFBState ν sM), invShockSpeed ν (sFBState ν sM) sM))
        (𝓝[>] sYR) (𝓝 YLHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sFBState ν sM) sM))
        (𝓝[>] sYR) (𝓝 YRHat)) ∧
    (invGUBMinus μw μo μg Γ = (fun s ↦ (inv s, invShockSpeed ν s 1)) '' Ioo (sB2 ν) (sB1 ν) ∧
      invGUBPlus μw μo μg Γ = {p | p.1 = B ∧
        p.2 ∈ Ioo (invShockSpeed ν (sB1 ν) 1) (invShockSpeed ν (sB2 ν) 1)}) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  have hmax : max (1 / 2 : ℝ) (sUmbilic ν) = sUmbilic ν := max_eq_right hU12.le
  obtain ⟨_, _, hUR, hR1⟩ := sFastDouble_bounds h1 h8
  have hSUpos : 0 < sUmbilic ν := (sUmbilic_mem_Ioo hν).1
  have hUeq := invState_sUmbilic hμw hμo hμg Γ
  have hSpU := invShockSpeed_sUmbilic_sUmbilic hν
  have htS := tendsto_invCurve_comp hμw hμo hμg Γ (sUmbilic ν) (sUmbilic ν) 2
    (continuous_sSState hν).continuousAt (sSState_sUmbilic hν) hSpU (Ioi (sUmbilic ν))
  have htFA_U := tendsto_invCurve_comp hμw hμo hμg Γ (sUmbilic ν) (sUmbilic ν) 2
    (continuousAt_sFAState hν hSUpos) (sFAState_sUmbilic h1.le) hSpU (Ioi (sUmbilic ν))
  have htFA_R := tendsto_invCurve_comp hμw hμo hμg Γ (sFastDoubleRight ν) (sFastDoubleLeft ν)
    (invShockSpeed ν (sFastDoubleLeft ν) (sFastDoubleRight ν))
    (continuousAt_sFAState hν (hSUpos.trans hUR)) (sFAState_sFastDoubleRight hν) rfl
    (Iio (sFastDoubleRight ν))
  have htFB_R := tendsto_invCurve_comp hμw hμo hμg Γ (sFastDoubleRight ν) (sFastDoubleLeft ν)
    (invShockSpeed ν (sFastDoubleLeft ν) (sFastDoubleRight ν))
    (continuous_sFBState hν).continuousAt (sFBState_sFastDoubleRight h1 h8) rfl
    (Ioi (sFastDoubleRight ν))
  rw [hUeq] at htS htFA_U
  have hFCB_set : {sM : ℝ | sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic ν)) 1 ∧ polyQ ν sM < 0} =
      Ioo (sUmbilic ν) (sFastDoubleRight ν) := by
    ext sM; simp only [mem_ofPred_eq, hmax, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨hsU, _⟩, hQ⟩
      have hle := (polyQ_le_zero_iff_le_sFastDoubleRight h1 (hSUpos.le.trans hsU.le)).mp hQ.le
      exact ⟨hsU, lt_of_le_of_ne hle fun heq ↦ by
        rw [heq, polyQ_sFastDoubleRight h1] at hQ; exact lt_irrefl 0 hQ⟩
    · rintro ⟨hsU, hsR⟩
      exact ⟨⟨hsU, hsR.le.trans hR1⟩,
        polyQ_neg_of_lt_sFastDoubleRight h1 (hSUpos.le.trans hsU.le) hsR⟩
  have hUCB_set : {sM : ℝ | sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic ν)) 1 ∧ 0 < polyQ ν sM} =
      Ioc (sFastDoubleRight ν) 1 := by
    ext sM; simp only [mem_ofPred_eq, hmax, mem_Ioc]
    constructor
    · rintro ⟨⟨hsU, hs1⟩, hQ⟩
      refine ⟨lt_of_not_ge fun hle ↦ hQ.not_ge ?_, hs1⟩
      exact (polyQ_le_zero_iff_le_sFastDoubleRight h1 (hSUpos.le.trans hsU.le)).mpr hle
    · rintro ⟨hRs, hs1⟩
      refine ⟨⟨hUR.trans hRs, hs1⟩, lt_of_not_ge fun hle ↦ ?_⟩
      have := (polyQ_le_zero_iff_le_sFastDoubleRight h1
        ((hSUpos.trans hUR).le.trans hRs.le)).mp hle
      linarith
  have hSCB_iff : ∀ p, p ∈ invSCB μw μo μg Γ ↔ ∃ sM ∈ Ioc (sUmbilic ν) 1,
      p = (invState μw μo μg Γ (sSState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sSState ν sM) sM) := by
    intro p
    have hm : max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)) = sUmbilic ν := hmax
    simpa only [hm] using invSCB_param_iff hμw hμo hμg Γ (p := p)
  have hFCB_iff : ∀ p, p ∈ invFCB μw μo μg Γ ↔ ∃ sM,
      (sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic ν)) 1 ∧ polyQ ν sM < 0) ∧
      p = (invState μw μo μg Γ (sFAState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sFAState ν sM) sM) := by
    intro p; simpa only [and_assoc] using invFCB_param_iff hμw hμo hμg Γ (p := p)
  have hUCB_iff : ∀ p, p ∈ invUCB μw μo μg Γ ↔ ∃ sM,
      (sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic ν)) 1 ∧ 0 < polyQ ν sM) ∧
      p = (invState μw μo μg Γ (sFBState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sFBState ν sM) sM) := by
    intro p; simpa only [and_assoc] using invUCB_param_iff hμw hμo hμg Γ (p := p)
  have hF1 : sFState (viscRatio μw μo μg Γ) 1 = sB2 ν := sFState_one_of_le_eight hν h8
  have hGUB_iff : ∀ p, p ∈ invGUB μw μo μg Γ ↔ ∃ s ∈ Ioo (sB2 ν) (sB1 ν),
      p = (invState μw μo μg Γ s, invOpposite μw μo μg Γ, invShockSpeed ν s 1) := by
    intro p; simpa only [hF1] using invGUB_param_iff hμw hμo hμg Γ (p := p)
  refine ⟨⟨image_left_of_param_iff hSCB_iff, image_right_of_param_iff hSCB_iff,
      by rw [sSState_one], by rw [sSState_one, invState_one], htS.1, htS.2⟩,
    ⟨by rw [invFCBMinus, image_left_of_param_iff hFCB_iff, hFCB_set],
      by rw [invFCBPlus, image_right_of_param_iff hFCB_iff, hFCB_set],
      htFA_U.1, htFA_U.2, htFA_R.1, htFA_R.2⟩,
    ⟨by rw [invUCBMinus, image_left_of_param_iff hUCB_iff, hUCB_set],
      by rw [invUCBPlus, image_right_of_param_iff hUCB_iff, hUCB_set],
      by rw [sFBState_one hν], by rw [sFBState_one hν, invState_one], htFB_R.1, htFB_R.2⟩,
    ⟨image_left_of_param_iff hGUB_iff,
      by simpa only [hF1] using invGUBPlus_eq_Ioo hμw hμo hμg Γ⟩⟩

/-- **Lemma (`lem:transnu3bondariesmayor8`)**: for `ν_Γ > 8`, the `UCB` boundary is empty and the
undercompressive surface associated with `[Γ, B]` has three boundary pairs:
1. `SCB^-` between `\widehat{B_1}` and `\widehat{U}`, `SCB^+` between `\widehat{U}` and
   `\widehat{B}`;
2. `FCB^-` between `\widehat{B_2^*}` and `\widehat{U}`, `FCB^+` between
   `\widecheck{B} = (B, 2)` and `\widehat{U}`;
3. `GUB^-` between `\widehat{B_2^*}` and `\widehat{B_1}`, and `GUB^+` between `\widehat{B}` and
   `\widecheck{B} = (B, 2)` (repairing the typographical `\widehat{U}` endpoint in `main.tex`
   line 1113). -/
theorem lem_transnu3bondariesmayor8 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h8 : 8 < viscRatio μw μo μg Γ) :
    let ν := viscRatio μw μo μg Γ
    let inv := invState μw μo μg Γ
    let sU := sUmbilic ν
    let B := invOpposite μw μo μg Γ
    let Umb := umbilicPoint μw μo μg
    let B1Hat := (inv (sB1 ν), invShockSpeed ν (sB1 ν) 1)
    let BHat := (B, invShockSpeed ν (sB1 ν) 1)
    let B2StarHat := (inv (sB2Star ν), invShockSpeed ν (sB2Star ν) 1)
    let BCheck := (B, (2 : ℝ))
    let UHat := (Umb, (2 : ℝ))
    (invSCBMinus μw μo μg Γ = (fun sM ↦ (inv (sSState ν sM),
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sU 1 ∧
      invSCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sU 1 ∧
      (inv (sSState ν 1), invShockSpeed ν (sSState ν 1) 1) = B1Hat ∧
      (inv 1, invShockSpeed ν (sSState ν 1) 1) = BHat ∧
      Tendsto (fun sM ↦ (inv (sSState ν sM), invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat)) ∧
    (invFCBMinus μw μo μg Γ = (fun sM ↦ (inv (sFAState ν sM),
        invShockSpeed ν (sFAState ν sM) sM)) '' Ioc sU 1 ∧
      invFCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sFAState ν sM) sM)) '' Ioc sU 1 ∧
      (inv (sFAState ν 1), invShockSpeed ν (sFAState ν 1) 1) = B2StarHat ∧
      (inv 1, invShockSpeed ν (sFAState ν 1) 1) = BCheck ∧
      Tendsto (fun sM ↦ (inv (sFAState ν sM), invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sFAState ν sM) sM))
        (𝓝[>] sU) (𝓝 UHat)) ∧
    (invGUBMinus μw μo μg Γ = (fun s ↦ (inv s, invShockSpeed ν s 1)) ''
        Ioo (sB2Star ν) (sB1 ν) ∧
      invGUBPlus μw μo μg Γ = {p | p.1 = B ∧
        p.2 ∈ Ioo (invShockSpeed ν (sB1 ν) 1) (2 : ℝ)} ∧
      invShockSpeed ν (sB1 ν) 1 < 2) ∧
    (invUCBMinus μw μo μg Γ = ∅ ∧ invUCBPlus μw μo μg Γ = ∅) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have h1 : 1 < ν := by linarith
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  have hmax : max (1 / 2 : ℝ) (sUmbilic ν) = sUmbilic ν := max_eq_right hU12.le
  have hUeq := invState_sUmbilic hμw hμo hμg Γ
  have hSpU := invShockSpeed_sUmbilic_sUmbilic hν
  have hB2star_speed : invShockSpeed ν (sB2Star ν) 1 = 2 := by
    obtain ⟨_, _, _, _, _, _, h1_eq, _⟩ := cor_x1x2r8 hμw hμo hμg Γ h8 ⟨hU.2, le_rfl⟩
    have hsp1 := (h1_eq rfl).2
    have hfast1 : fastSpeed μw μo μg (invOpposite μw μo μg Γ) = 2 := by
      rw [← invState_one μw μo μg Γ,
        (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hU.2.le).2,
        lambdaA_eq_reduced hμw hμo hμg Γ 1, reducedDenom_one]
      norm_num
    linarith
  have htS := tendsto_invCurve_comp hμw hμo hμg Γ (sUmbilic ν) (sUmbilic ν) 2
    (continuous_sSState hν).continuousAt (sSState_sUmbilic hν) hSpU (Ioi (sUmbilic ν))
  have htFA := tendsto_invCurve_comp hμw hμo hμg Γ (sUmbilic ν) (sUmbilic ν) 2
    (continuousAt_sFAState hν hU.1) (sFAState_sUmbilic h1.le) hSpU (Ioi (sUmbilic ν))
  rw [hUeq] at htS htFA
  have hSCB_iff : ∀ p, p ∈ invSCB μw μo μg Γ ↔ ∃ sM ∈ Ioc (sUmbilic ν) 1,
      p = (invState μw μo μg Γ (sSState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sSState ν sM) sM) := by
    intro p
    have hm : max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)) = sUmbilic ν := hmax
    simpa only [hm] using invSCB_param_iff hμw hμo hμg Γ (p := p)
  have hFCB_iff : ∀ p, p ∈ invFCB μw μo μg Γ ↔ ∃ sM ∈ Ioc (sUmbilic ν) 1,
      p = (invState μw μo μg Γ (sFAState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sFAState ν sM) sM) := by
    intro p
    rw [invFCB_param_iff hμw hμo hμg Γ, hmax]
    exact exists_congr fun sM ↦
      ⟨fun ⟨hsM, _, heq⟩ ↦ ⟨hsM, heq⟩,
        fun ⟨hsM, heq⟩ ↦ ⟨hsM, polyQ_neg_of_eight_lt h8 (hU.1.trans hsM.1).le hsM.2, heq⟩⟩
  have hF1 : sFState (viscRatio μw μo μg Γ) 1 = sB2Star ν := sFState_one_of_eight_lt h8
  have hGUB_iff : ∀ p, p ∈ invGUB μw μo μg Γ ↔ ∃ s ∈ Ioo (sB2Star ν) (sB1 ν),
      p = (invState μw μo μg Γ s, invOpposite μw μo μg Γ, invShockSpeed ν s 1) := by
    intro p; simpa only [hF1] using invGUB_param_iff hμw hμo hμg Γ (p := p)
  have hUCB_empty : invUCB μw μo μg Γ = ∅ := by
    ext p; simp only [invUCB_param_iff hμw hμo hμg Γ, mem_empty_iff_false, iff_false]
    rintro ⟨sM, hsM, hQ, _⟩
    have := polyQ_neg_of_eight_lt h8 (hU.1.trans ((le_max_right _ _).trans_lt hsM.1)).le hsM.2
    linarith
  have hB2sp : invShockSpeed (viscRatio μw μo μg Γ)
      (sFState (viscRatio μw μo μg Γ) 1) 1 = 2 := by
    rw [hF1]; exact hB2star_speed
  refine ⟨⟨image_left_of_param_iff hSCB_iff, image_right_of_param_iff hSCB_iff,
      by rw [sSState_one], by rw [sSState_one, invState_one], htS.1, htS.2⟩,
    ⟨image_left_of_param_iff hFCB_iff, image_right_of_param_iff hFCB_iff,
      by rw [sFAState_one], by rw [sFAState_one, invState_one, hB2star_speed], htFA.1, htFA.2⟩,
    ⟨image_left_of_param_iff hGUB_iff,
      by simpa only [hB2sp] using invGUBPlus_eq_Ioo hμw hμo hμg Γ,
      invShockSpeed_sB1_one_lt_two hν⟩,
    by simp [invUCBMinus, hUCB_empty], by simp [invUCBPlus, hUCB_empty]⟩

/-- Sharp refutation of the `main.tex` line 1113 typo claiming `\widehat{U}` is an endpoint of
`GUB^+` for `ν_Γ > 8`: `(umbilicPoint, 2)` does not even lie in `closure (invGUBPlus Γ)`. -/
theorem lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h8 : 8 < viscRatio μw μo μg Γ) :
    (umbilicPoint μw μo μg, (2 : ℝ)) ∉ closure (invGUBPlus μw μo μg Γ) := by
  have hsub : invGUBPlus μw μo μg Γ ⊆ {p : (Fin 2 → ℝ) × ℝ | p.1 = invOpposite μw μo μg Γ} := by
    intro p hp
    rcases (lem_transnu3bondariesmayor8 hμw hμo hμg Γ h8).2.2.1 with ⟨_, hG, _⟩
    rw [hG] at hp
    exact hp.1
  have hcl : IsClosed {p : (Fin 2 → ℝ) × ℝ | p.1 = invOpposite μw μo μg Γ} :=
    isClosed_eq continuous_fst continuous_const
  intro hmem
  have hEq : umbilicPoint μw μo μg = invOpposite μw μo μg Γ :=
    (closure_minimal hsub hcl) hmem
  have hint := umbilicPoint_mem_satTriangleInterior hμw hμo hμg
  rw [hEq, satTriangleInterior_eq_interior] at hint
  have hbd := invOpposite_mem_boundarySatTriangle hμw hμo hμg Γ
  rw [boundarySatTriangle_eq_frontier, frontier, isClosed_satTriangle.closure_eq] at hbd
  exact hbd.2 hint

/-- **Lemma (`lem:transnu3bondariesmenor1`)**: for `0 < ν_Γ ≤ 1`, the `FCB` boundary is empty and
the undercompressive surface associated with `[Γ, B]` has three boundary pairs:
1. `SCB^-` between `\widehat{B_1}` and `\widehat{U}`, `SCB^+` between `\widehat{B}` and
   `\widehat{B_0} = (B_0, 2)`;
2. `UCB^-` between `\widehat{B_2}` and `\widehat{U}`, `UCB^+` between `\widecheck{B}` and
   `\widehat{B_0} = (B_0, 2)`;
3. `GUB^-` between `\widehat{B_2}` and `\widehat{B_1}`, `GUB^+` between `\widecheck{B}` and
   `\widehat{B}`. -/
theorem lem_transnu3bondariesmenor1 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hν1 : viscRatio μw μo μg Γ ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    let inv := invState μw μo μg Γ
    let B := invOpposite μw μo μg Γ
    let Umb := umbilicPoint μw μo μg
    let B0 := inv sB0
    let B1Hat := (inv (sB1 ν), invShockSpeed ν (sB1 ν) 1)
    let BHat := (B, invShockSpeed ν (sB1 ν) 1)
    let B2Hat := (inv (sB2 ν), invShockSpeed ν (sB2 ν) 1)
    let BCheck := (B, invShockSpeed ν (sB2 ν) 1)
    let B0Hat := (B0, (2 : ℝ))
    let UHat := (Umb, (2 : ℝ))
    (invSCBMinus μw μo μg Γ = (fun sM ↦ (inv (sSState ν sM),
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sB0 1 ∧
      invSCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sSState ν sM) sM)) '' Ioc sB0 1 ∧
      (inv (sSState ν 1), invShockSpeed ν (sSState ν 1) 1) = B1Hat ∧
      (inv 1, invShockSpeed ν (sSState ν 1) 1) = BHat ∧
      Tendsto (fun sM ↦ (inv (sSState ν sM), invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sB0) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sSState ν sM) sM))
        (𝓝[>] sB0) (𝓝 B0Hat)) ∧
    (invUCBMinus μw μo μg Γ = (fun sM ↦ (inv (sFBState ν sM),
        invShockSpeed ν (sFBState ν sM) sM)) '' Ioc sB0 1 ∧
      invUCBPlus μw μo μg Γ = (fun sM ↦ (inv sM,
        invShockSpeed ν (sFBState ν sM) sM)) '' Ioc sB0 1 ∧
      (inv (sFBState ν 1), invShockSpeed ν (sFBState ν 1) 1) = B2Hat ∧
      (inv 1, invShockSpeed ν (sFBState ν 1) 1) = BCheck ∧
      Tendsto (fun sM ↦ (inv (sFBState ν sM), invShockSpeed ν (sFBState ν sM) sM))
        (𝓝[>] sB0) (𝓝 UHat) ∧
      Tendsto (fun sM ↦ (inv sM, invShockSpeed ν (sFBState ν sM) sM))
        (𝓝[>] sB0) (𝓝 B0Hat)) ∧
    (invGUBMinus μw μo μg Γ = (fun s ↦ (inv s, invShockSpeed ν s 1)) '' Ioo (sB2 ν) (sB1 ν) ∧
      invGUBPlus μw μo μg Γ = {p | p.1 = B ∧
        p.2 ∈ Ioo (invShockSpeed ν (sB1 ν) 1) (invShockSpeed ν (sB2 ν) 1)}) ∧
    (invFCBMinus μw μo μg Γ = ∅ ∧ invFCBPlus μw μo μg Γ = ∅) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU_le : sUmbilic ν ≤ 1 / 2 := (sInflection_le_half_iff hν).mp hν1 |>.1
  have hmax : max (1 / 2 : ℝ) (sUmbilic ν) = 1 / 2 := max_eq_left hU_le
  have hUeq := invState_sUmbilic hμw hμo hμg Γ
  have hSpH := invShockSpeed_sUmbilic_half hν
  have htS := tendsto_invCurve_comp hμw hμo hμg Γ sB0 (sUmbilic ν) 2
    (continuous_sSState hν).continuousAt (by rw [sB0_eq, sSState_half hν.ne'])
    (by rw [sB0_eq]; exact hSpH) (Ioi sB0)
  have htFB := tendsto_invCurve_comp hμw hμo hμg Γ sB0 (sUmbilic ν) 2
    (continuous_sFBState hν).continuousAt (by rw [sB0_eq, sFBState_half hν])
    (by rw [sB0_eq]; exact hSpH) (Ioi sB0)
  rw [hUeq] at htS htFB
  have h8 : ν ≤ 8 := hν1.trans (by norm_num)
  have hSCB_iff : ∀ p, p ∈ invSCB μw μo μg Γ ↔ ∃ sM ∈ Ioc sB0 1,
      p = (invState μw μo μg Γ (sSState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sSState ν sM) sM) := by
    intro p
    have hm : max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)) = sB0 := by
      rw [sB0_eq]; exact hmax
    simpa only [hm] using invSCB_param_iff hμw hμo hμg Γ (p := p)
  have hUCB_iff : ∀ p, p ∈ invUCB μw μo μg Γ ↔ ∃ sM ∈ Ioc sB0 1,
      p = (invState μw μo μg Γ (sFBState ν sM), invState μw μo μg Γ sM,
        invShockSpeed ν (sFBState ν sM) sM) := by
    intro p
    rw [invUCB_param_iff hμw hμo hμg Γ, hmax, sB0_eq]
    exact exists_congr fun sM ↦
      ⟨fun ⟨hsM, _, heq⟩ ↦ ⟨hsM, heq⟩,
        fun ⟨hsM, heq⟩ ↦ ⟨hsM, polyQ_pos_of_nu_le_one hν hν1 hsM.1, heq⟩⟩
  have hF1 : sFState (viscRatio μw μo μg Γ) 1 = sB2 ν := sFState_one_of_le_eight hν h8
  have hGUB_iff : ∀ p, p ∈ invGUB μw μo μg Γ ↔ ∃ s ∈ Ioo (sB2 ν) (sB1 ν),
      p = (invState μw μo μg Γ s, invOpposite μw μo μg Γ, invShockSpeed ν s 1) := by
    intro p; simpa only [hF1] using invGUB_param_iff hμw hμo hμg Γ (p := p)
  have hFCB_empty : invFCB μw μo μg Γ = ∅ := by
    ext p; simp only [invFCB_param_iff hμw hμo hμg Γ, mem_empty_iff_false, iff_false]
    rintro ⟨sM, hsM, hQ, _⟩
    linarith [polyQ_pos_of_nu_le_one hν hν1 ((le_max_left _ _).trans_lt hsM.1)]
  refine ⟨⟨image_left_of_param_iff hSCB_iff, image_right_of_param_iff hSCB_iff,
      by rw [sSState_one], by rw [sSState_one, invState_one], htS.1, htS.2⟩,
    ⟨image_left_of_param_iff hUCB_iff, image_right_of_param_iff hUCB_iff,
      by rw [sFBState_one hν], by rw [sFBState_one hν, invState_one], htFB.1, htFB.2⟩,
    ⟨image_left_of_param_iff hGUB_iff,
      by simpa only [hF1] using invGUBPlus_eq_Ioo hμw hμo hμg Γ⟩,
    by simp [invFCBMinus, hFCB_empty], by simp [invFCBPlus, hFCB_empty]⟩

end BoundaryRegimes

/-! ### 3. The `(U, B_0]` Gap and Mixed-Contact Compatibility Boundary -/

section GapAndCompatibility

/-- **The `(U, B_0]` projection gap and transitional-rarefaction bridge (`Remark`, `Claim`,
Section 6)**: whenever a right state `s_R` lies in `(s_U, s_{B_0}]` (which forces `0 < ν_Γ < 1`):
1. `(invState Γ s_R, σ) ∉ invSurfacePlus` for every speed `σ ∈ ℝ`, and no distinct left state
   `invState Γ s_L` (`s_L ∈ [0, 1]`) forms an admissible undercompressive shock to
   `invState Γ s_R`;
2. when `ν_Γ < 1`, every `s_U ∈ [0, s_U]` connects to `invState Γ s_R` via a transitional
   rarefaction (`thm_transRaref`). -/
theorem identitySurface_gap_before_D0 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sR : ℝ} (hsR : sR ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) sB0) :
    (∀ σ : ℝ, (invState μw μo μg Γ sR, σ) ∉ invSurfacePlus μw μo μg Γ) ∧
      (∀ sL ∈ Icc (0 : ℝ) 1, sL ≠ sR →
        ¬ ∃ σ : ℝ, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1) σ
          (invState μw μo μg Γ sL) (invState μw μo μg Γ sR)) ∧
      (viscRatio μw μo μg Γ < 1 →
        ∀ sU ∈ Icc (0 : ℝ) (sUmbilic (viscRatio μw μo μg Γ)),
          let ν := viscRatio μw μo μg Γ
          let sUm := sUmbilic ν
          let M := invState μw μo μg Γ sR
          let Umb := invState μw μo μg Γ sUm
          IsInvariantRarefaction μw μo μg Γ true sU sUm ∧
            IsSpeedCompatible (fastSpeed μw μo μg Umb) (slowSpeed μw μo μg Umb) ∧
            (sR ≤ sInflection ν → IsInvariantRarefaction μw μo μg Γ false sUm sR) ∧
            (sInflection ν < sR →
              let s3 := sM3State ν sR
              let M3 := invState μw μo μg Γ s3
              s3 ∈ Ico sUm (sInflection ν) ∧
                IsInvariantRarefaction μw μo μg Γ false sUm s3 ∧
                IsSpeedCompatible (slowSpeed μw μo μg M3) (invShockSpeed ν s3 sR) ∧
                IsLeftCharSShock μw μo μg (invShockSpeed ν s3 sR) M3 M ∧
                ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
                  (invShockSpeed ν s3 sR) M3 M γ)) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  refine ⟨fun σ hmem ↦ ?_, fun sL hsL hne ↦
    claim_L1145_no_undercompressive_before_D0 hμw hμo hμg Γ hsR hsL hne,
    fun hlt sU hsU ↦ thm_transRaref hμw hμo hμg Γ hlt hsU hsR⟩
  rw [invSurfacePlus_eq_iUnion hμw hμo hμg Γ, mem_iUnion] at hmem
  rcases hmem with ⟨sM, hmem⟩
  rw [mem_iUnion] at hmem
  rcases hmem with ⟨hsM, hcurve⟩
  rw [mem_invCurvePlusOpen_iff] at hcurve
  have hseq := congrArg (effSat Γ) hcurve.1
  simp only [effSat_invState heff] at hseq
  have hsM_half : (1 / 2 : ℝ) < sM := (le_max_left _ _).trans_lt hsM.1
  rw [sB0_eq] at hsR
  linarith [hsR.2]

/-- **Remark (`rem:transitionalBY1`)**: on any invariant line `[Γ, B]` flanking a type-`II`
umbilic region (`InFlankingTypeIIRegion`), a mixed double contact state `X^Γ` along `(U, B]` exists
iff `(ν_Γ^-)^2 / ν_Γ ≤ 8`. When `(ν_Γ^-)^2 / ν_Γ > 8`, no `X^Γ` exists in `Ω` (and `8 < ν_Γ`),
whereas when `(ν_Γ^-)^2 / ν_Γ ≤ 8`, every `M` between `X^Γ` and `B` has a nonempty
undercompressive segment `Ioo (sFState ν sM) (sSState ν sM)` and closed fiber `invCurveMinus`. -/
theorem rem_transitionalBY1 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hII : InFlankingTypeIIRegion μw μo μg Γ) :
    let ν := viscRatio μw μo μg Γ
    (1 < ν) ∧
      ((∃ sX ∈ Ioc (sUmbilic ν) 1,
        ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg Γ sX ∧ ∃ σ : ℝ,
          MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
            U' (invState μw μo μg Γ sX) ∧
          slowSpeed μw μo μg U' = σ ∧
          σ = fastSpeed μw μo μg (invState μw μo μg Γ sX)) ↔
        (viscRatioMinus μw μo μg Γ) ^ 2 / ν ≤ 8) ∧
      (8 < (viscRatioMinus μw μo μg Γ) ^ 2 / ν → 8 < ν) ∧
      (∀ sX ∈ Ioc (sUmbilic ν) 1,
        ∀ sM ∈ Icc sX 1,
          sFState ν sM < sSState ν sM ∧
          (∀ s ∈ Ioo (sFState ν sM) (sSState ν sM),
            (invState μw μo μg Γ s, invShockSpeed ν s sM) ∈ invCurveMinus μw μo μg Γ sM ∧
              IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
                (invShockSpeed ν s sM) (invState μw μo μg Γ s) (invState μw μo μg Γ sM))) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have h1 : 1 < ν := by
    have hcor := cor_nuUmbilic hμw hμo hμg
    cases Γ
    · rcases (inFlankingTypeIIRegion_gas μw μo μg).mp hII with hO | hW
      · exact (hcor.1.mp hO).2.1
      · exact (hcor.2.1.mp hW).2.1
    · rcases (inFlankingTypeIIRegion_water μw μo μg).mp hII with hG | hO
      · exact (hcor.2.2.1.mp hG).2.2
      · exact (hcor.1.mp hO).2.2
    · rcases (inFlankingTypeIIRegion_oil μw μo μg).mp hII with hW | hG
      · exact (hcor.2.1.mp hW).2.2
      · exact (hcor.2.2.1.mp hG).2.1
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  refine ⟨h1, mixedContact_invariantLine_iff hμw hμo hμg Γ hII,
    fun hgt ↦ hgt.trans (viscRatioMinus_sq_div_viscRatio_lt hμw hμo hμg Γ),
    fun _ hsX sM hsM ↦ ?_⟩
  have hsMU : sUmbilic ν < sM := hsX.1.trans_le hsM.1
  have hsM_half : 1 / 2 < sM := hU12.trans hsMU
  have hF_S := sFState_lt_sSState hν hsMU hsM_half
  have hF_pos := sFState_pos hν (hU.1.trans hsMU)
  have hS_U := sSState_lt_sUmbilic hν hsMU hsM_half
  refine ⟨hF_S, fun s hs ↦ ⟨mem_invCurveMinus_iff.mpr ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩, ?_⟩⟩
  have hs0 : 0 ≤ s := hF_pos.le.trans hs.1.le
  have hs1 : s ≤ 1 := (hs.2.trans hS_U).le.trans hU.2.le
  refine (admissibleUndercompressive_invState_iff hμw hμo hμg Γ ⟨hs0, hs1⟩
    ⟨hsMU, hsM.2⟩ ((hs.2.trans hS_U).trans hsMU).ne).mpr ⟨rfl, hsM_half, hs.2, fun hQ ↦ ?_,
      fun hQ ↦ ?_⟩
  · have hL := hs.1; rwa [sFState_eq_sFAState hQ] at hL
  · have hL := hs.1; rwa [sFState_eq_sFBState hQ] at hL

end GapAndCompatibility

end Papers.arxiv_2412_04439
