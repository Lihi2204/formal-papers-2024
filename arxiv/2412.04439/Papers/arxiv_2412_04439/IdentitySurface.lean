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

public import Papers.arxiv_2412_04439.ReducedSharpness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ruled Undercompressive Shock Surface for Identity Viscosity (`B(U) = I`)

Formalizes the ruled-surface construction of Section 6 of
`arXiv:2412.04439` (*Structure of undercompressive shock waves in three-phase flow in porous media*
by L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin):

1. **Unified lower-endpoint map `sFState` and speed monotonicity**: pieces together `sFAState`
   (`polyQ ≤ 0`) and `sFBState` (`0 < polyQ`), and proves strict antitone monotonicity of
   `s ↦ invShockSpeed ν s sM` on `[s_F(M), s_S(M)]` (`σ_S ≤ σ_U ≤ σ_F`).
2. **Ruled-surface curves `C_M^±` and projections `T^±`**: defines `invCurveMinus` / `invCurvePlus`
   (along with their open interiors) and proves that the projections `invSurfaceMinus` and
   `invSurfacePlus` of `undercompressiveSurface ... (fun _ ↦ 1)` over `[Γ, B]` coincide with
   their ruled unions (`\eqref{1060}`, `\eqref{1061}`).
3. **Continuity and boundary evaluation lemmas**: continuity of `invState`, `invShockSpeed`,
   `sSState`, `sFAState`, and `sFBState`, plus endpoint evaluations shared with
   `IdentitySurfaceBoundaries`.

## Main declarations

* `sFState`, `sFState_def`, `sFState_apply`, `sFState_eq_sFAState`, `sFState_eq_sFBState`,
  `sFState_one_of_le_eight`, `sFState_one_of_eight_lt`, `sFState_pos`, `sFState_lt_sSState`,
  `sFState_lt_sUmbilic`.
* `invShockSpeed_strictAntiOn_undercompressiveInterval`, `invShockSpeed_sSState_lt_sFState`.
* `invCurveMinus`, `invCurveMinusOpen`, `invCurvePlus`, `invCurvePlusOpen`,
  `invSurfaceTriples`, `invSurfaceMinus`, `invSurfacePlus`, `invCurveMinus_endpoints`,
  `mem_invCurvePlusOpen_iff_exists`, `mem_invSurfaceTriples_iff`, `invSurfaceMinus_eq_iUnion`,
  `invSurfacePlus_eq_iUnion`.
* Continuity and endpoint identities: `continuous_invState`, `continuousAt_invShockSpeed`,
  `continuous_sSState`, `continuousAt_sFAState`, `continuous_sFBState`, `sSState_sUmbilic`,
  `sFAState_sUmbilic`, `sFBState_sFastDoubleRight`, `invShockSpeed_sUmbilic_sUmbilic`,
  `invShockSpeed_sB1_one`, `invShockSpeed_sB1_one_lt_two`, `tendsto_pair_right_of_continuousAt`.

## Source correspondence

* `main.tex` Section 6 (`\label{section:TransSurface}`,
  `\eqref{1060}`, `\eqref{1061}`).

## Formalization Notes

None in this module (see `IdentitySurfaceBoundaries` for `lem:transnu3bondariesmayor8` line 1113).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Unified Lower Endpoint `sFState` and Monotonicity of Shock Speed -/

section EndpointAndSpeedMonotonicity

/-- Unified lower undercompressive endpoint `s_F(ν, s_M)`: `sFAState` when `polyQ ≤ 0` and
`sFBState` when `0 < polyQ`. -/
def sFState (ν sM : ℝ) : ℝ :=
  if polyQ ν sM ≤ 0 then sFAState ν sM else sFBState ν sM

lemma sFState_def :
    sFState = fun ν sM ↦ if polyQ ν sM ≤ 0 then sFAState ν sM else sFBState ν sM := (rfl)

lemma sFState_apply (ν sM : ℝ) :
    sFState ν sM = if polyQ ν sM ≤ 0 then sFAState ν sM else sFBState ν sM := (rfl)

lemma sFState_eq_sFAState {ν sM : ℝ} (hQ : polyQ ν sM ≤ 0) :
    sFState ν sM = sFAState ν sM := by
  simp only [sFState_apply, hQ, ↓reduceIte]

lemma sFState_eq_sFBState {ν sM : ℝ} (hQ : 0 < polyQ ν sM) :
    sFState ν sM = sFBState ν sM := by
  simp only [sFState_apply, hQ.not_ge, ↓reduceIte]

lemma sFState_one_of_le_eight {ν : ℝ} (hν : 0 < ν) (h8 : ν ≤ 8) :
    sFState ν 1 = sB2 ν := by
  rcases eq_or_lt_of_le h8 with rfl | hlt
  · have hQ : polyQ 8 1 = 0 := by rw [polyQ_apply]; norm_num
    have hFA : sFAState 8 1 = sB2Star 8 := sFAState_one
    have h9 : Real.sqrt ((8 : ℝ) + 1) = 3 := by
      rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h80 : Real.sqrt ((8 : ℝ) * (8 - 8)) = 0 := by norm_num
    have hB2 : sB2Star 8 = sB2 8 := by
      rw [sB2Star_apply, sB2_apply, h9, h80]
      norm_num
    rw [sFState_eq_sFAState hQ.le, hFA, hB2]
  · have hQ : 0 < polyQ ν 1 := by rw [polyQ_apply]; linarith
    rw [sFState_eq_sFBState hQ, sFBState_one hν]

lemma sFState_one_of_eight_lt {ν : ℝ} (h8 : 8 < ν) : sFState ν 1 = sB2Star ν := by
  have hQ : polyQ ν 1 < 0 := by rw [polyQ_apply]; linarith
  rw [sFState_eq_sFAState hQ.le, sFAState_one]

lemma sFState_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) : 0 < sFState ν sM := by
  by_cases hQ : polyQ ν sM ≤ 0
  · rw [sFState_eq_sFAState hQ]; exact sFAState_pos hν hsM
  · rw [sFState_eq_sFBState (not_le.mp hQ)]; exact sFBState_pos hν hsM.le

lemma sFState_lt_sSState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) : sFState ν sM < sSState ν sM := by
  by_cases hQ : polyQ ν sM ≤ 0
  · rw [sFState_eq_sFAState hQ]; exact sFAState_lt_sSState hν hsU hsM_half hQ
  · rw [sFState_eq_sFBState (not_le.mp hQ)]; exact sFBState_lt_sSState hν hsU hsM_half

lemma sFState_lt_sUmbilic {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) : sFState ν sM < sUmbilic ν := by
  by_cases hQ : polyQ ν sM ≤ 0
  · rw [sFState_eq_sFAState hQ]; exact sFAState_lt_sUmbilic hν hsU hsM_half hQ
  · rw [sFState_eq_sFBState (not_le.mp hQ)]; exact sFBState_lt_sUmbilic hν hsM_half

private lemma continuous_reducedDenom (ν : ℝ) : Continuous (reducedDenom ν) := by
  have h : reducedDenom ν = fun s ↦ s ^ 2 + ν * (1 - s) ^ 2 :=
    funext fun s ↦ reducedDenom_apply ν s
  rw [h]
  exact (continuous_id.pow 2).add
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))

private lemma continuous_invShockSpeed_left {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    Continuous (fun s ↦ invShockSpeed ν s sM) := by
  have heq : (fun s ↦ invShockSpeed ν s sM) =
      fun s ↦ (s + sM - 2 * s * sM) * ν / (reducedDenom ν s * reducedDenom ν sM) :=
    funext fun s ↦ invShockSpeed_apply ν s sM
  rw [heq]
  refine Continuous.div ?_ ((continuous_reducedDenom ν).mul continuous_const) fun s ↦
    mul_ne_zero (reducedDenom_pos hν s).ne' (reducedDenom_pos hν sM).ne'
  exact (((continuous_id.add continuous_const).sub
    ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const

/-- Along `[s_F(M), s_S(M)]` (`1/2 < s_M ≤ 1` and `s_U < s_M`), `s ↦ σ(s; s_M)` is strictly
decreasing, giving `σ(S; M) ≤ σ(U; M) ≤ σ(F; M)`. -/
theorem invShockSpeed_strictAntiOn_undercompressiveInterval {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    StrictAntiOn (fun s ↦ invShockSpeed ν s sM) (Icc (sFState ν sM) (sSState ν sM)) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hsM_pos : 0 < sM := hU.1.trans hsMU
  have hS_U : sSState ν sM < sUmbilic ν := sSState_lt_sUmbilic hν hsMU hsM_half
  have hS_1 : sSState ν sM ≤ 1 := hS_U.le.trans hU.2.le
  have hFB_le_F : sFBState ν sM ≤ sFState ν sM := by
    by_cases hQ : polyQ ν sM ≤ 0
    · rw [sFState_eq_sFAState hQ]
      exact (sFBState_le_sFAState hν hsMU hsM_half hsM1 hQ).1
    · rw [sFState_eq_sFBState (not_le.mp hQ)]
  have hderiv : ∀ s ∈ Ico (sFState ν sM) (sSState ν sM),
      HasDerivAt (fun x ↦ invShockSpeed ν x sM)
        ((invShockSpeed ν s sM - lambdaB μw μo μg Γ s) / (sM - s)) s := fun s hs ↦ by
    have hs_lt_M : s < sM := (hs.2.trans hS_U).trans hsMU
    have hne : sM - s ≠ 0 := sub_ne_zero.mpr hs_lt_M.ne'
    have hD_s : HasDerivAt (fun x ↦ reducedFlux ν x) (lambdaB μw μo μg Γ s) s :=
      hasDerivAt_reducedFlux hμw hμo hμg Γ s
    have hnum : HasDerivAt (fun x ↦ reducedFlux ν sM - reducedFlux ν x)
        (-lambdaB μw μo μg Γ s) s := by
      simpa using (hasDerivAt_const s (reducedFlux ν sM)).fun_sub hD_s
    have hden : HasDerivAt (fun x ↦ sM - x) (-1) s := by
      simpa using (hasDerivAt_const s sM).fun_sub (hasDerivAt_id s)
    have hq := hnum.div hden hne
    have hEqOn : (fun x ↦ (reducedFlux ν sM - reducedFlux ν x) / (sM - x)) =ᶠ[𝓝 s]
        (fun x ↦ invShockSpeed ν x sM) := by
      have hne_nb : ∀ᶠ x in 𝓝 s, x ≠ sM :=
        (isOpen_ne (x := sM)).mem_nhds hs_lt_M.ne
      refine hne_nb.mono fun x hx ↦ ?_
      have hrh := satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν x sM
      rw [MeasureTheory.satisfiesRankineHugoniot_iff, smul_eq_mul] at hrh
      dsimp only
      rw [div_eq_iff (sub_ne_zero.mpr hx.symm), hrh]
    refine (hq.congr_of_eventuallyEq hEqOn.symm).congr_deriv ?_
    have hrh := satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν s sM
    rw [MeasureTheory.satisfiesRankineHugoniot_iff, smul_eq_mul] at hrh
    field_simp [hne]; linarith
  have hcont : ContinuousOn (fun s ↦ invShockSpeed ν s sM) (Icc (sFState ν sM) (sSState ν sM)) :=
    (continuous_invShockSpeed_left hν sM).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_lt_M : s < sM := (hs.2.trans hS_U).trans hsMU
  have hs1 : s ≤ 1 := hs.2.le.trans hS_1
  have hFB_lt_s : sFBState ν sM < s := hFB_le_F.trans_lt hs.1
  have hpolyB_neg : polyB ν sM s < 0 := (polyB_neg_iff hν hsM_half hs1).mpr hFB_lt_s
  have hDM := reducedDenom_pos hν sM
  have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ s sM
  dsimp only at heq
  have hmul : (invShockSpeed ν s sM - lambdaB μw μo μg Γ s) *
      (reducedDenom ν s) ^ 2 * reducedDenom ν sM < 0 := by
    rw [heq]; exact mul_neg_of_pos_of_neg (mul_pos hν (sub_pos.mpr hs_lt_M)) hpolyB_neg
  have hneg : invShockSpeed ν s sM - lambdaB μw μo μg Γ s < 0 :=
    neg_of_mul_neg_left (neg_of_mul_neg_left hmul hDM.le) (sq_nonneg _)
  rw [(hderiv s ⟨hs.1.le, hs.2⟩).deriv]
  exact div_neg_of_neg_of_pos hneg (sub_pos.mpr hs_lt_M)

private lemma interval_speed_anti_and_lt {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    0 < ν ∧ sFState ν sM < sSState ν sM ∧
      StrictAntiOn (fun s ↦ invShockSpeed ν s sM) (Icc (sFState ν sM) (sSState ν sM)) := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  exact ⟨hν, sFState_lt_sSState hν hsMU hsM_half,
    invShockSpeed_strictAntiOn_undercompressiveInterval hμw hμo hμg Γ hsMU hsM_half hsM1⟩

lemma invShockSpeed_sSState_lt_sFState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    invShockSpeed ν (sSState ν sM) sM < invShockSpeed ν (sFState ν sM) sM := by
  obtain ⟨_, hlt, hanti⟩ := interval_speed_anti_and_lt hμw hμo hμg Γ hsMU hsM_half hsM1
  exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

end EndpointAndSpeedMonotonicity

/-! ### 2. Ruled-Surface Fibers `C_M^±` and Identity-Viscosity Projections `T^±` -/

section RuledFibersAndSurface

/-- Closed lower ruled fiber `C_M^- ⊆ Ω × ℝ` over `[F(M), S(M)]` (`\eqref{1060}`). -/
def invCurveMinus (μw μo μg : ℝ) (Γ : InvariantVertex) (sM : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | ∃ s ∈ Icc (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
    p = (invState μw μo μg Γ s, invShockSpeed (viscRatio μw μo μg Γ) s sM)}

/-- Open lower ruled fiber `(F(M), S(M))` of admissible undercompressive shocks. -/
def invCurveMinusOpen (μw μo μg : ℝ) (Γ : InvariantVertex) (sM : ℝ) :
    Set ((Fin 2 → ℝ) × ℝ) :=
  {p | ∃ s ∈ Ioo (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
    p = (invState μw μo μg Γ s, invShockSpeed (viscRatio μw μo μg Γ) s sM)}

/-- Closed upper vertical fiber `C_M^+ ⊆ Ω × ℝ` at right state `M` (`\eqref{1061}`). -/
def invCurvePlus (μw μo μg : ℝ) (Γ : InvariantVertex) (sM : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | p.1 = invState μw μo μg Γ sM ∧
    p.2 ∈ Icc
      (invShockSpeed (viscRatio μw μo μg Γ) (sSState (viscRatio μw μo μg Γ) sM) sM)
      (invShockSpeed (viscRatio μw μo μg Γ) (sFState (viscRatio μw μo μg Γ) sM) sM)}

/-- Open upper vertical fiber at `M` corresponding to admissible undercompressive shocks. -/
def invCurvePlusOpen (μw μo μg : ℝ) (Γ : InvariantVertex) (sM : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | p.1 = invState μw μo μg Γ sM ∧
    p.2 ∈ Ioo
      (invShockSpeed (viscRatio μw μo μg Γ) (sSState (viscRatio μw μo μg Γ) sM) sM)
      (invShockSpeed (viscRatio μw μo μg Γ) (sFState (viscRatio μw μo μg Γ) sM) sM)}

@[simp] lemma mem_invCurveMinus_iff {μw μo μg : ℝ} {Γ : InvariantVertex} {sM : ℝ}
    {p : (Fin 2 → ℝ) × ℝ} :
    p ∈ invCurveMinus μw μo μg Γ sM ↔
      ∃ s ∈ Icc (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
        p = (invState μw μo μg Γ s, invShockSpeed (viscRatio μw μo μg Γ) s sM) := (Iff.rfl)

@[simp] lemma mem_invCurveMinusOpen_iff {μw μo μg : ℝ} {Γ : InvariantVertex} {sM : ℝ}
    {p : (Fin 2 → ℝ) × ℝ} :
    p ∈ invCurveMinusOpen μw μo μg Γ sM ↔
      ∃ s ∈ Ioo (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
        p = (invState μw μo μg Γ s, invShockSpeed (viscRatio μw μo μg Γ) s sM) := (Iff.rfl)

@[simp] lemma mem_invCurvePlus_iff {μw μo μg : ℝ} {Γ : InvariantVertex} {sM : ℝ}
    {p : (Fin 2 → ℝ) × ℝ} :
    p ∈ invCurvePlus μw μo μg Γ sM ↔
      p.1 = invState μw μo μg Γ sM ∧
        p.2 ∈ Icc
          (invShockSpeed (viscRatio μw μo μg Γ) (sSState (viscRatio μw μo μg Γ) sM) sM)
          (invShockSpeed (viscRatio μw μo μg Γ) (sFState (viscRatio μw μo μg Γ) sM) sM) := (Iff.rfl)

@[simp] lemma mem_invCurvePlusOpen_iff {μw μo μg : ℝ} {Γ : InvariantVertex} {sM : ℝ}
    {p : (Fin 2 → ℝ) × ℝ} :
    p ∈ invCurvePlusOpen μw μo μg Γ sM ↔
      p.1 = invState μw μo μg Γ sM ∧
        p.2 ∈ Ioo
          (invShockSpeed (viscRatio μw μo μg Γ) (sSState (viscRatio μw μo μg Γ) sM) sM)
          (invShockSpeed (viscRatio μw μo μg Γ) (sFState (viscRatio μw μo μg Γ) sM) sM) := (Iff.rfl)

/-- Endpoints and speed bounds along `invCurveMinus`: every point on `C_M^-` satisfies
`σ_S ≤ p.2 ≤ σ_F`, and both endpoints `\widehat{F}`, `\widehat{S}` belong to `C_M^-`. -/
theorem invCurveMinus_endpoints {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    (invState μw μo μg Γ (sSState ν sM), invShockSpeed ν (sSState ν sM) sM) ∈
        invCurveMinus μw μo μg Γ sM ∧
      (invState μw μo μg Γ (sFState ν sM), invShockSpeed ν (sFState ν sM) sM) ∈
        invCurveMinus μw μo μg Γ sM ∧
      ∀ p ∈ invCurveMinus μw μo μg Γ sM,
        p.2 ∈ Icc (invShockSpeed ν (sSState ν sM) sM) (invShockSpeed ν (sFState ν sM) sM) := by
  set ν := viscRatio μw μo μg Γ
  obtain ⟨_, hlt, hanti⟩ := interval_speed_anti_and_lt hμw hμo hμg Γ hsMU hsM_half hsM1
  refine ⟨⟨sSState ν sM, ⟨hlt.le, le_rfl⟩, rfl⟩, ⟨sFState ν sM, ⟨le_rfl, hlt.le⟩, rfl⟩, ?_⟩
  rintro p ⟨s, hs, rfl⟩
  exact ⟨hanti.antitoneOn hs ⟨hlt.le, le_rfl⟩ hs.2,
    hanti.antitoneOn ⟨le_rfl, hlt.le⟩ hs hs.1⟩

/-- The open vertical segment `invCurvePlusOpen` consists precisely of `(M, σ(s; s_M))` as `s`
varies over `(s_F(M), s_S(M))`. -/
theorem mem_invCurvePlusOpen_iff_exists {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1)
    {p : (Fin 2 → ℝ) × ℝ} :
    p ∈ invCurvePlusOpen μw μo μg Γ sM ↔
      ∃ s ∈ Ioo (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
        p = (invState μw μo μg Γ sM, invShockSpeed (viscRatio μw μo μg Γ) s sM) := by
  set ν := viscRatio μw μo μg Γ
  obtain ⟨hν, hlt, hanti⟩ := interval_speed_anti_and_lt hμw hμo hμg Γ hsMU hsM_half hsM1
  constructor
  · rintro ⟨hp1, hσ1, hσ2⟩
    have hcont : ContinuousOn (fun s ↦ invShockSpeed ν s sM)
        (Icc (sFState ν sM) (sSState ν sM)) :=
      (continuous_invShockSpeed_left hν sM).continuousOn
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hlt.le hcont ⟨hσ1.le, hσ2.le⟩
    have hs_oo : s ∈ Ioo (sFState ν sM) (sSState ν sM) := by
      refine ⟨lt_of_le_of_ne hs_mem.1 fun heq ↦ ?_, lt_of_le_of_ne hs_mem.2 fun heq ↦ ?_⟩
      · rw [← heq] at hs_eq; linarith
      · rw [heq] at hs_eq; linarith
    exact ⟨s, hs_oo, Prod.ext hp1 hs_eq.symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, hanti ⟨hs.1.le, hs.2.le⟩ ⟨hlt.le, le_rfl⟩ hs.2,
      hanti ⟨le_rfl, hlt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1⟩

/-- Identity-viscosity undercompressive shock triples `(U⁻, U⁺, σ)` along `[Γ, B]` with `U⁻ ≠ U⁺`
and `U⁺ ∈ (U, B]`. -/
def invSurfaceTriples (μw μo μg : ℝ) (Γ : InvariantVertex) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p ∈ undercompressiveSurface μw μo μg (fun _ ↦ 1) |
    ∃ sL ∈ Icc (0 : ℝ) 1, ∃ sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1,
      sL ≠ sM ∧ p.1 = invState μw μo μg Γ sL ∧ p.2.1 = invState μw μo μg Γ sM}

/-- `(U⁻, σ)`-projection `T^- ⊆ Ω × ℝ` of the identity-viscosity undercompressive surface along
`[Γ, B]`. -/
def invSurfaceMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.1, p.2.2)) '' invSurfaceTriples μw μo μg Γ

/-- `(U⁺, σ)`-projection `T^+ ⊆ Ω × ℝ` of the identity-viscosity undercompressive surface along
`[Γ, B]`. -/
def invSurfacePlus (μw μo μg : ℝ) (Γ : InvariantVertex) : Set ((Fin 2 → ℝ) × ℝ) :=
  (fun p ↦ (p.2.1, p.2.2)) '' invSurfaceTriples μw μo μg Γ

theorem mem_invSurfaceTriples_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ invSurfaceTriples μw μo μg Γ ↔
      ∃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        ∃ sL ∈ Ioo (sFState (viscRatio μw μo μg Γ) sM) (sSState (viscRatio μw μo μg Γ) sM),
          p = (invState μw μo μg Γ sL, invState μw μo μg Γ sM,
            invShockSpeed (viscRatio μw μo μg Γ) sL sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · rintro ⟨hpT, sL, hsL, sM, hsM, hne, hp1, hp2⟩
    rcases p with ⟨U1, U2, σ⟩
    dsimp only at hp1 hp2
    subst hp1 hp2
    rw [mem_undercompressiveSurface_iff] at hpT
    dsimp only at hpT
    obtain ⟨rfl, hsM_half, hs_S, hFA, hFB⟩ :=
      (admissibleUndercompressive_invState_iff hμw hμo hμg Γ hsL hsM hne).mp hpT
    refine ⟨sM, ⟨max_lt hsM_half hsM.1, hsM.2⟩, sL, ⟨?_, hs_S⟩, rfl⟩
    by_cases hQ : polyQ ν sM ≤ 0
    · rw [sFState_eq_sFAState hQ]; exact hFA hQ
    · rw [sFState_eq_sFBState (not_le.mp hQ)]; exact hFB (not_le.mp hQ)
  · rintro ⟨sM, hsM, sL, hsL, rfl⟩
    have hsMU : sUmbilic ν < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    have hF_pos := sFState_pos hν (hU.1.trans hsMU)
    have hS_U := sSState_lt_sUmbilic hν hsMU hsM_half
    have hsL0 : 0 ≤ sL := hF_pos.le.trans hsL.1.le
    have hsLU : sL < sUmbilic ν := hsL.2.trans hS_U
    have hsL1 : sL ≤ 1 := hsLU.le.trans hU.2.le
    have hne : sL ≠ sM := (hsLU.trans hsMU).ne
    have hadm : IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
        (invShockSpeed ν sL sM) (invState μw μo μg Γ sL) (invState μw μo μg Γ sM) := by
      refine (admissibleUndercompressive_invState_iff hμw hμo hμg Γ ⟨hsL0, hsL1⟩
        ⟨hsMU, hsM.2⟩ hne).mpr ⟨rfl, hsM_half, hsL.2, fun hQ ↦ ?_, fun hQ ↦ ?_⟩
      · have hL := hsL.1; rwa [sFState_eq_sFAState hQ] at hL
      · have hL := hsL.1; rwa [sFState_eq_sFBState hQ] at hL
    exact ⟨mem_undercompressiveSurface_iff.mpr hadm, sL, ⟨hsL0, hsL1⟩, sM, ⟨hsMU, hsM.2⟩,
      hne, rfl, rfl⟩

/-- Ruled-union representation of `T^-`: `invSurfaceMinus` equals the union of the open fibers
`C_M^-` over `s_M ∈ (max(1/2, s_U), 1]`. -/
theorem invSurfaceMinus_eq_iUnion {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    invSurfaceMinus μw μo μg Γ =
      ⋃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        invCurveMinusOpen μw μo μg Γ sM := by
  ext ⟨U, σ⟩
  simp only [invSurfaceMinus, mem_image, mem_iUnion, exists_prop, mem_invCurveMinusOpen_iff]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    obtain ⟨sM, hsM, sL, hsL, rfl⟩ := (mem_invSurfaceTriples_iff hμw hμo hμg Γ).mp hp
    dsimp only at hpeq
    exact ⟨sM, hsM, sL, hsL, hpeq.symm⟩
  · rintro ⟨sM, hsM, sL, hsL, heq⟩
    refine ⟨(invState μw μo μg Γ sL, invState μw μo μg Γ sM,
      invShockSpeed (viscRatio μw μo μg Γ) sL sM), ?_, heq.symm⟩
    exact (mem_invSurfaceTriples_iff hμw hμo hμg Γ).mpr ⟨sM, hsM, sL, hsL, rfl⟩

/-- Ruled-union representation of `T^+`: `invSurfacePlus` equals the union of the vertical open
segments `C_M^+` over `s_M ∈ (max(1/2, s_U), 1]`. -/
theorem invSurfacePlus_eq_iUnion {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    invSurfacePlus μw μo μg Γ =
      ⋃ sM ∈ Ioc (max (1 / 2 : ℝ) (sUmbilic (viscRatio μw μo μg Γ))) 1,
        invCurvePlusOpen μw μo μg Γ sM := by
  ext ⟨U, σ⟩
  simp only [invSurfacePlus, mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    obtain ⟨sM, hsM, sL, hsL, rfl⟩ := (mem_invSurfaceTriples_iff hμw hμo hμg Γ).mp hp
    have hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    refine ⟨sM, hsM, (mem_invCurvePlusOpen_iff_exists hμw hμo hμg Γ hsMU hsM_half hsM.2).mpr
      ⟨sL, hsL, ?_⟩⟩
    simpa using hpeq.symm
  · rintro ⟨sM, hsM, hmem⟩
    have hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM := (le_max_right _ _).trans_lt hsM.1
    have hsM_half : 1 / 2 < sM := (le_max_left _ _).trans_lt hsM.1
    obtain ⟨sL, hsL, heq⟩ :=
      (mem_invCurvePlusOpen_iff_exists hμw hμo hμg Γ hsMU hsM_half hsM.2).mp hmem
    refine ⟨(invState μw μo μg Γ sL, invState μw μo μg Γ sM,
      invShockSpeed (viscRatio μw μo μg Γ) sL sM), ?_, ?_⟩
    · exact (mem_invSurfaceTriples_iff hμw hμo hμg Γ).mpr ⟨sM, hsM, sL, hsL, rfl⟩
    · exact heq.symm

end RuledFibersAndSurface

/-! ### 3. Continuity and Endpoint Limits on Invariant Lines -/

section ContinuityAndLimits

lemma continuous_invState (μw μo μg : ℝ) (Γ : InvariantVertex) :
    Continuous (invState μw μo μg Γ) := by
  have heq : invState μw μo μg Γ =
      fun s ↦ (1 - s) • invVertex Γ + s • invOpposite μw μo μg Γ :=
    funext fun s ↦ invState_apply μw μo μg Γ s
  rw [heq]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

lemma continuousAt_invShockSpeed {ν : ℝ} (hν : 0 < ν) (a b : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ invShockSpeed ν p.1 p.2) (a, b) := by
  have heq : (fun p : ℝ × ℝ ↦ invShockSpeed ν p.1 p.2) =
      fun p ↦ (p.1 + p.2 - 2 * p.1 * p.2) * ν / (reducedDenom ν p.1 * reducedDenom ν p.2) :=
    funext fun p ↦ invShockSpeed_apply ν p.1 p.2
  rw [heq]
  have hD := continuous_reducedDenom ν
  refine ContinuousAt.div ?_
    ((hD.continuousAt.comp continuousAt_fst).mul (hD.continuousAt.comp continuousAt_snd))
    (mul_ne_zero (reducedDenom_pos hν a).ne' (reducedDenom_pos hν b).ne')
  exact (((continuousAt_fst.add continuousAt_snd).sub
    ((continuousAt_const.mul continuousAt_fst).mul continuousAt_snd))).mul continuousAt_const

lemma continuous_sSState {ν : ℝ} (hν : 0 < ν) : Continuous (sSState ν) := by
  have heq : sSState ν = fun sM ↦ ν * sM / (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) :=
    funext fun sM ↦ sSState_apply ν sM
  rw [heq]
  exact Continuous.div (continuous_const.mul continuous_id)
    ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))))
    fun sM ↦ (sSState_den_pos hν sM).ne'

lemma continuousAt_sFAState {ν : ℝ} (hν : 0 < ν) {sM : ℝ} (hsM : 0 < sM) :
    ContinuousAt (sFAState ν) sM := by
  have heq : sFAState ν =
      fun s ↦ ((2 * s + 1) * ν + Real.sqrt (-ν * polyQ ν s)) / (4 * s * (1 + ν)) :=
    funext fun s ↦ sFAState_apply ν s
  rw [heq]
  have hQ : Continuous (polyQ ν) := by
    have h : polyQ ν = fun s ↦ (4 * ν + 8) * s ^ 2 - 4 * ν * s - ν :=
      funext fun s ↦ polyQ_apply ν s
    rw [h]; fun_prop
  have hrt : ContinuousAt (fun s ↦ Real.sqrt (-ν * polyQ ν s)) sM :=
    ContinuousAt.sqrt (continuousAt_const.mul hQ.continuousAt)
  exact (((((continuousAt_const.mul continuousAt_id).add continuousAt_const).mul
    continuousAt_const).add hrt).div
    ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) (by positivity))

lemma continuous_sFBState {ν : ℝ} (hν : 0 < ν) : Continuous (sFBState ν) := by
  have heq : sFBState ν = fun sM ↦ 2 * ν / (2 * sM * (ν + 1) +
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν))) :=
    funext fun sM ↦ sFBState_apply ν sM
  rw [heq]
  have hrad : Continuous fun sM : ℝ ↦
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)) := by fun_prop
  refine Continuous.div continuous_const
    (((continuous_const.mul continuous_id).mul continuous_const).add hrad) fun sM ↦ ?_
  have hr : 0 < Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)) :=
    Real.sqrt_pos.mpr (sFBState_radicand_pos hν sM)
  rcases le_or_gt 0 sM with hs0 | hs0
  · linarith [mul_nonneg (mul_nonneg zero_le_two hs0) (by linarith : 0 ≤ ν + 1)]
  · have hlt : -(2 * sM * (ν + 1)) <
        Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)) := by
      have hid : 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν) -
          (-(2 * sM * (ν + 1))) ^ 2 = 4 * ν * (ν + 1) * (1 - 2 * sM) := by ring
      have hpos : 0 < 4 * ν * (ν + 1) * (1 - 2 * sM) := by
        exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
      have hsq : (-(2 * sM * (ν + 1))) ^ 2 <
          Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)) ^ 2 := by
        rw [Real.sq_sqrt (sFBState_radicand_pos hν sM).le]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
    linarith

lemma sSState_sUmbilic {ν : ℝ} (hν : 0 < ν) :
    sSState ν (sUmbilic ν) = sUmbilic ν := by
  have h1 : 1 + ν ≠ 0 := by linarith
  have hden := (sSState_den_pos hν (sUmbilic ν)).ne'
  rw [sSState_apply, sUmbilic_apply]
  field_simp [h1, hden]; ring

lemma sFAState_sUmbilic {ν : ℝ} (h1 : 1 ≤ ν) :
    sFAState ν (sUmbilic ν) = sUmbilic ν := by
  have hν : 0 < ν := by linarith
  have h1p : 1 + ν ≠ 0 := by linarith
  have hQ : -ν * polyQ ν (sUmbilic ν) = (ν * (ν - 1) / (1 + ν)) ^ 2 := by
    rw [polyQ_apply, sUmbilic_apply]; field_simp [h1p]; ring
  rw [sFAState_apply, hQ, Real.sqrt_sq (div_nonneg (mul_nonneg hν.le (by linarith)) (by linarith)),
    sUmbilic_apply]
  field_simp [h1p, hν.ne']; ring

lemma sFBState_sFastDoubleRight {ν : ℝ} (h1 : 1 < ν) (h8 : ν ≤ 8) :
    sFBState ν (sFastDoubleRight ν) = sFastDoubleLeft ν := by
  have hν : 0 < ν := by linarith
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  obtain ⟨_, hLU, hUR, _⟩ := sFastDouble_bounds h1 h8
  have hR_half : 1 / 2 < sFastDoubleRight ν := hU12.trans hUR
  have hL1 : sFastDoubleLeft ν ≤ 1 := (hLU.trans (sUmbilic_mem_Ioo hν).2).le
  have hB0 : polyB ν (sFastDoubleRight ν) (sFastDoubleLeft ν) = 0 := by
    have h1' : 0 < ν + 1 := by linarith
    have hsq : 2 * sFastDoubleLeft ν ^ 2 * (ν + 1) = ν := by
      rw [sFastDoubleLeft_apply, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1'.le)]
      field_simp [h1'.ne']
    have h1L : 1 - sFastDoubleLeft ν ≠ 0 := by linarith
    have hR_eq : sFastDoubleRight ν = sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν)) := by
      rw [← doubleContactMap_sFastDoubleLeft hν, doubleContactMap_apply]
      have hden : 2 * sFastDoubleLeft ν ^ 2 * (ν + 1) - 2 * ν * sFastDoubleLeft ν + ν =
          2 * ν * (1 - sFastDoubleLeft ν) := by linarith
      rw [hden]; field_simp [hν.ne', h1L]
    have hmul : (1 - sFastDoubleLeft ν) *
        polyB ν (sFastDoubleRight ν) (sFastDoubleLeft ν) = 0 := by
      rw [polyB_apply, hR_eq]
      have hid : (1 - sFastDoubleLeft ν) *
          ((2 * (sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν))) - 1) * (ν + 1) *
            sFastDoubleLeft ν ^ 2 -
            2 * (sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν))) * (ν + 1) *
            sFastDoubleLeft ν + ν) =
          (sFastDoubleLeft ν - 1) * (2 * sFastDoubleLeft ν ^ 2 * (ν + 1) - ν) := by
        field_simp [h1L]; ring
      rw [hid, hsq, sub_self, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left h1L
  exact le_antisymm
    ((polyB_nonpos_iff hν hR_half hL1).mp hB0.le)
    (not_lt.mp fun hlt ↦ ((polyB_neg_iff hν hR_half hL1).mpr hlt).ne hB0)

lemma invShockSpeed_sUmbilic_sUmbilic {ν : ℝ} (hν : 0 < ν) :
    invShockSpeed ν (sUmbilic ν) (sUmbilic ν) = 2 := by
  have h1 : 1 + ν ≠ 0 := by linarith
  have hD : reducedDenom ν (sUmbilic ν) = ν / (1 + ν) := by
    rw [reducedDenom_apply, sUmbilic_apply]; field_simp [h1]; ring
  rw [invShockSpeed_apply, hD, sUmbilic_apply]
  field_simp [hν.ne', h1]; ring

lemma invShockSpeed_sB1_one {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    let ν := viscRatio μw μo μg Γ
    invShockSpeed ν (sB1 ν) 1 = slowSpeed μw μo μg (invState μw μo μg Γ (sB1 ν)) := by
  set ν := viscRatio μw μo μg Γ
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hB1_U : sB1 ν < sUmbilic ν := (sB2_lt_sB1_lt_sUmbilic hν).2.2.1
  dsimp only [ν]
  rw [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hB1_U.le).1,
    lambdaA_eq_reduced hμw hμo hμg Γ, invShockSpeed_apply, reducedDenom_one, mul_one,
    sB1_apply, reducedDenom_apply]
  field_simp [hν.ne', (by linarith : 2 + ν ≠ 0)]; ring

lemma invShockSpeed_sB1_one_lt_two {ν : ℝ} (hν : 0 < ν) :
    invShockSpeed ν (sB1 ν) 1 < 2 := by
  have hval : invShockSpeed ν (sB1 ν) 1 = 2 * (2 + ν) / (ν + 4) := by
    rw [invShockSpeed_apply, reducedDenom_one, mul_one, sB1_apply, reducedDenom_apply]
    field_simp [hν.ne', (by linarith : 2 + ν ≠ 0), (by linarith : ν + 4 ≠ 0)]; ring
  rw [hval, div_lt_iff₀ (by linarith)]
  linarith

lemma tendsto_pair_right_of_continuousAt {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {g : ℝ → ℝ} (a : ℝ) {x₀ : α} {y₀ : ℝ}
    (hf : ContinuousAt f a) (hfx : f a = x₀)
    (hg : ContinuousAt g a) (hgy : g a = y₀) (S : Set ℝ) :
    Tendsto (fun t ↦ (f t, g t)) (𝓝[S] a) (𝓝 (x₀, y₀)) := by
  have h1 : Tendsto (fun t ↦ (f t, g t)) (𝓝 a) (𝓝 (f a, g a)) := hf.prodMk hg
  rw [hfx, hgy] at h1
  exact h1.mono_left nhdsWithin_le_nhds

end ContinuityAndLimits

end Papers.arxiv_2412_04439
