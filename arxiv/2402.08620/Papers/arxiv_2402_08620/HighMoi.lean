module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High Multiplicity of Infection ($m > 1$) One-Wave Particle Accounting

This module formalizes the single-wave simultaneous-infection particle accounting of Section 4.3
(`m > 1`) in two regimes:
1. Pure helper virus inoculation ($V_0 > C_0$, $D_0 = 0$), establishing the exact infection-plus-
   lysis and reservoir yields $V_f = (\eta + m - 1) C_0$, $D_f = \beta \eta C_0$, total yield
   $V_f + D_f = (B + m - 1) C_0$, and the dominance inequality $V_f \ge D_f$ (in fact $V_f > D_f$).
2. Co-inoculation with excess helper virus ($V_0 > C_0 > D_0 > 0$), formalizing the two-step
   invasion sequence (step (a) proportional primary infection, step (b) secondary superinfection
   $(b_1)$ and $(b_2)$), verifying the inequality $V_a > C_D \iff V_0 > C_0$, proving the
   post-invasion cell counts $C_V = C_0 - D_0 > 0$ and $C_{DV} = D_0$ and reservoir
   $V_f^{(r)} = V_0 - C_0$, and establishing the final yields $V_f$, $D_f$, and exact total
   $V_f + D_f = V_0 + C_0 (B - 1)$.

## Main declarations

* **Case 1 ($V_0 > C_0, D_0 = 0$)**:
  * `highMoiCase1FinalV`, `highMoiCase1FinalD`: final HV and DVG counts combining infection/lysis
    and reservoir contributions.
  * `highMoiCase1_sum_eq`: Eq. `\label{moi:larger:1:vfplusDf:case1}`, $V_f + D_f = (B + m - 1) C_0$.
  * `highMoiCase1_finalD_le_finalV`, `highMoiCase1_finalD_lt_finalV`: proof that $V_f \ge D_f$
    (and strictly $V_f > D_f$ for $m > 1, C_0 > 0, \beta \in [0, 1]$).
* **Case 2 ($V_0 > C_0 > D_0 > 0$)**:
  * `highMoiStep1CV`, `highMoiStep1CD`, `highMoiStep1RemV`, `highMoiStep1RemD`: post-step-(a)
    infected cells and remaining free particles.
  * `highMoiStep1_remV_gt_CD_iff`: equivalence $V_a > C_D \iff V_0 > C_0$.
  * `highMoiStep2_remD_lt_CV_iff`: equivalence $D_a < C_V \iff D_0 < C_0$.
  * `highMoiStep2_reservoirV_eq`, `highMoiStep2_CV_eq`, `highMoiStep2_CDV_eq`: post-step-(b)
    cell populations and reservoir, proving $V_1^{(r)} = V_0 - C_0$, $C_V^{(2)} = C_0 - D_0$, and
    $C_{DV} = D_0$.
  * `highMoiCase2FinalV`, `highMoiCase2FinalD`, `highMoiCase2_positivity`,
    `highMoiCase2_at_D0_zero`: final HV and DVG counts combining infection/lysis and reservoir
    contributions, positivity checks, and consistency with Case 1 at $D_0 = 0$.
  * `highMoiCase2_sum_eq`: Eq. `\label{eq:B:moi}`, $V_f + D_f = V_0 + C_0 (B - 1)$.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`), Section 4.3 (`\label{se:m:larger:1}`, lines 735–820):
* Item 1 ($V_0 > C_0$, $D_0 = 0$, Eq. `\label{moi:larger:1:vfplusDf:case1}`, lines 744–765):
  `highMoiCase1FinalV`, `highMoiCase1FinalD`, `highMoiCase1_sum_eq`,
  `highMoiCase1_finalD_le_finalV`, `highMoiCase1_finalD_lt_finalV`.
* Item 2 ($V_0 > C_0 > D_0 > 0$, steps (a)–(b), Eq. `\label{eq:B:moi}`, lines 766–819):
  `highMoiStep1*`, `highMoiStep1_remV_gt_CD_iff`, `highMoiStep2*`, `highMoiCase2FinalV`,
  `highMoiCase2FinalD`, `highMoiCase2_sum_eq`.

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

/-! ### Case 1: Pure helper-virus inoculation ($V_0 > C_0$, $D_0 = 0$) -/

/-- Case 1 final HV count $V_f = V_f^{(i)} + V_f^{(r)} = \eta C_0 + (m - 1) C_0 =
(\eta + m - 1) C_0$. -/
noncomputable def highMoiCase1FinalV (p : Params) (C0 m : ℝ) : ℝ :=
  (p.eta + m - 1) * C0

/-- Definitional equation for `highMoiCase1FinalV`. -/
lemma highMoiCase1FinalV_def (p : Params) (C0 m : ℝ) :
    highMoiCase1FinalV p C0 m = (p.eta + m - 1) * C0 := rfl

/-- Case 1 final DVG count $D_f = D_f^{(i)} = \beta \eta C_0$. -/
noncomputable def highMoiCase1FinalD (p : Params) (C0 : ℝ) : ℝ :=
  p.β * p.eta * C0

/-- Definitional equation for `highMoiCase1FinalD`. -/
lemma highMoiCase1FinalD_def (p : Params) (C0 : ℝ) :
    highMoiCase1FinalD p C0 = p.β * p.eta * C0 := rfl

/-- Decomposition of Case 1 final HV count into infection-lysis ($\eta C_0$) and reservoir
($(m - 1) C_0$) terms when $V_0 = m C_0$. -/
lemma highMoiCase1FinalV_eq_inf_add_res (p : Params) {C0 V0 m : ℝ} (hm : V0 = m * C0) :
    highMoiCase1FinalV p C0 m = p.eta * C0 + (V0 - C0) := by
  rw [highMoiCase1FinalV_def, hm]
  ring

/-- Eq. `\label{moi:larger:1:vfplusDf:case1}`: in Case 1 ($V_0 > C_0, D_0 = 0$),
$V_f + D_f = (B + m - 1) C_0$. -/
theorem highMoiCase1_sum_eq (p : Params) (C0 m : ℝ) :
    highMoiCase1FinalV p C0 m + highMoiCase1FinalD p C0 = (p.B + m - 1) * C0 := by
  rw [highMoiCase1FinalV_def, highMoiCase1FinalD_def]
  have hB : p.eta * (1 + p.β) = p.B := p.eta_mul_one_add_β
  linear_combination C0 * hB

/-- In Case 1 ($m > 1$, $C_0 > 0$, $\beta \in [0, 1]$), the final HV load strictly exceeds
the final DVG load: $V_f > D_f$. -/
theorem highMoiCase1_finalD_lt_finalV (p : Params) {C0 m : ℝ} (hC0 : 0 < C0) (hm : 1 < m) :
    highMoiCase1FinalD p C0 < highMoiCase1FinalV p C0 m := by
  rw [highMoiCase1FinalD_def, highMoiCase1FinalV_def]
  have h1 : (p.β - 1) * p.eta ≤ 0 := by
    have hβ : p.β - 1 ≤ 0 := by linarith [p.β_le_one]
    exact mul_nonpos_of_nonpos_of_nonneg hβ p.eta_pos.le
  have h2 : (p.β - 1) * p.eta < m - 1 := by linarith
  nlinarith

/-- Non-strict form stated in Section 4.3 (line 760): $V_f \ge D_f$ in Case 1. -/
theorem highMoiCase1_finalD_le_finalV (p : Params) {C0 m : ℝ} (hC0 : 0 < C0) (hm : 1 < m) :
    highMoiCase1FinalD p C0 ≤ highMoiCase1FinalV p C0 m :=
  (highMoiCase1_finalD_lt_finalV p hC0 hm).le

/-! ### Case 2: Co-inoculation with excess HV ($V_0 > C_0 > D_0 > 0$) -/

/-- Step (a) singly HV-infected cell count $C_V = V_0 / m$. -/
noncomputable def highMoiStep1CV (V0 m : ℝ) : ℝ := V0 / m

/-- Definitional equation for `highMoiStep1CV`. -/
lemma highMoiStep1CV_def (V0 m : ℝ) : highMoiStep1CV V0 m = V0 / m := rfl

/-- Step (a) singly DVG-infected cell count $C_D = D_0 / m$. -/
noncomputable def highMoiStep1CD (D0 m : ℝ) : ℝ := D0 / m

/-- Definitional equation for `highMoiStep1CD`. -/
lemma highMoiStep1CD_def (D0 m : ℝ) : highMoiStep1CD D0 m = D0 / m := rfl

/-- Step (a) remaining free HVs $V_a = V_0 (1 - 1 / m)$. -/
noncomputable def highMoiStep1RemV (V0 m : ℝ) : ℝ := V0 * (1 - 1 / m)

/-- Definitional equation for `highMoiStep1RemV`. -/
lemma highMoiStep1RemV_def (V0 m : ℝ) : highMoiStep1RemV V0 m = V0 * (1 - 1 / m) := rfl

/-- Step (a) remaining free DVGs $D_a = D_0 (1 - 1 / m)$. -/
noncomputable def highMoiStep1RemD (D0 m : ℝ) : ℝ := D0 * (1 - 1 / m)

/-- Definitional equation for `highMoiStep1RemD`. -/
lemma highMoiStep1RemD_def (D0 m : ℝ) : highMoiStep1RemD D0 m = D0 * (1 - 1 / m) := rfl

/-- Step (a) density-proportional cell infection identities when $m = (V_0 + D_0) / C_0$:
$C_V = (V_0 / (V_0 + D_0)) C_0$ and $C_D = (D_0 / (V_0 + D_0)) C_0$. -/
lemma highMoiStep1_proportional {C0 V0 D0 m : ℝ} (hC0 : 0 < C0) (hVD : 0 < V0 + D0)
    (hm : m = (V0 + D0) / C0) :
    highMoiStep1CV V0 m = V0 / (V0 + D0) * C0 ∧
    highMoiStep1CD D0 m = D0 / (V0 + D0) * C0 ∧
    highMoiStep1CV V0 m + highMoiStep1CD D0 m = C0 := by
  have hC0' : C0 ≠ 0 := ne_of_gt hC0
  have hVD' : V0 + D0 ≠ 0 := ne_of_gt hVD
  refine ⟨?_, ?_, ?_⟩
  · rw [highMoiStep1CV_def, hm]; field_simp [hC0', hVD']
  · rw [highMoiStep1CD_def, hm]; field_simp [hC0', hVD']
  · rw [highMoiStep1CV_def, highMoiStep1CD_def, hm]; field_simp [hC0', hVD']

/-- Section 4.3 (line 779): the remaining free virus exceeds the DVG-infected cells after
step (a) if and only if $V_0 > C_0$: $V_a > C_D \iff V_0 > C_0$. -/
theorem highMoiStep1_remV_gt_CD_iff {C0 V0 D0 m : ℝ} (hC0 : 0 < C0) (hVD : 0 < V0 + D0)
    (hm : m = (V0 + D0) / C0) :
    highMoiStep1CD D0 m < highMoiStep1RemV V0 m ↔ C0 < V0 := by
  have hm_pos : 0 < m := by rw [hm]; exact div_pos hVD hC0
  have hVD_eq : V0 + D0 = m * C0 := by
    rw [hm]
    exact (div_mul_cancel₀ (V0 + D0) (ne_of_gt hC0)).symm
  rw [highMoiStep1CD_def, highMoiStep1RemV_def]
  have hdiff : V0 * (1 - 1 / m) - D0 / m = V0 - C0 := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
    linarith
  constructor <;> intro h <;> linarith

/-- Step $(b_2)$ comparison: the remaining free DVGs are strictly fewer than $C_V$ cells if and
only if $D_0 < C_0$, ensuring no free DVG reservoir remains after step $(b_2)$. -/
theorem highMoiStep2_remD_lt_CV_iff {C0 V0 D0 m : ℝ} (hC0 : 0 < C0) (hVD : 0 < V0 + D0)
    (hm : m = (V0 + D0) / C0) :
    highMoiStep1RemD D0 m < highMoiStep1CV V0 m ↔ D0 < C0 := by
  have hm_pos : 0 < m := by rw [hm]; exact div_pos hVD hC0
  have hVD_eq : V0 + D0 = m * C0 := by
    rw [hm]
    exact (div_mul_cancel₀ (V0 + D0) (ne_of_gt hC0)).symm
  rw [highMoiStep1RemD_def, highMoiStep1CV_def]
  have hdiff : V0 / m - D0 * (1 - 1 / m) = C0 - D0 := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
    linarith
  constructor <;> intro h <;> linarith

/-- Step $(b_1)$ virus reservoir after superinfecting all $C_D$ cells:
$V_1^{(r)} = V_a - C_D = V_0 - C_0$. -/
lemma highMoiStep2_reservoirV_eq {C0 V0 D0 m : ℝ} (hC0 : 0 < C0) (hVD : 0 < V0 + D0)
    (hm : m = (V0 + D0) / C0) :
    highMoiStep1RemV V0 m - highMoiStep1CD D0 m = V0 - C0 := by
  have hm_pos : 0 < m := by rw [hm]; exact div_pos hVD hC0
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hVD_eq : V0 + D0 = m * C0 := by
    rw [hm]
    exact (div_mul_cancel₀ (V0 + D0) (ne_of_gt hC0)).symm
  rw [highMoiStep1RemV_def, highMoiStep1CD_def]
  field_simp [hm_ne]
  linarith

/-- Step $(b_2)$ remaining singly HV-infected cells after DVG superinfection:
$C_V^{(2)} = C_V - D_a = C_0 - D_0$. -/
lemma highMoiStep2_CV_eq {C0 V0 D0 m : ℝ} (hC0 : 0 < C0) (hVD : 0 < V0 + D0)
    (hm : m = (V0 + D0) / C0) :
    highMoiStep1CV V0 m - highMoiStep1RemD D0 m = C0 - D0 := by
  have hm_pos : 0 < m := by rw [hm]; exact div_pos hVD hC0
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hVD_eq : V0 + D0 = m * C0 := by
    rw [hm]
    exact (div_mul_cancel₀ (V0 + D0) (ne_of_gt hC0)).symm
  rw [highMoiStep1CV_def, highMoiStep1RemD_def]
  field_simp [hm_ne]
  linarith

/-- Total coinfected cells after steps $(b_1)$ and $(b_2)$:
$C_{DV} = C_{DV}^{(1)} + C_{DV}^{(2)} = D_0 / m + D_0 (1 - 1 / m) = D_0$. -/
lemma highMoiStep2_CDV_eq (D0 m : ℝ) :
    highMoiStep1CD D0 m + highMoiStep1RemD D0 m = D0 := by
  rw [highMoiStep1CD_def, highMoiStep1RemD_def]
  ring

/-- Case 2 final HV count (line 807):
$V_f = \eta (C_0 - D_0) + (\eta / \kappa) D_0 + (V_0 - C_0)$. -/
noncomputable def highMoiCase2FinalV (p : Params) (C0 V0 D0 : ℝ) : ℝ :=
  p.eta * (C0 - D0) + (p.eta / p.kappa) * D0 + (V0 - C0)

/-- Definitional equation for `highMoiCase2FinalV`. -/
lemma highMoiCase2FinalV_def (p : Params) (C0 V0 D0 : ℝ) :
    highMoiCase2FinalV p C0 V0 D0 =
      p.eta * (C0 - D0) + (p.eta / p.kappa) * D0 + (V0 - C0) := rfl

/-- Case 2 final DVG count (line 808):
$D_f = \beta \eta (C_0 - D_0) + (\eta / \kappa)(\beta + \delta) D_0$. -/
noncomputable def highMoiCase2FinalD (p : Params) (C0 D0 : ℝ) : ℝ :=
  p.β * p.eta * (C0 - D0) + (p.eta / p.kappa) * (p.β + p.δ) * D0

/-- Definitional equation for `highMoiCase2FinalD`. -/
lemma highMoiCase2FinalD_def (p : Params) (C0 D0 : ℝ) :
    highMoiCase2FinalD p C0 D0 =
      p.β * p.eta * (C0 - D0) + (p.eta / p.kappa) * (p.β + p.δ) * D0 := rfl

/-- Eq. `\label{eq:B:moi}` (line 812): in Case 2 ($V_0 > C_0 > D_0 > 0$), the total final
viral particles satisfy $V_f + D_f = V_0 + C_0 (B - 1)$. -/
theorem highMoiCase2_sum_eq (p : Params) (C0 V0 D0 : ℝ) :
    highMoiCase2FinalV p C0 V0 D0 + highMoiCase2FinalD p C0 D0 = V0 + C0 * (p.B - 1) := by
  rw [highMoiCase2FinalV_def, highMoiCase2FinalD_def]
  have hB1 : p.eta * (1 + p.β) = p.B := p.eta_mul_one_add_β
  have hB2 : (1 + p.β + p.δ) * (p.eta / p.kappa) = p.B := p.coinfected_burst_size
  linear_combination (C0 - D0) * hB1 + D0 * hB2

/-- Positivity checks in Case 2 ($V_0 > C_0 > D_0 > 0$): $m > 1$, $V_a > 0$, $V_1^{(r)} > 0$,
and $C_V^{(2)} > 0$. -/
lemma highMoiCase2_positivity {C0 V0 D0 m : ℝ} (hD0 : 0 < D0) (hDC : D0 < C0) (hCV : C0 < V0)
    (hm : m = (V0 + D0) / C0) :
    1 < m ∧ 0 < highMoiStep1RemV V0 m ∧ 0 < highMoiStep1RemV V0 m - highMoiStep1CD D0 m ∧
      0 < highMoiStep1CV V0 m - highMoiStep1RemD D0 m := by
  have hC0 : 0 < C0 := hD0.trans hDC
  have hV0 : 0 < V0 := hC0.trans hCV
  have hm1 : 1 < m := by
    rw [hm, one_lt_div hC0]
    linarith
  have hm_pos : 0 < m := by linarith
  have h1m : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hm_pos]
    exact hm1
  refine ⟨hm1, ?_, ?_, ?_⟩
  · rw [highMoiStep1RemV_def]
    exact mul_pos hV0 h1m
  · rw [highMoiStep2_reservoirV_eq hC0 (by linarith) hm]
    linarith
  · rw [highMoiStep2_CV_eq hC0 (by linarith) hm]
    linarith

/-- Consistency check between Case 2 ($D_0 \to 0$) and Case 1 ($V_0 = m C_0$):
setting $D_0 = 0$ in `highMoiCase2FinalV` and `highMoiCase2FinalD` recovers Case 1 exactly. -/
lemma highMoiCase2_at_D0_zero (p : Params) {C0 V0 m : ℝ} (hm : V0 = m * C0) :
    highMoiCase2FinalV p C0 V0 0 = highMoiCase1FinalV p C0 m ∧
    highMoiCase2FinalD p C0 0 = highMoiCase1FinalD p C0 := by
  rw [highMoiCase2FinalV_def, highMoiCase2FinalD_def, highMoiCase1FinalV_def,
    highMoiCase1FinalD_def, hm]
  constructor <;> ring

end Papers.arxiv_2402_08620
