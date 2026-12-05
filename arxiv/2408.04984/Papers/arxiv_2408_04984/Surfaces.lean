module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.CurveOrdering

/-!
# Operating-Diagram Thresholds, Cases, Boundary Surfaces, and Surface Intersections

Defines the critical dilution thresholds `D_i^*, D_i^m` and critical inflow substrate thresholds
`S_{2j}^{in*}`, the three operating-diagram cases with
tabulated Monod/Haldane witnesses, the sixteen boundary surfaces `\gamma_0..\gamma_{15}` in
`Set SerialOpParams` together with `(D, S_1^{in})` and `(S_2^{in}, S_1^{in})` planar slices, and
proves Remark 5.1 and the triple-surface / triple-line intersection theorems of
`\label{propPositionCurv}` and `\label{PropPosiCurvDfix}`.

## Main declarations

* `D1Star`, `D2Star`, `D1Max`, `D2Max`, `s21InStar`, `s22InStar`, `s23InStar`, `s24InStar`:
  critical dilution and inflow VFA thresholds with ordering equivalences.
* `IsCase1`, `IsCase2`, `IsCase3`: the three operating-diagram regimes,
  mutual exclusivity, trichotomy, and ground witnesses on `tabHaldane`, `tabMonod06`, `tabMonod03`.
* `gamma0`..`gamma15`, `sliceDS1In`, `sliceS2InS1In`: boundary surfaces and 2D
  planar slices with `@[simp]` membership equivalences.
* `gamma6_inter_lt_D1Max_eq`, `gamma7_inter_lt_D2Max_eq`, `sliceDS1In_gamma6`, `sliceDS1In_gamma7`,
  `sliceS2InS1In_gamma10`..`sliceS2InS1In_gamma13`: Remark 5.1(1)–(2).
* `propPositionCurv_P1_mem`, `propPositionCurv_P2_mem`, `exists_P1_mem`, `exists_P2_mem`,
  `mem_gamma0_inter_gamma4_inter_gamma10_iff`, `mem_gamma0_inter_gamma5_inter_gamma12_iff`,
  `mem_gamma1_inter_gamma2_inter_gamma11_iff`, `mem_gamma1_inter_gamma3_inter_gamma13_iff`:
  exact triple-surface and triple-line intersections.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984` (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`): `\label{TabSurf}`, Remark 5.1 (lines 597–608), and `\label{PropPosiCurvDfix}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Critical Dilution and Inflow Substrate Thresholds -/

/-- Critical first-chemostat dilution threshold `D_1^* := r_1 \mu_2(S_2^{in})`. -/
def D1Star (op : SerialOpParams) (μ₂ : ℝ → ℝ) : ℝ := op.r₁ * μ₂ op.s2In

/-- Critical second-chemostat dilution threshold `D_2^* := r_2 \mu_2(S_2^{in})`. -/
def D2Star (op : SerialOpParams) (μ₂ : ℝ → ℝ) : ℝ := op.r₂ * μ₂ op.s2In

/-- Maximum first-chemostat dilution threshold `D_1^m := r_1 \mu_2(S_2^m)`. -/
def D1Max (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : ℝ := op.r₁ * μ₂ s₂m

/-- Maximum second-chemostat dilution threshold `D_2^m := r_2 \mu_2(S_2^m)`. -/
def D2Max (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : ℝ := op.r₂ * μ₂ s₂m

theorem D1Star_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) : D1Star op μ₂ = op.r₁ * μ₂ op.s2In := rfl
theorem D2Star_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) : D2Star op μ₂ = op.r₂ * μ₂ op.s2In := rfl
theorem D1Max_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    D1Max op μ₂ s₂m = op.r₁ * μ₂ s₂m := rfl
theorem D2Max_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    D2Max op μ₂ s₂m = op.r₂ * μ₂ s₂m := rfl

section DilutionThresholds

variable {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₂

theorem D1Max_pos : 0 < D1Max op μ₂ s₂m := mul_pos op.r₁_pos h₂.peak_pos
theorem D2Max_pos : 0 < D2Max op μ₂ s₂m := mul_pos op.r₂_pos h₂.peak_pos
theorem D1Star_nonneg : 0 ≤ D1Star op μ₂ :=
  mul_nonneg op.r₁_pos.le (h₂.nonneg_of_nonneg op.s2In_nonneg)
theorem D2Star_nonneg : 0 ≤ D2Star op μ₂ :=
  mul_nonneg op.r₂_pos.le (h₂.nonneg_of_nonneg op.s2In_nonneg)

theorem D1Star_pos_of_pos (hs2 : 0 < op.s2In) : 0 < D1Star op μ₂ :=
  mul_pos op.r₁_pos (h₂.pos_of_pos hs2)
theorem D2Star_pos_of_pos (hs2 : 0 < op.s2In) : 0 < D2Star op μ₂ :=
  mul_pos op.r₂_pos (h₂.pos_of_pos hs2)

theorem D1Star_eq_zero_of_s2In_eq_zero (hs2 : op.s2In = 0) : D1Star op μ₂ = 0 := by
  rw [D1Star_def, hs2, h₂.apply_zero, mul_zero]
theorem D2Star_eq_zero_of_s2In_eq_zero (hs2 : op.s2In = 0) : D2Star op μ₂ = 0 := by
  rw [D2Star_def, hs2, h₂.apply_zero, mul_zero]

theorem D1Star_le_D1Max : D1Star op μ₂ ≤ D1Max op μ₂ s₂m :=
  mul_le_mul_of_nonneg_left (h₂.le_peak op.s2In_nonneg) op.r₁_pos.le
theorem D2Star_le_D2Max : D2Star op μ₂ ≤ D2Max op μ₂ s₂m :=
  mul_le_mul_of_nonneg_left (h₂.le_peak op.s2In_nonneg) op.r₂_pos.le

theorem D1Star_lt_D1Max_of_ne (hne : op.s2In ≠ s₂m) : D1Star op μ₂ < D1Max op μ₂ s₂m :=
  mul_lt_mul_of_pos_left (h₂.lt_peak_of_ne op.s2In_nonneg hne) op.r₁_pos
theorem D2Star_lt_D2Max_of_ne (hne : op.s2In ≠ s₂m) : D2Star op μ₂ < D2Max op μ₂ s₂m :=
  mul_lt_mul_of_pos_left (h₂.lt_peak_of_ne op.s2In_nonneg hne) op.r₂_pos

theorem D1Star_lt_D1Max_iff : D1Star op μ₂ < D1Max op μ₂ s₂m ↔ op.s2In ≠ s₂m :=
  ⟨fun h heq ↦ h.ne (by rw [D1Star_def, D1Max_def, heq]), D1Star_lt_D1Max_of_ne h₂⟩
theorem D2Star_lt_D2Max_iff : D2Star op μ₂ < D2Max op μ₂ s₂m ↔ op.s2In ≠ s₂m :=
  ⟨fun h heq ↦ h.ne (by rw [D2Star_def, D2Max_def, heq]), D2Star_lt_D2Max_of_ne h₂⟩

theorem D1Max_lt_D2Max_iff : D1Max op μ₂ s₂m < D2Max op μ₂ s₂m ↔ op.r < 1 / 2 := by
  rw [D1Max_def, D2Max_def, mul_lt_mul_iff_left₀ h₂.peak_pos, op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem D2Max_lt_D1Max_iff : D2Max op μ₂ s₂m < D1Max op μ₂ s₂m ↔ 1 / 2 < op.r := by
  rw [D1Max_def, D2Max_def, mul_lt_mul_iff_left₀ h₂.peak_pos, op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem D1Max_eq_D2Max_iff : D1Max op μ₂ s₂m = D2Max op μ₂ s₂m ↔ op.r = 1 / 2 := by
  rw [D1Max_def, D2Max_def, mul_eq_mul_right_iff, op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ (h₂.peak_pos.ne' h).elim),
    fun h ↦ Or.inl (by linarith)⟩

theorem D1Star_lt_D2Star_iff (hs2 : 0 < op.s2In) :
    D1Star op μ₂ < D2Star op μ₂ ↔ op.r < 1 / 2 := by
  rw [D1Star_def, D2Star_def, mul_lt_mul_iff_left₀ (h₂.pos_of_pos hs2), op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem D2Star_lt_D1Star_iff (hs2 : 0 < op.s2In) :
    D2Star op μ₂ < D1Star op μ₂ ↔ 1 / 2 < op.r := by
  rw [D1Star_def, D2Star_def, mul_lt_mul_iff_left₀ (h₂.pos_of_pos hs2), op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem D1Star_eq_D2Star_iff (hs2 : 0 < op.s2In) :
    D1Star op μ₂ = D2Star op μ₂ ↔ op.r = 1 / 2 := by
  rw [D1Star_def, D2Star_def, mul_eq_mul_right_iff, op.r₁_def, op.r₂_def]
  exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ ((h₂.pos_of_pos hs2).ne' h).elim),
    fun h ↦ Or.inl (by linarith)⟩

end DilutionThresholds

/-- Critical inflow VFA threshold `S_{21}^{in*} := \lambda_2^{11}(D, r)`. -/
noncomputable def s21InStar (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda21One op μ₂ s₂m

/-- Critical inflow VFA threshold `S_{22}^{in*} := \lambda_2^{21}(D, r)`. -/
noncomputable def s22InStar (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda21Two op μ₂ s₂m

/-- Critical inflow VFA threshold `S_{23}^{in*} := \lambda_2^{12}(D, r)`. -/
noncomputable def s23InStar (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda22One op μ₂ s₂m

/-- Critical inflow VFA threshold `S_{24}^{in*} := \lambda_2^{22}(D, r)`. -/
noncomputable def s24InStar (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda22Two op μ₂ s₂m

theorem s21InStar_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    s21InStar op μ₂ s₂m = lambda21One op μ₂ s₂m := rfl
theorem s22InStar_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    s22InStar op μ₂ s₂m = lambda21Two op μ₂ s₂m := rfl
theorem s23InStar_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    s23InStar op μ₂ s₂m = lambda22One op μ₂ s₂m := rfl
theorem s24InStar_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    s24InStar op μ₂ s₂m = lambda22Two op μ₂ s₂m := rfl

/-! ## 2. Three Operating-Diagram Cases and Tabulated Witnesses -/

/-- Operating-diagram Case 1: `\mu_2(S_2^m) < m_1`. -/
def IsCase1 (μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop := μ₂ s₂m < m₁

/-- Operating-diagram Case 2: `m_1 < \mu_2(S_2^{in})`. -/
def IsCase2 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop := m₁ < μ₂ op.s2In

/-- Operating-diagram Case 3: `\mu_2(S_2^{in}) < m_1 < \mu_2(S_2^m)`. -/
def IsCase3 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Prop :=
  μ₂ op.s2In < m₁ ∧ m₁ < μ₂ s₂m

theorem isCase1_def (μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : IsCase1 μ₂ m₁ s₂m = (μ₂ s₂m < m₁) := rfl
theorem isCase2_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (m₁ : ℝ) :
    IsCase2 op μ₂ m₁ = (m₁ < μ₂ op.s2In) := rfl
theorem isCase3_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    IsCase3 op μ₂ m₁ s₂m = (μ₂ op.s2In < m₁ ∧ m₁ < μ₂ s₂m) := rfl

theorem isCase1_iff {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} : IsCase1 μ₂ m₁ s₂m ↔ μ₂ s₂m < m₁ := Iff.rfl
theorem isCase2_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ : ℝ} :
    IsCase2 op μ₂ m₁ ↔ m₁ < μ₂ op.s2In := Iff.rfl
theorem isCase3_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} :
    IsCase3 op μ₂ m₁ s₂m ↔ μ₂ op.s2In < m₁ ∧ m₁ < μ₂ s₂m := Iff.rfl

/-- Mutual exclusivity of Case 1 and Case 2 under `IsInhibitedGrowth`. -/
theorem not_isCase1_and_isCase2 {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) : ¬ (IsCase1 μ₂ m₁ s₂m ∧ IsCase2 op μ₂ m₁) :=
  fun ⟨hc1, hc2⟩ ↦ (hc1.trans hc2).not_ge (h₂.le_peak op.s2In_nonneg)

/-- Mutual exclusivity of Case 1 and Case 3. -/
theorem not_isCase1_and_isCase3 {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} :
    ¬ (IsCase1 μ₂ m₁ s₂m ∧ IsCase3 op μ₂ m₁ s₂m) :=
  fun ⟨hc1, _, hc3⟩ ↦ hc1.asymm hc3

/-- Mutual exclusivity of Case 2 and Case 3. -/
theorem not_isCase2_and_isCase3 {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} :
    ¬ (IsCase2 op μ₂ m₁ ∧ IsCase3 op μ₂ m₁ s₂m) :=
  fun ⟨hc2, hc3, _⟩ ↦ hc2.asymm hc3

/-- Exhaustive trichotomy of Cases 1, 2, 3 away from the degenerate equalities
`m_1 = \mu_2(S_2^m)` and `m_1 = \mu_2(S_2^{in})`. -/
theorem isCase1_or_isCase2_or_isCase3 {op : SerialOpParams} {μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (hm_peak : m₁ ≠ μ₂ s₂m) (hm_in : m₁ ≠ μ₂ op.s2In) :
    IsCase1 μ₂ m₁ s₂m ∨ IsCase2 op μ₂ m₁ ∨ IsCase3 op μ₂ m₁ s₂m := by
  rcases lt_trichotomy m₁ (μ₂ s₂m) with hlt_p | heq_p | hgt_p
  · rcases lt_trichotomy m₁ (μ₂ op.s2In) with hlt_i | heq_i | hgt_i
    · exact Or.inr (Or.inl hlt_i)
    · exact (hm_in heq_i).elim
    · exact Or.inr (Or.inr ⟨hgt_i, hlt_p⟩)
  · exact (hm_peak heq_p).elim
  · exact Or.inl hgt_p

private lemma tabHaldane_peak_bounds :
    1 / 2 < tabHaldane tabHaldanePeak ∧ tabHaldane tabHaldanePeak < 6 / 10 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  have hp_gt : 48 < tabHaldanePeak := by nlinarith
  have hp_lt : tabHaldanePeak < 49 := by nlinarith
  have hden : 0 < (928 / 100 : ℝ) + tabHaldanePeak + tabHaldanePeak ^ 2 / 256 := by positivity
  rw [tabHaldane_def, haldaneGrowth_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- Ground witness for Case 1 on tabulated parameters (`tabMonod06` has `m_1 = 6/10`, used in
Figures `FigDO1`, `FigDO3`, `FigDO4`, `FigDO5Dfix`). -/
theorem isCase1_tabHaldane_tabMonod06 : IsCase1 tabHaldane (6 / 10) tabHaldanePeak :=
  tabHaldane_peak_bounds.2

/-- Ground witness for Case 2 on tabulated parameters (`tabMonod03` has `m_1 = 3/10`,
`S_2^{in} = 150`, used in Figure `FigDO2`). -/
theorem isCase2_tabHaldane_tabMonod03 {op : SerialOpParams} (hs2 : op.s2In = 150) :
    IsCase2 op tabHaldane (3 / 10) := by
  rw [isCase2_iff, hs2, tabHaldane_def, haldaneGrowth_def]; norm_num

/-- Ground witness for Case 3 on tabulated Haldane kinetics (`m_1 = 1/2`, `S_2^{in} = 150`). -/
theorem isCase3_tabHaldane_half {op : SerialOpParams} (hs2 : op.s2In = 150) :
    IsCase3 op tabHaldane (1 / 2) tabHaldanePeak := by
  refine ⟨?_, tabHaldane_peak_bounds.1⟩
  rw [hs2, tabHaldane_def, haldaneGrowth_def]; norm_num

/-- Inhabited ground witness in `SerialOpParams` realizing Cases 2 and 3 at `S_2^{in} = 150`. -/
theorem exists_op_isCase2_and_isCase3_tabHaldane :
    ∃ op : SerialOpParams, op.s2In = 150 ∧ IsCase2 op tabHaldane (3 / 10) ∧
      IsCase3 op tabHaldane (1 / 2) tabHaldanePeak :=
  ⟨⟨1 / 10, 1 / 2, 100, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    rfl, isCase2_tabHaldane_tabMonod03 rfl, isCase3_tabHaldane_half rfl⟩

/-! ## 3. Operating-Diagram Boundary Surfaces `\gamma_0..\gamma_{15}` and Planar Slices -/

/-- Boundary surface `\gamma_0`: `S_1^{in} = \lambda_1^1(D, r)` with `D < r_1 m_1`. -/
def gamma0 (μ₁ : ℝ → ℝ) (m₁ : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ ∧ op.D < op.r₁ * m₁}

/-- Boundary surface `\gamma_1`: `S_1^{in} = \lambda_1^2(D, r)` with `D < r_2 m_1`. -/
def gamma1 (μ₁ : ℝ → ℝ) (m₁ : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ ∧ op.D < op.r₂ * m₁}

/-- Boundary surface `\gamma_2`: `S_1^{in} = F_{21}` with `D < r_2 \min(m_1, \mu_2(S_2^m))`. -/
def gamma2 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = F21 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₂ * min m₁ (μ₂ s₂m)}

/-- Boundary surface `\gamma_3`: `S_1^{in} = F_{22}` with `D < r_2 \min(m_1, \mu_2(S_2^m))`. -/
def gamma3 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = F22 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₂ * min m₁ (μ₂ s₂m)}

/-- Boundary surface `\gamma_4`: `S_1^{in} = F_{11}` with `D < r_1 \min(m_1, \mu_2(S_2^m))`. -/
def gamma4 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = F11 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₁ * min m₁ (μ₂ s₂m)}

/-- Boundary surface `\gamma_5`: `S_1^{in} = F_{12}` with `D < r_1 \min(m_1, \mu_2(S_2^m))`. -/
def gamma5 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s1In : WithTop ℝ) = F12 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₁ * min m₁ (μ₂ s₂m)}

/-- Boundary surface `\gamma_6`: `D = D_1^* := r_1 \mu_2(S_2^{in})`. -/
def gamma6 (μ₂ : ℝ → ℝ) : Set SerialOpParams := {op | op.D = D1Star op μ₂}

/-- Boundary surface `\gamma_7`: `D = D_2^* := r_2 \mu_2(S_2^{in})`. -/
def gamma7 (μ₂ : ℝ → ℝ) : Set SerialOpParams := {op | op.D = D2Star op μ₂}

/-- Boundary surface `\gamma_8`: `D = D_1^m := r_1 \mu_2(S_2^m)`. -/
def gamma8 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams := {op | op.D = D1Max op μ₂ s₂m}

/-- Boundary surface `\gamma_9`: `D = D_2^m := r_2 \mu_2(S_2^m)`. -/
def gamma9 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams := {op | op.D = D2Max op μ₂ s₂m}

/-- Boundary surface `\gamma_{10}`: `S_2^{in} = S_{21}^{in*}` with `D < D_1^m`. -/
def gamma10 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s2In : WithTop ℝ) = s21InStar op μ₂ s₂m ∧ op.D < D1Max op μ₂ s₂m}

/-- Boundary surface `\gamma_{11}`: `S_2^{in} = S_{22}^{in*}` with `D < D_2^m`. -/
def gamma11 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s2In : WithTop ℝ) = s22InStar op μ₂ s₂m ∧ op.D < D2Max op μ₂ s₂m}

/-- Boundary surface `\gamma_{12}`: `S_2^{in} = S_{23}^{in*}` with `D < D_1^m`. -/
def gamma12 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s2In : WithTop ℝ) = s23InStar op μ₂ s₂m ∧ op.D < D1Max op μ₂ s₂m}

/-- Boundary surface `\gamma_{13}`: `S_2^{in} = S_{24}^{in*}` with `D < D_2^m`. -/
def gamma13 (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Set SerialOpParams :=
  {op | (op.s2In : WithTop ℝ) = s24InStar op μ₂ s₂m ∧ op.D < D2Max op μ₂ s₂m}

/-- Boundary surface `\gamma_{14}`: `\phi_1 = 0` with `D \le D_2^m` and `\lambda_1^1 < S_1^{in}`. -/
def gamma14 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | phi1 sc op μ₁ μ₂ m₁ s₂m = 0 ∧ op.D ≤ D2Max op μ₂ s₂m ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)}

/-- Boundary surface `\gamma_{15}`: `\phi_2 = 0` with `D \le D_2^m` and `\lambda_1^1 < S_1^{in}`. -/
def gamma15 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | phi2 sc op μ₁ μ₂ m₁ s₂m = 0 ∧ op.D ≤ D2Max op μ₂ s₂m ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)}

@[simp] theorem mem_gamma0_iff {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ} :
    op ∈ gamma0 μ₁ m₁ ↔ (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ ∧ op.D < op.r₁ * m₁ := Iff.rfl
@[simp] theorem mem_gamma1_iff {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ} :
    op ∈ gamma1 μ₁ m₁ ↔ (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ ∧ op.D < op.r₂ * m₁ := Iff.rfl
@[simp] theorem mem_gamma2_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma2 sc μ₁ μ₂ m₁ s₂m ↔
      (op.s1In : WithTop ℝ) = F21 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₂ * min m₁ (μ₂ s₂m) := Iff.rfl
@[simp] theorem mem_gamma3_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma3 sc μ₁ μ₂ m₁ s₂m ↔
      (op.s1In : WithTop ℝ) = F22 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₂ * min m₁ (μ₂ s₂m) := Iff.rfl
@[simp] theorem mem_gamma4_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma4 sc μ₁ μ₂ m₁ s₂m ↔
      (op.s1In : WithTop ℝ) = F11 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₁ * min m₁ (μ₂ s₂m) := Iff.rfl
@[simp] theorem mem_gamma5_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma5 sc μ₁ μ₂ m₁ s₂m ↔
      (op.s1In : WithTop ℝ) = F12 sc op μ₁ μ₂ m₁ s₂m ∧ op.D < op.r₁ * min m₁ (μ₂ s₂m) := Iff.rfl
@[simp] theorem mem_gamma6_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} :
    op ∈ gamma6 μ₂ ↔ op.D = D1Star op μ₂ := Iff.rfl
@[simp] theorem mem_gamma7_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} :
    op ∈ gamma7 μ₂ ↔ op.D = D2Star op μ₂ := Iff.rfl
@[simp] theorem mem_gamma8_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma8 μ₂ s₂m ↔ op.D = D1Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma9_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma9 μ₂ s₂m ↔ op.D = D2Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma10_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma10 μ₂ s₂m ↔
      (op.s2In : WithTop ℝ) = s21InStar op μ₂ s₂m ∧ op.D < D1Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma11_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma11 μ₂ s₂m ↔
      (op.s2In : WithTop ℝ) = s22InStar op μ₂ s₂m ∧ op.D < D2Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma12_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma12 μ₂ s₂m ↔
      (op.s2In : WithTop ℝ) = s23InStar op μ₂ s₂m ∧ op.D < D1Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma13_iff {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ} :
    op ∈ gamma13 μ₂ s₂m ↔
      (op.s2In : WithTop ℝ) = s24InStar op μ₂ s₂m ∧ op.D < D2Max op μ₂ s₂m := Iff.rfl
@[simp] theorem mem_gamma14_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma14 sc μ₁ μ₂ m₁ s₂m ↔ phi1 sc op μ₁ μ₂ m₁ s₂m = 0 ∧ op.D ≤ D2Max op μ₂ s₂m ∧
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := Iff.rfl
@[simp] theorem mem_gamma15_iff {op : SerialOpParams} {sc : StoichCoeffs} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} :
    op ∈ gamma15 sc μ₁ μ₂ m₁ s₂m ↔ phi2 sc op μ₁ μ₂ m₁ s₂m = 0 ∧ op.D ≤ D2Max op μ₂ s₂m ∧
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := Iff.rfl

/-- Planar `(D, S_1^{in})` slice of a 4D operating-parameter set `S` at fixed `(r, S_2^{in})`. -/
def sliceDS1In (S : Set SerialOpParams) (r s2In : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ op ∈ S, op.D = p.1 ∧ op.r = r ∧ op.s1In = p.2 ∧ op.s2In = s2In}

/-- Planar `(S_2^{in}, S_1^{in})` slice of a 4D operating-parameter set `S` at fixed `(D, r)`. -/
def sliceS2InS1In (S : Set SerialOpParams) (D r : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ op ∈ S, op.D = D ∧ op.r = r ∧ op.s1In = p.2 ∧ op.s2In = p.1}

theorem sliceDS1In_def (S : Set SerialOpParams) (r s2In : ℝ) :
    sliceDS1In S r s2In =
      {p | ∃ op ∈ S, op.D = p.1 ∧ op.r = r ∧ op.s1In = p.2 ∧ op.s2In = s2In} := rfl
theorem sliceS2InS1In_def (S : Set SerialOpParams) (D r : ℝ) :
    sliceS2InS1In S D r =
      {p | ∃ op ∈ S, op.D = D ∧ op.r = r ∧ op.s1In = p.2 ∧ op.s2In = p.1} := rfl

@[simp]
theorem pair_mem_sliceDS1In_iff (S : Set SerialOpParams) (op : SerialOpParams) :
    (op.D, op.s1In) ∈ sliceDS1In S op.r op.s2In ↔ op ∈ S :=
  ⟨fun ⟨_, hop', hD, hr, hs1, hs2⟩ ↦ SerialOpParams.ext hD hr hs1 hs2 ▸ hop',
    fun hop ↦ ⟨op, hop, rfl, rfl, rfl, rfl⟩⟩

@[simp]
theorem pair_mem_sliceS2InS1In_iff (S : Set SerialOpParams) (op : SerialOpParams) :
    (op.s2In, op.s1In) ∈ sliceS2InS1In S op.D op.r ↔ op ∈ S :=
  ⟨fun ⟨_, hop', hD, hr, hs1, hs2⟩ ↦ SerialOpParams.ext hD hr hs1 hs2 ▸ hop',
    fun hop ↦ ⟨op, hop, rfl, rfl, rfl, rfl⟩⟩

theorem sliceDS1In_inter (S₁ S₂ : Set SerialOpParams) (r s2In : ℝ) :
    sliceDS1In (S₁ ∩ S₂) r s2In = sliceDS1In S₁ r s2In ∩ sliceDS1In S₂ r s2In := by
  ext ⟨D, s1In⟩
  refine ⟨fun ⟨op, ⟨h1, h2⟩, eqs⟩ ↦ ⟨⟨op, h1, eqs⟩, ⟨op, h2, eqs⟩⟩, ?_⟩
  rintro ⟨⟨op₁, h1, hD1, hr1, hs11, hs21⟩, ⟨op₂, h2, hD2, hr2, hs12, hs22⟩⟩
  have heq := SerialOpParams.ext (hD1.trans hD2.symm) (hr1.trans hr2.symm)
    (hs11.trans hs12.symm) (hs21.trans hs22.symm)
  exact ⟨op₁, ⟨h1, heq ▸ h2⟩, hD1, hr1, hs11, hs21⟩

theorem sliceS2InS1In_inter (S₁ S₂ : Set SerialOpParams) (D r : ℝ) :
    sliceS2InS1In (S₁ ∩ S₂) D r = sliceS2InS1In S₁ D r ∩ sliceS2InS1In S₂ D r := by
  ext ⟨s2In, s1In⟩
  refine ⟨fun ⟨op, ⟨h1, h2⟩, eqs⟩ ↦ ⟨⟨op, h1, eqs⟩, ⟨op, h2, eqs⟩⟩, ?_⟩
  rintro ⟨⟨op₁, h1, hD1, hr1, hs11, hs21⟩, ⟨op₂, h2, hD2, hr2, hs12, hs22⟩⟩
  have heq := SerialOpParams.ext (hD1.trans hD2.symm) (hr1.trans hr2.symm)
    (hs11.trans hs12.symm) (hs21.trans hs22.symm)
  exact ⟨op₁, ⟨h1, heq ▸ h2⟩, hD1, hr1, hs11, hs21⟩

/-! ## 4. Remark 5.1 and Surface Intersection Theorems -/

private lemma lt_mul_min_iff {d r a b : ℝ} (hr : 0 < r) :
    d < r * min a b ↔ d < r * a ∧ d < r * b := by
  rcases min_cases a b with ⟨h, hle⟩ | ⟨h, hle⟩ <;> rw [h]
  · exact ⟨fun hd ↦ ⟨hd, hd.trans_le (mul_le_mul_of_nonneg_left hle hr.le)⟩, And.left⟩
  · exact ⟨fun hd ↦ ⟨hd.trans_le (mul_le_mul_of_nonneg_left hle.le hr.le), hd⟩, And.right⟩

private lemma remark51_aux {μ₂ : ℝ → ℝ} {s₂m D ri s2In : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hD_pos : 0 < D) (hri_pos : 0 < ri) (hs2_nn : 0 ≤ s2In) :
    (D < ri * μ₂ s₂m ∧ D = ri * μ₂ s2In) ↔
      ((s2In : WithTop ℝ) = lambda21 μ₂ s₂m (D / ri) ∧ D < ri * μ₂ s₂m) ∨
        ((s2In : WithTop ℝ) = lambda22 μ₂ s₂m (D / ri) ∧ D < ri * μ₂ s₂m) := by
  rw [← or_and_right]
  refine (and_congr_right fun _ ↦ ?_).trans and_comm
  have heq_iff : D = ri * μ₂ s2In ↔ μ₂ s2In = D / ri := by
    rw [eq_div_iff hri_pos.ne', mul_comm (μ₂ s2In) ri, eq_comm]
  rw [heq_iff]
  rcases hs2_nn.eq_or_lt with rfl | hs2_pos
  · rw [h₂.apply_zero]
    exact iff_of_false (div_pos hD_pos hri_pos).ne (not_or.mpr
      ⟨(lambda21_pos μ₂ s₂m (D / ri)).ne, (lambda22_pos h₂ (D / ri)).ne⟩)
  · exact apply_eq_iff_eq_lambda2 h₂ hs2_pos

section Intersections

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- Remark 5.1(1) (pointwise): for `D < D_1^m`, `op ∈ \gamma_6 ↔ op ∈ \gamma_{10} ∪ \gamma_{12}`. -/
theorem mem_gamma6_iff_mem_gamma10_or_gamma12 (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hD : op.D < D1Max op μ₂ s₂m) :
    op ∈ gamma6 μ₂ ↔ op ∈ gamma10 μ₂ s₂m ∪ gamma12 μ₂ s₂m := by
  have h := remark51_aux h₂ op.D_pos op.r₁_pos op.s2In_nonneg
  simp only [mem_gamma6_iff, mem_union, mem_gamma10_iff, mem_gamma12_iff, D1Star_def, D1Max_def,
    s21InStar_def, s23InStar_def, lambda21One_def, lambda22One_def, SerialOpParams.D₁_def] at hD ⊢
  exact ⟨fun h6 ↦ h.mp ⟨hD, h6⟩, fun h1012 ↦ (h.mpr h1012).2⟩

/-- Remark 5.1(1) (set form): `{op | op.D < D_1^m} ∩ \gamma_6 = \gamma_{10} ∪ \gamma_{12}`. -/
theorem gamma6_inter_lt_D1Max_eq (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    {op : SerialOpParams | op.D < D1Max op μ₂ s₂m} ∩ gamma6 μ₂ =
      gamma10 μ₂ s₂m ∪ gamma12 μ₂ s₂m := by
  ext op
  exact remark51_aux h₂ op.D_pos op.r₁_pos op.s2In_nonneg

/-- Remark 5.1(1) (pointwise): for `D < D_2^m`, `op ∈ \gamma_7 ↔ op ∈ \gamma_{11} ∪ \gamma_{13}`. -/
theorem mem_gamma7_iff_mem_gamma11_or_gamma13 (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hD : op.D < D2Max op μ₂ s₂m) :
    op ∈ gamma7 μ₂ ↔ op ∈ gamma11 μ₂ s₂m ∪ gamma13 μ₂ s₂m := by
  have h := remark51_aux h₂ op.D_pos op.r₂_pos op.s2In_nonneg
  simp only [mem_gamma7_iff, mem_union, mem_gamma11_iff, mem_gamma13_iff, D2Star_def, D2Max_def,
    s22InStar_def, s24InStar_def, lambda21Two_def, lambda22Two_def, SerialOpParams.D₂_def] at hD ⊢
  exact ⟨fun h7 ↦ h.mp ⟨hD, h7⟩, fun h1113 ↦ (h.mpr h1113).2⟩

/-- Remark 5.1(1) (set form): `{op | op.D < D_2^m} ∩ \gamma_7 = \gamma_{11} ∪ \gamma_{13}`. -/
theorem gamma7_inter_lt_D2Max_eq (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    {op : SerialOpParams | op.D < D2Max op μ₂ s₂m} ∩ gamma7 μ₂ =
      gamma11 μ₂ s₂m ∪ gamma13 μ₂ s₂m := by
  ext op
  exact remark51_aux h₂ op.D_pos op.r₂_pos op.s2In_nonneg

/-- Remark 5.1(2): `\gamma_6` slices to the vertical half-line `D = r \mu_2(S_2^{in})` in
`(D, S_1^{in})`. -/
theorem sliceDS1In_gamma6 (h₂ : IsInhibitedGrowth μ₂ s₂m) {r s2In : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hs2 : 0 < s2In) :
    sliceDS1In (gamma6 μ₂) r s2In = {p : ℝ × ℝ | p.1 = r * μ₂ s2In ∧ 0 ≤ p.2} := by
  ext ⟨D, s1In⟩
  refine ⟨fun ⟨op, h6, hD, hr, hs1, hs2'⟩ ↦
    ⟨hD.symm.trans (h6.trans (by rw [D1Star_def, op.r₁_def, hr, hs2'])), hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  rintro ⟨rfl, hs1⟩
  exact ⟨⟨r * μ₂ s2In, r, s1In, s2In, mul_pos hr0 (h₂.pos_of_pos hs2), hr0, hr1, hs1, hs2.le⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_7` slices to the vertical half-line `D = (1 - r) \mu_2(S_2^{in})` in
`(D, S_1^{in})`. -/
theorem sliceDS1In_gamma7 (h₂ : IsInhibitedGrowth μ₂ s₂m) {r s2In : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hs2 : 0 < s2In) :
    sliceDS1In (gamma7 μ₂) r s2In = {p : ℝ × ℝ | p.1 = (1 - r) * μ₂ s2In ∧ 0 ≤ p.2} := by
  ext ⟨D, s1In⟩
  refine ⟨fun ⟨op, h7, hD, hr, hs1, hs2'⟩ ↦
    ⟨hD.symm.trans (h7.trans (by rw [D2Star_def, op.r₂_def, hr, hs2'])), hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  rintro ⟨rfl, hs1⟩
  exact ⟨⟨(1 - r) * μ₂ s2In, r, s1In, s2In, mul_pos (sub_pos.mpr hr1) (h₂.pos_of_pos hs2), hr0,
    hr1, hs1, hs2.le⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_8` slices to the vertical half-line `D = r \mu_2(S_2^m)` in
`(D, S_1^{in})`. -/
theorem sliceDS1In_gamma8 (h₂ : IsInhibitedGrowth μ₂ s₂m) {r s2In : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hs2 : 0 ≤ s2In) :
    sliceDS1In (gamma8 μ₂ s₂m) r s2In = {p : ℝ × ℝ | p.1 = r * μ₂ s₂m ∧ 0 ≤ p.2} := by
  ext ⟨D, s1In⟩
  refine ⟨fun ⟨op, h8, hD, hr, hs1, _⟩ ↦
    ⟨hD.symm.trans (h8.trans (by rw [D1Max_def, op.r₁_def, hr])), hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  rintro ⟨rfl, hs1⟩
  exact ⟨⟨r * μ₂ s₂m, r, s1In, s2In, mul_pos hr0 h₂.peak_pos, hr0, hr1, hs1, hs2⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_9` slices to the vertical half-line `D = (1 - r) \mu_2(S_2^m)` in
`(D, S_1^{in})`. -/
theorem sliceDS1In_gamma9 (h₂ : IsInhibitedGrowth μ₂ s₂m) {r s2In : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hs2 : 0 ≤ s2In) :
    sliceDS1In (gamma9 μ₂ s₂m) r s2In = {p : ℝ × ℝ | p.1 = (1 - r) * μ₂ s₂m ∧ 0 ≤ p.2} := by
  ext ⟨D, s1In⟩
  refine ⟨fun ⟨op, h9, hD, hr, hs1, _⟩ ↦
    ⟨hD.symm.trans (h9.trans (by rw [D2Max_def, op.r₂_def, hr])), hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  rintro ⟨rfl, hs1⟩
  exact ⟨⟨(1 - r) * μ₂ s₂m, r, s1In, s2In, mul_pos (sub_pos.mpr hr1) h₂.peak_pos, hr0, hr1, hs1,
    hs2⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_{10}` slices to `S_2^{in} = \lambda_2^{11}(D, r)` in
`(S_2^{in}, S_1^{in})` when `D < r \mu_2(S_2^m)`. -/
theorem sliceS2InS1In_gamma10 {D r : ℝ} (hD0 : 0 < D) (hr0 : 0 < r) (hr1 : r < 1)
    (hDm : D < r * μ₂ s₂m) :
    sliceS2InS1In (gamma10 μ₂ s₂m) D r =
      {p : ℝ × ℝ | (p.1 : WithTop ℝ) = lambda21 μ₂ s₂m (D / r) ∧ 0 ≤ p.2} := by
  ext ⟨s2In, s1In⟩
  refine ⟨fun ⟨op, ⟨heq, _⟩, hD, hr, hs1, hs2⟩ ↦ ⟨?_, hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  · simpa [s21InStar_def, lambda21One_def, SerialOpParams.D₁_def, SerialOpParams.r₁_def, hD, hr,
      hs2] using heq
  · rintro ⟨heq, hs1⟩
    exact ⟨⟨D, r, s1In, s2In, hD0, hr0, hr1, hs1, (pos_of_lambda21_eq_coe heq.symm).le⟩,
      ⟨heq, hDm⟩, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_{11}` slices to `S_2^{in} = \lambda_2^{21}(D, r)` in
`(S_2^{in}, S_1^{in})` when `D < (1 - r) \mu_2(S_2^m)`. -/
theorem sliceS2InS1In_gamma11 {D r : ℝ} (hD0 : 0 < D) (hr0 : 0 < r) (hr1 : r < 1)
    (hDm : D < (1 - r) * μ₂ s₂m) :
    sliceS2InS1In (gamma11 μ₂ s₂m) D r =
      {p : ℝ × ℝ | (p.1 : WithTop ℝ) = lambda21 μ₂ s₂m (D / (1 - r)) ∧ 0 ≤ p.2} := by
  ext ⟨s2In, s1In⟩
  refine ⟨fun ⟨op, ⟨heq, _⟩, hD, hr, hs1, hs2⟩ ↦ ⟨?_, hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  · simpa [s22InStar_def, lambda21Two_def, SerialOpParams.D₂_def, SerialOpParams.r₂_def, hD, hr,
      hs2] using heq
  · rintro ⟨heq, hs1⟩
    exact ⟨⟨D, r, s1In, s2In, hD0, hr0, hr1, hs1, (pos_of_lambda21_eq_coe heq.symm).le⟩,
      ⟨heq, hDm⟩, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_{12}` slices to `S_2^{in} = \lambda_2^{12}(D, r)` in
`(S_2^{in}, S_1^{in})` when `D < r \mu_2(S_2^m)`. -/
theorem sliceS2InS1In_gamma12 (h₂ : IsInhibitedGrowth μ₂ s₂m) {D r : ℝ} (hD0 : 0 < D)
    (hr0 : 0 < r) (hr1 : r < 1) (hDm : D < r * μ₂ s₂m) :
    sliceS2InS1In (gamma12 μ₂ s₂m) D r =
      {p : ℝ × ℝ | (p.1 : WithTop ℝ) = lambda22 μ₂ s₂m (D / r) ∧ 0 ≤ p.2} := by
  ext ⟨s2In, s1In⟩
  refine ⟨fun ⟨op, ⟨heq, _⟩, hD, hr, hs1, hs2⟩ ↦ ⟨?_, hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  · simpa [s23InStar_def, lambda22One_def, SerialOpParams.D₁_def, SerialOpParams.r₁_def, hD, hr,
      hs2] using heq
  · rintro ⟨heq, hs1⟩
    exact ⟨⟨D, r, s1In, s2In, hD0, hr0, hr1, hs1, (pos_of_lambda22_eq_coe h₂ heq.symm).le⟩,
      ⟨heq, hDm⟩, rfl, rfl, rfl, rfl⟩

/-- Remark 5.1(2): `\gamma_{13}` slices to `S_2^{in} = \lambda_2^{22}(D, r)` in
`(S_2^{in}, S_1^{in})` when `D < (1 - r) \mu_2(S_2^m)`. -/
theorem sliceS2InS1In_gamma13 (h₂ : IsInhibitedGrowth μ₂ s₂m) {D r : ℝ} (hD0 : 0 < D)
    (hr0 : 0 < r) (hr1 : r < 1) (hDm : D < (1 - r) * μ₂ s₂m) :
    sliceS2InS1In (gamma13 μ₂ s₂m) D r =
      {p : ℝ × ℝ | (p.1 : WithTop ℝ) = lambda22 μ₂ s₂m (D / (1 - r)) ∧ 0 ≤ p.2} := by
  ext ⟨s2In, s1In⟩
  refine ⟨fun ⟨op, ⟨heq, _⟩, hD, hr, hs1, hs2⟩ ↦ ⟨?_, hs1 ▸ op.s1In_nonneg⟩, ?_⟩
  · simpa [s24InStar_def, lambda22Two_def, SerialOpParams.D₂_def, SerialOpParams.r₂_def, hD, hr,
      hs2] using heq
  · rintro ⟨heq, hs1⟩
    exact ⟨⟨D, r, s1In, s2In, hD0, hr0, hr1, hs1, (pos_of_lambda22_eq_coe h₂ heq.symm).le⟩,
      ⟨heq, hDm⟩, rfl, rfl, rfl, rfl⟩

/-- Along `\gamma_6`, `D < D_1^m` holds iff `S_2^{in} \ne S_2^m` (and for `S_2^m \le S_2^{in}`,
iff `S_2^m < S_2^{in}`). -/
theorem D_lt_D1Max_iff_of_mem_gamma6 (h₂ : IsInhibitedGrowth μ₂ s₂m) (h6 : op ∈ gamma6 μ₂) :
    (op.D < D1Max op μ₂ s₂m ↔ op.s2In ≠ s₂m) ∧
      (s₂m ≤ op.s2In → (op.D < D1Max op μ₂ s₂m ↔ s₂m < op.s2In)) := by
  rw [mem_gamma6_iff] at h6
  rw [h6, D1Star_lt_D1Max_iff h₂]
  exact ⟨Iff.rfl, fun hle ↦ ⟨fun hne ↦ lt_of_le_of_ne hle hne.symm, ne_of_gt⟩⟩

/-- Along `\gamma_7`, `D < D_2^m` holds iff `S_2^{in} \ne S_2^m` (and for `S_2^m \le S_2^{in}`,
iff `S_2^m < S_2^{in}`). -/
theorem D_lt_D2Max_iff_of_mem_gamma7 (h₂ : IsInhibitedGrowth μ₂ s₂m) (h7 : op ∈ gamma7 μ₂) :
    (op.D < D2Max op μ₂ s₂m ↔ op.s2In ≠ s₂m) ∧
      (s₂m ≤ op.s2In → (op.D < D2Max op μ₂ s₂m ↔ s₂m < op.s2In)) := by
  rw [mem_gamma7_iff] at h7
  rw [h7, D2Star_lt_D2Max_iff h₂]
  exact ⟨Iff.rfl, fun hle ↦ ⟨fun hne ↦ lt_of_le_of_ne hle hne.symm, ne_of_gt⟩⟩

/-- Triple-surface intersection at `P_1 = (D_1^*, \lambda_1^1(D_1^*, r))`: `\gamma_0 \cap
\gamma_6` always holds when `\mu_2(S_2^{in}) < m_1`,
intersecting `\gamma_5` when `S_2^m < S_2^{in}` and `\gamma_4` when `S_2^{in} < S_2^m`. -/
theorem propPositionCurv_P1_mem (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hm : μ₂ op.s2In < m₁) (hD : op.D = D1Star op μ₂)
    (hs1 : (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁) :
    op ∈ gamma0 μ₁ m₁ ∩ gamma6 μ₂ ∧
      (s₂m < op.s2In → op ∈ gamma0 μ₁ m₁ ∩ gamma5 sc μ₁ μ₂ m₁ s₂m ∩ gamma6 μ₂) ∧
      (s₂m ≤ op.s2In →
        (op ∈ gamma0 μ₁ m₁ ∩ gamma5 sc μ₁ μ₂ m₁ s₂m ∩ gamma6 μ₂ ↔ s₂m < op.s2In)) ∧
      (op.s2In < s₂m → op ∈ gamma0 μ₁ m₁ ∩ gamma4 sc μ₁ μ₂ m₁ s₂m ∩ gamma6 μ₂) := by
  have hDm : op.D < op.r₁ * m₁ := by rw [hD, D1Star_def]; exact mul_lt_mul_of_pos_left hm op.r₁_pos
  have h0 : op ∈ gamma0 μ₁ m₁ := ⟨hs1, hDm⟩
  have h6 : op ∈ gamma6 μ₂ := hD
  have hint := propPositionCurv_one_intersect (sc := sc) h₁ h₂ hD hm
  have h5_of_gt : s₂m < op.s2In → op ∈ gamma0 μ₁ m₁ ∩ gamma5 sc μ₁ μ₂ m₁ s₂m ∩ gamma6 μ₂ :=
    fun hgt ↦ ⟨⟨h0, hs1.trans (hint.2 hgt.le).1.symm, (lt_mul_min_iff op.r₁_pos).mpr
      ⟨hDm, hD ▸ D1Star_lt_D1Max_of_ne h₂ hgt.ne'⟩⟩, h6⟩
  refine ⟨⟨h0, h6⟩, h5_of_gt, fun hge ↦ ⟨fun ⟨⟨_, _, hmin⟩, _⟩ ↦ ?_, h5_of_gt⟩, fun hlt ↦
    ⟨⟨h0, hs1.trans (hint.1 hlt.le).1.symm, (lt_mul_min_iff op.r₁_pos).mpr
      ⟨hDm, hD ▸ D1Star_lt_D1Max_of_ne h₂ hlt.ne⟩⟩, h6⟩⟩
  exact (D_lt_D1Max_iff_of_mem_gamma6 h₂ h6).2 hge |>.mp ((lt_mul_min_iff op.r₁_pos).mp hmin).2

/-- Triple-surface intersection at `P_2 = (D_2^*, \lambda_1^2(D_2^*, r))`: `\gamma_1 \cap
\gamma_7` always holds when `\mu_2(S_2^{in}) < m_1`,
intersecting `\gamma_3` when `S_2^m < S_2^{in}` and `\gamma_2` when `S_2^{in} < S_2^m`. -/
theorem propPositionCurv_P2_mem (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hm : μ₂ op.s2In < m₁) (hD : op.D = D2Star op μ₂)
    (hs1 : (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁) :
    op ∈ gamma1 μ₁ m₁ ∩ gamma7 μ₂ ∧
      (s₂m < op.s2In → op ∈ gamma1 μ₁ m₁ ∩ gamma3 sc μ₁ μ₂ m₁ s₂m ∩ gamma7 μ₂) ∧
      (s₂m ≤ op.s2In →
        (op ∈ gamma1 μ₁ m₁ ∩ gamma3 sc μ₁ μ₂ m₁ s₂m ∩ gamma7 μ₂ ↔ s₂m < op.s2In)) ∧
      (op.s2In < s₂m → op ∈ gamma1 μ₁ m₁ ∩ gamma2 sc μ₁ μ₂ m₁ s₂m ∩ gamma7 μ₂) := by
  have hDm : op.D < op.r₂ * m₁ := by rw [hD, D2Star_def]; exact mul_lt_mul_of_pos_left hm op.r₂_pos
  have h1 : op ∈ gamma1 μ₁ m₁ := ⟨hs1, hDm⟩
  have h7 : op ∈ gamma7 μ₂ := hD
  have hint := propPositionCurv_two_intersect (sc := sc) h₁ h₂ hD hm
  have h3_of_gt : s₂m < op.s2In → op ∈ gamma1 μ₁ m₁ ∩ gamma3 sc μ₁ μ₂ m₁ s₂m ∩ gamma7 μ₂ :=
    fun hgt ↦ ⟨⟨h1, hs1.trans (hint.2 hgt.le).1.symm, (lt_mul_min_iff op.r₂_pos).mpr
      ⟨hDm, hD ▸ D2Star_lt_D2Max_of_ne h₂ hgt.ne'⟩⟩, h7⟩
  refine ⟨⟨h1, h7⟩, h3_of_gt, fun hge ↦ ⟨fun ⟨⟨_, _, hmin⟩, _⟩ ↦ ?_, h3_of_gt⟩, fun hlt ↦
    ⟨⟨h1, hs1.trans (hint.1 hlt.le).1.symm, (lt_mul_min_iff op.r₂_pos).mpr
      ⟨hDm, hD ▸ D2Star_lt_D2Max_of_ne h₂ hlt.ne⟩⟩, h7⟩⟩
  exact (D_lt_D2Max_iff_of_mem_gamma7 h₂ h7).2 hge |>.mp ((lt_mul_min_iff op.r₂_pos).mp hmin).2

/-- Existence of the intersection point `P_1(S_2^{in}, r)` in `SerialOpParams` for any
`r ∈ (0, 1)` and `S_2^{in} > 0` satisfying `\mu_2(S_2^{in}) < m_1`. -/
theorem exists_P1_mem (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {r s2In : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs2 : 0 < s2In) (hm : μ₂ s2In < m₁) :
    ∃ op : SerialOpParams, op.r = r ∧ op.s2In = s2In ∧
      op.D = D1Star op μ₂ ∧ (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ ∧
      op ∈ gamma0 μ₁ m₁ ∩ gamma6 μ₂ := by
  have hμ_pos : 0 < μ₂ s2In := h₂.pos_of_pos hs2
  have hne : lambda1 μ₁ m₁ (r * μ₂ s2In / r) ≠ ⊤ := by
    rw [mul_div_cancel_left₀ _ hr0.ne']; exact (lambda1_ne_top_iff h₁).mpr ⟨hμ_pos, hm⟩
  let op : SerialOpParams := ⟨r * μ₂ s2In, r, (lambda1 μ₁ m₁ (r * μ₂ s2In / r)).untop hne, s2In,
    mul_pos hr0 hμ_pos, hr0, hr1, (lambda1_eq_coe_untop h₁ hne).1.le, hs2.le⟩
  have hs1 : (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ := WithTop.coe_untop _ hne
  exact ⟨op, rfl, rfl, rfl, hs1, (propPositionCurv_P1_mem (sc := tabStoich) h₁ h₂ hm rfl hs1).1⟩

/-- Existence of the intersection point `P_2(S_2^{in}, r)` in `SerialOpParams` for any
`r ∈ (0, 1)` and `S_2^{in} > 0` satisfying `\mu_2(S_2^{in}) < m_1`. -/
theorem exists_P2_mem (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {r s2In : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs2 : 0 < s2In) (hm : μ₂ s2In < m₁) :
    ∃ op : SerialOpParams, op.r = r ∧ op.s2In = s2In ∧
      op.D = D2Star op μ₂ ∧ (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ ∧
      op ∈ gamma1 μ₁ m₁ ∩ gamma7 μ₂ := by
  have hr2 : 0 < 1 - r := sub_pos.mpr hr1
  have hμ_pos : 0 < μ₂ s2In := h₂.pos_of_pos hs2
  have hne : lambda1 μ₁ m₁ ((1 - r) * μ₂ s2In / (1 - r)) ≠ ⊤ := by
    rw [mul_div_cancel_left₀ _ hr2.ne']; exact (lambda1_ne_top_iff h₁).mpr ⟨hμ_pos, hm⟩
  let op : SerialOpParams := ⟨(1 - r) * μ₂ s2In, r,
    (lambda1 μ₁ m₁ ((1 - r) * μ₂ s2In / (1 - r))).untop hne, s2In, mul_pos hr2 hμ_pos, hr0, hr1,
    (lambda1_eq_coe_untop h₁ hne).1.le, hs2.le⟩
  have hs1 : (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ := WithTop.coe_untop _ hne
  exact ⟨op, rfl, rfl, rfl, hs1, (propPositionCurv_P2_mem (sc := tabStoich) h₁ h₂ hm rfl hs1).1⟩

private lemma triple_dfix_aux {ri Di s1In s2In : ℝ} {l2 : WithTop ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hri : 0 < ri) (hDi_eq : Di = op.D / ri) (hl2_ne : op.D < ri * μ₂ s₂m → l2 ≠ ⊤) :
    (((s1In : WithTop ℝ) = lambda1 μ₁ m₁ Di ∧ op.D < ri * m₁) ∧
      ((s1In : WithTop ℝ) = Fcurve sc s2In (lambda1 μ₁ m₁ Di) l2 ∧
        op.D < ri * min m₁ (μ₂ s₂m))) ∧
      ((s2In : WithTop ℝ) = l2 ∧ op.D < ri * μ₂ s₂m) ↔
      op.D < ri * min m₁ (μ₂ s₂m) ∧ (s2In : WithTop ℝ) = l2 ∧
        (s1In : WithTop ℝ) = lambda1 μ₁ m₁ Di := by
  constructor
  · rintro ⟨⟨⟨hs1, _⟩, ⟨_, hmin⟩⟩, ⟨hs2, _⟩⟩
    exact ⟨hmin, hs2, hs1⟩
  · rintro ⟨hmin, hs2, hs1⟩
    obtain ⟨hDm, hDs⟩ := (lt_mul_min_iff hri).mp hmin
    have hDi_pos : 0 < Di := hDi_eq ▸ div_pos op.D_pos hri
    have hDi_lt : Di < m₁ := by rw [hDi_eq, div_lt_iff₀ hri, mul_comm m₁ ri]; exact hDm
    have hl1_ne : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDi_lt⟩
    have hF : Fcurve sc s2In (lambda1 μ₁ m₁ Di) l2 = lambda1 μ₁ m₁ Di :=
      (Fcurve_lt_coe_iff hl1_ne (hl2_ne hDs)).2.2.mpr hs2.symm
    exact ⟨⟨⟨hs1, hDm⟩, ⟨hs1.trans hF.symm, hmin⟩⟩, ⟨hs2, hDs⟩⟩

/-- Exact triple-line intersection `\gamma_0 \cap \gamma_4 \cap \gamma_{10}` at
`(S_{21}^{in*}, \lambda_1^1)`. -/
theorem mem_gamma0_inter_gamma4_inter_gamma10_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    op ∈ gamma0 μ₁ m₁ ∩ gamma4 sc μ₁ μ₂ m₁ s₂m ∩ gamma10 μ₂ s₂m ↔
      op.D < op.r₁ * min m₁ (μ₂ s₂m) ∧ (op.s2In : WithTop ℝ) = s21InStar op μ₂ s₂m ∧
        (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ :=
  triple_dfix_aux h₁ op.r₁_pos rfl fun hDs ↦ (lambda21One_ne_top_iff op h₂).mpr hDs.le

/-- Exact triple-line intersection `\gamma_0 \cap \gamma_5 \cap \gamma_{12}` at
`(S_{23}^{in*}, \lambda_1^1)`. -/
theorem mem_gamma0_inter_gamma5_inter_gamma12_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    op ∈ gamma0 μ₁ m₁ ∩ gamma5 sc μ₁ μ₂ m₁ s₂m ∩ gamma12 μ₂ s₂m ↔
      op.D < op.r₁ * min m₁ (μ₂ s₂m) ∧ (op.s2In : WithTop ℝ) = s23InStar op μ₂ s₂m ∧
        (op.s1In : WithTop ℝ) = lambda1One op μ₁ m₁ :=
  triple_dfix_aux h₁ op.r₁_pos rfl fun hDs ↦ (lambda22One_ne_top_iff op h₂).mpr hDs.le

/-- Exact triple-line intersection `\gamma_1 \cap \gamma_2 \cap \gamma_{11}` at
`(S_{22}^{in*}, \lambda_1^2)`. -/
theorem mem_gamma1_inter_gamma2_inter_gamma11_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    op ∈ gamma1 μ₁ m₁ ∩ gamma2 sc μ₁ μ₂ m₁ s₂m ∩ gamma11 μ₂ s₂m ↔
      op.D < op.r₂ * min m₁ (μ₂ s₂m) ∧ (op.s2In : WithTop ℝ) = s22InStar op μ₂ s₂m ∧
        (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ :=
  triple_dfix_aux h₁ op.r₂_pos rfl fun hDs ↦ (lambda21Two_ne_top_iff op h₂).mpr hDs.le

/-- Exact triple-line intersection `\gamma_1 \cap \gamma_3 \cap \gamma_{13}` at
`(S_{24}^{in*}, \lambda_1^2)`. -/
theorem mem_gamma1_inter_gamma3_inter_gamma13_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    op ∈ gamma1 μ₁ m₁ ∩ gamma3 sc μ₁ μ₂ m₁ s₂m ∩ gamma13 μ₂ s₂m ↔
      op.D < op.r₂ * min m₁ (μ₂ s₂m) ∧ (op.s2In : WithTop ℝ) = s24InStar op μ₂ s₂m ∧
        (op.s1In : WithTop ℝ) = lambda1Two op μ₁ m₁ :=
  triple_dfix_aux h₁ op.r₂_pos rfl fun hDs ↦ (lambda22Two_ne_top_iff op h₂).mpr hDs.le

end Intersections

end Papers.arxiv_2408_04984
