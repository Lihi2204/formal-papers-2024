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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Equilibria
public import Papers.arxiv_2408_04984.EquilibriaClassification
public import Papers.arxiv_2408_04984.EquilibriaExistence
public import Papers.arxiv_2408_04984.RootAnalysis

/-!
# Steady-State Coexistence Existence and Exhaustive Classification

Formalizes the remaining existence equivalences (`\mathcal{E}_{01}^{11}`, `\mathcal{E}_{02}^{11}`,
`\mathcal{E}_{11}^{11}`, `\mathcal{E}_{12}^{11}` and 8D `\mathcal{F}`) from `\label{TableCondExis}`
and the complete 15-family exhaustive classifications (`isReducedEq_classification` and
`isSerialEq_classification`, matching `\label{propES}` and `\label{TabComSS}`) of `HFH-24-08-09.tex`
(`arXiv:2408.04984v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

section Helpers

private lemma untopD_lt_of_eq_pos {μ : ℝ → ℝ} {Di k c : ℝ} {l : WithTop ℝ} (h0 : μ 0 ≠ Di)
    (hk : 0 < k) (hpos : 0 < (c - l.untopD 0) / k)
    (hμ : μ (c - k * ((c - l.untopD 0) / k)) = Di) : l < (c : WithTop ℝ) := by
  cases l with
  | top =>
    rw [WithTop.untopD_top, sub_zero, mul_div_cancel₀ _ hk.ne', sub_self] at hμ
    exact False.elim (h0 hμ)
  | coe s =>
    rw [WithTop.untopD_coe, div_pos_iff_of_pos_right hk, sub_pos] at hpos
    exact WithTop.coe_lt_coe.mpr hpos

private lemma x21_upper_lt_x12SolE10 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) {l₂ : WithTop ℝ} (hl2_pos : (0 : WithTop ℝ) < l₂)
    (hl1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF : Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂ < (op.s1In : WithTop ℝ)) :
    let x21 := (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)
    0 < x21 ∧ x21 < (op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃ := by
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ l₂).mp (ne_top_of_lt hF)
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  have hs₂_pos : 0 < s₂ := WithTop.coe_lt_coe.mp (hs₂ ▸ hl2_pos)
  have hF_lt : s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In) < op.s1In := by
    rw [← WithTop.coe_lt_coe, ← Fcurve_coe_coe, hs₁, hs₂]; exact hF
  have huF : (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0 =
      s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In) := by
    rw [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.untopD_coe]
  have hu1 : (lambda1One op μ₁ m₁).untopD 0 = s₁ := by rw [← hs₁, WithTop.untopD_coe]
  have h11_lt : (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ < x12SolE10 sc op μ₁ m₁ :=
    (x12SolE10_mem_Ioo h₁ hl1).1
  have heq : (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In))) =
      (op.s2In + sc.k₂ * ((op.s1In - s₁) / sc.k₁) - s₂) / sc.k₃ := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
  rw [huF]
  refine ⟨mul_pos (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos)) (sub_pos.mpr hF_lt), ?_⟩
  rw [heq, ← hu1, div_lt_div_iff_of_pos_right sc.k₃_pos]
  nlinarith [sc.k₂_pos]

private lemma upperE1i_x21_eq_sub_lambda {sc : StoichCoeffs} {op : SerialOpParams}
    {l₁ l₂ : WithTop ℝ} (hl1 : l₁ ≠ ⊤) (hl2 : l₂ ≠ ⊤) :
    (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l₁ l₂).untopD 0) =
      (op.s2In + sc.k₂ * ((op.s1In - l₁.untopD 0) / sc.k₁) - l₂.untopD 0) / sc.k₃ := by
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2
  rw [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe]
  field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring

end Helpers

/-! ## 1. Existence Conditions (`\label{TableCondExis}`, Coexistence Families) -/

section CoexistenceEquivalences

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma isReducedEq_E0i_11At_aux (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {l₂ : WithTop ℝ} (h_coe : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁)
    {x22 : ℝ} :
    let x := mkState4 0 ((op.s2In - l₂.untopD 0) / sc.k₃)
      ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22
    (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        l₂ < (op.s2In : WithTop ℝ) ∧
        x22 ∈ Ioo ((op.s2In - l₂.untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - l₂.untopD 0) / sc.k₃) x22 := by
  intro x
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x, x11R_mkState4, x21R_mkState4, x12R_mkState4, x22R_mkState4]
  constructor
  · rintro ⟨⟨hup, hlo⟩, hx21, hx12, _⟩
    have hl2 : l₂ < (op.s2In : WithTop ℝ) := by
      rw [isUpperEq_iff, mem_upperDomain_iff] at hup
      have hμ := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
      simp only [mul_zero, add_zero] at hμ
      exact untopD_lt_of_eq_pos (by rw [h₂.apply_zero]; exact op.D₁_pos.ne) sc.k₃_pos hx21 hμ
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl2)
    obtain ⟨hs_pos, _⟩ := h_coe hs.symm
    have hx21_lt : (op.s2In - l₂.untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In hs_pos) sc.k₃_pos
    rcases (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21 hx21_lt).mp hlo with
      ⟨h0, _⟩ | ⟨hl12, -, hmem, hfg⟩
    · exact False.elim (hx12.ne' h0)
    · exact ⟨hl12, hl2, hmem, hfg⟩
  · rintro ⟨hl12, hl2, hmem, hfg⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl2)
    obtain ⟨hs_pos, hμ₂⟩ := h_coe hs.symm
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl2
    have hx21_pos : 0 < (op.s2In - l₂.untopD 0) / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
    have hx21_lt : (op.s2In - l₂.untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In hs_pos) sc.k₃_pos
    have hup : IsUpperEq sc op μ₁ μ₂ 0 ((op.s2In - l₂.untopD 0) / sc.k₃) := by
      rw [isUpperEq_iff, mem_upperDomain_iff, ← hs, WithTop.untopD_coe]
      exact ⟨⟨le_rfl, (div_pos (sub_pos.mpr hs_lt) sc.k₃_pos).le, by simpa using op.s1In_nonneg,
        by rw [mul_div_cancel₀ _ sc.k₃_ne_zero]; linarith⟩, mul_zero _,
        by simp only [mul_zero, add_zero, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_sub_cancel, hμ₂,
          sub_self, zero_mul]⟩
    have hlo := (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21_pos hx21_lt).mpr
      (Or.inr ⟨hl12, rfl, hmem, hfg⟩)
    exact ⟨⟨hup, hlo⟩, hx21_pos, (x12_bounds_of_lambda1Two hl12).1, hx21_pos.trans hmem.1⟩

/-- Branch characterization for `\mathcal{E}_{01}^{11}`. -/
theorem isReducedEq_eqE01_11At_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ} :
    (IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22 := by
  rw [eqE01_11At_def]
  exact isReducedEq_E0i_11At_aux h₁ h₂ fun h ↦
    let p := (lambda21_coe_eq_iff h₂).mp h; ⟨p.1.1, p.2⟩

/-- Branch characterization for `\mathcal{E}_{02}^{11}`. -/
theorem isReducedEq_eqE02_11At_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ} :
    (IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 := by
  rw [eqE02_11At_def]
  exact isReducedEq_E0i_11At_aux h₁ h₂ fun h ↦
    let p := (lambda22_coe_eq_iff h₂).mp h; ⟨h₂.s₂m_pos.trans_le p.1, p.2⟩

private lemma exists_E0i_11_aux {l₂ : WithTop ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl2_pos : (0 : WithTop ℝ) < l₂)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) (hl2 : l₂ < (op.s2In : WithTop ℝ)) :
    let x21 := (op.s2In - l₂.untopD 0) / sc.k₃
    let x12 := (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁
    ∃ x22 ∈ Ioo x21 ((op.s2In + sc.k₂ * x12) / sc.k₃),
      f3Fun sc op μ₂ x12 x22 = g2Fun op x21 x22 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl2)
  have hs_pos : 0 < s := WithTop.coe_lt_coe.mp (hs ▸ hl2_pos)
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl2
  have hx21_pos : 0 < (op.s2In - l₂.untopD 0) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
  have hx12_pos : 0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ :=
    (x12_bounds_of_lambda1Two hl12).1
  have hx21_lt : (op.s2In - l₂.untopD 0) / sc.k₃ <
      (op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [mul_pos sc.k₂_pos hx12_pos]
  exact lemH3_exists h₂ hx21_pos hx21_lt

/-- Exact existence condition for `\mathcal{E}_{01}^{11}`:
`S_1^{in} > \lambda_1^2` and `S_2^{in} > \lambda_2^{11}`. -/
theorem exists_isReducedEq_E01_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  constructor
  · rintro ⟨x22, h⟩; exact ⟨((isReducedEq_eqE01_11At_iff h₁ h₂).mp h).1,
      ((isReducedEq_eqE01_11At_iff h₁ h₂).mp h).2.1⟩
  · rintro ⟨hl12, hl21⟩
    obtain ⟨x22, hmem, hfg⟩ := exists_E0i_11_aux (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) h₂
      (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁) hl12 hl21
    exact ⟨x22, (isReducedEq_eqE01_11At_iff h₁ h₂).mpr ⟨hl12, hl21, hmem, hfg⟩⟩

/-- Exact existence condition for 8D `\mathcal{F}_{01}^{11}`. -/
theorem exists_isSerialEq_F01_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsSerialEq sc op μ₁ μ₂ (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF01_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x21_liftToOmega,
    x12_liftToOmega, x21R_eqE01_11At, x12R_eqE01_11At] using
    exists_isReducedEq_E01_11_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{02}^{11}`:
`S_1^{in} > \lambda_1^2` and `S_2^{in} > \lambda_2^{12}`. -/
theorem exists_isReducedEq_E02_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  constructor
  · rintro ⟨x22, h⟩; exact ⟨((isReducedEq_eqE02_11At_iff h₁ h₂).mp h).1,
      ((isReducedEq_eqE02_11At_iff h₁ h₂).mp h).2.1⟩
  · rintro ⟨hl12, hl22⟩
    obtain ⟨x22, hmem, hfg⟩ := exists_E0i_11_aux (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) h₂
      (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁) hl12 hl22
    exact ⟨x22, (isReducedEq_eqE02_11At_iff h₁ h₂).mpr ⟨hl12, hl22, hmem, hfg⟩⟩

/-- Exact existence condition for 8D `\mathcal{F}_{02}^{11}`. -/
theorem exists_isSerialEq_F02_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsSerialEq sc op μ₁ μ₂ (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF02_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x21_liftToOmega,
    x12_liftToOmega, x21R_eqE02_11At, x12R_eqE02_11At] using
    exists_isReducedEq_E02_11_iff (sc := sc) (op := op) h₁ h₂

private lemma isReducedEq_E1i_11At_aux (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {l₂ : WithTop ℝ} (hl2_pos : (0 : WithTop ℝ) < l₂)
    (h_coe : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁)
    (h_top : l₂ = ⊤ → ∀ {c : ℝ}, 0 ≤ c → μ₂ c ≠ op.D₁) {x22 : ℝ} :
    let x11Val := (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁
    let x21Val := (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)
    let x := mkState4 x11Val x21Val (x12SolE10 sc op μ₁ m₁) x22
    (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂) <
          (op.s1In : WithTop ℝ) ∧
        x22 ∈ Ioo x21Val ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 = g2Fun op x21Val x22 := by
  intro x11Val x21Val x
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x, x11R_mkState4, x21R_mkState4, x12R_mkState4, x22R_mkState4]
  constructor
  · rintro ⟨⟨hup, hlo⟩, hx11, hx21, _, _⟩
    have hmax : max (lambda1One op μ₁ m₁) (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂) <
        (op.s1In : WithTop ℝ) := by
      rw [max_lt_iff]
      rw [isUpperEq_iff, mem_upperDomain_iff] at hup
      have hμ₁ := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.1).resolve_right hx11.ne')
      have hμ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
      have hl1 := untopD_lt_of_eq_pos (by rw [h₁.apply_zero]; exact op.D₁_pos.ne) sc.k₁_pos hx11 hμ₁
      have h0 : 0 ≤ op.s2In + sc.k₂ * x11Val - sc.k₃ * x21Val := sub_nonneg.mpr hup.1.2.2.2
      have hF : Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂ < (op.s1In : WithTop ℝ) := by
        obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl1)
        cases h_l2 : l₂ with
        | top => exact False.elim (h_top h_l2 h0 hμ₂)
        | coe l₂r =>
          rw [← hl₁, Fcurve_coe_coe, WithTop.coe_lt_coe]
          have hx21' := hx21
          dsimp only [x21Val] at hx21'
          rw [h_l2, ← hl₁, Fcurve_coe_coe, WithTop.untopD_coe] at hx21'
          exact sub_pos.mp ((mul_pos_iff_of_pos_left
            (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos))).mp hx21')
      exact ⟨hl1, hF⟩
    have hl1 := (max_lt_iff.mp hmax).1
    obtain ⟨_, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
    obtain ⟨_, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁ hl2_pos hl1 (max_lt_iff.mp hmax).2
    have hlo' := (isLowerEq_at_pos_pos_iff (sc := sc) (op := op) h₁ h₂ hx11 hx11_lt hx21
      (by simpa only [x12SolE10_def] using hx21_lt)).mp hlo
    exact ⟨hmax, hlo'.2.1, hlo'.2.2⟩
  · rintro ⟨hmax, hmem, hfg⟩
    obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
    obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
    obtain ⟨hx21_pos, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁ hl2_pos hl1 hF
    obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ l₂).mp (ne_top_of_lt hF)
    obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
    obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
    obtain ⟨_, hμ₁⟩ := (lambda1_coe_eq_iff h₁).mp hs₁.symm
    obtain ⟨_, hμ₂⟩ := h_coe hs₂.symm
    have hup : IsUpperEq sc op μ₁ μ₂ x11Val x21Val := by
      rw [isUpperEq_iff, mem_upperDomain_iff]
      have hx21_eq := upperE1i_x21_eq_sub_lambda (sc := sc) (op := op) hl1_ne hl2_ne
      have hs1_eq : op.s1In - sc.k₁ * x11Val = s₁ := by
        dsimp only [x11Val]; rw [← hs₁, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₁_ne_zero]; ring
      have hs2_eq : op.s2In + sc.k₂ * x11Val - sc.k₃ * x21Val = s₂ := by
        dsimp only [x21Val]
        rw [hx21_eq, ← hs₂, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₃_ne_zero]; ring
      refine ⟨⟨hx11_pos.le, hx21_pos.le, by linarith, by linarith⟩, ?_, ?_⟩
      · rw [hs1_eq, hμ₁, sub_self, zero_mul]
      · rw [hs2_eq, hμ₂, sub_self, zero_mul]
    have hlo := (isLowerEq_at_pos_pos_iff (sc := sc) (op := op) h₁ h₂ hx11_pos hx11_lt hx21_pos
      (by simpa only [x12SolE10_def] using hx21_lt)).mpr ⟨rfl, hmem, hfg⟩
    exact ⟨⟨hup, hlo⟩, hx11_pos, hx21_pos, x12SolE10_pos h₁ hl1, hx21_pos.trans hmem.1⟩

/-- Branch characterization for `\mathcal{E}_{11}^{11}`. -/
theorem isReducedEq_eqE11_11At_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ} :
    (IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)) x22 := by
  rw [eqE11_11At_def, F11_def]
  exact isReducedEq_E1i_11At_aux h₁ h₂ (lambda21_pos μ₂ s₂m op.D₁)
    (fun h ↦ let p := (lambda21_coe_eq_iff h₂).mp h; ⟨p.1.1, p.2⟩)
    (fun h {_} hc ↦ ((h₂.le_peak hc).trans_lt
      (not_le.mp fun hle ↦ (lambda21_eq_top_iff h₂).mp h ⟨op.D₁_pos, hle⟩)).ne)

/-- Branch characterization for `\mathcal{E}_{12}^{11}`. -/
theorem isReducedEq_eqE12_11At_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ} :
    (IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22 ∈ Ioo (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)) x22 := by
  rw [eqE12_11At_def, F12_def]
  exact isReducedEq_E1i_11At_aux h₁ h₂ (lambda22_pos h₂ op.D₁)
    (fun h ↦ let p := (lambda22_coe_eq_iff h₂).mp h; ⟨h₂.s₂m_pos.trans_le p.1, p.2⟩)
    (fun h {_} hc ↦ ((h₂.le_peak hc).trans_lt
      (not_le.mp fun hle ↦ (lambda22_eq_top_iff h₂).mp h ⟨op.D₁_pos, hle⟩)).ne)

/-- Exact existence condition for `\mathcal{E}_{11}^{11}`:
`S_1^{in} > \max(\lambda_1^1, F_{11})`. -/
theorem exists_isReducedEq_E11_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  constructor
  · rintro ⟨x22, h⟩; exact ((isReducedEq_eqE11_11At_iff h₁ h₂).mp h).1
  · intro hmax
    obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
    rw [F11_def] at hF
    obtain ⟨hx21_pos, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁
      (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁) hl1 hF
    obtain ⟨x22, hmem, hfg⟩ := lemH3_exists h₂ hx21_pos hx21_lt
    exact ⟨x22, (isReducedEq_eqE11_11At_iff h₁ h₂).mpr ⟨hmax, by simpa [F11_def] using hmem,
      by simpa [F11_def] using hfg⟩⟩

/-- Exact existence condition for 8D `\mathcal{F}_{11}^{11}`. -/
theorem exists_isSerialEq_F11_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsSerialEq sc op μ₁ μ₂ (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  simpa only [eqF11_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x11_liftToOmega,
    x21_liftToOmega, x12_liftToOmega, x11R_eqE11_11At, x21R_eqE11_11At, x12R_eqE11_11At] using
    exists_isReducedEq_E11_11_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{12}^{11}`:
`S_1^{in} > \max(\lambda_1^1, F_{12})`. -/
theorem exists_isReducedEq_E12_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  constructor
  · rintro ⟨x22, h⟩; exact ((isReducedEq_eqE12_11At_iff h₁ h₂).mp h).1
  · intro hmax
    obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
    rw [F12_def] at hF
    obtain ⟨hx21_pos, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁
      (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁) hl1 hF
    obtain ⟨x22, hmem, hfg⟩ := lemH3_exists h₂ hx21_pos hx21_lt
    exact ⟨x22, (isReducedEq_eqE12_11At_iff h₁ h₂).mpr ⟨hmax, by simpa [F12_def] using hmem,
      by simpa [F12_def] using hfg⟩⟩

/-- Exact existence condition for 8D `\mathcal{F}_{12}^{11}`. -/
theorem exists_isSerialEq_F12_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsSerialEq sc op μ₁ μ₂ (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) ↔
      max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  simpa only [eqF12_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x11_liftToOmega,
    x21_liftToOmega, x12_liftToOmega, x11R_eqE12_11At, x21R_eqE12_11At, x12R_eqE12_11At] using
    exists_isReducedEq_E12_11_iff (sc := sc) (op := op) h₁ h₂

end CoexistenceEquivalences

/-! ## 2. Exhaustive 15-Family Classification -/

section ExhaustiveClassification

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- **Proposition `\label{propES}` (4D exhaustive classification)**: `x : State4` is a reduced
steady state if and only if it belongs to one of the 15 steady-state families of `\label{TabComSS}`
under its exact existence condition in `\label{TableCondExis}`. -/
theorem isReducedEq_classification (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (x : State4) :
    IsReducedEq sc op μ₁ μ₂ x ↔
      (x = eqE00_00) ∨
      (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ x = eqE00_01 sc op μ₂ s₂m) ∨
      (lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ x = eqE00_02 sc op μ₂ s₂m) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ x = eqE00_10 sc op μ₁ m₁) ∨
      (max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x = eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∨
      (max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x = eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ x = eqE10_10 sc op μ₁ m₁) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧
        x = eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m ∧
        x = eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ x = eqE01_01 sc op μ₂ s₂m) ∨
      (lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22R x ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃) ∧
        f2Fun sc op μ₂ (x22R x) =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (x22R x) ∧
        x = eqE02_01At sc op μ₂ s₂m (x22R x)) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22R x ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) (x22R x) =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (x22R x) ∧
        x = eqE01_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22R x ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) (x22R x) =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (x22R x) ∧
        x = eqE02_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)) ∨
      (max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22R x ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) (x22R x) =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m (x22R x))) (x22R x) ∧
        x = eqE11_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)) ∨
      (max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22R x ∈ Ioo (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) (x22R x) =
          g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m (x22R x))) (x22R x) ∧
        x = eqE12_11At sc op μ₁ μ₂ m₁ s₂m (x22R x)) := by
  constructor
  · intro hx
    rw [isReducedEq_iff_isUpperEq_and_isLowerEq] at hx
    rcases hx with ⟨hup, hlo⟩
    rw [isUpperEq_classification (sc := sc) (op := op) h₁ h₂] at hup
    rcases hup with h_e00 | ⟨hl11, h_e10⟩ | ⟨hl21, h_e01⟩ | ⟨hl22, h_e02⟩ |
        ⟨hl11, hF11, h_e11⟩ | ⟨hl11, hF12, h_e12⟩
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e00
      simp only [upperE00_def] at hx11 hx21
      rw [hx11, hx21, isLowerEq_at_zero_zero_iff h₁ h₂] at hlo
      rcases hlo with ⟨hc, hd⟩ | ⟨hlt, hc, hd⟩ | ⟨hlt, hc, hd⟩ | ⟨hlt, hc, hd⟩ |
          ⟨hmax, hc, hd⟩ | ⟨hmax, hc, hd⟩
      · exact Or.inl (state4_ext hx11 hx21 hc hd)
      · exact Or.inr (Or.inl ⟨hlt, state4_ext hx11 hx21 hc hd⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hlt, state4_ext hx11 hx21 hc hd⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, state4_ext hx11 hx21 hc hd⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmax, state4_ext hx11 hx21 hc hd⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmax, state4_ext hx11 hx21 hc hd⟩)))))
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e10
      simp only [upperE10_def] at hx11 hx21
      obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl11
      rw [hx11, hx21, isLowerEq_at_pos_zero_iff h₁ h₂ hx11_pos hx11_lt] at hlo
      rcases hlo with ⟨hc, hd0 | ⟨hlt, hd⟩ | ⟨hlt, hd⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl11, state4_ext hx11 hx21 hc hd0⟩))))))
      · have hphi1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m :=
          (zero_lt_phi1_iff sc op μ₁ μ₂ m₁ s₂m).mpr (by simpa [x12SolE10_def] using hlt)
        have hform := (phiAux_pos_formula (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁)
          (l2 := lambda21Two op μ₂ s₂m) (by simpa [phi1_def] using hphi1)).2.1
        rw [← phi1_def] at hform
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl11, hphi1, state4_ext hx11 hx21 hc ?_⟩)))))))
        simpa only [x22R_eqE10_11, hform, x12SolE10_def] using hd
      · have hphi2 : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m :=
          (zero_lt_phi2_iff sc op μ₁ μ₂ m₁ s₂m).mpr (by simpa [x12SolE10_def] using hlt)
        have hform := (phiAux_pos_formula (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁)
          (l2 := lambda22Two op μ₂ s₂m) (by simpa [phi2_def] using hphi2)).2.1
        rw [← phi2_def] at hform
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl11, hphi2, state4_ext hx11 hx21 hc ?_⟩))))))))
        simpa only [x22R_eqE10_12, hform, x12SolE10_def] using hd
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e01
      simp only [upperE01_def] at hx11 hx21
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
      obtain ⟨⟨hs_pos, _⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
      have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl21
      have hx21_pos : 0 < (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
        rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
      have hx21_lt :
          (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
        rw [← hs, WithTop.untopD_coe]
        exact div_lt_div_of_pos_right (sub_lt_self op.s2In hs_pos) sc.k₃_pos
      rw [hx11, hx21, isLowerEq_at_zero_pos_iff h₁ h₂ hx21_pos hx21_lt] at hlo
      rcases hlo with ⟨hc, hd_mem, hfg⟩ | ⟨hl12, hc, hd_mem, hfg⟩
      · have hx22_eq := (x22E01_01_eq_of_mem_Ioo h₂ hl21 hd_mem hfg).symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hl21, state4_ext hx11 hx21 hc hx22_eq⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨hl12, hl21, hc ▸ hd_mem, hc ▸ hfg,
            state4_ext hx11 hx21 hc rfl⟩)))))))))))
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e02
      simp only [upperE02_def] at hx11 hx21
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
      obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
      have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl22
      have hx21_pos : 0 < (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
        rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
      have hx21_lt :
          (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
        rw [← hs, WithTop.untopD_coe]
        exact div_lt_div_of_pos_right (sub_lt_self op.s2In (h₂.s₂m_pos.trans_le hsm)) sc.k₃_pos
      rw [hx11, hx21, isLowerEq_at_zero_pos_iff h₁ h₂ hx21_pos hx21_lt] at hlo
      rcases hlo with ⟨hc, hd_mem, hfg⟩ | ⟨hl12, hc, hd_mem, hfg⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hl22, hd_mem, hfg, state4_ext hx11 hx21 hc rfl⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨hl12, hl22, hc ▸ hd_mem, hc ▸ hfg,
            state4_ext hx11 hx21 hc rfl⟩))))))))))))
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e11
      simp only [upperE11_def] at hx11 hx21
      obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl11
      obtain ⟨hx21_pos, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁ (l₂ := lambda21One op μ₂ s₂m)
        (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁) hl11
        (by simpa [F11_def] using hF11)
      rw [← F11_def] at hx21_pos hx21_lt
      rw [hx11, hx21, isLowerEq_at_pos_pos_iff h₁ h₂ hx11_pos hx11_lt hx21_pos
        (by simpa [x12SolE10_def] using hx21_lt)] at hlo
      rcases hlo with ⟨hc, hd_mem, hfg⟩
      rw [← x12SolE10_def] at hc
      rw [hc] at hd_mem hfg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨max_lt hl11 hF11, by simpa using hd_mem,
          by simpa using hfg, state4_ext hx11 hx21 (by simpa [x12SolE10_def] using hc)
            rfl⟩)))))))))))))
    · obtain ⟨hx11, hx21⟩ := Prod.ext_iff.mp h_e12
      simp only [upperE12_def] at hx11 hx21
      obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl11
      obtain ⟨hx21_pos, hx21_lt⟩ := x21_upper_lt_x12SolE10 h₁ (l₂ := lambda22One op μ₂ s₂m)
        (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁) hl11
        (by simpa [F12_def] using hF12)
      rw [← F12_def] at hx21_pos hx21_lt
      rw [hx11, hx21, isLowerEq_at_pos_pos_iff h₁ h₂ hx11_pos hx11_lt hx21_pos
        (by simpa [x12SolE10_def] using hx21_lt)] at hlo
      rcases hlo with ⟨hc, hd_mem, hfg⟩
      rw [← x12SolE10_def] at hc
      rw [hc] at hd_mem hfg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨max_lt hl11 hF12, by simpa using hd_mem,
          by simpa using hfg, state4_ext hx11 hx21 (by simpa [x12SolE10_def] using hc)
            rfl⟩)))))))))))))
  · rintro (rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hmax, rfl⟩ | ⟨hmax, rfl⟩ |
      ⟨hlt, rfl⟩ | ⟨hlt, hp1, rfl⟩ | ⟨hlt, hp2, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hlt, hm, hfg, heq⟩ |
      ⟨hl12, hl21, hm, hfg, heq⟩ | ⟨hl12, hl22, hm, hfg, heq⟩ | ⟨hmax, hm, hfg, heq⟩ |
      ⟨hmax, hm, hfg, heq⟩)
    · exact isReducedEq_eqE00_00 sc op μ₁ μ₂
    · exact ((isReducedEq_eqE00_01_iff h₁ h₂).mpr hlt).1
    · exact ((isReducedEq_eqE00_02_iff h₁ h₂).mpr hlt).1
    · exact ((isReducedEq_eqE00_10_iff h₁ h₂).mpr hlt).1
    · exact ((isReducedEq_eqE00_11_iff h₁ h₂).mpr hmax).1
    · exact ((isReducedEq_eqE00_12_iff h₁ h₂).mpr hmax).1
    · exact ((isReducedEq_eqE10_10_iff h₁ h₂).mpr hlt).1
    · exact ((isReducedEq_eqE10_11_iff h₁ h₂).mpr ⟨hlt, hp1⟩).1
    · exact ((isReducedEq_eqE10_12_iff h₁ h₂).mpr ⟨hlt, hp2⟩).1
    · exact ((isReducedEq_eqE01_01_iff h₁ h₂).mpr hlt).1
    · rw [heq]; exact ((isReducedEq_eqE02_01At_iff h₁ h₂).mpr ⟨hlt, by simpa using hm,
        by simpa using hfg⟩).1
    · rw [heq]; exact ((isReducedEq_eqE01_11At_iff h₁ h₂).mpr ⟨hl12, hl21, by simpa using hm,
        by simpa using hfg⟩).1
    · rw [heq]; exact ((isReducedEq_eqE02_11At_iff h₁ h₂).mpr ⟨hl12, hl22, by simpa using hm,
        by simpa using hfg⟩).1
    · rw [heq]; exact ((isReducedEq_eqE11_11At_iff h₁ h₂).mpr ⟨hmax, by simpa using hm,
        by simpa using hfg⟩).1
    · rw [heq]; exact ((isReducedEq_eqE12_11At_iff h₁ h₂).mpr ⟨hmax, by simpa using hm,
        by simpa using hfg⟩).1

/-- **Proposition `\label{propES}` (8D exhaustive classification)**: `ξ : State8` is a nonnegative
steady state of the 8D serial AM2 system if and only if `ξ` is one of the 15 lifted families
`\mathcal{F}_{ij}^{kl}` under the exact existence condition in `\label{TableCondExis}`. -/
theorem isSerialEq_classification (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (ξ : State8) :
    IsSerialEq sc op μ₁ μ₂ ξ ↔
      (ξ = eqF00_00 sc op) ∨
      (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ ξ = eqF00_01 sc op μ₂ s₂m) ∨
      (lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ ξ = eqF00_02 sc op μ₂ s₂m) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ ξ = eqF00_10 sc op μ₁ m₁) ∨
      (max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        ξ = eqF00_11 sc op μ₁ μ₂ m₁ s₂m) ∨
      (max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        ξ = eqF00_12 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ ξ = eqF10_10 sc op μ₁ m₁) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧
        ξ = eqF10_11 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m ∧
        ξ = eqF10_12 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ ξ = eqF01_01 sc op μ₂ s₂m) ∨
      (lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ξ ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃) ∧
        f2Fun sc op μ₂ (x22 ξ) =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (x22 ξ) ∧
        ξ = eqF02_01At sc op μ₂ s₂m (x22 ξ)) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ξ ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) (x22 ξ) =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (x22 ξ) ∧
        ξ = eqF01_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ξ ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) ∧
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) (x22 ξ) =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (x22 ξ) ∧
        ξ = eqF02_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)) ∨
      (max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22 ξ ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) (x22 ξ) =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ))) (x22 ξ) ∧
        ξ = eqF11_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)) ∨
      (max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        x22 ξ ∈ Ioo (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) ∧
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) (x22 ξ) =
          g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ))) (x22 ξ) ∧
        ξ = eqF12_11At sc op μ₁ μ₂ m₁ s₂m (x22 ξ)) := by
  have hcl := isReducedEq_classification (sc := sc) (op := op) h₁ h₂ (projReduced ξ)
  simp only [x22R_projReduced] at hcl
  constructor
  · intro hser
    obtain ⟨_, hred, hlift⟩ := (isSerialEq_iff_mem_omegaSet_and_isReducedEq sc op μ₁ μ₂ ξ).mp hser
    have hdisj := hcl.mp hred
    rcases hdisj with heq | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ |
        ⟨a, heq⟩ | ⟨a, b, heq⟩ | ⟨a, b, heq⟩ | ⟨a, heq⟩ | ⟨a, b, c, heq⟩ |
        ⟨a, b, c, d, heq⟩ | ⟨a, b, c, d, heq⟩ | ⟨a, b, c, heq⟩ | ⟨a, b, c, heq⟩ <;>
      have h8 := hlift.trans (congrArg (liftToOmega sc op) heq)
    · exact Or.inl h8
    · exact Or.inr (Or.inl ⟨a, h8⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, h8⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h8⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h8⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h8⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h8⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, h8⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨a, b, h8⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨a, h8⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨a, b, c, h8⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨a, b, c, d, h8⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, h8⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, h8⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, h8⟩)))))))))))))
  · intro hdisj
    rcases hdisj with heq | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ |
        ⟨a, heq⟩ | ⟨a, b, heq⟩ | ⟨a, b, heq⟩ | ⟨a, heq⟩ | ⟨a, b, c, heq⟩ |
        ⟨a, b, c, d, heq⟩ | ⟨a, b, c, d, heq⟩ | ⟨a, b, c, heq⟩ | ⟨a, b, c, heq⟩ <;>
      rw [heq]
    · exact isSerialEq_eqF00_00 sc op μ₁ μ₂
    · exact ((isSerialEq_eqF00_01_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF00_02_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF00_10_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF00_11_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF00_12_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF10_10_iff h₁ h₂).mpr a).1
    · exact ((isSerialEq_eqF10_11_iff h₁ h₂).mpr ⟨a, b⟩).1
    · exact ((isSerialEq_eqF10_12_iff h₁ h₂).mpr ⟨a, b⟩).1
    · exact ((isSerialEq_eqF01_01_iff h₁ h₂).mpr a).1
    · exact ((isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ _).mp
        ((isReducedEq_eqE02_01At_iff h₁ h₂).mpr ⟨a, by simpa using b, by simpa using c⟩).1)
    · exact ((isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ _).mp
        ((isReducedEq_eqE01_11At_iff h₁ h₂).mpr ⟨a, b, by simpa using c, by simpa using d⟩).1)
    · exact ((isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ _).mp
        ((isReducedEq_eqE02_11At_iff h₁ h₂).mpr ⟨a, b, by simpa using c, by simpa using d⟩).1)
    · exact ((isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ _).mp
        ((isReducedEq_eqE11_11At_iff h₁ h₂).mpr ⟨a, b, by simpa using c⟩).1)
    · exact ((isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ _).mp
        ((isReducedEq_eqE12_11At_iff h₁ h₂).mpr ⟨a, b, by simpa using c⟩).1)

end ExhaustiveClassification

end Papers.arxiv_2408_04984
