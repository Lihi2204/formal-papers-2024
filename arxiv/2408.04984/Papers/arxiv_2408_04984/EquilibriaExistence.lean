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
public import Papers.arxiv_2408_04984.RootAnalysis

/-!
# Steady-State Existence Conditions for Boundary and Upper-Washout Families

Formalizes exact necessary and sufficient existence conditions (`\label{TableCondExis}` in
`HFH-24-08-09.tex`, `arXiv:2408.04984v1`) for the steady-state families `\mathcal{E}_{00}^{00}`,
`\mathcal{E}_{00}^{01}`, `\mathcal{E}_{00}^{02}`, `\mathcal{E}_{00}^{10}`,
`\mathcal{E}_{00}^{11}`, `\mathcal{E}_{00}^{12}`, `\mathcal{E}_{10}^{10}`,
`\mathcal{E}_{10}^{11}`, `\mathcal{E}_{10}^{12}`, `\mathcal{E}_{01}^{01}`, and
`\mathcal{E}_{02}^{01}`, together with their lifted 8D counterparts `\mathcal{F}_{ij}^{kl}`,
under standard Lean axioms.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984` (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`): Section `\label{SecExisMulti}`, and
`\label{TableCondExis}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

section Helpers

theorem phiAux_pos_formula {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} {l2 : WithTop ℝ} (hpos : (0 : WithBot ℝ) < phiAux sc op μ₁ m₁ l2) :
    l2 < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) ∧
      (phiAux sc op μ₁ m₁ l2).unbotD 0 =
        op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - l2.untopD 0 ∧
      0 < (phiAux sc op μ₁ m₁ l2).unbotD 0 / sc.k₃ := by
  have hlt := (zero_lt_phiAux_iff sc op μ₁ m₁ l2).mp hpos
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hphi : phiAux sc op μ₁ m₁ l2 =
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - s : ℝ) : WithBot ℝ) := by
    rw [← hs, phiAux_coe, phiVal_def]
  have hu_l : l2.untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
  have hu_p : (phiAux sc op μ₁ m₁ l2).unbotD 0 =
      op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - s := by
    rw [hphi, WithBot.unbotD_coe]
  have hs_lt : s < op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ := by
    rw [← WithTop.coe_lt_coe, hs]; exact hlt
  exact ⟨hlt, by rw [hu_l, hu_p], div_pos (by linarith) sc.k₃_pos⟩

private lemma pos_of_unbotD_div_pos {k : ℝ} (hk : 0 < k) {w : WithBot ℝ}
    (hw : 0 < w.unbotD 0 / k) : (0 : WithBot ℝ) < w := by
  cases w with
  | bot => simp at hw
  | coe r =>
    rw [WithBot.unbotD_coe, div_pos_iff_of_pos_right hk] at hw
    exact WithBot.coe_lt_coe.mpr hw

theorem x11_bounds_of_lambda1One {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (hl1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    0 < (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ ∧
      (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ < op.s1In / sc.k₁ := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl1)
  have hs_pos : 0 < s := pos_of_lambda1_eq_coe hs.symm
  have hs_lt : s < op.s1In := by rw [← WithTop.coe_lt_coe, hs]; exact hl1
  rw [← hs, WithTop.untopD_coe]
  exact ⟨div_pos (sub_pos.mpr hs_lt) sc.k₁_pos,
    div_lt_div_of_pos_right (sub_lt_self op.s1In hs_pos) sc.k₁_pos⟩

theorem x12_bounds_of_lambda1Two {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ}
    {m₁ : ℝ} (hl2 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ ∧
      (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ < op.s1In / sc.k₁ := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl2)
  have hs_pos : 0 < s := pos_of_lambda1_eq_coe hs.symm
  have hs_lt : s < op.s1In := by rw [← WithTop.coe_lt_coe, hs]; exact hl2
  rw [← hs, WithTop.untopD_coe]
  exact ⟨div_pos (sub_pos.mpr hs_lt) sc.k₁_pos,
    div_lt_div_of_pos_right (sub_lt_self op.s1In hs_pos) sc.k₁_pos⟩

private lemma E00_1i_pos_from_reduced {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ : ℝ → ℝ} {m₁ x22 : ℝ} {l2 : WithTop ℝ}
    (hmax : max (lambda1Two op μ₁ m₁) (Fcurve sc op.s2In (lambda1Two op μ₁ m₁) l2) <
      (op.s1In : WithTop ℝ))
    (hx22 : x22 = (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (Fcurve sc op.s2In (lambda1Two op μ₁ m₁) l2).untopD 0)) :
    0 < x22 := by
  have hF := (max_lt_iff.mp hmax).2
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hF)
  have hs_lt : s < op.s1In := by rw [← WithTop.coe_lt_coe, hs]; exact hF
  rw [hx22, ← hs, WithTop.untopD_coe]
  exact mul_pos (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos)) (sub_pos.mpr hs_lt)

end Helpers

/-! ## 1. Existence Conditions (`\label{TableCondExis}`, Boundary and Upper-Washout Families) -/

section ExistenceEquivalences

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- Washout steady state `\mathcal{E}_{00}^{00}` always exists in `M`. -/
theorem isReducedEq_eqE00_00 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) :
    IsReducedEq sc op μ₁ μ₂ eqE00_00 := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq, eqE00_00_def]
  refine ⟨isUpperEq_upperE00 sc op μ₁ μ₂, ?_⟩
  rw [isLowerEq_iff]
  exact ⟨le_rfl, le_rfl, by simpa using op.s1In_nonneg, by simpa using op.s2In_nonneg,
    by simp, by simp⟩

/-- Lifted 8D washout steady state `\mathcal{F}_{00}^{00}` always exists in `Ω`. -/
theorem isSerialEq_eqF00_00 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) :
    IsSerialEq sc op μ₁ μ₂ (eqF00_00 sc op) :=
  (isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ eqE00_00).mp
    (isReducedEq_eqE00_00 sc op μ₁ μ₂)

/-- Exact existence condition for `\mathcal{E}_{00}^{01}`: `S_2^{in} > \lambda_2^{21}`. -/
theorem isReducedEq_eqE00_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) ∧
        0 < x22R (eqE00_01 sc op μ₂ s₂m)) ↔
      lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE00_01, x21R_eqE00_01, x12R_eqE00_01, x22R_eqE00_01]
  rw [isLowerEq_at_zero_zero_iff h₁ h₂]
  constructor
  · rintro ⟨⟨_, hlo⟩, hpos⟩
    rcases hlo with ⟨_, h0⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩ | ⟨_, _, h0⟩ | ⟨hmax, h0, _⟩ |
        ⟨hmax, h0, _⟩
    · exact False.elim (hpos.ne' h0)
    · exact hlt
    · exact (lambda21_le_lambda22 h₂ op.D₂).trans_lt (by simpa [lambda22Two_def] using hlt)
    · exact False.elim (hpos.ne' h0)
    · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) (max_lt_iff.mp hmax).1).1.ne h0)
    · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) (max_lt_iff.mp hmax).1).1.ne h0)
  · intro hlt
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hlt
    refine ⟨⟨isUpperEq_upperE00 sc op μ₁ μ₂, Or.inr (Or.inl ⟨hlt, rfl, rfl⟩)⟩, ?_⟩
    rw [← hs, WithTop.untopD_coe]
    exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos

/-- Exact existence condition for 8D `\mathcal{F}_{00}^{01}`. -/
theorem isSerialEq_eqF00_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF00_01 sc op μ₂ s₂m) ∧
        0 < x22 (eqF00_01 sc op μ₂ s₂m)) ↔
      lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF00_01_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x22_liftToOmega] using
    isReducedEq_eqE00_01_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{00}^{02}`: `S_2^{in} > \lambda_2^{22}`. -/
theorem isReducedEq_eqE00_02_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m) ∧
        0 < x22R (eqE00_02 sc op μ₂ s₂m)) ↔
      lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE00_02, x21R_eqE00_02, x12R_eqE00_02, x22R_eqE00_02]
  rw [isLowerEq_at_zero_zero_iff h₁ h₂]
  constructor
  · rintro ⟨⟨_, hlo⟩, hpos⟩
    rcases hlo with ⟨_, h0⟩ | ⟨hlt, -, heq⟩ | ⟨hlt, _⟩ | ⟨_, _, h0⟩ | ⟨hmax, h0, _⟩ |
        ⟨hmax, h0, _⟩
    · exact False.elim (hpos.ne' h0)
    · have hne2 : lambda22Two op μ₂ s₂m ≠ ⊤ :=
        (lambda22Two_ne_top_iff op h₂).mpr ((lambda21Two_ne_top_iff op h₂).mp (ne_top_of_lt hlt))
      obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hne2
      have hs₁_lt : s₁ < op.s2In := by rw [← WithTop.coe_lt_coe, hs₁]; exact hlt
      rw [← hs₁, WithTop.untopD_coe, ← hs₂, WithTop.untopD_coe] at heq
      have h_eq : s₂ = s₁ := by linarith [(div_left_inj₀ sc.k₃_ne_zero).mp heq]
      rw [← hs₂, WithTop.coe_lt_coe, h_eq]; exact hs₁_lt
    · exact hlt
    · exact False.elim (hpos.ne' h0)
    · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) (max_lt_iff.mp hmax).1).1.ne h0)
    · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) (max_lt_iff.mp hmax).1).1.ne h0)
  · intro hlt
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hlt
    refine ⟨⟨isUpperEq_upperE00 sc op μ₁ μ₂, Or.inr (Or.inr (Or.inl ⟨hlt, rfl, rfl⟩))⟩, ?_⟩
    rw [← hs, WithTop.untopD_coe]
    exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos

/-- Exact existence condition for 8D `\mathcal{F}_{00}^{02}`. -/
theorem isSerialEq_eqF00_02_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF00_02 sc op μ₂ s₂m) ∧
        0 < x22 (eqF00_02 sc op μ₂ s₂m)) ↔
      lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF00_02_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x22_liftToOmega] using
    isReducedEq_eqE00_02_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{00}^{10}`: `S_1^{in} > \lambda_1^2`. -/
theorem isReducedEq_eqE00_10_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) ∧
        0 < x12R (eqE00_10 sc op μ₁ m₁)) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE00_10, x21R_eqE00_10, x12R_eqE00_10, x22R_eqE00_10]
  rw [isLowerEq_at_zero_zero_iff h₁ h₂]
  constructor
  · rintro ⟨⟨_, hlo⟩, hpos⟩
    rcases hlo with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨hlt, _⟩ | ⟨hmax, _⟩ | ⟨hmax, _⟩
    · exact False.elim (hpos.ne' h0)
    · exact False.elim (hpos.ne' h0)
    · exact False.elim (hpos.ne' h0)
    · exact hlt
    · exact (max_lt_iff.mp hmax).1
    · exact (max_lt_iff.mp hmax).1
  · intro hlt
    exact ⟨⟨isUpperEq_upperE00 sc op μ₁ μ₂,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, rfl, rfl⟩)))⟩,
      (x12_bounds_of_lambda1Two hlt).1⟩

/-- Exact existence condition for 8D `\mathcal{F}_{00}^{10}`. -/
theorem isSerialEq_eqF00_10_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF00_10 sc op μ₁ m₁) ∧
        0 < x12 (eqF00_10 sc op μ₁ m₁)) ↔
      lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  simpa only [eqF00_10_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x12_liftToOmega] using
    isReducedEq_eqE00_10_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{00}^{11}`:
`S_1^{in} > \max(\lambda_1^2, F_{21})`. -/
theorem isReducedEq_eqE00_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)) ↔
      max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE00_11, x21R_eqE00_11, x12R_eqE00_11, x22R_eqE00_11]
  rw [isLowerEq_at_zero_zero_iff h₁ h₂]
  constructor
  · rintro ⟨⟨_, hlo⟩, hx12, hx22⟩
    rcases hlo with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h0⟩ | ⟨hmax, _⟩ | ⟨hmax, _⟩
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx22.ne' h0)
    · exact hmax
    · exact max_lt (max_lt_iff.mp hmax).1 ((F21_le_F22 h₂).trans_lt (max_lt_iff.mp hmax).2)
  · intro hmax
    refine ⟨⟨isUpperEq_upperE00 sc op μ₁ μ₂,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmax, rfl, rfl⟩))))⟩,
      (x12_bounds_of_lambda1Two (max_lt_iff.mp hmax).1).1, ?_⟩
    rw [F21_def] at hmax
    exact E00_1i_pos_from_reduced hmax rfl

/-- Exact existence condition for 8D `\mathcal{F}_{00}^{11}`. -/
theorem isSerialEq_eqF00_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12 (eqF00_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22 (eqF00_11 sc op μ₁ μ₂ m₁ s₂m)) ↔
      max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  simpa only [eqF00_11_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x12_liftToOmega,
    x22_liftToOmega] using isReducedEq_eqE00_11_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{00}^{12}`:
`S_1^{in} > \max(\lambda_1^2, F_{22})`. -/
theorem isReducedEq_eqE00_12_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)) ↔
      max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE00_12, x21R_eqE00_12, x12R_eqE00_12, x22R_eqE00_12]
  rw [isLowerEq_at_zero_zero_iff h₁ h₂]
  constructor
  · rintro ⟨⟨_, hlo⟩, hx12, hx22⟩
    rcases hlo with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h0⟩ | ⟨hmax, -, heq⟩ | ⟨hmax, _⟩
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx12.ne' h0)
    · exact False.elim (hx22.ne' h0)
    · have hl2 := (max_lt_iff.mp hmax).1
      have hF1 := (max_lt_iff.mp hmax).2
      have h21_ne := (Fcurve_ne_top_iff sc op.s2In _ _).mp
        (ne_top_of_lt (by simpa [F21_def] using hF1))
      have h22_ne : lambda22Two op μ₂ s₂m ≠ ⊤ :=
        (lambda22Two_ne_top_iff op h₂).mpr ((lambda21Two_ne_top_iff op h₂).mp h21_ne.2)
      obtain ⟨F₁, hF₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hF1)
      obtain ⟨F₂, hF₂⟩ := WithTop.ne_top_iff_exists.mp
        ((Fcurve_ne_top_iff sc op.s2In _ _).mpr ⟨h21_ne.1, h22_ne⟩)
      rw [← F22_def] at hF₂
      have heq' : F₁ = F₂ := by
        rw [← hF₂, ← hF₁, WithTop.untopD_coe, WithTop.untopD_coe] at heq
        have hkpos : sc.k₂ / (sc.k₁ * sc.k₃) ≠ 0 :=
          (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos)).ne'
        linarith [mul_left_cancel₀ hkpos heq]
      exact max_lt hl2 (by rw [← hF₂, ← heq', hF₁]; exact hF1)
    · exact hmax
  · intro hmax
    refine ⟨⟨isUpperEq_upperE00 sc op μ₁ μ₂,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hmax, rfl, rfl⟩))))⟩,
      (x12_bounds_of_lambda1Two (max_lt_iff.mp hmax).1).1, ?_⟩
    rw [F22_def] at hmax
    exact E00_1i_pos_from_reduced hmax rfl

/-- Exact existence condition for 8D `\mathcal{F}_{00}^{12}`. -/
theorem isSerialEq_eqF00_12_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12 (eqF00_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22 (eqF00_12 sc op μ₁ μ₂ m₁ s₂m)) ↔
      max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) := by
  simpa only [eqF00_12_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x12_liftToOmega,
    x22_liftToOmega] using isReducedEq_eqE00_12_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{10}^{10}`: `S_1^{in} > \lambda_1^1`. -/
theorem isReducedEq_eqE10_10_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) ∧
        0 < x11R (eqE10_10 sc op μ₁ m₁) ∧ 0 < x12R (eqE10_10 sc op μ₁ m₁)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE10_10, x21R_eqE10_10, x12R_eqE10_10, x22R_eqE10_10]
  constructor
  · rintro ⟨⟨hup, _⟩, hx11, _⟩
    exact (upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mp
      ⟨by simpa [upperE10_def] using hup, hx11⟩
  · intro hl1
    obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
    have hup := ((upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mpr hl1).1
    have hlo := (isLowerEq_at_pos_zero_iff (sc := sc) (op := op) h₁ h₂ hx11_pos hx11_lt).mpr
      ⟨rfl, Or.inl rfl⟩
    exact ⟨⟨by simpa [upperE10_def] using hup, by simpa [x12SolE10_def] using hlo⟩,
      hx11_pos, x12SolE10_pos h₁ hl1⟩

/-- Exact existence condition for 8D `\mathcal{F}_{10}^{10}`. -/
theorem isSerialEq_eqF10_10_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF10_10 sc op μ₁ m₁) ∧
        0 < x11 (eqF10_10 sc op μ₁ m₁) ∧ 0 < x12 (eqF10_10 sc op μ₁ m₁)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  simpa only [eqF10_10_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x11_liftToOmega,
    x12_liftToOmega] using isReducedEq_eqE10_10_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{10}^{11}`: `S_1^{in} > \lambda_1^1` and
`\phi_1 > 0`. -/
theorem isReducedEq_eqE10_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE10_11, x21R_eqE10_11, x12R_eqE10_11, x22R_eqE10_11]
  constructor
  · rintro ⟨⟨hup, _⟩, hx11, _, hx22⟩
    exact ⟨(upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mp
        ⟨by simpa [upperE10_def] using hup, hx11⟩,
      pos_of_unbotD_div_pos sc.k₃_pos hx22⟩
  · rintro ⟨hl1, hphi1⟩
    obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
    rw [phi1_def] at hphi1 ⊢
    obtain ⟨hlt, hform, hx22_pos⟩ := phiAux_pos_formula hphi1
    have hup := ((upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mpr hl1).1
    have hlo := (isLowerEq_at_pos_zero_iff (sc := sc) (op := op) h₁ h₂ hx11_pos hx11_lt).mpr
      ⟨rfl, Or.inr (Or.inl ⟨by simpa [x12SolE10_def] using hlt,
        congrArg (· / sc.k₃) (by simpa [x12SolE10_def] using hform)⟩)⟩
    exact ⟨⟨by simpa [upperE10_def] using hup, by simpa [x12SolE10_def] using hlo⟩,
      hx11_pos, x12SolE10_pos h₁ hl1, hx22_pos⟩

/-- Exact existence condition for 8D `\mathcal{F}_{10}^{11}`. -/
theorem isSerialEq_eqF10_11_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x11 (eqF10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12 (eqF10_11 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22 (eqF10_11 sc op μ₁ μ₂ m₁ s₂m)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m := by
  simpa only [eqF10_11_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x11_liftToOmega,
    x12_liftToOmega, x22_liftToOmega] using isReducedEq_eqE10_11_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{10}^{12}`: `S_1^{in} > \lambda_1^1` and
`\phi_2 > 0`. -/
theorem isReducedEq_eqE10_12_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x11R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE10_12, x21R_eqE10_12, x12R_eqE10_12, x22R_eqE10_12]
  constructor
  · rintro ⟨⟨hup, _⟩, hx11, _, hx22⟩
    exact ⟨(upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mp
        ⟨by simpa [upperE10_def] using hup, hx11⟩,
      pos_of_unbotD_div_pos sc.k₃_pos hx22⟩
  · rintro ⟨hl1, hphi2⟩
    obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
    rw [phi2_def] at hphi2 ⊢
    obtain ⟨hlt, hform, hx22_pos⟩ := phiAux_pos_formula hphi2
    have hup := ((upperE10_isUpperEq_iff (sc := sc) (op := op) (μ₂ := μ₂) h₁).mpr hl1).1
    have hlo := (isLowerEq_at_pos_zero_iff (sc := sc) (op := op) h₁ h₂ hx11_pos hx11_lt).mpr
      ⟨rfl, Or.inr (Or.inr ⟨by simpa [x12SolE10_def] using hlt,
        congrArg (· / sc.k₃) (by simpa [x12SolE10_def] using hform)⟩)⟩
    exact ⟨⟨by simpa [upperE10_def] using hup, by simpa [x12SolE10_def] using hlo⟩,
      hx11_pos, x12SolE10_pos h₁ hl1, hx22_pos⟩

/-- Exact existence condition for 8D `\mathcal{F}_{10}^{12}`. -/
theorem isSerialEq_eqF10_12_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x11 (eqF10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x12 (eqF10_12 sc op μ₁ μ₂ m₁ s₂m) ∧
        0 < x22 (eqF10_12 sc op μ₁ μ₂ m₁ s₂m)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m := by
  simpa only [eqF10_12_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x11_liftToOmega,
    x12_liftToOmega, x22_liftToOmega] using isReducedEq_eqE10_12_iff (sc := sc) (op := op) h₁ h₂

/-- Exact existence condition for `\mathcal{E}_{01}^{01}`: `S_2^{in} > \lambda_2^{11}`. -/
theorem isReducedEq_eqE01_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsReducedEq sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) ∧
        0 < x21R (eqE01_01 sc op μ₂ s₂m) ∧ 0 < x22R (eqE01_01 sc op μ₂ s₂m)) ↔
      lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE01_01, x21R_eqE01_01, x12R_eqE01_01, x22R_eqE01_01]
  constructor
  · rintro ⟨⟨hup, _⟩, hx21, _⟩
    exact (upperE01_isUpperEq_iff (sc := sc) (op := op) (μ₁ := μ₁) h₂).mp
      ⟨by simpa [upperE01_def] using hup, hx21⟩
  · intro hl21
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
    obtain ⟨⟨hs_pos, _⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl21
    have hx21_pos : 0 < (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
    have hx21_lt :
        (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In hs_pos) sc.k₃_pos
    have hup := ((upperE01_isUpperEq_iff (sc := sc) (op := op) (μ₁ := μ₁) h₂).mpr hl21).1
    have hlo := (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21_pos hx21_lt).mpr
      (Or.inl ⟨rfl, x22E01_01_mem_Ioo h₂ hl21, x22E01_01_spec h₂ hl21⟩)
    exact ⟨⟨by simpa [upperE01_def] using hup, hlo⟩, hx21_pos, x22E01_01_pos h₂ hl21⟩

/-- Exact existence condition for 8D `\mathcal{F}_{01}^{01}`. -/
theorem isSerialEq_eqF01_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsSerialEq sc op μ₁ μ₂ (eqF01_01 sc op μ₂ s₂m) ∧
        0 < x21 (eqF01_01 sc op μ₂ s₂m) ∧ 0 < x22 (eqF01_01 sc op μ₂ s₂m)) ↔
      lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF01_01_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x21_liftToOmega,
    x22_liftToOmega] using isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂

/-- Branch characterization for `\mathcal{E}_{02}^{01}`. -/
theorem isReducedEq_eqE02_01At_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ} :
    (IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
        0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) ↔
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃) ∧
        f2Fun sc op μ₂ x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq]
  simp only [x11R_eqE02_01At, x21R_eqE02_01At, x12R_eqE02_01At, x22R_eqE02_01At]
  constructor
  · rintro ⟨⟨hup, hlo⟩, hx21, _⟩
    have hl22 := (upperE02_isUpperEq_iff (sc := sc) (op := op) (μ₁ := μ₁) h₂).mp
      ⟨by simpa [upperE02_def] using hup, hx21⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
    obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
    have hx21_lt : (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In (h₂.s₂m_pos.trans_le hsm)) sc.k₃_pos
    rcases (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21 hx21_lt).mp hlo with
      ⟨_, hmem, hfg⟩ | ⟨hl12, h0, _⟩
    · exact ⟨hl22, hmem, hfg⟩
    · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) hl12).1.ne h0)
  · rintro ⟨hl22, hmem, hfg⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
    obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl22
    have hx21_pos : 0 < (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
    have hx21_lt : (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In (h₂.s₂m_pos.trans_le hsm)) sc.k₃_pos
    have hup := ((upperE02_isUpperEq_iff (sc := sc) (op := op) (μ₁ := μ₁) h₂).mpr hl22).1
    have hlo := (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21_pos hx21_lt).mpr
      (Or.inl ⟨rfl, hmem, hfg⟩)
    exact ⟨⟨by simpa [upperE02_def] using hup, hlo⟩, hx21_pos, hx21_pos.trans hmem.1⟩

/-- Exact existence condition for `\mathcal{E}_{02}^{01}`: `S_2^{in} > \lambda_2^{12}`. -/
theorem exists_isReducedEq_E02_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
        0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) ↔
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  constructor
  · rintro ⟨x22, h⟩; exact ((isReducedEq_eqE02_01At_iff h₁ h₂).mp h).1
  · intro hl22
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
    obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
    have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl22
    have hx21_pos : 0 < (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
    have hx21_lt : (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
      rw [← hs, WithTop.untopD_coe]
      exact div_lt_div_of_pos_right (sub_lt_self op.s2In (h₂.s₂m_pos.trans_le hsm)) sc.k₃_pos
    obtain ⟨x22, hmem, hfg⟩ := lemH2_exists (sc := sc) h₂ hx21_pos hx21_lt
    exact ⟨x22, (isReducedEq_eqE02_01At_iff h₁ h₂).mpr ⟨hl22, hmem, hfg⟩⟩

/-- Exact existence condition for 8D `\mathcal{F}_{02}^{01}`. -/
theorem exists_isSerialEq_F02_01_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (∃ x22 : ℝ, IsSerialEq sc op μ₁ μ₂ (eqF02_01At sc op μ₂ s₂m x22) ∧
        0 < x21 (eqF02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) ↔
      lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  simpa only [eqF02_01At_def, ← isReducedEq_iff_isSerialEq_liftToOmega, x21_liftToOmega,
    x21R_eqE02_01At] using exists_isReducedEq_E02_01_iff (sc := sc) (op := op) h₁ h₂

end ExistenceEquivalences

end Papers.arxiv_2408_04984
