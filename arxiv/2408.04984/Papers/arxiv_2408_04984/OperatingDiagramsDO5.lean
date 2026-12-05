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

public import Papers.arxiv_2408_04984.Regions

/-!
# Operating Diagrams in `(S₂^{in}, S₁^{in})` at Fixed `(D, r)`

Formalizes Section `\label{sec2DO}` and Table 10 of
`arXiv:2408.04984v1` (`HFH-24-08-09.tex`, lines 1269–1299 and 2660–2800):
positivity of `\phi_1` (`zero_lt_phi1_of_max_F21_lambda1One_lt`), cross-reactor `F`-curve
ordering helpers, all 30 region sets `regionCondDO5_J0`..`regionCondDO5_J69`, and Proposition
`\label{PropDO-Dfix}` (`propDO_Dfix_J0`..`propDO_Dfix_J49`, `propDO_Dfix`); disjointness,
partitioning, and `TabParamVal` slice verification live in `OperatingDiagramsDO5Partition`.

## Formalization Notes

* `\label{PropDO-Dfix}` and `\label{TabRegionCondDO5}` (`HFH-24-08-09.tex`, lines 1296, 2663,
  2774) write `D ∈ (0, \mu_2(S_2^m))`, whereas `\lambda_2^{11}` and `\lambda_2^{12}` are finite
  only for `D < D_1^m = r_1 \mu_2(S_2^m)`; `\label{FigDO5Dfix}` (line 1234) prints `D = 0.17`,
  `r = 0.3` (giving `D_1 = 0.567 > \mu_2(S_2^m) ≈ 0.536`), whereas `D = 17/100`, `r = 1/3`
  satisfies `D < \min(r_1 m_1, r_1 \mu_2(S_2^m))`.
* On `\mathcal{J}_{65}, \mathcal{J}_{66}, \mathcal{J}_{63}, \mathcal{J}_{62}, \mathcal{J}_{46}`,
  `F_{12}(0) ≤ F_{22}(0)` alone does not force `\phi_2 < 0` on `(\lambda_1^1, F_{12})`; the
  intercept inequality `\lambda_1^1 + (k_1 / k_2) \lambda_2^{12} ≤ (k_1 / k_2) \lambda_2^{22}`
  implies both `F_{12} < F_{22}` and `\phi_2 < 0` on `(\lambda_1^1, F_{12}]`.
* `\mathcal{J}_{48}` (`HFH-24-08-09.tex`, line 917) prints `U` for `\mathcal{E}_{00}^{10}`;
  `propDO_Dfix_J48` establishes the repaired tristable behavior `regionBehaviorJ48`.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Positivity of `\phi_1` and Cross-Reactor `F`-Curve Ordering Helpers -/

/-- Positivity `\phi_1 > 0` whenever `\max(\lambda_1^1, F_{21}) < S_1^{in}`. -/
theorem zero_lt_phi1_of_max_F21_lambda1One_lt {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF21 : F21 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m := by
  rcases lt_or_ge (lambda21Two op μ₂ s₂m) (op.s2In : WithTop ℝ) with hlt | hge
  · exact lem2D_phi1_pos h₁ hs1 hlt
  · rw [F21_def] at hF21
    obtain ⟨hl12_ne, hl21_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF21)
    obtain ⟨l₁₂, hl₁₂⟩ := WithTop.ne_top_iff_exists.mp hl12_ne
    obtain ⟨l₂₁, hl₂₁⟩ := WithTop.ne_top_iff_exists.mp hl21_ne
    have hs2In_le : op.s2In ≤ l₂₁ := by rw [← WithTop.coe_le_coe, hl₂₁]; exact hge
    have hF_real : l₁₂ + (sc.k₁ / sc.k₂) * (l₂₁ - op.s2In) < op.s1In := by
      rw [← hl₁₂, ← hl₂₁, Fcurve_coe_coe, WithTop.coe_lt_coe] at hF21; exact hF21
    have hl12_lt : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
      have : 0 ≤ (sc.k₁ / sc.k₂) * (l₂₁ - op.s2In) :=
        mul_nonneg (div_pos sc.k₁_pos sc.k₂_pos).le (sub_nonneg.mpr hs2In_le)
      rw [← hl₁₂, WithTop.coe_lt_coe]; linarith
    have hx_lt := sub_lambda1Two_div_lt_x12SolE10 (sc := sc) h₁ hs1 hl12_lt
    rw [← hl₁₂, WithTop.untopD_coe, div_lt_iff₀ sc.k₁_pos] at hx_lt
    have heq : sc.k₂ * (l₁₂ + (sc.k₁ / sc.k₂) * (l₂₁ - op.s2In)) =
        sc.k₂ * l₁₂ + sc.k₁ * (l₂₁ - op.s2In) := by field_simp [sc.k₂_ne_zero]
    have hscaled : sc.k₂ * l₁₂ + sc.k₁ * (l₂₁ - op.s2In) < sc.k₂ * op.s1In := by
      linarith [mul_lt_mul_of_pos_left hF_real sc.k₂_pos]
    have h3 : sc.k₁ * (l₂₁ - op.s2In) < sc.k₁ * (sc.k₂ * x12SolE10 sc op μ₁ m₁) := by
      linarith [mul_lt_mul_of_pos_left hx_lt sc.k₂_pos]
    rw [zero_lt_phi1_iff, ← hl₂₁, WithTop.coe_lt_coe]
    linarith [(mul_lt_mul_iff_right₀ sc.k₁_pos).mp h3]

private lemma D_bounds_of_lt_half {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) :
    op.D < op.r₁ * m₁ ∧ op.D < op.r₁ * μ₂ s₂m ∧
      op.D < op.r₂ * m₁ ∧ op.D < op.r₂ * μ₂ s₂m := by
  obtain ⟨h1m, h1s⟩ := lt_min_iff.mp hD
  have hr12 : op.r₁ < op.r₂ := by rw [op.r₁_def, op.r₂_def]; linarith
  exact ⟨h1m, h1s, h1m.trans (mul_lt_mul_of_pos_right hr12 h₁.m₁_pos),
    h1s.trans (mul_lt_mul_of_pos_right hr12 h₂.peak_pos)⟩

private lemma coe_untopD_of_ne_top {x : WithTop ℝ} (hx : x ≠ ⊤) :
    ((x.untopD 0 : ℝ) : WithTop ℝ) = x := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hx; rw [WithTop.untopD_coe]

private lemma Fcurve_eq_coe_untopD {sc : StoichCoeffs} {s2In : ℝ} {a b : WithTop ℝ}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) : Fcurve sc s2In a b =
      ((a.untopD 0 + (sc.k₁ / sc.k₂) * (b.untopD 0 - s2In) : ℝ) : WithTop ℝ) := by
  rw [← coe_untopD_of_ne_top ha, ← coe_untopD_of_ne_top hb, Fcurve_coe_coe]
  simp only [WithTop.untopD_coe]

section CrossReactorOrdering

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

private lemma F21_coe_formula (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) :
    F21 sc op μ₁ μ₂ m₁ s₂m = (((lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * ((lambda21Two op μ₂ s₂m).untopD 0 - op.s2In) : ℝ) : WithTop ℝ) ∧
      lambda1One op μ₁ m₁ = (((lambda1One op μ₁ m₁).untopD 0 : ℝ) : WithTop ℝ) := by
  obtain ⟨h1m, _, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  exact ⟨(F21_def sc op μ₁ μ₂ m₁ s₂m).trans (Fcurve_eq_coe_untopD
    ((lambda1Two_ne_top_iff op h₁).mpr h2m) ((lambda21Two_ne_top_iff op h₂).mpr h2s.le)),
    (coe_untopD_of_ne_top ((lambda1One_ne_top_iff op h₁).mpr h1m)).symm⟩

private lemma F12_F22_coe_formula (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) :
    F12 sc op μ₁ μ₂ m₁ s₂m = (((lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * ((lambda22One op μ₂ s₂m).untopD 0 - op.s2In) : ℝ) : WithTop ℝ) ∧
    F22 sc op μ₁ μ₂ m₁ s₂m = (((lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * ((lambda22Two op μ₂ s₂m).untopD 0 - op.s2In) : ℝ) : WithTop ℝ) := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  exact ⟨(F12_def sc op μ₁ μ₂ m₁ s₂m).trans (Fcurve_eq_coe_untopD
    ((lambda1One_ne_top_iff op h₁).mpr h1m) ((lambda22One_ne_top_iff op h₂).mpr h1s.le)),
    (F22_def sc op μ₁ μ₂ m₁ s₂m).trans (Fcurve_eq_coe_untopD
    ((lambda1Two_ne_top_iff op h₁).mpr h2m) ((lambda22Two_ne_top_iff op h₂).mpr h2s.le))⟩

/-- Cross-reactor bound `F_{21} ≤ \lambda_1^1` from `F_{21}(0) ≤ \lambda_1^1`. -/
theorem F21_le_lambda1One_of_intercept_le (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0) :
    F21 sc op μ₁ μ₂ m₁ s₂m ≤ lambda1One op μ₁ m₁ := by
  obtain ⟨hF, hl⟩ := F21_coe_formula h₁ h₂ hr hD
  rw [hF, hl, WithTop.coe_le_coe]
  linarith [mul_le_mul_of_nonneg_left (sub_le_self ((lambda21Two op μ₂ s₂m).untopD 0)
    op.s2In_nonneg) (div_pos sc.k₁_pos sc.k₂_pos).le]

/-- Strict bound `F_{21} < \lambda_1^1` when `0 < S_2^{in}` and `F_{21}(0) ≤ \lambda_1^1`. -/
theorem F21_lt_lambda1One_of_intercept_le_of_pos (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hs2 : 0 < op.s2In) : F21 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ := by
  obtain ⟨hF, hl⟩ := F21_coe_formula h₁ h₂ hr hD
  rw [hF, hl, WithTop.coe_lt_coe]
  linarith [mul_lt_mul_of_pos_left (sub_lt_self ((lambda21Two op μ₂ s₂m).untopD 0) hs2)
    (div_pos sc.k₁_pos sc.k₂_pos)]

/-- Strict bound `F_{21} < \lambda_1^1` for all `S_2^{in} ≥ 0` from `F_{21}(0) < \lambda_1^1`. -/
theorem F21_lt_lambda1One_of_intercept_lt (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 < (lambda1One op μ₁ m₁).untopD 0) :
    F21 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ := by
  obtain ⟨hF, hl⟩ := F21_coe_formula h₁ h₂ hr hD
  rw [hF, hl, WithTop.coe_lt_coe]
  linarith [mul_le_mul_of_nonneg_left (sub_le_self ((lambda21Two op μ₂ s₂m).untopD 0)
    op.s2In_nonneg) (div_pos sc.k₁_pos sc.k₂_pos).le]

/-- Positivity `\phi_1 > 0` whenever `\lambda_1^1 < S_1^{in}` and `F_{21}(0) ≤ \lambda_1^1`. -/
theorem zero_lt_phi1_of_lambda1One_lt (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m :=
  zero_lt_phi1_of_max_F21_lambda1One_lt h₁ hs1
    ((F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0).trans_lt hs1)

/-- Parallel-line ordering `F_{12} ≤ F_{22}` from `F_{12}(0) ≤ F_{22}(0)`. -/
theorem F12_le_F22_of_intercept_le (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0) :
    F12 sc op μ₁ μ₂ m₁ s₂m ≤ F22 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1, h2⟩ := F12_F22_coe_formula h₁ h₂ hr hD
  rw [h1, h2, WithTop.coe_le_coe]; linarith

/-- Strict parallel-line ordering `F_{12} < F_{22}` from `F_{12}(0) < F_{22}(0)`. -/
theorem F12_lt_F22_of_intercept_lt (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 <
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0) :
    F12 sc op μ₁ μ₂ m₁ s₂m < F22 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1, h2⟩ := F12_F22_coe_formula h₁ h₂ hr hD
  rw [h1, h2, WithTop.coe_lt_coe]; linarith

/-- Strict intercept bound `F_{12}(0) < F_{22}(0)` whenever
`\lambda_1^1 + (k_1 / k_2) \lambda_2^{12} ≤ (k_1 / k_2) \lambda_2^{22}`. -/
theorem F12_intercept_lt_of_F12_zero_le (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0) :
    (lambda1One op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 <
    (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0 := by
  obtain ⟨_, _, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hl12_pos : 0 < (lambda1Two op μ₁ m₁).untopD 0 :=
    pos_of_lambda1_eq_coe (coe_untopD_of_ne_top ((lambda1Two_ne_top_iff op h₁).mpr h2m)).symm
  linarith

/-- Negativity `\phi_2 < 0` on `\lambda_1^1 < S_1^{in} ≤ F_{12}` whenever
`\lambda_1^1 + (k_1 / k_2) \lambda_2^{12} ≤ (k_1 / k_2) \lambda_2^{22}`. -/
theorem phi2_lt_zero_of_le_F12 (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hle : (op.s1In : WithTop ℝ) ≤ F12 sc op μ₁ μ₂ m₁ s₂m) :
    phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) := by
  obtain ⟨h1m, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hl22_2 := (lambda22Two_ne_top_iff op h₂).mpr h2s.le
  rw [F12_def, Fcurve_eq_coe_untopD ((lambda1One_ne_top_iff op h₁).mpr h1m)
    ((lambda22One_ne_top_iff op h₂).mpr h1s.le), WithTop.coe_le_coe] at hle
  have hx_lt : sc.k₂ * x12SolE10 sc op μ₁ m₁ < (sc.k₂ / sc.k₁) * op.s1In := by
    have hm := mul_lt_mul_of_pos_left (x12SolE10_mem_Ioo (sc := sc) h₁ hs1).2 sc.k₂_pos
    linarith [show sc.k₂ * (op.s1In / sc.k₁) = (sc.k₂ / sc.k₁) * op.s1In by ring]
  have hk : 0 < sc.k₂ / sc.k₁ := div_pos sc.k₂_pos sc.k₁_pos
  have hmul1 := mul_le_mul_of_nonneg_left hle hk.le
  have hmul2 := mul_le_mul_of_nonneg_left hF12_0 hk.le
  have hc (z : ℝ) : (sc.k₂ / sc.k₁) * ((sc.k₁ / sc.k₂) * z) = z := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]
  rw [mul_add, hc] at hmul1; rw [mul_add, hc, hc] at hmul2
  rw [phi2_lt_zero_iff, ← coe_untopD_of_ne_top hl22_2, WithTop.coe_lt_coe]
  linarith

end CrossReactorOrdering

/-! ## 2. Explicit Operating-Diagram Region Sets -/

/-- Band 1 (`S_2^{in} < \lambda_2^{21}`) of `\label{TabRegionCondDO5}`. -/
abbrev Band1 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m
/-- Band 2 (`\lambda_2^{21} < S_2^{in} < \lambda_2^{11}`) of `\label{TabRegionCondDO5}`. -/
abbrev Band2 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m
/-- Band 3 (`\lambda_2^{11} < S_2^{in} < \lambda_2^{12}`) of `\label{TabRegionCondDO5}`. -/
abbrev Band3 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m
/-- Band 4 (`\lambda_2^{12} < S_2^{in} < \lambda_2^{22}`) of `\label{TabRegionCondDO5}`. -/
abbrev Band4 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m
/-- Band 5 (`\lambda_2^{22} < S_2^{in}`) of `\label{TabRegionCondDO5}`. -/
abbrev Band5 (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)

/-- Region `\mathcal{J}_0`. -/
def regionCondDO5_J0 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}
/-- Region `\mathcal{J}_1`. -/
def regionCondDO5_J1 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F21 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{64}`. -/
def regionCondDO5_J64 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧
    F21 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}
/-- Region `\mathcal{J}_{65}`. -/
def regionCondDO5_J65 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{66}`. -/
def regionCondDO5_J66 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧
    F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{67}`. -/
def regionCondDO5_J67 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}
/-- Region `\mathcal{J}_{68}`. -/
def regionCondDO5_J68 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{69}`. -/
def regionCondDO5_J69 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band1 op μ₂ s₂m ∧ F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_4`. -/
def regionCondDO5_J4 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}
/-- Region `\mathcal{J}_5`. -/
def regionCondDO5_J5 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}
/-- Region `\mathcal{J}_{63}`. -/
def regionCondDO5_J63 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{62}`. -/
def regionCondDO5_J62 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧
    F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{61}`. -/
def regionCondDO5_J61 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}
/-- Region `\mathcal{J}_{60}`. -/
def regionCondDO5_J60 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{27}`. -/
def regionCondDO5_J27 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band2 op μ₂ s₂m ∧ F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{15}`. -/
def regionCondDO5_J15 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}
/-- Region `\mathcal{J}_{56}`. -/
def regionCondDO5_J56 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}
/-- Region `\mathcal{J}_{46}`. -/
def regionCondDO5_J46 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{57}`. -/
def regionCondDO5_J57 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}
/-- Region `\mathcal{J}_{58}`. -/
def regionCondDO5_J58 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧ F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{59}`. -/
def regionCondDO5_J59 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band3 op μ₂ s₂m ∧ F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{50}`. -/
def regionCondDO5_J50 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧
    max (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}
/-- Region `\mathcal{J}_{51}`. -/
def regionCondDO5_J51 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}
/-- Region `\mathcal{J}_{52}`. -/
def regionCondDO5_J52 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m ∧ phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}
/-- Region `\mathcal{J}_{53}`. -/
def regionCondDO5_J53 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧
    F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}
/-- Region `\mathcal{J}_{54}`. -/
def regionCondDO5_J54 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧ lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m)}
/-- Region `\mathcal{J}_{55}`. -/
def regionCondDO5_J55 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band4 op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{47}`. -/
def regionCondDO5_J47 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band5 op μ₂ s₂m ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}
/-- Region `\mathcal{J}_{48}`. -/
def regionCondDO5_J48 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band5 op μ₂ s₂m ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}
/-- Region `\mathcal{J}_{49}`. -/
def regionCondDO5_J49 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | Band5 op μ₂ s₂m ∧ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)}

/-- Map `k : Fin 30` in `\label{TabRegionCondDO5}` to `i : Fin 70` in `\label{TabRegDOJi}`. -/
def regionIndexDO5 (k : Fin 30) : Fin 70 :=
  match k.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨1, by decide⟩   | 2 => ⟨64, by decide⟩
  | 3 => ⟨65, by decide⟩  | 4 => ⟨66, by decide⟩  | 5 => ⟨67, by decide⟩
  | 6 => ⟨68, by decide⟩  | 7 => ⟨69, by decide⟩  | 8 => ⟨4, by decide⟩
  | 9 => ⟨5, by decide⟩   | 10 => ⟨63, by decide⟩ | 11 => ⟨62, by decide⟩
  | 12 => ⟨61, by decide⟩ | 13 => ⟨60, by decide⟩ | 14 => ⟨27, by decide⟩
  | 15 => ⟨15, by decide⟩ | 16 => ⟨56, by decide⟩ | 17 => ⟨46, by decide⟩
  | 18 => ⟨57, by decide⟩ | 19 => ⟨58, by decide⟩ | 20 => ⟨59, by decide⟩
  | 21 => ⟨50, by decide⟩ | 22 => ⟨51, by decide⟩ | 23 => ⟨52, by decide⟩
  | 24 => ⟨53, by decide⟩ | 25 => ⟨54, by decide⟩ | 26 => ⟨55, by decide⟩
  | 27 => ⟨47, by decide⟩ | 28 => ⟨48, by decide⟩ | _ => ⟨49, by decide⟩

/-- Indexed dispatcher for the 30 region sets of `\label{TabRegionCondDO5}` in table order. -/
def regionCondDO5 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ)
    (k : Fin 30) : Set SerialOpParams :=
  match k.val with
  | 0 => regionCondDO5_J0 μ₁ μ₂ m₁ s₂m       | 1 => regionCondDO5_J1 sc μ₁ μ₂ m₁ s₂m
  | 2 => regionCondDO5_J64 sc μ₁ μ₂ m₁ s₂m   | 3 => regionCondDO5_J65 sc μ₁ μ₂ m₁ s₂m
  | 4 => regionCondDO5_J66 sc μ₁ μ₂ m₁ s₂m   | 5 => regionCondDO5_J67 sc μ₁ μ₂ m₁ s₂m
  | 6 => regionCondDO5_J68 sc μ₁ μ₂ m₁ s₂m   | 7 => regionCondDO5_J69 sc μ₁ μ₂ m₁ s₂m
  | 8 => regionCondDO5_J4 μ₁ μ₂ m₁ s₂m       | 9 => regionCondDO5_J5 μ₁ μ₂ m₁ s₂m
  | 10 => regionCondDO5_J63 sc μ₁ μ₂ m₁ s₂m  | 11 => regionCondDO5_J62 sc μ₁ μ₂ m₁ s₂m
  | 12 => regionCondDO5_J61 sc μ₁ μ₂ m₁ s₂m  | 13 => regionCondDO5_J60 sc μ₁ μ₂ m₁ s₂m
  | 14 => regionCondDO5_J27 sc μ₁ μ₂ m₁ s₂m  | 15 => regionCondDO5_J15 μ₁ μ₂ m₁ s₂m
  | 16 => regionCondDO5_J56 μ₁ μ₂ m₁ s₂m     | 17 => regionCondDO5_J46 sc μ₁ μ₂ m₁ s₂m
  | 18 => regionCondDO5_J57 sc μ₁ μ₂ m₁ s₂m  | 19 => regionCondDO5_J58 sc μ₁ μ₂ m₁ s₂m
  | 20 => regionCondDO5_J59 sc μ₁ μ₂ m₁ s₂m  | 21 => regionCondDO5_J50 sc μ₁ μ₂ m₁ s₂m
  | 22 => regionCondDO5_J51 sc μ₁ μ₂ m₁ s₂m  | 23 => regionCondDO5_J52 sc μ₁ μ₂ m₁ s₂m
  | 24 => regionCondDO5_J53 sc μ₁ μ₂ m₁ s₂m  | 25 => regionCondDO5_J54 sc μ₁ μ₂ m₁ s₂m
  | 26 => regionCondDO5_J55 μ₁ μ₂ m₁ s₂m     | 27 => regionCondDO5_J47 μ₁ μ₂ m₁ s₂m
  | 28 => regionCondDO5_J48 μ₁ μ₂ m₁ s₂m     | _ => regionCondDO5_J49 μ₁ μ₂ m₁ s₂m

/-! ## 3. Proposition `\label{PropDO-Dfix}`: Steady-State Behaviors Across All 30 Regions -/

private lemma mk15 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Prop}
    (h05 : a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5) (h10_11 : a6 ∧ a7 ∧ a8 ∧ a13 ∧ a14)
    (h01_02 : a9 ∧ a10 ∧ a11 ∧ a12) :
    a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14 :=
  ⟨h05.1, h05.2.1, h05.2.2.1, h05.2.2.2.1, h05.2.2.2.2.1, h05.2.2.2.2.2, h10_11.1, h10_11.2.1,
    h10_11.2.2.1, h01_02.1, h01_02.2.1, h01_02.2.2.1, h01_02.2.2.2, h10_11.2.2.2.1,
    h10_11.2.2.2.2⟩

section Helpers

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

private lemma blk_abs (hs1 : (op.s1In : WithTop ℝ) ≤ lambda1One op μ₁ m₁) :
    E10_10_Absent sc op μ₁ μ₂ m₁ ∧ E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e10_10_absent_of h₁ h₂ hs1, e10_11_absent_of h₁ h₂ (Or.inl hs1),
    e10_12_absent_of h₁ h₂ (Or.inl hs1), e11_11_absent_of h₁ h₂ (hs1.trans (le_max_left _ _)),
    e12_11_absent_of h₁ h₂ (hs1.trans (le_max_left _ _))⟩

private lemma blk_tan (h2s : op.D < op.r₂ * μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs1_F11 : (op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m)
    (hp1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hp2 : phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)) :
    E10_10_Unstable sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e10_10_unstable_of h₁ h₂ hl11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hl11 hp1 h2s (Or.inr (Or.inl hs1_F11)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le), e11_11_absent_of h₁ h₂ (le_max_of_le_right hs1_F11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right (hs1_F11.trans_le (F11_le_F12 h₂)).le)⟩

private lemma blk_red (h1s : op.D < op.r₁ * μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF11 : F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hs1_F12 : (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m)
    (hp1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hp2 : phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)) :
    E10_10_Unstable sc op μ₁ μ₂ m₁ ∧ E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e10_10_unstable_of h₁ h₂ hl11 (Or.inl ⟨hF11, hs1_F12⟩),
    e10_11_unstable_of h₁ h₂ hl11 hp1 ⟨hF11, hs1_F12⟩, e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hl11 hF11) h1s,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hs1_F12.le)⟩

private lemma blk_wheat (h1s : op.D < op.r₁ * μ₂ s₂m) (h2s : op.D < op.r₂ * μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hp1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hp2 : phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)) :
    E10_10_Unstable sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e10_10_unstable_of h₁ h₂ hl11 (Or.inr ⟨hp1, hp2⟩),
    e10_11_les_of h₁ h₂ hl11 hp1 h2s (Or.inr (Or.inr hF12)),
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hl11 ((F11_le_F12 h₂).trans_lt hF12)) h1s,
    e12_11_unstable_of h₁ h₂ (max_lt hl11 hF12)⟩

private lemma blk_mag (h1s : op.D < op.r₁ * μ₂ s₂m) (h2s : op.D < op.r₂ * μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hp1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hp2 : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
      E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e10_10_les_of h₁ h₂ hl11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hl11 hp1 h2s (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hl11 hp2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hl11 ((F11_le_F12 h₂).trans_lt hF12)) h1s,
    e12_11_unstable_of h₁ h₂ (max_lt hl11 hF12)⟩

private lemma mid_le211 (hs2 : (op.s2In : WithTop ℝ) ≤ lambda21One op μ₂ s₂m)
    (hl12 : lambda21One op μ₂ s₂m ≤ lambda22One op μ₂ s₂m) :
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e01_01_absent_of h₁ h₂ hs2, e02_01_absent_of h₁ h₂ (hs2.trans hl12),
    e01_11_absent_of h₁ h₂ (Or.inr hs2), e02_11_absent_of h₁ h₂ (Or.inr (hs2.trans hl12))⟩

private lemma mid_b3_hi (hlo : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hhi : (op.s2In : WithTop ℝ) ≤ lambda22One op μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e01_01_unstable_of h₁ h₂ hlo ((min_le_left _ _).trans_lt hs1), e02_01_absent_of h₁ h₂ hhi,
    e01_11_unstable_of h₁ h₂ (hl12.trans hs1) hlo hs1, e02_11_absent_of h₁ h₂ (Or.inr hhi)⟩

private lemma mid_b45_hi (hl21 : lambda21One op μ₂ s₂m < lambda22One op μ₂ s₂m)
    (hlo : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hl12 : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e01_01_unstable_of h₁ h₂ (hl21.trans hlo) ((min_le_left _ _).trans_lt hs1),
    e02_01_unstable_of h₁ h₂ hlo,
    e01_11_unstable_of h₁ h₂ (hl12.trans hs1) (hl21.trans hlo) hs1,
    e02_11_unstable_of h₁ h₂ (hl12.trans hs1) hlo⟩

private lemma low_b1_hi0 (hs2 : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁)
    (hF21 : F21 sc op μ₁ μ₂ m₁ s₂m ≤ lambda1One op μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) ≤ F22 sc op μ₁ μ₂ m₁ s₂m) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_left _ _).trans_lt hs1)),
    e00_01_absent_of h₁ h₂ hs2.le,
    e00_02_absent_of h₁ h₂ (hs2.le.trans (lambda21_le_lambda22 h₂ _)),
    e00_10_unstable_of h₁ h₂ (hl12.trans hs1) (Or.inl hs1),
    e00_11_unstable_of h₁ h₂ ((max_le hl12.le hF21).trans_lt hs1) (Or.inl hs1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22)⟩

private lemma low_b24_hi0 (hlo : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hhi : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁)
    (hF21 : F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) ≤ F22 sc op μ₁ μ₂ m₁ s₂m) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_left _ _).trans_lt hs1)),
    e00_01_unstable_of h₁ h₂ hlo (Or.inl ((min_le_left _ _).trans_lt hs1)),
    e00_02_absent_of h₁ h₂ hhi, e00_10_unstable_of h₁ h₂ (hl12.trans hs1) (Or.inl hs1),
    e00_11_unstable_of h₁ h₂ (max_lt (hl12.trans hs1) (hF21.trans (hl12.trans hs1))) (Or.inl hs1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22)⟩

private lemma low_b24_hi1 (hlo : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hhi : (op.s2In : WithTop ℝ) ≤ lambda22Two op μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁)
    (hF21 : F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁)
    (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_left _ _).trans_lt hs1)),
    e00_01_unstable_of h₁ h₂ hlo (Or.inl ((min_le_left _ _).trans_lt hs1)),
    e00_02_absent_of h₁ h₂ hhi, e00_10_unstable_of h₁ h₂ (hl12.trans hs1) (Or.inl hs1),
    e00_11_unstable_of h₁ h₂ (max_lt (hl12.trans hs1) (hF21.trans (hl12.trans hs1))) (Or.inl hs1),
    e00_12_unstable_of h₁ h₂ (max_lt (hl12.trans hs1) hF22)⟩

private lemma b2_low (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hb : Band2 op μ₂ s₂m) :
    (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m ∧ F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ ∧
      lambda1One op μ₁ m₁ < F11 sc op μ₁ μ₂ m₁ s₂m ∧
      F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m ∧
      lambda21One op μ₂ s₂m ≤ lambda22One op μ₂ s₂m := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have h22 := hb.2.trans (hc.2.1.trans hc.2.2)
  have h1 := (propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.1 hb.2
  exact ⟨h22, ((propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.2.1 ⟨hb.1, h22⟩).1,
    h1.1, h1.2, hc.2.1.le⟩

private lemma b3_low (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hb : Band3 op μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m ∧
      F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ ∧
      F11 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ ∧
      lambda1One op μ₁ m₁ < F12 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have h21 := hc.1.trans hb.1
  have h22 := hb.2.trans hc.2.2
  have h1 := (propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.2.1 hb
  exact ⟨h21, h22, ((propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.2.1 ⟨h21, h22⟩).1,
    h1.1, h1.2⟩

private lemma b4_low (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hb : Band4 op μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
      F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ ∧
      lambda1Two op μ₁ m₁ < F22 sc op μ₁ μ₂ m₁ s₂m ∧
      F12 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s
  have hp2 := (propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.2.1
    ⟨(hc.1.trans hc.2.1).trans hb.1, hb.2⟩
  exact ⟨(hc.1.trans hc.2.1).trans hb.1, hc.2.1.trans hb.1, hp2.1, hp2.2,
    ((propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.2.2 hb.1).2⟩

theorem propDO_Dfix_J0 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J0 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ0 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact mk15 ⟨e00_00_les_of h₁ h₂ (lt_min (hop.2.trans hl12) hop.2)
      (Or.inl (hop.1.trans hc.1)) (Or.inl hop.1), e00_01_absent_of h₁ h₂ hop.1.le,
    e00_02_absent_of h₁ h₂ (hop.1.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_absent_of h₁ h₂ hop.2.le, e00_11_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _)),
    e00_12_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _))⟩
    (blk_abs h₁ h₂ (hop.2.trans hl12).le) (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

theorem propDO_Dfix_J1 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hop : op ∈ regionCondDO5_J1 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ1 sc op μ₁ μ₂ m₁ s₂m := by
  have hc := lambda2_chain_lt_half h₂ hr (lt_min_iff.mp hD).2
  have hs11 := hop.2.2.trans_le (F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0)
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_01_absent_of h₁ h₂ hop.1.le,
    e00_02_absent_of h₁ h₂ (hop.1.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_les_of h₁ h₂ hop.2.1 hs11 (Or.inl (hop.1.trans hc.1)) (Or.inr (Or.inl hop.2.2)),
    e00_11_absent_of h₁ h₂ (le_max_of_le_right hop.2.2.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right (hop.2.2.le.trans (F21_le_F22 h₂)))⟩
    (blk_abs h₁ h₂ hs11.le) (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

theorem propDO_Dfix_J64 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J64 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ64 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s
  have hl12 := ((propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.1 hop.1).1.trans hop.2.1
  have h1 := (propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.1 (hop.1.trans hc.1)
  have hsF22 := hop.2.2.trans
    (h1.1.trans (h1.2.trans_le (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22)))
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hl12)),
    e00_01_absent_of h₁ h₂ hop.1.le,
    e00_02_absent_of h₁ h₂ (hop.1.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_unstable_of h₁ h₂ hl12 (Or.inr (Or.inr ⟨hop.2.1, hsF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hl12 hop.2.1) h2s hop.2.2 (Or.inl (hop.1.trans hc.1)),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hsF22.le)⟩
    (blk_abs h₁ h₂ hop.2.2.le) (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

theorem propDO_Dfix_J65 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J65 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ65 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hsF12 := hop.2.2.trans_le (F11_le_F12 h₂)
  have hsF22 := hsF12.trans (F12_lt_F22_of_intercept_lt h₁ h₂ hr hD
    (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0))
  exact mk15 (low_b1_hi0 h₁ h₂ hop.1 (lambda1Two_lt_lambda1One h₁ hr h2m)
      (F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0) hop.2.1 hsF22.le)
    (blk_tan h₁ h₂ h2s hop.2.1 hop.2.2 (zero_lt_phi1_of_lambda1One_lt h₁ h₂ hr hD hF21_0 hop.2.1)
      (phi2_lt_zero_of_le_F12 h₁ h₂ hr hD hF12_0 hop.2.1 hsF12.le))
    (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

theorem propDO_Dfix_J66 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J66 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ66 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1m, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s
  have hs11 := ((propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.1 (hop.1.trans hc.1)).1.trans
    hop.2.1
  have hsF22 := hop.2.2.trans (F12_lt_F22_of_intercept_lt h₁ h₂ hr hD
    (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0))
  exact mk15 (low_b1_hi0 h₁ h₂ hop.1 (lambda1Two_lt_lambda1One h₁ hr h2m)
      (F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0) hs11 hsF22.le)
    (blk_red h₁ h₂ h1s hs11 hop.2.1 hop.2.2 (zero_lt_phi1_of_lambda1One_lt h₁ h₂ hr hD hF21_0 hs11)
      (phi2_lt_zero_of_le_F12 h₁ h₂ hr hD hF12_0 hs11 hop.2.2.le))
    (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

private lemma propDO_Dfix_b1_F12_F22 (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hb : Band1 op μ₂ s₂m) (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    (E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) := by
  obtain ⟨h1m, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s
  have h1 := (propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.1 (hb.trans hc.1)
  have hs11 := (h1.1.trans h1.2).trans hF12
  exact ⟨low_b1_hi0 h₁ h₂ hb (lambda1Two_lt_lambda1One h₁ hr h2m)
      (F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0) hs11 hF22.le,
    mid_le211 h₁ h₂ (hb.trans hc.1).le hc.2.1.le,
    hs11, zero_lt_phi1_of_lambda1One_lt h₁ h₂ hr hD hF21_0 hs11⟩

theorem propDO_Dfix_J67 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hop : op ∈ regionCondDO5_J67 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ67 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ :=
    propDO_Dfix_b1_F12_F22 h₁ h₂ hr hD hF21_0 hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_wheat h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J68 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hop : op ∈ regionCondDO5_J68 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ68 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ :=
    propDO_Dfix_b1_F12_F22 h₁ h₂ hr hD hF21_0 hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_mag h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J69 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J69 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ69 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have h1 := (propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.1 (hop.1.trans hc.1)
  have hF12 := (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22).trans_lt hop.2
  have hs11 := (h1.1.trans h1.2).trans hF12
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_left _ _).trans_lt hs11)),
    e00_01_absent_of h₁ h₂ hop.1.le,
    e00_02_absent_of h₁ h₂ (hop.1.le.trans (lambda21_le_lambda22 h₂ _)),
    e00_10_unstable_of h₁ h₂ (hl12.trans hs11) (Or.inl hs11),
    e00_11_unstable_of h₁ h₂ ((max_le hl12.le
      (F21_le_lambda1One_of_intercept_le h₁ h₂ hr hD hF21_0)).trans_lt hs11) (Or.inl hs11),
    e00_12_unstable_of h₁ h₂ (max_lt (hl12.trans hs11) hop.2)⟩
    (blk_mag h₁ h₂ h1s h2s hs11 hF12 (zero_lt_phi1_of_lambda1One_lt h₁ h₂ hr hD hF21_0 hs11)
      (zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hop.2))
    (mid_le211 h₁ h₂ (hop.1.trans hc.1).le hc.2.1.le)

theorem propDO_Dfix_J4 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J4 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ4 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact mk15
    ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inr ⟨hop.1.1, hop.1.2.trans (hc.2.1.trans hc.2.2)⟩)),
      e00_01_les_of h₁ h₂ hop.1.1 h2s (lt_min (hop.2.trans hl12) hop.2) (Or.inl hop.1.2),
      e00_02_absent_of h₁ h₂ (hop.1.2.trans (hc.2.1.trans hc.2.2)).le,
      e00_10_absent_of h₁ h₂ hop.2.le, e00_11_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _)),
      e00_12_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _))⟩
    (blk_abs h₁ h₂ (hop.2.trans hl12).le) (mid_le211 h₁ h₂ hop.1.2.le hc.2.1.le)

theorem propDO_Dfix_J5 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J5 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ5 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs22, hF21, hl11_F11, hF11_12, hl21⟩ := b2_low h₁ h₂ hr hD hop.1
  have hsF22 := hop.2.2.trans
    (hl11_F11.trans (hF11_12.trans_le (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22)))
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_01_unstable_of h₁ h₂ hop.1.1 (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_02_absent_of h₁ h₂ hs22.le,
    e00_10_unstable_of h₁ h₂ hop.2.1 (Or.inr (Or.inr ⟨hF21.trans hop.2.1, hsF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hop.2.1 (hF21.trans hop.2.1))
      (D_bounds_of_lt_half h₁ h₂ hr hD).2.2.2 hop.2.2 (Or.inl hop.1.2),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hsF22.le)⟩
    (blk_abs h₁ h₂ hop.2.2.le) (mid_le211 h₁ h₂ hop.1.2.le hl21)

theorem propDO_Dfix_J63 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J63 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ63 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs22, hF21, _, _, hl21⟩ := b2_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, _, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hsF12 := hop.2.2.trans_le (F11_le_F12 h₂)
  have hsF22 := hsF12.trans (F12_lt_F22_of_intercept_lt h₁ h₂ hr hD
    (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0))
  exact mk15 (low_b24_hi0 h₁ h₂ hop.1.1 hs22.le (lambda1Two_lt_lambda1One h₁ hr h2m) hF21 hop.2.1
      hsF22.le) (blk_tan h₁ h₂ h2s hop.2.1 hop.2.2 (lem2D_phi1_pos (sc := sc) h₁ hop.2.1 hop.1.1)
      (phi2_lt_zero_of_le_F12 h₁ h₂ hr hD hF12_0 hop.2.1 hsF12.le))
    (mid_le211 h₁ h₂ hop.1.2.le hl21)

theorem propDO_Dfix_J62 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J62 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ62 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs22, hF21, hl11_F11, _, hl21⟩ := b2_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hs11 := hl11_F11.trans hop.2.1
  have hsF22 := hop.2.2.trans (F12_lt_F22_of_intercept_lt h₁ h₂ hr hD
    (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0))
  exact mk15 (low_b24_hi0 h₁ h₂ hop.1.1 hs22.le (lambda1Two_lt_lambda1One h₁ hr h2m) hF21 hs11
      hsF22.le) (blk_red h₁ h₂ h1s hs11 hop.2.1 hop.2.2 (lem2D_phi1_pos (sc := sc) h₁ hs11 hop.1.1)
      (phi2_lt_zero_of_le_F12 h₁ h₂ hr hD hF12_0 hs11 hop.2.2.le))
    (mid_le211 h₁ h₂ hop.1.2.le hl21)

private lemma propDO_Dfix_b2_F12_F22 (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) (hb : Band2 op μ₂ s₂m)
    (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    (E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) := by
  obtain ⟨hs22, hF21, hl11_F11, hF11_12, hl21⟩ := b2_low (sc := sc) h₁ h₂ hr hD hb
  obtain ⟨_, _, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hs11 := (hl11_F11.trans hF11_12).trans hF12
  exact ⟨low_b24_hi0 h₁ h₂ hb.1 hs22.le (lambda1Two_lt_lambda1One h₁ hr h2m) hF21 hs11 hF22.le,
    mid_le211 h₁ h₂ hb.2.le hl21, hs11, lem2D_phi1_pos (sc := sc) h₁ hs11 hb.1⟩

theorem propDO_Dfix_J61 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J61 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ61 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ := propDO_Dfix_b2_F12_F22 h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_wheat h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J60 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J60 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ60 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ := propDO_Dfix_b2_F12_F22 h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_mag h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J27 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J27 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ27 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs22, hF21, hl11_F11, hF11_12, hl21⟩ := b2_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hF12 := (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22).trans_lt hop.2
  have hs11 := (hl11_F11.trans hF11_12).trans hF12
  exact mk15 (low_b24_hi1 h₁ h₂ hop.1.1 hs22.le (lambda1Two_lt_lambda1One h₁ hr h2m) hF21 hs11
      hop.2) (blk_mag h₁ h₂ h1s h2s hs11 hF12 (lem2D_phi1_pos (sc := sc) h₁ hs11 hop.1.1)
      (zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hop.2)) (mid_le211 h₁ h₂ hop.1.2.le hl21)

theorem propDO_Dfix_J15 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J15 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ15 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inl hop.1)),
    e00_01_unstable_of h₁ h₂ (hc.1.trans hop.1.1) (Or.inr hop.1),
    e00_02_absent_of h₁ h₂ (hop.1.2.trans hc.2.2).le, e00_10_absent_of h₁ h₂ hop.2.le,
    e00_11_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _)),
    e00_12_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _))⟩ (blk_abs h₁ h₂ (hop.2.trans hl12).le)
    ⟨e01_01_les_of h₁ h₂ hop.1.1 h1s (lt_min (hop.2.trans hl12) hop.2),
      e02_01_absent_of h₁ h₂ hop.1.2.le, e01_11_absent_of h₁ h₂ (Or.inl hop.2.le),
      e02_11_absent_of h₁ h₂ (Or.inl hop.2.le)⟩

theorem propDO_Dfix_J56 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J56 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ56 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, hs22, hF21, _, hl11_F12⟩ := b3_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hsF22 := hop.2.2.trans (hl11_F12.trans_le (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22))
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_01_unstable_of h₁ h₂ hs21 (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_02_absent_of h₁ h₂ hs22.le,
    e00_10_unstable_of h₁ h₂ hop.2.1 (Or.inr (Or.inl hop.1)),
    e00_11_unstable_of h₁ h₂ (max_lt hop.2.1 (hF21.trans hop.2.1)) (Or.inr hop.1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hsF22.le)⟩ (blk_abs h₁ h₂ hop.2.2.le)
    ⟨e01_01_unstable_of h₁ h₂ hop.1.1 ((min_le_right _ _).trans_lt hop.2.1),
      e02_01_absent_of h₁ h₂ hop.1.2.le,
      e01_11_stabilizable_of h₁ h₂ hop.2.1 hop.1.1 hop.2.2 h1s,
      e02_11_absent_of h₁ h₂ (Or.inr hop.1.2.le)⟩

theorem propDO_Dfix_J46 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J46 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ46 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, hs22, hF21, hF11, _⟩ := b3_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have hsF22 := hop.2.2.trans (F12_lt_F22_of_intercept_lt h₁ h₂ hr hD
    (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0))
  exact mk15 (low_b24_hi0 h₁ h₂ hs21 hs22.le hl12 hF21 hop.2.1 hsF22.le)
    (blk_red h₁ h₂ h1s hop.2.1 (hF11.trans hop.2.1) hop.2.2
      (lem2D_phi1_pos (sc := sc) h₁ hop.2.1 hs21)
      (phi2_lt_zero_of_le_F12 h₁ h₂ hr hD hF12_0 hop.2.1 hop.2.2.le))
    (mid_b3_hi h₁ h₂ hop.1.1 hop.1.2.le hl12 hop.2.1)

private lemma propDO_Dfix_b3_F12_F22 (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) (hb : Band3 op μ₂ s₂m)
    (hF12 : F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    (E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) := by
  obtain ⟨hs21, hs22, hF21, _, hl11_F12⟩ := b3_low (sc := sc) h₁ h₂ hr hD hb
  obtain ⟨_, _, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m; have hs11 := hl11_F12.trans hF12
  exact ⟨low_b24_hi0 h₁ h₂ hs21 hs22.le hl12 hF21 hs11 hF22.le,
    mid_b3_hi h₁ h₂ hb.1 hb.2.le hl12 hs11, hs11, lem2D_phi1_pos (sc := sc) h₁ hs11 hs21⟩

theorem propDO_Dfix_J57 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J57 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ57 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ := propDO_Dfix_b3_F12_F22 h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_wheat h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J58 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J58 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ58 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hs11, hp1⟩ := propDO_Dfix_b3_F12_F22 h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_mag h₁ h₂ h1s h2s hs11 hop.2.1 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J59 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF12_22 : (lambda1One op μ₁ m₁).untopD 0 +
        (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
      (lambda1Two op μ₁ m₁).untopD 0 + (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (hop : op ∈ regionCondDO5_J59 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ59 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, hs22, hF21, _, hl11_F12⟩ := b3_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hF12 := (F12_le_F22_of_intercept_le h₁ h₂ hr hD hF12_22).trans_lt hop.2
  have hs11 := hl11_F12.trans hF12; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact mk15 (low_b24_hi1 h₁ h₂ hs21 hs22.le hl12 hF21 hs11 hop.2)
    (blk_mag h₁ h₂ h1s h2s hs11 hF12 (lem2D_phi1_pos (sc := sc) h₁ hs11 hs21)
      (zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hop.2))
    (mid_b3_hi h₁ h₂ hop.1.1 hop.1.2.le hl12 hs11)

theorem propDO_Dfix_J50 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J50 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ50 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, _, hF21, _, hF12⟩ := b4_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have hs11 := (le_max_left _ _).trans_lt hop.2; have hF22 := (le_max_right _ _).trans_lt hop.2
  exact mk15 (low_b24_hi1 h₁ h₂ hs21 hop.1.2.le hl12 hF21 hs11 hF22)
    (blk_mag h₁ h₂ h1s h2s hs11 (hF12.trans hs11) (lem2D_phi1_pos (sc := sc) h₁ hs11 hs21)
      (zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22))
    (mid_b45_hi h₁ h₂ hc.2.1 hop.1.1 hl12 hs11)

private lemma propDO_Dfix_b4_btwn (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) (hb : Band4 op μ₂ s₂m)
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : (op.s1In : WithTop ℝ) < F22 sc op μ₁ μ₂ m₁ s₂m) :
    (E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
      E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m) ∧
    (E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m) ∧
    (F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
      (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) := by
  obtain ⟨hs21, _, hF21, _, hF12⟩ := b4_low (sc := sc) h₁ h₂ hr hD hb
  obtain ⟨_, h1s, h2m, _⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact ⟨low_b24_hi0 h₁ h₂ hs21 hb.2.le hl12 hF21 hs11 hF22.le,
    mid_b45_hi h₁ h₂ hc.2.1 hb.1 hl12 hs11, hF12.trans hs11,
    lem2D_phi1_pos (sc := sc) h₁ hs11 hs21⟩

theorem propDO_Dfix_J51 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J51 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ51 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hF12, hp1⟩ := propDO_Dfix_b4_btwn h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_mag h₁ h₂ h1s h2s hop.2.1 hF12 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J52 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J52 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ52 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  obtain ⟨h05, hmid, hF12, hp1⟩ := propDO_Dfix_b4_btwn h₁ h₂ hr hD hop.1 hop.2.1 hop.2.2.1
  exact mk15 h05 (blk_wheat h₁ h₂ h1s h2s hop.2.1 hF12 hp1 hop.2.2.2) hmid

theorem propDO_Dfix_J53 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J53 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ53 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, hs21_1, hF21, hl12_F22, _⟩ := b4_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hl12 := hl12_F22.trans hop.2.1
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hl12)),
    e00_01_unstable_of h₁ h₂ hs21 (Or.inl ((min_le_right _ _).trans_lt hl12)),
    e00_02_absent_of h₁ h₂ hop.1.2.le,
    e00_10_les_of h₁ h₂ hl12 hop.2.2 (Or.inr hop.1.1) (Or.inr (Or.inr hop.2.1)),
    e00_11_les_of h₁ h₂ (max_lt hl12 (hF21.trans hl12)) h2s hop.2.2 (Or.inr hop.1.1),
    e00_12_unstable_of h₁ h₂ (max_lt hl12 hop.2.1)⟩ (blk_abs h₁ h₂ hop.2.2.le)
    ⟨e01_01_unstable_of h₁ h₂ hs21_1 ((min_le_right _ _).trans_lt hl12),
      e02_01_unstable_of h₁ h₂ hop.1.1,
      e01_11_stabilizable_of h₁ h₂ hl12 hs21_1 hop.2.2 h1s, e02_11_unstable_of h₁ h₂ hl12 hop.1.1⟩

theorem propDO_Dfix_J54 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J54 sc μ₁ μ₂ m₁ s₂m) : regionBehaviorJ54 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hs21, hs21_1, hF21, _, _⟩ := b4_low (sc := sc) h₁ h₂ hr hD hop.1
  obtain ⟨_, h1s, _, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hs11 := hop.2.2.trans_le (min_le_left _ _); have hsF22 := hop.2.2.trans_le (min_le_right _ _)
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_01_unstable_of h₁ h₂ hs21 (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_02_absent_of h₁ h₂ hop.1.2.le,
    e00_10_unstable_of h₁ h₂ hop.2.1 (Or.inr (Or.inr ⟨hF21.trans hop.2.1, hsF22⟩)),
    e00_11_les_of h₁ h₂ (max_lt hop.2.1 (hF21.trans hop.2.1)) h2s hs11 (Or.inr hop.1.1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hsF22.le)⟩ (blk_abs h₁ h₂ hs11.le)
    ⟨e01_01_unstable_of h₁ h₂ hs21_1 ((min_le_right _ _).trans_lt hop.2.1),
      e02_01_unstable_of h₁ h₂ hop.1.1,
      e01_11_stabilizable_of h₁ h₂ hop.2.1 hs21_1 hs11 h1s,
      e02_11_unstable_of h₁ h₂ hop.2.1 hop.1.1⟩

theorem propDO_Dfix_J55 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J55 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ55 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hs21 := hc.1.trans (hc.2.1.trans hop.1.1)
  have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inr ⟨hs21, hop.1.2⟩)),
    e00_01_les_of h₁ h₂ hs21 h2s (lt_min (hop.2.trans hl12) hop.2) (Or.inr hop.1.1),
    e00_02_absent_of h₁ h₂ hop.1.2.le, e00_10_absent_of h₁ h₂ hop.2.le,
    e00_11_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _)),
    e00_12_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _))⟩ (blk_abs h₁ h₂ (hop.2.trans hl12).le)
    ⟨e01_01_les_of h₁ h₂ (hc.2.1.trans hop.1.1) h1s (lt_min (hop.2.trans hl12) hop.2),
      e02_01_unstable_of h₁ h₂ hop.1.1, e01_11_absent_of h₁ h₂ (Or.inl hop.2.le),
      e02_11_absent_of h₁ h₂ (Or.inl hop.2.le)⟩

theorem propDO_Dfix_J47 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J47 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ47 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have hs1m := lt_min (hop.2.trans hl12) hop.2; have hs12 := hc.2.2.trans hop.1
  exact mk15 ⟨e00_00_les_of h₁ h₂ hs1m (Or.inr hs12) (Or.inr hop.1),
    e00_01_les_of h₁ h₂ ((hc.1.trans hc.2.1).trans hs12) h2s hs1m (Or.inr hs12),
    e00_02_unstable_of h₁ h₂ hop.1, e00_10_absent_of h₁ h₂ hop.2.le,
    e00_11_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _)),
    e00_12_absent_of h₁ h₂ (hop.2.le.trans (le_max_left _ _))⟩ (blk_abs h₁ h₂ (hop.2.trans hl12).le)
    ⟨e01_01_les_of h₁ h₂ (hc.2.1.trans hs12) h1s hs1m, e02_01_unstable_of h₁ h₂ hs12,
      e01_11_absent_of h₁ h₂ (Or.inl hop.2.le), e02_11_absent_of h₁ h₂ (Or.inl hop.2.le)⟩

theorem propDO_Dfix_J48 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J48 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ48 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hs2_12 := hc.2.2.trans hop.1
  have hs2_11 := hc.2.1.trans hs2_12
  have hp2 := (propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.2.2 hop.1
  have hF22 := hp2.2.trans hop.2.1
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_01_unstable_of h₁ h₂ (hc.1.trans hs2_11) (Or.inl ((min_le_right _ _).trans_lt hop.2.1)),
    e00_02_unstable_of h₁ h₂ hop.1,
    e00_10_les_of h₁ h₂ hop.2.1 hop.2.2 (Or.inr hs2_12) (Or.inr (Or.inr hF22)),
    e00_11_les_of h₁ h₂ (max_lt hop.2.1 (hp2.1.trans hF22)) h2s hop.2.2 (Or.inr hs2_12),
    e00_12_unstable_of h₁ h₂ (max_lt hop.2.1 hF22)⟩ (blk_abs h₁ h₂ hop.2.2.le)
    ⟨e01_01_unstable_of h₁ h₂ hs2_11 ((min_le_right _ _).trans_lt hop.2.1),
      e02_01_unstable_of h₁ h₂ hs2_12, e01_11_stabilizable_of h₁ h₂ hop.2.1 hs2_11 hop.2.2 h1s,
      e02_11_unstable_of h₁ h₂ hop.2.1 hs2_12⟩

theorem propDO_Dfix_J49 (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hop : op ∈ regionCondDO5_J49 μ₁ μ₂ m₁ s₂m) : regionBehaviorJ49 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨h1m, h1s, h2m, h2s⟩ := D_bounds_of_lt_half h₁ h₂ hr hD
  have hc := lambda2_chain_lt_half h₂ hr h1s; have hl12 := lambda1Two_lt_lambda1One h₁ hr h2m
  have hs2_12 := hc.2.2.trans hop.1; have hs2_21 := hc.1.trans (hc.2.1.trans hs2_12)
  have hp2 := (propPosiCurvDfix_two (sc := sc) h₁ h₂ h2m h2s).2.2.2.2 hop.1
  have hF22 := (hp2.2.trans hl12).trans hop.2
  have hF12 := ((propPosiCurvDfix_one (sc := sc) h₁ h₂ h1m h1s).2.2.2.2 hs2_12).2.trans hop.2
  exact mk15 ⟨e00_00_unstable_of h₁ h₂ (Or.inl ((min_le_left _ _).trans_lt hop.2)),
    e00_01_unstable_of h₁ h₂ hs2_21 (Or.inl ((min_le_left _ _).trans_lt hop.2)),
    e00_02_unstable_of h₁ h₂ hop.1, e00_10_unstable_of h₁ h₂ (hl12.trans hop.2) (Or.inl hop.2),
    e00_11_unstable_of h₁ h₂ (max_lt (hl12.trans hop.2) (hp2.1.trans hF22)) (Or.inl hop.2),
    e00_12_unstable_of h₁ h₂ (max_lt (hl12.trans hop.2) hF22)⟩
    (blk_mag h₁ h₂ h1s h2s hop.2 hF12 (lem2D_phi1_pos (sc := sc) h₁ hop.2 hs2_21)
      (lem2D_phi2_pos (sc := sc) h₁ hop.2 hop.1)) (mid_b45_hi h₁ h₂ hc.2.1 hs2_12 hl12 hop.2)

/-- **Proposition `\label{PropDO-Dfix}`**: steady-state existence and stability across all 30
operating-diagram regions of `\label{TabRegionCondDO5}`. -/
theorem propDO_Dfix (hr : op.r < 1 / 2) (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hF21_0 : (lambda1Two op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda21Two op μ₂ s₂m).untopD 0 ≤ (lambda1One op μ₁ m₁).untopD 0)
    (hF12_0 : (lambda1One op μ₁ m₁).untopD 0 +
      (sc.k₁ / sc.k₂) * (lambda22One op μ₂ s₂m).untopD 0 ≤
        (sc.k₁ / sc.k₂) * (lambda22Two op μ₂ s₂m).untopD 0)
    (k : Fin 30) (hop : op ∈ regionCondDO5 sc μ₁ μ₂ m₁ s₂m k) :
    regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m (regionIndexDO5 k) := by
  have hF12_22 := (F12_intercept_lt_of_F12_zero_le h₁ h₂ hr hD hF12_0).le
  fin_cases k
  · exact propDO_Dfix_J0 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J1 h₁ h₂ hr hD hF21_0 hop
  · exact propDO_Dfix_J64 h₁ h₂ hr hD hF12_22 hop
  · exact propDO_Dfix_J65 h₁ h₂ hr hD hF21_0 hF12_0 hop
  · exact propDO_Dfix_J66 h₁ h₂ hr hD hF21_0 hF12_0 hop
  · exact propDO_Dfix_J67 h₁ h₂ hr hD hF21_0 hop
  · exact propDO_Dfix_J68 h₁ h₂ hr hD hF21_0 hop
  · exact propDO_Dfix_J69 h₁ h₂ hr hD hF21_0 hF12_22 hop
  · exact propDO_Dfix_J4 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J5 h₁ h₂ hr hD hF12_22 hop
  · exact propDO_Dfix_J63 h₁ h₂ hr hD hF12_0 hop
  · exact propDO_Dfix_J62 h₁ h₂ hr hD hF12_0 hop
  · exact propDO_Dfix_J61 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J60 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J27 h₁ h₂ hr hD hF12_22 hop
  · exact propDO_Dfix_J15 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J56 h₁ h₂ hr hD hF12_22 hop
  · exact propDO_Dfix_J46 h₁ h₂ hr hD hF12_0 hop
  · exact propDO_Dfix_J57 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J58 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J59 h₁ h₂ hr hD hF12_22 hop
  · exact propDO_Dfix_J50 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J51 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J52 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J53 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J54 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J55 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J47 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J48 h₁ h₂ hr hD hop
  · exact propDO_Dfix_J49 h₁ h₂ hr hD hop

end Helpers


end Papers.arxiv_2408_04984

