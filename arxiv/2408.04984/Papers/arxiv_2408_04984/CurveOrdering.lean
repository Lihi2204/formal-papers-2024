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
public import Papers.arxiv_2408_04984.RootAnalysis

/-!
# Operating-Diagram Boundary Curves and Relative Ordering Propositions

Defines the operating-diagram boundary curves `F_{ij}` in `WithTop ℝ` with
order-bridge lemmas, proves `\label{LemmaPositionLambdai}`, and `\label{PropPosiCurvDfix}`, and
establishes `\label{Lem2D}`, and `zero_lt_phi2_of_max_F22_lambda1One_lt` under standard Lean
axioms.

## Main declarations

* `Fcurve`, `F11`, `F12`, `F21`, `F22`, `F11_le_F12`, `F21_le_F22`, `Fcurve_lt_coe_iff`,
  `Fcurve_strictMono_pair`, `Fcurve_lt_of_eq_left`: boundary curves `F_{ij}` in `WithTop ℝ`.
* `lemmaPositionLambdai_lt_half`, `lemmaPositionLambdai_gt_half`, `lemmaPositionLambdai_eq_half`:
  relative positions of `\lambda_1^i` and `\lambda_2^{ij}`.
* `propPositionCurv_one_*`, `propPositionCurv_two_*`: ordering in `(D, S_1^{in})` wrt `D_i^*`.
* `propF21F11_lt_half`, `propF21F11_gt_half`: ordering between `F_{21}` and `F_{11}`.
* `propPosiCurvDfix_one`, `propPosiCurvDfix_two`: ordering in `(S_2^{in}, S_1^{in})`.
* `lem2D_phi1_pos`, `lem2D_phi2_pos`, `lemr3_phi1_pos`, `lemr3_phi2_pos`,
  `zero_lt_phi2_of_max_F22_lambda1One_lt`: positivity of `\phi_1` and `\phi_2`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984` (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`): `\label{TabFunc1}`, and
`\label{Lem2D}`.

## Formalization Notes

* In `\label{PropPosiCurvDfix}` (`HFH-24-08-09.tex`, line 1288), the second bullet prints
  `S_{24}^{in*} < S_2^{in} < S_{24}^{in*}` instead of `S_{22}^{in*} < S_2^{in} < S_{24}^{in*}`;
  `propPosiCurvDfix_two` formalizes the mathematically valid interval
  `S_{22}^{in*} < S_2^{in} < S_{24}^{in*}`.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Operating-Diagram Boundary Curves `F_{ij}` -/

/-- Operating-diagram boundary curve `l₁ + (k₁ / k₂) * (l₂ - S₂^{in})` in `WithTop ℝ`,
returning `⊤` when `l₁ = ⊤` or `l₂ = ⊤`. -/
noncomputable def Fcurve (sc : StoichCoeffs) (s2In : ℝ) (l1 l2 : WithTop ℝ) : WithTop ℝ := by
  classical
  exact if h : l1 ≠ ⊤ ∧ l2 ≠ ⊤ then
    ((l1.untop h.1 + (sc.k₁ / sc.k₂) * (l2.untop h.2 - s2In) : ℝ) : WithTop ℝ)
  else ⊤

theorem Fcurve_def (sc : StoichCoeffs) (s2In : ℝ) (l1 l2 : WithTop ℝ) :
    Fcurve sc s2In l1 l2 = by
      classical
      exact if h : l1 ≠ ⊤ ∧ l2 ≠ ⊤ then
        ((l1.untop h.1 + (sc.k₁ / sc.k₂) * (l2.untop h.2 - s2In) : ℝ) : WithTop ℝ)
      else ⊤ := rfl

@[simp]
theorem Fcurve_coe_coe (sc : StoichCoeffs) (s2In a b : ℝ) :
    Fcurve sc s2In (a : WithTop ℝ) (b : WithTop ℝ) =
      ((a + (sc.k₁ / sc.k₂) * (b - s2In) : ℝ) : WithTop ℝ) := by
  classical
  rw [Fcurve_def, dite_eq_left ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩]; rfl

@[simp]
theorem Fcurve_top_left (sc : StoichCoeffs) (s2In : ℝ) (l2 : WithTop ℝ) :
    Fcurve sc s2In ⊤ l2 = ⊤ := by
  classical
  rw [Fcurve_def, dite_eq_right (fun h ↦ h.1 rfl)]

@[simp]
theorem Fcurve_top_right (sc : StoichCoeffs) (s2In : ℝ) (l1 : WithTop ℝ) :
    Fcurve sc s2In l1 ⊤ = ⊤ := by
  classical
  rw [Fcurve_def, dite_eq_right (fun h ↦ h.2 rfl)]

theorem Fcurve_eq_top_iff (sc : StoichCoeffs) (s2In : ℝ) (l1 l2 : WithTop ℝ) :
    Fcurve sc s2In l1 l2 = ⊤ ↔ l1 = ⊤ ∨ l2 = ⊤ := by
  cases l1 with
  | top => simp
  | coe x =>
    cases l2 with
    | top => simp
    | coe y =>
      rw [Fcurve_coe_coe]
      exact iff_of_false WithTop.coe_ne_top (not_or.mpr ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩)

theorem Fcurve_ne_top_iff (sc : StoichCoeffs) (s2In : ℝ) (l1 l2 : WithTop ℝ) :
    Fcurve sc s2In l1 l2 ≠ ⊤ ↔ l1 ≠ ⊤ ∧ l2 ≠ ⊤ := by
  rw [ne_eq, Fcurve_eq_top_iff, not_or]

/-- Strict monotonicity of `Fcurve` when both arguments increase strictly from finite values. -/
theorem Fcurve_strictMono_pair {sc : StoichCoeffs} {s2In : ℝ}
    {a₁ a₂ b₁ b₂ : WithTop ℝ} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤) (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Fcurve sc s2In a₁ b₁ < Fcurve sc s2In a₂ b₂ := by
  obtain ⟨x₁, rfl⟩ := WithTop.ne_top_iff_exists.mp ha₁
  obtain ⟨y₁, rfl⟩ := WithTop.ne_top_iff_exists.mp hb₁
  by_cases h2 : a₂ = ⊤ ∨ b₂ = ⊤
  · rw [(Fcurve_eq_top_iff sc s2In a₂ b₂).mpr h2, Fcurve_coe_coe]; exact WithTop.coe_lt_top _
  · push Not at h2
    obtain ⟨x₂, rfl⟩ := WithTop.ne_top_iff_exists.mp h2.1
    obtain ⟨y₂, rfl⟩ := WithTop.ne_top_iff_exists.mp h2.2
    simp only [Fcurve_coe_coe, WithTop.coe_lt_coe] at ha hb ⊢
    nlinarith [div_pos sc.k₁_pos sc.k₂_pos]

/-- Strict monotonicity of `Fcurve` in its second argument when the first is finite and fixed. -/
theorem Fcurve_lt_of_eq_left {sc : StoichCoeffs} {s2In : ℝ}
    {a b₁ b₂ : WithTop ℝ} (ha : a ≠ ⊤) (hb₁ : b₁ ≠ ⊤) (hb : b₁ < b₂) :
    Fcurve sc s2In a b₁ < Fcurve sc s2In a b₂ := by
  obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨y₁, rfl⟩ := WithTop.ne_top_iff_exists.mp hb₁
  cases b₂ with
  | top => rw [Fcurve_coe_coe, Fcurve_top_right]; exact WithTop.coe_lt_top _
  | coe y₂ =>
    simp only [Fcurve_coe_coe, WithTop.coe_lt_coe] at hb ⊢
    nlinarith [div_pos sc.k₁_pos sc.k₂_pos]

private lemma Fcurve_le_of_eq_left {sc : StoichCoeffs} {s2In : ℝ}
    {a b₁ b₂ : WithTop ℝ} (hb : b₁ ≤ b₂) :
    Fcurve sc s2In a b₁ ≤ Fcurve sc s2In a b₂ := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  · rcases eq_or_ne b₂ ⊤ with rfl | hb₂
    · simp
    · rcases hb.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (Fcurve_lt_of_eq_left ha (ne_top_of_le_ne_top hb₂ hb) hlt).le

private lemma Fcurve_eq_left_of_right_eq {sc : StoichCoeffs} {s2In : ℝ}
    {a b : WithTop ℝ} (hb : (s2In : WithTop ℝ) = b) :
    Fcurve sc s2In a b = a := by
  cases a with
  | top => simp
  | coe x => rw [← hb, Fcurve_coe_coe, sub_self, mul_zero, add_zero]

/-- Comparison equivalences between `Fcurve sc s2In a b` and `a` for finite `a, b`. -/
theorem Fcurve_lt_coe_iff {sc : StoichCoeffs} {s2In : ℝ} {a b : WithTop ℝ}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (Fcurve sc s2In a b < a ↔ b < (s2In : WithTop ℝ)) ∧
    (a < Fcurve sc s2In a b ↔ (s2In : WithTop ℝ) < b) ∧
    (Fcurve sc s2In a b = a ↔ b = (s2In : WithTop ℝ)) := by
  obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp hb
  simp only [Fcurve_coe_coe, WithTop.coe_lt_coe, WithTop.coe_inj]
  have hk : 0 < sc.k₁ / sc.k₂ := div_pos sc.k₁_pos sc.k₂_pos
  refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ le_antisymm (by nlinarith) (by nlinarith), fun h ↦ by rw [h]; ring_nf⟩⟩

/-- Operating-diagram curve `F_{11}(D, r, S_2^{in})` in `WithTop ℝ`. -/
noncomputable def F11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithTop ℝ :=
  Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda21One op μ₂ s₂m)

/-- Operating-diagram curve `F_{12}(D, r, S_2^{in})` in `WithTop ℝ`. -/
noncomputable def F12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithTop ℝ :=
  Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda22One op μ₂ s₂m)

/-- Operating-diagram curve `F_{21}(D, r, S_2^{in})` in `WithTop ℝ`. -/
noncomputable def F21 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithTop ℝ :=
  Fcurve sc op.s2In (lambda1Two op μ₁ m₁) (lambda21Two op μ₂ s₂m)

/-- Operating-diagram curve `F_{22}(D, r, S_2^{in})` in `WithTop ℝ`. -/
noncomputable def F22 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : WithTop ℝ :=
  Fcurve sc op.s2In (lambda1Two op μ₁ m₁) (lambda22Two op μ₂ s₂m)

theorem F11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    F11 sc op μ₁ μ₂ m₁ s₂m = Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda21One op μ₂ s₂m) :=
  rfl
theorem F12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    F12 sc op μ₁ μ₂ m₁ s₂m = Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda22One op μ₂ s₂m) :=
  rfl
theorem F21_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    F21 sc op μ₁ μ₂ m₁ s₂m = Fcurve sc op.s2In (lambda1Two op μ₁ m₁) (lambda21Two op μ₂ s₂m) :=
  rfl
theorem F22_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    F22 sc op μ₁ μ₂ m₁ s₂m = Fcurve sc op.s2In (lambda1Two op μ₁ m₁) (lambda22Two op μ₂ s₂m) :=
  rfl

/-- Non-strict ordering `F_{11} ≤ F_{12}` in `WithTop ℝ`. -/
theorem F11_le_F12 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) : F11 sc op μ₁ μ₂ m₁ s₂m ≤ F12 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F11_def, F12_def]; exact Fcurve_le_of_eq_left (lambda21_le_lambda22 h₂ op.D₁)

/-- Non-strict ordering `F_{21} ≤ F_{22}` in `WithTop ℝ`. -/
theorem F21_le_F22 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) : F21 sc op μ₁ μ₂ m₁ s₂m ≤ F22 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F21_def, F22_def]; exact Fcurve_le_of_eq_left (lambda21_le_lambda22 h₂ op.D₂)

/-! ## 2. Relative Positions of Break-Even Concentrations -/

private lemma D₁_lt_iff (op : SerialOpParams) (y : ℝ) : op.D₁ < y ↔ op.D < op.r₁ * y := by
  rw [SerialOpParams.D₁_def, div_lt_iff₀ op.r₁_pos, mul_comm y op.r₁]
private lemma lt_D₁_iff (op : SerialOpParams) (y : ℝ) : y < op.D₁ ↔ op.r₁ * y < op.D := by
  rw [SerialOpParams.D₁_def, lt_div_iff₀ op.r₁_pos, mul_comm y op.r₁]
private lemma D₁_le_iff (op : SerialOpParams) (y : ℝ) : op.D₁ ≤ y ↔ op.D ≤ op.r₁ * y := by
  rw [SerialOpParams.D₁_def, div_le_iff₀ op.r₁_pos, mul_comm y op.r₁]
private lemma D₁_eq_iff (op : SerialOpParams) (y : ℝ) : op.D₁ = y ↔ op.D = op.r₁ * y := by
  rw [SerialOpParams.D₁_def, div_eq_iff op.r₁_ne_zero, mul_comm y op.r₁]
private lemma D₂_lt_iff (op : SerialOpParams) (y : ℝ) : op.D₂ < y ↔ op.D < op.r₂ * y := by
  rw [SerialOpParams.D₂_def, div_lt_iff₀ op.r₂_pos, mul_comm y op.r₂]
private lemma lt_D₂_iff (op : SerialOpParams) (y : ℝ) : y < op.D₂ ↔ op.r₂ * y < op.D := by
  rw [SerialOpParams.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm y op.r₂]
private lemma D₂_le_iff (op : SerialOpParams) (y : ℝ) : op.D₂ ≤ y ↔ op.D ≤ op.r₂ * y := by
  rw [SerialOpParams.D₂_def, div_le_iff₀ op.r₂_pos, mul_comm y op.r₂]
private lemma D₂_eq_iff (op : SerialOpParams) (y : ℝ) : op.D₂ = y ↔ op.D = op.r₂ * y := by
  rw [SerialOpParams.D₂_def, div_eq_iff op.r₂_ne_zero, mul_comm y op.r₂]

private lemma lambda1_lt_of_lt {μ₁ : ℝ → ℝ} {m₁ d₁ d₂ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hd₁ : 0 < d₁) (hm : d₁ < m₁) (hlt : d₁ < d₂) : lambda1 μ₁ m₁ d₁ < lambda1 μ₁ m₁ d₂ := by
  by_cases hd₂ : d₂ < m₁
  · exact lambda1_strictMono h₁ ⟨hd₁, hm⟩ ⟨hd₁.trans hlt, hd₂⟩ hlt
  · rw [lambda1_eq_top_of_ge μ₁ (not_lt.mp hd₂)]
    exact lt_top_iff_ne_top.mpr ((lambda1_ne_top_iff h₁).mpr ⟨hd₁, hm⟩)

private lemma lambda2_chain_of_lt {μ₂ : ℝ → ℝ} {s₂m d₁ d₂ : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hd₁ : 0 < d₁) (hm : d₂ < μ₂ s₂m) (hlt : d₁ < d₂) :
    lambda21 μ₂ s₂m d₁ < lambda21 μ₂ s₂m d₂ ∧
      lambda21 μ₂ s₂m d₂ < lambda22 μ₂ s₂m d₂ ∧ lambda22 μ₂ s₂m d₂ < lambda22 μ₂ s₂m d₁ :=
  ⟨lambda21_strictMono h₂ ⟨hd₁, hlt.le.trans hm.le⟩ ⟨hd₁.trans hlt, hm.le⟩ hlt,
    lambda21_lt_lambda22 h₂ (hd₁.trans hlt) hm,
    lambda22_strictAnti h₂ ⟨hd₁, hlt.le.trans hm.le⟩ ⟨hd₁.trans hlt, hm.le⟩ hlt⟩

private lemma lambda2_chain_of_le {μ₂ : ℝ → ℝ} {s₂m d₁ d₂ : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hd₁ : 0 < d₁) (hm : d₂ ≤ μ₂ s₂m) (hlt : d₁ < d₂) :
    lambda21 μ₂ s₂m d₁ < lambda21 μ₂ s₂m d₂ ∧
      lambda21 μ₂ s₂m d₂ ≤ lambda22 μ₂ s₂m d₂ ∧ lambda22 μ₂ s₂m d₂ < lambda22 μ₂ s₂m d₁ :=
  ⟨lambda21_strictMono h₂ ⟨hd₁, hlt.le.trans hm⟩ ⟨hd₁.trans hlt, hm⟩ hlt,
    lambda21_le_lambda22 h₂ d₂,
    lambda22_strictAnti h₂ ⟨hd₁, hlt.le.trans hm⟩ ⟨hd₁.trans hlt, hm⟩ hlt⟩

private lemma lambda21_lt_of_lt {μ₂ : ℝ → ℝ} {s₂m d₁ d₂ : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hd₁ : 0 < d₁) (hm : d₁ ≤ μ₂ s₂m) (hlt : d₁ < d₂) :
    lambda21 μ₂ s₂m d₁ < lambda21 μ₂ s₂m d₂ := by
  by_cases hd₂ : d₂ ≤ μ₂ s₂m
  · exact lambda21_strictMono h₂ ⟨hd₁, hm⟩ ⟨hd₁.trans hlt, hd₂⟩ hlt
  · rw [lambda21_eq_top_of_not μ₂ (fun h ↦ hd₂ h.2)]
    exact lt_top_iff_ne_top.mpr ((lambda21_ne_top_iff h₂).mpr ⟨hd₁, hm⟩)

section PositionLambdai

variable {op : SerialOpParams}

/-- Ordering `\lambda_1^2 < \lambda_1^1` when `r < 1/2` and `D < r_2 m_1`. -/
theorem lambda1Two_lt_lambda1One {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hr : op.r < 1 / 2) (hD : op.D < op.r₂ * m₁) : lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁ := by
  rw [lambda1Two_def, lambda1One_def]
  exact lambda1_lt_of_lt h₁ op.D₂_pos ((D₂_lt_iff op m₁).mpr hD) (op.D₂_lt_D₁_iff.mpr hr)

/-- Ordering `\lambda_1^1 < \lambda_1^2` when `1/2 < r` and `D < r_1 m_1`. -/
theorem lambda1One_lt_lambda1Two {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hr : 1 / 2 < op.r) (hD : op.D < op.r₁ * m₁) : lambda1One op μ₁ m₁ < lambda1Two op μ₁ m₁ := by
  rw [lambda1One_def, lambda1Two_def]
  exact lambda1_lt_of_lt h₁ op.D₁_pos ((D₁_lt_iff op m₁).mpr hD) (op.D₁_lt_D₂_iff.mpr hr)

/-- Equality `\lambda_1^1 = \lambda_1^2` when `r = 1/2`. -/
theorem lambda1One_eq_lambda1Two (μ₁ : ℝ → ℝ) (m₁ : ℝ) (hr : op.r = 1 / 2) :
    lambda1One op μ₁ m₁ = lambda1Two op μ₁ m₁ := by
  rw [lambda1One_def, lambda1Two_def, op.D₁_eq_D₂_iff.mpr hr]

/-- Strict chain `\lambda_2^{21} < \lambda_2^{11} < \lambda_2^{12} < \lambda_2^{22}`
(`r < 1/2`, `D < r_1 \mu_2(S_2^m)`). -/
theorem lambda2_chain_lt_half {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : op.r < 1 / 2) (hD : op.D < op.r₁ * μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < lambda21One op μ₂ s₂m ∧ lambda21One op μ₂ s₂m < lambda22One op μ₂ s₂m ∧
      lambda22One op μ₂ s₂m < lambda22Two op μ₂ s₂m := by
  rw [lambda21Two_def, lambda21One_def, lambda22One_def, lambda22Two_def]
  exact lambda2_chain_of_lt h₂ op.D₂_pos ((D₁_lt_iff op (μ₂ s₂m)).mpr hD) (op.D₂_lt_D₁_iff.mpr hr)

/-- Chain `\lambda_2^{21} < \lambda_2^{11} \le \lambda_2^{12} < \lambda_2^{22}`
(`r < 1/2`, `D \le r_1 \mu_2(S_2^m)`). -/
theorem lambda2_chain_lt_half_le {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : op.r < 1 / 2) (hD : op.D ≤ op.r₁ * μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < lambda21One op μ₂ s₂m ∧ lambda21One op μ₂ s₂m ≤ lambda22One op μ₂ s₂m ∧
      lambda22One op μ₂ s₂m < lambda22Two op μ₂ s₂m := by
  rw [lambda21Two_def, lambda21One_def, lambda22One_def, lambda22Two_def]
  exact lambda2_chain_of_le h₂ op.D₂_pos ((D₁_le_iff op (μ₂ s₂m)).mpr hD) (op.D₂_lt_D₁_iff.mpr hr)

/-- Strict chain `\lambda_2^{11} < \lambda_2^{21} < \lambda_2^{22} < \lambda_2^{12}`
(`1/2 < r`, `D < r_2 \mu_2(S_2^m)`). -/
theorem lambda2_chain_gt_half {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : 1 / 2 < op.r) (hD : op.D < op.r₂ * μ₂ s₂m) :
    lambda21One op μ₂ s₂m < lambda21Two op μ₂ s₂m ∧ lambda21Two op μ₂ s₂m < lambda22Two op μ₂ s₂m ∧
      lambda22Two op μ₂ s₂m < lambda22One op μ₂ s₂m := by
  rw [lambda21One_def, lambda21Two_def, lambda22Two_def, lambda22One_def]
  exact lambda2_chain_of_lt h₂ op.D₁_pos ((D₂_lt_iff op (μ₂ s₂m)).mpr hD) (op.D₁_lt_D₂_iff.mpr hr)

/-- Chain `\lambda_2^{11} < \lambda_2^{21} \le \lambda_2^{22} < \lambda_2^{12}`
(`1/2 < r`, `D \le r_2 \mu_2(S_2^m)`). -/
theorem lambda2_chain_gt_half_le {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hr : 1 / 2 < op.r) (hD : op.D ≤ op.r₂ * μ₂ s₂m) :
    lambda21One op μ₂ s₂m < lambda21Two op μ₂ s₂m ∧ lambda21Two op μ₂ s₂m ≤ lambda22Two op μ₂ s₂m ∧
      lambda22Two op μ₂ s₂m < lambda22One op μ₂ s₂m := by
  rw [lambda21One_def, lambda21Two_def, lambda22Two_def, lambda22One_def]
  exact lambda2_chain_of_le h₂ op.D₁_pos ((D₂_le_iff op (μ₂ s₂m)).mpr hD) (op.D₁_lt_D₂_iff.mpr hr)

/-- Equality `\lambda_2^{11} = \lambda_2^{21}` when `r = 1/2`. -/
theorem lambda21One_eq_lambda21Two (μ₂ : ℝ → ℝ) (s₂m : ℝ) (hr : op.r = 1 / 2) :
    lambda21One op μ₂ s₂m = lambda21Two op μ₂ s₂m := by
  rw [lambda21One_def, lambda21Two_def, op.D₁_eq_D₂_iff.mpr hr]

/-- Equality `\lambda_2^{12} = \lambda_2^{22}` when `r = 1/2`. -/
theorem lambda22One_eq_lambda22Two (μ₂ : ℝ → ℝ) (s₂m : ℝ) (hr : op.r = 1 / 2) :
    lambda22One op μ₂ s₂m = lambda22Two op μ₂ s₂m := by
  rw [lambda22One_def, lambda22Two_def, op.D₁_eq_D₂_iff.mpr hr]

/-- Ordering `\lambda_2^{21} < \lambda_2^{11}` when `r < 1/2` and `D \le r_2 \mu_2(S_2^m)`. -/
theorem lambda21Two_lt_lambda21One_of_lt_half {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : op.r < 1 / 2) (hD : op.D ≤ op.r₂ * μ₂ s₂m) :
    lambda21Two op μ₂ s₂m < lambda21One op μ₂ s₂m := by
  rw [lambda21Two_def, lambda21One_def]
  exact lambda21_lt_of_lt h₂ op.D₂_pos ((D₂_le_iff op (μ₂ s₂m)).mpr hD) (op.D₂_lt_D₁_iff.mpr hr)

/-- Ordering `\lambda_2^{11} < \lambda_2^{21}` when `1/2 < r` and `D \le r_1 \mu_2(S_2^m)`. -/
theorem lambda21One_lt_lambda21Two_of_gt_half {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : 1 / 2 < op.r) (hD : op.D ≤ op.r₁ * μ₂ s₂m) :
    lambda21One op μ₂ s₂m < lambda21Two op μ₂ s₂m := by
  rw [lambda21One_def, lambda21Two_def]
  exact lambda21_lt_of_lt h₂ op.D₁_pos ((D₁_le_iff op (μ₂ s₂m)).mpr hD) (op.D₁_lt_D₂_iff.mpr hr)

/-- Ordering of `\lambda_1^i` and `\lambda_2^{ij}` for `r < 1/2`. -/
theorem lemmaPositionLambdai_lt_half {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : op.r < 1 / 2) :
    (op.D < op.r₂ * m₁ → lambda1Two op μ₁ m₁ < lambda1One op μ₁ m₁) ∧
      (op.D < op.r₁ * μ₂ s₂m → lambda21Two op μ₂ s₂m < lambda21One op μ₂ s₂m ∧
        lambda21One op μ₂ s₂m < lambda22One op μ₂ s₂m ∧
        lambda22One op μ₂ s₂m < lambda22Two op μ₂ s₂m) :=
  ⟨fun hDm ↦ lambda1Two_lt_lambda1One h₁ hr hDm, fun hDs ↦ lambda2_chain_lt_half h₂ hr hDs⟩

/-- Ordering of `\lambda_1^i` and `\lambda_2^{ij}` for `1/2 < r`. -/
theorem lemmaPositionLambdai_gt_half {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) (hr : 1 / 2 < op.r) :
    (op.D < op.r₁ * m₁ → lambda1One op μ₁ m₁ < lambda1Two op μ₁ m₁) ∧
      (op.D < op.r₂ * μ₂ s₂m → lambda21One op μ₂ s₂m < lambda21Two op μ₂ s₂m ∧
        lambda21Two op μ₂ s₂m < lambda22Two op μ₂ s₂m ∧
        lambda22Two op μ₂ s₂m < lambda22One op μ₂ s₂m) :=
  ⟨fun hDm ↦ lambda1One_lt_lambda1Two h₁ hr hDm, fun hDs ↦ lambda2_chain_gt_half h₂ hr hDs⟩

/-- Coincidence of `\lambda_1^i` and `\lambda_2^{ij}` when `r = 1/2`. -/
theorem lemmaPositionLambdai_eq_half (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) (hr : op.r = 1 / 2) :
    lambda1One op μ₁ m₁ = lambda1Two op μ₁ m₁ ∧
      lambda21One op μ₂ s₂m = lambda21Two op μ₂ s₂m ∧
      lambda22One op μ₂ s₂m = lambda22Two op μ₂ s₂m :=
  ⟨lambda1One_eq_lambda1Two μ₁ m₁ hr, lambda21One_eq_lambda21Two μ₂ s₂m hr,
    lambda22One_eq_lambda22Two μ₂ s₂m hr⟩

end PositionLambdai

/-! ## 3. Curve Ordering in `(D, S_1^{in})` -/

section GrowthBoth

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

omit h₁ in
private lemma pos_s2In_of_eq_apply {Di : ℝ} (hDi_pos : 0 < Di) (hDi : Di = μ₂ op.s2In) :
    0 < op.s2In := by
  rcases op.s2In_nonneg.eq_or_lt with h0 | hpos
  · exfalso; rw [← h0, h₂.apply_zero] at hDi; exact hDi_pos.ne' hDi
  · exact hpos

private lemma positionCurv_intersect_aux {Di : ℝ} (hDi_pos : 0 < Di) (hDi : Di = μ₂ op.s2In)
    (hm : μ₂ op.s2In < m₁) :
    (op.s2In ≤ s₂m →
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) = lambda1 μ₁ m₁ Di ∧
        lambda1 μ₁ m₁ Di ≠ ⊤) ∧
      (s₂m ≤ op.s2In →
        Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) = lambda1 μ₁ m₁ Di ∧
          lambda1 μ₁ m₁ Di ≠ ⊤) := by
  have hs2 : 0 < op.s2In := pos_s2In_of_eq_apply h₂ hDi_pos hDi
  have hl1 : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDi ▸ hm⟩
  refine ⟨fun hle ↦ ⟨Fcurve_eq_left_of_right_eq
      ((lambda21_coe_eq_iff h₂).mpr ⟨⟨hs2, hle⟩, hDi.symm⟩).symm, hl1⟩,
    fun hge ↦ ⟨Fcurve_eq_left_of_right_eq
      ((lambda22_coe_eq_iff h₂).mpr ⟨hge, hDi.symm⟩).symm, hl1⟩⟩

private lemma positionCurv_lt_aux {Di : ℝ} (hDi_pos : 0 < Di) (hDm : Di < m₁)
    (hDs : Di < μ₂ op.s2In) :
    Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) < lambda1 μ₁ m₁ Di ∧
      lambda1 μ₁ m₁ Di < Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) := by
  have hDp : Di < μ₂ s₂m := hDs.trans_le (h₂.le_peak op.s2In_nonneg)
  have hl1 : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDm⟩
  obtain ⟨h21, h22⟩ := (lt_apply_iff_btwn_lambda2 h₂ op.s2In_nonneg hDi_pos).mp hDs
  exact ⟨(Fcurve_lt_coe_iff hl1 ((lambda21_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩)).1.mpr h21,
    (Fcurve_lt_coe_iff hl1 ((lambda22_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩)).2.1.mpr h22⟩

private lemma positionCurv_gt_ge_aux {Di : ℝ} (hDi_pos : 0 < Di) (hDm : Di < m₁)
    (hDp : Di < μ₂ s₂m) (hDgt : μ₂ op.s2In < Di) (hs2m : s₂m ≤ op.s2In) :
    Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) <
        Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) ∧
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) < lambda1 μ₁ m₁ Di := by
  have hl1 : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDm⟩
  have hl21 : lambda21 μ₂ s₂m Di ≠ ⊤ := (lambda21_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩
  have hl22 : lambda22 μ₂ s₂m Di ≠ ⊤ := (lambda22_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩
  have h22_lt : lambda22 μ₂ s₂m Di < (op.s2In : WithTop ℝ) := by
    rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg hDi_pos).mp hDgt with hlt | hgt
    · exact False.elim (hlt.not_ge ((lambda21_lt_s2m h₂ hDi_pos hDp).le.trans
        (WithTop.coe_le_coe.mpr hs2m)))
    · exact hgt
  exact ⟨Fcurve_lt_of_eq_left hl1 hl21 (lambda21_lt_lambda22 h₂ hDi_pos hDp),
    (Fcurve_lt_coe_iff hl1 hl22).1.mpr h22_lt⟩

private lemma positionCurv_gt_lt_aux {Di : ℝ} (hDi_pos : 0 < Di) (hDm : Di < m₁)
    (hDp : Di < μ₂ s₂m) (hDgt : μ₂ op.s2In < Di) (hs2m : op.s2In < s₂m) :
    lambda1 μ₁ m₁ Di < Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) ∧
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) <
        Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) := by
  have hl1 : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDm⟩
  have hl21 : lambda21 μ₂ s₂m Di ≠ ⊤ := (lambda21_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩
  have hs2_lt : (op.s2In : WithTop ℝ) < lambda21 μ₂ s₂m Di := by
    rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg hDi_pos).mp hDgt with hlt | hgt
    · exact hlt
    · exact False.elim (hgt.not_ge ((WithTop.coe_lt_coe.mpr hs2m).trans
        (s2m_lt_lambda22 h₂ hDi_pos hDp)).le)
  exact ⟨(Fcurve_lt_coe_iff hl1 hl21).2.1.mpr hs2_lt,
    Fcurve_lt_of_eq_left hl1 hl21 (lambda21_lt_lambda22 h₂ hDi_pos hDp)⟩

/-- Intersection of `\gamma_0`, `\gamma_6`, and `\gamma_4` (`S_2^{in} \le S_2^m`) or
`\gamma_5` (`S_2^m \le S_2^{in}`) at `D = D_1^*`. -/
theorem propPositionCurv_one_intersect (hD : op.D = op.r₁ * μ₂ op.s2In) (hm : μ₂ op.s2In < m₁) :
    (op.s2In ≤ s₂m → F11 sc op μ₁ μ₂ m₁ s₂m = lambda1One op μ₁ m₁ ∧ lambda1One op μ₁ m₁ ≠ ⊤) ∧
      (s₂m ≤ op.s2In → F12 sc op μ₁ μ₂ m₁ s₂m = lambda1One op μ₁ m₁ ∧ lambda1One op μ₁ m₁ ≠ ⊤) := by
  rw [F11_def, F12_def, lambda1One_def, lambda21One_def, lambda22One_def]
  exact positionCurv_intersect_aux h₁ h₂ op.D₁_pos ((D₁_eq_iff op (μ₂ op.s2In)).mpr hD) hm

/-- Ordering `F_{11} < \lambda_1^1 < F_{12}` for `D < D_1^*` and `D < r_1 m_1`. -/
theorem propPositionCurv_one_lt (hDm : op.D < op.r₁ * m₁) (hDs : op.D < op.r₁ * μ₂ op.s2In) :
    F11 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ ∧
      lambda1One op μ₁ m₁ < F12 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F11_def, F12_def, lambda1One_def, lambda21One_def, lambda22One_def]
  exact positionCurv_lt_aux h₁ h₂ op.D₁_pos ((D₁_lt_iff op m₁).mpr hDm)
    ((D₁_lt_iff op (μ₂ op.s2In)).mpr hDs)

/-- Ordering `F_{11} < F_{12} < \lambda_1^1` when `D_1^* < D < \min(r_1 m_1, r_1 \mu_2(S_2^m))`
and `S_2^m \le S_2^{in}`. -/
theorem propPositionCurv_one_gt_ge (hDlt : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hDgt : op.r₁ * μ₂ op.s2In < op.D) (hs2m : s₂m ≤ op.s2In) :
    F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m ∧
      F12 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ := by
  rw [F11_def, F12_def, lambda1One_def, lambda21One_def, lambda22One_def]
  exact positionCurv_gt_ge_aux h₁ h₂ op.D₁_pos ((D₁_lt_iff op m₁).mpr (lt_min_iff.mp hDlt).1)
    ((D₁_lt_iff op (μ₂ s₂m)).mpr (lt_min_iff.mp hDlt).2) ((lt_D₁_iff op (μ₂ op.s2In)).mpr hDgt)
    hs2m

/-- Ordering `\lambda_1^1 < F_{11} < F_{12}` when `D_1^* < D < \min(r_1 m_1, r_1 \mu_2(S_2^m))`
and `S_2^{in} < S_2^m`. -/
theorem propPositionCurv_one_gt_lt (hDlt : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m))
    (hDgt : op.r₁ * μ₂ op.s2In < op.D) (hs2m : op.s2In < s₂m) :
    lambda1One op μ₁ m₁ < F11 sc op μ₁ μ₂ m₁ s₂m ∧
      F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F11_def, F12_def, lambda1One_def, lambda21One_def, lambda22One_def]
  exact positionCurv_gt_lt_aux h₁ h₂ op.D₁_pos ((D₁_lt_iff op m₁).mpr (lt_min_iff.mp hDlt).1)
    ((D₁_lt_iff op (μ₂ s₂m)).mpr (lt_min_iff.mp hDlt).2) ((lt_D₁_iff op (μ₂ op.s2In)).mpr hDgt)
    hs2m

/-- Intersection of `\gamma_1`, `\gamma_7`, and `\gamma_2` (`S_2^{in} \le S_2^m`) or
`\gamma_3` (`S_2^m \le S_2^{in}`) at `D = D_2^*`. -/
theorem propPositionCurv_two_intersect (hD : op.D = op.r₂ * μ₂ op.s2In) (hm : μ₂ op.s2In < m₁) :
    (op.s2In ≤ s₂m → F21 sc op μ₁ μ₂ m₁ s₂m = lambda1Two op μ₁ m₁ ∧ lambda1Two op μ₁ m₁ ≠ ⊤) ∧
      (s₂m ≤ op.s2In → F22 sc op μ₁ μ₂ m₁ s₂m = lambda1Two op μ₁ m₁ ∧ lambda1Two op μ₁ m₁ ≠ ⊤) := by
  rw [F21_def, F22_def, lambda1Two_def, lambda21Two_def, lambda22Two_def]
  exact positionCurv_intersect_aux h₁ h₂ op.D₂_pos ((D₂_eq_iff op (μ₂ op.s2In)).mpr hD) hm

/-- Ordering `F_{21} < \lambda_1^2 < F_{22}` for `D < D_2^*` and `D < r_2 m_1`. -/
theorem propPositionCurv_two_lt (hDm : op.D < op.r₂ * m₁) (hDs : op.D < op.r₂ * μ₂ op.s2In) :
    F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ ∧
      lambda1Two op μ₁ m₁ < F22 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F21_def, F22_def, lambda1Two_def, lambda21Two_def, lambda22Two_def]
  exact positionCurv_lt_aux h₁ h₂ op.D₂_pos ((D₂_lt_iff op m₁).mpr hDm)
    ((D₂_lt_iff op (μ₂ op.s2In)).mpr hDs)

/-- Ordering `F_{21} < F_{22} < \lambda_1^2` when `D_2^* < D < \min(r_2 m_1, r_2 \mu_2(S_2^m))`
and `S_2^m \le S_2^{in}`. -/
theorem propPositionCurv_two_gt_ge (hDlt : op.D < min (op.r₂ * m₁) (op.r₂ * μ₂ s₂m))
    (hDgt : op.r₂ * μ₂ op.s2In < op.D) (hs2m : s₂m ≤ op.s2In) :
    F21 sc op μ₁ μ₂ m₁ s₂m < F22 sc op μ₁ μ₂ m₁ s₂m ∧
      F22 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ := by
  rw [F21_def, F22_def, lambda1Two_def, lambda21Two_def, lambda22Two_def]
  exact positionCurv_gt_ge_aux h₁ h₂ op.D₂_pos ((D₂_lt_iff op m₁).mpr (lt_min_iff.mp hDlt).1)
    ((D₂_lt_iff op (μ₂ s₂m)).mpr (lt_min_iff.mp hDlt).2) ((lt_D₂_iff op (μ₂ op.s2In)).mpr hDgt)
    hs2m

/-- Ordering `\lambda_1^2 < F_{21} < F_{22}` when `D_2^* < D < \min(r_2 m_1, r_2 \mu_2(S_2^m))`
and `S_2^{in} < S_2^m`. -/
theorem propPositionCurv_two_gt_lt (hDlt : op.D < min (op.r₂ * m₁) (op.r₂ * μ₂ s₂m))
    (hDgt : op.r₂ * μ₂ op.s2In < op.D) (hs2m : op.s2In < s₂m) :
    lambda1Two op μ₁ m₁ < F21 sc op μ₁ μ₂ m₁ s₂m ∧
      F21 sc op μ₁ μ₂ m₁ s₂m < F22 sc op μ₁ μ₂ m₁ s₂m := by
  rw [F21_def, F22_def, lambda1Two_def, lambda21Two_def, lambda22Two_def]
  exact positionCurv_gt_lt_aux h₁ h₂ op.D₂_pos ((D₂_lt_iff op m₁).mpr (lt_min_iff.mp hDlt).1)
    ((D₂_lt_iff op (μ₂ s₂m)).mpr (lt_min_iff.mp hDlt).2) ((lt_D₂_iff op (μ₂ op.s2In)).mpr hDgt)
    hs2m

/-- Strict ordering `F_{21} < F_{11}` for `r < 1/2` and `D < \min(r_2 m_1, r_2 \mu_2(S_2^m))`
(generalizing `\label{PropF21F11}` to all `S_2^{in} \ge 0` and including `F_{11} = \top`). -/
theorem propF21F11_lt_half (hr : op.r < 1 / 2)
    (hD : op.D < min (op.r₂ * m₁) (op.r₂ * μ₂ s₂m)) :
    F21 sc op μ₁ μ₂ m₁ s₂m < F11 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hDm, hDs⟩ := lt_min_iff.mp hD
  rw [F21_def, F11_def]
  exact Fcurve_strictMono_pair ((lambda1Two_ne_top_iff op h₁).mpr hDm)
    ((lambda21Two_ne_top_iff op h₂).mpr hDs.le) (lambda1Two_lt_lambda1One h₁ hr hDm)
    (lambda21Two_lt_lambda21One_of_lt_half h₂ hr hDs.le)

/-- Strict ordering `F_{11} < F_{21}` for `1/2 < r` and `D < \min(r_1 m_1, r_1 \mu_2(S_2^m))`
(generalizing `\label{PropF21F11}` to all `S_2^{in} \ge 0` and including `F_{21} = \top`). -/
theorem propF21F11_gt_half (hr : 1 / 2 < op.r)
    (hD : op.D < min (op.r₁ * m₁) (op.r₁ * μ₂ s₂m)) :
    F11 sc op μ₁ μ₂ m₁ s₂m < F21 sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨hDm, hDs⟩ := lt_min_iff.mp hD
  rw [F11_def, F21_def]
  exact Fcurve_strictMono_pair ((lambda1One_ne_top_iff op h₁).mpr hDm)
    ((lambda21One_ne_top_iff op h₂).mpr hDs.le) (lambda1One_lt_lambda1Two h₁ hr hDm)
    (lambda21One_lt_lambda21Two_of_gt_half h₂ hr hDs.le)

/-! ## 4. Curve Ordering in `(S_2^{in}, S_1^{in})` -/

private lemma posiCurvDfix_aux {Di : ℝ} (hDi_pos : 0 < Di) (hDm : Di < m₁) (hDp : Di < μ₂ s₂m) :
    ((op.s2In : WithTop ℝ) = lambda21 μ₂ s₂m Di →
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) = lambda1 μ₁ m₁ Di) ∧
    ((op.s2In : WithTop ℝ) = lambda22 μ₂ s₂m Di →
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) = lambda1 μ₁ m₁ Di) ∧
    ((op.s2In : WithTop ℝ) < lambda21 μ₂ s₂m Di →
      lambda1 μ₁ m₁ Di < Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) ∧
        Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) <
          Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di)) ∧
    (lambda21 μ₂ s₂m Di < (op.s2In : WithTop ℝ) ∧ (op.s2In : WithTop ℝ) < lambda22 μ₂ s₂m Di →
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) < lambda1 μ₁ m₁ Di ∧
        lambda1 μ₁ m₁ Di < Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di)) ∧
    (lambda22 μ₂ s₂m Di < (op.s2In : WithTop ℝ) →
      Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda21 μ₂ s₂m Di) <
          Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) ∧
        Fcurve sc op.s2In (lambda1 μ₁ m₁ Di) (lambda22 μ₂ s₂m Di) < lambda1 μ₁ m₁ Di) := by
  have hl1 : lambda1 μ₁ m₁ Di ≠ ⊤ := (lambda1_ne_top_iff h₁).mpr ⟨hDi_pos, hDm⟩
  have hl21 : lambda21 μ₂ s₂m Di ≠ ⊤ := (lambda21_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩
  have hl22 : lambda22 μ₂ s₂m Di ≠ ⊤ := (lambda22_ne_top_iff h₂).mpr ⟨hDi_pos, hDp.le⟩
  have hlt2 := lambda21_lt_lambda22 h₂ hDi_pos hDp
  exact ⟨Fcurve_eq_left_of_right_eq, Fcurve_eq_left_of_right_eq,
    fun h ↦ ⟨(Fcurve_lt_coe_iff hl1 hl21).2.1.mpr h, Fcurve_lt_of_eq_left hl1 hl21 hlt2⟩,
    fun h ↦ ⟨(Fcurve_lt_coe_iff hl1 hl21).1.mpr h.1, (Fcurve_lt_coe_iff hl1 hl22).2.1.mpr h.2⟩,
    fun h ↦ ⟨Fcurve_lt_of_eq_left hl1 hl21 hlt2, (Fcurve_lt_coe_iff hl1 hl22).1.mpr h⟩⟩

/-- Intersections and ordering of `(F_{11}, \lambda_1^1, F_{12})` in `(S_2^{in}, S_1^{in})`. -/
theorem propPosiCurvDfix_one (hDm : op.D < op.r₁ * m₁) (hDs : op.D < op.r₁ * μ₂ s₂m) :
    ((op.s2In : WithTop ℝ) = lambda21One op μ₂ s₂m →
      F11 sc op μ₁ μ₂ m₁ s₂m = lambda1One op μ₁ m₁) ∧
    ((op.s2In : WithTop ℝ) = lambda22One op μ₂ s₂m →
      F12 sc op μ₁ μ₂ m₁ s₂m = lambda1One op μ₁ m₁) ∧
    ((op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m →
      lambda1One op μ₁ m₁ < F11 sc op μ₁ μ₂ m₁ s₂m ∧
        F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m →
      F11 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ ∧
        lambda1One op μ₁ m₁ < F12 sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) →
      F11 sc op μ₁ μ₂ m₁ s₂m < F12 sc op μ₁ μ₂ m₁ s₂m ∧
        F12 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁) := by
  rw [F11_def, F12_def, lambda1One_def, lambda21One_def, lambda22One_def]
  exact posiCurvDfix_aux h₁ h₂ op.D₁_pos ((D₁_lt_iff op m₁).mpr hDm)
    ((D₁_lt_iff op (μ₂ s₂m)).mpr hDs)

/-- Intersections and ordering of `(F_{21}, \lambda_1^2, F_{22})` in `(S_2^{in}, S_1^{in})`
(`\label{PropPosiCurvDfix}`, repaired interval `S_{22}^{in*} < S_2^{in} < S_{24}^{in*}`). -/
theorem propPosiCurvDfix_two (hDm : op.D < op.r₂ * m₁) (hDs : op.D < op.r₂ * μ₂ s₂m) :
    ((op.s2In : WithTop ℝ) = lambda21Two op μ₂ s₂m →
      F21 sc op μ₁ μ₂ m₁ s₂m = lambda1Two op μ₁ m₁) ∧
    ((op.s2In : WithTop ℝ) = lambda22Two op μ₂ s₂m →
      F22 sc op μ₁ μ₂ m₁ s₂m = lambda1Two op μ₁ m₁) ∧
    ((op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m →
      lambda1Two op μ₁ m₁ < F21 sc op μ₁ μ₂ m₁ s₂m ∧
        F21 sc op μ₁ μ₂ m₁ s₂m < F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m →
      F21 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁ ∧
        lambda1Two op μ₁ m₁ < F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) →
      F21 sc op μ₁ μ₂ m₁ s₂m < F22 sc op μ₁ μ₂ m₁ s₂m ∧
        F22 sc op μ₁ μ₂ m₁ s₂m < lambda1Two op μ₁ m₁) := by
  rw [F21_def, F22_def, lambda1Two_def, lambda21Two_def, lambda22Two_def]
  exact posiCurvDfix_aux h₁ h₂ op.D₂_pos ((D₂_lt_iff op m₁).mpr hDm)
    ((D₂_lt_iff op (μ₂ s₂m)).mpr hDs)

/-! ## 5. Positivity of `\phi_1` and `\phi_2` -/

omit h₂ in
private lemma s2In_lt_s2In_add_k2_x12 (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    (op.s2In : WithTop ℝ) < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) :=
  WithTop.coe_lt_coe.mpr (lt_add_of_pos_right op.s2In (mul_pos sc.k₂_pos (x12SolE10_pos h₁ hs1)))

omit h₂ in
/-- Positivity `\phi_1 > 0` for `\lambda_1^1 < S_1^{in}` and `\lambda_2^{21} < S_2^{in}`. -/
theorem lem2D_phi1_pos (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl2 : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m :=
  (zero_lt_phi1_iff sc op μ₁ μ₂ m₁ s₂m).mpr (hl2.trans (s2In_lt_s2In_add_k2_x12 h₁ hs1))

omit h₂ in
/-- Positivity `\phi_2 > 0` for `\lambda_1^1 < S_1^{in}` and `\lambda_2^{22} < S_2^{in}`. -/
theorem lem2D_phi2_pos (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl2 : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m :=
  (zero_lt_phi2_iff sc op μ₁ μ₂ m₁ s₂m).mpr (hl2.trans (s2In_lt_s2In_add_k2_x12 h₁ hs1))

/-- Positivity `\phi_1 > 0` when `\lambda_1^1 < S_1^{in}`, `D \le r_2 \mu_2(S_2^m)`, and
`S_2^m < S_2^{in}`. -/
theorem lemr3_phi1_pos (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hD : op.D ≤ op.r₂ * μ₂ s₂m) (hs2m : s₂m < op.s2In) :
    (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m := by
  have h21 : lambda21Two op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
    rw [lambda21Two_def]; exact lambda21_le_s2m h₂ op.D₂_pos ((D₂_le_iff op (μ₂ s₂m)).mpr hD)
  exact lem2D_phi1_pos h₁ hs1 (h21.trans_lt (WithTop.coe_lt_coe.mpr hs2m))

/-- Positivity `\phi_2 > 0` when `\lambda_1^1 < S_1^{in}`, `D_2^* < D \le r_2 \mu_2(S_2^m)`, and
`S_2^m < S_2^{in}`. -/
theorem lemr3_phi2_pos (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hD : op.D ≤ op.r₂ * μ₂ s₂m) (hs2m : s₂m < op.s2In) (hD2 : op.r₂ * μ₂ op.s2In < op.D) :
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m := by
  have hnot : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m ∨
      lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
    rw [lambda21Two_def, lambda22Two_def]
    exact (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₂_pos).mp
      ((lt_D₂_iff op (μ₂ op.s2In)).mpr hD2)
  have h21 : lambda21Two op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
    rw [lambda21Two_def]; exact lambda21_le_s2m h₂ op.D₂_pos ((D₂_le_iff op (μ₂ s₂m)).mpr hD)
  have h22 : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
    rcases hnot with hlt | hgt
    · exact False.elim (hlt.not_ge (h21.trans (WithTop.coe_le_coe.mpr hs2m.le)))
    · exact hgt
  exact lem2D_phi2_pos h₁ hs1 h22

omit h₂ in
/-- Positivity `\phi_2 > 0` whenever `\max(\lambda_1^1, F_{22}) < S_1^{in}`. -/
theorem zero_lt_phi2_of_max_F22_lambda1One_lt (hs1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF22 : F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) :
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m := by
  rcases lt_or_ge (lambda22Two op μ₂ s₂m) (op.s2In : WithTop ℝ) with hlt | hge
  · exact lem2D_phi2_pos h₁ hs1 hlt
  · rw [F22_def] at hF22
    obtain ⟨hl12_ne, hl22_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF22)
    obtain ⟨l₁₂, hl₁₂⟩ := WithTop.ne_top_iff_exists.mp hl12_ne
    obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp hl22_ne
    have hs2In_le : op.s2In ≤ l₂₂ := by rw [← WithTop.coe_le_coe, hl₂₂]; exact hge
    have hF_real : l₁₂ + (sc.k₁ / sc.k₂) * (l₂₂ - op.s2In) < op.s1In := by
      rw [← hl₁₂, ← hl₂₂, Fcurve_coe_coe, WithTop.coe_lt_coe] at hF22; exact hF22
    have hl12_lt : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
      have : 0 ≤ (sc.k₁ / sc.k₂) * (l₂₂ - op.s2In) :=
        mul_nonneg (div_pos sc.k₁_pos sc.k₂_pos).le (sub_nonneg.mpr hs2In_le)
      rw [← hl₁₂, WithTop.coe_lt_coe]; linarith
    have hx_lt := sub_lambda1Two_div_lt_x12SolE10 (sc := sc) h₁ hs1 hl12_lt
    rw [← hl₁₂, WithTop.untopD_coe, div_lt_iff₀ sc.k₁_pos] at hx_lt
    have hscaled : sc.k₂ * l₁₂ + sc.k₁ * (l₂₂ - op.s2In) < sc.k₂ * op.s1In := by
      have heq : sc.k₂ * (l₁₂ + (sc.k₁ / sc.k₂) * (l₂₂ - op.s2In)) =
          sc.k₂ * l₁₂ + sc.k₁ * (l₂₂ - op.s2In) := by field_simp [sc.k₂_ne_zero]
      linarith [mul_lt_mul_of_pos_left hF_real sc.k₂_pos]
    have h3 : sc.k₁ * (l₂₂ - op.s2In) < sc.k₁ * (sc.k₂ * x12SolE10 sc op μ₁ m₁) := by
      linarith [mul_lt_mul_of_pos_left hx_lt sc.k₂_pos]
    rw [zero_lt_phi2_iff, ← hl₂₂, WithTop.coe_lt_coe]
    linarith [(mul_lt_mul_iff_right₀ sc.k₁_pos).mp h3]

end GrowthBoth

end Papers.arxiv_2408_04984
