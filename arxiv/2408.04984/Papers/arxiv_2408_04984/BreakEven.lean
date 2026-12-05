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
public import Papers.arxiv_2408_04984.Defs

/-!
# Break-Even Substrate Concentrations in Extended Real Arithmetic

Defines the break-even substrate concentrations `\lambda_1^i(D, r)` (`i = 1, 2`) and
`\lambda_2^{ij}(D, r)` (`i, j = 1, 2`) in `WithTop ℝ` (`+∞` outside the positive growth window),
together with monotonicity, peak inequalities, derivative signs, and universal order equivalences
for all `s ≥ 0` and `D_i > 0`.

## Main declarations

* `lambda1`, `lambda1One`, `lambda1Two`: monotonic break-even concentrations `\lambda_1^i` in
  `WithTop ℝ`, with `lambda1_strictMono`, `lambda1_monotoneOn`, and universal order equivalences
  `lt_lambda1_iff_apply_lt`, `lambda1_lt_iff_apply_gt`, `le_lambda1_iff_apply_le`,
  `lambda1_le_iff_apply_ge`, and `apply_eq_iff_eq_lambda1`.
* `lambda21`, `lambda22`, `lambda21One`, `lambda22One`, `lambda21Two`, `lambda22Two`: inhibited
  break-even concentrations `\lambda_2^{i1} \le \lambda_2^{i2}` in `WithTop ℝ`, with strict
  monotonicity/antitonicity on `(0, \mu_2(S_2^m)]`, derivative signs away from the peak `S_2^m`,
  and universal interval-membership equivalences `lt_apply_iff_btwn_lambda2`,
  `apply_lt_iff_not_mem_lambda2`, `le_apply_iff_mem_Icc_lambda2`, `apply_le_iff_lambda2`,
  `notMem_Icc_lambda2_iff_apply_lt`, and `apply_eq_iff_eq_lambda2`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984`:

* Section `\label{SecExisMulti}` (`HFH-24-08-09.tex`):
  * `\label{TabFunc1}`: `lambda1`, `lambda1One`, `lambda1Two`, `lambda21`, `lambda22`,
    `lambda21One`, `lambda22One`, `lambda21Two`, `lambda22Two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Monotonic Break-Even Concentration `\lambda_1` -/

/-- Break-even substrate concentration `\lambda_1` in `WithTop ℝ`: `⊤` when `¬ (0 < Di ∧ Di < m₁)`,
and the unique `s > 0` satisfying `μ₁ s = Di` otherwise. -/
noncomputable def lambda1 (μ₁ : ℝ → ℝ) (m₁ Di : ℝ) : WithTop ℝ := by
  classical
  exact if h : (0 < Di ∧ Di < m₁) ∧ ∃ s : ℝ, 0 < s ∧ μ₁ s = Di then
    (Classical.choose h.2 : ℝ)
  else
    ⊤

theorem lambda1_def (μ₁ : ℝ → ℝ) (m₁ Di : ℝ) :
    lambda1 μ₁ m₁ Di = by
      classical
      exact if h : (0 < Di ∧ Di < m₁) ∧ ∃ s : ℝ, 0 < s ∧ μ₁ s = Di then
        (Classical.choose h.2 : ℝ)
      else ⊤ := rfl

@[simp]
theorem lambda1_pos (μ₁ : ℝ → ℝ) (m₁ Di : ℝ) : (0 : WithTop ℝ) < lambda1 μ₁ m₁ Di := by
  classical
  rw [lambda1_def]
  split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (Classical.choose_spec h.2).1
  · exact WithTop.coe_lt_top 0

@[simp]
theorem lambda1_ne_zero (μ₁ : ℝ → ℝ) (m₁ Di : ℝ) : lambda1 μ₁ m₁ Di ≠ 0 :=
  (lambda1_pos μ₁ m₁ Di).ne'

theorem lambda1_eq_top_of_not (μ₁ : ℝ → ℝ) {m₁ Di : ℝ} (h : ¬ (0 < Di ∧ Di < m₁)) :
    lambda1 μ₁ m₁ Di = ⊤ := by
  classical
  rw [lambda1_def, dite_eq_right (fun h' ↦ (h h'.1).elim)]

@[simp]
theorem lambda1_eq_top_of_ge (μ₁ : ℝ → ℝ) {m₁ Di : ℝ} (h : m₁ ≤ Di) :
    lambda1 μ₁ m₁ Di = ⊤ :=
  lambda1_eq_top_of_not μ₁ fun h' ↦ not_lt_of_ge h h'.2

@[simp]
theorem lambda1_eq_top_of_le_zero (μ₁ : ℝ → ℝ) {m₁ Di : ℝ} (h : Di ≤ 0) :
    lambda1 μ₁ m₁ Di = ⊤ :=
  lambda1_eq_top_of_not μ₁ fun h' ↦ not_lt_of_ge h h'.1

theorem pos_of_lambda1_eq_coe {μ₁ : ℝ → ℝ} {m₁ Di s : ℝ}
    (h : lambda1 μ₁ m₁ Di = (s : WithTop ℝ)) : 0 < s := by
  have hpos : (0 : WithTop ℝ) < (s : WithTop ℝ) := h ▸ lambda1_pos μ₁ m₁ Di
  exact WithTop.coe_lt_coe.mp hpos

section Lambda1Mono

variable {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
include h₁

/-- Equivalence between `lambda1 μ₁ m₁ Di = s` and `0 < s ∧ μ₁ s = Di`. -/
theorem lambda1_coe_eq_iff {Di s : ℝ} :
    lambda1 μ₁ m₁ Di = (s : WithTop ℝ) ↔ 0 < s ∧ μ₁ s = Di := by
  classical
  rw [lambda1_def]
  constructor
  · intro heq
    split_ifs at heq with h
    · obtain ⟨hs, hμ⟩ := Classical.choose_spec h.2
      rw [WithTop.coe_eq_coe] at heq
      exact heq ▸ ⟨hs, hμ⟩
    · exact (WithTop.top_ne_coe heq).elim
  · rintro ⟨hs, hμ⟩
    have hDi : 0 < Di := hμ ▸ h₁.pos_of_pos hs
    have hm : Di < m₁ := hμ ▸ h₁.lt_limit hs.le
    have hcond : (0 < Di ∧ Di < m₁) ∧ ∃ t : ℝ, 0 < t ∧ μ₁ t = Di := ⟨⟨hDi, hm⟩, s, hs, hμ⟩
    rw [dite_eq_left hcond, WithTop.coe_eq_coe]
    obtain ⟨ht, htμ⟩ := Classical.choose_spec hcond.2
    exact h₁.strictMonoOn.injOn ht.le hs.le (htμ.trans hμ.symm)

/-- For `s > 0`, `μ₁ s = Di` holds if and only if `(s : WithTop ℝ) = lambda1 μ₁ m₁ Di`. -/
theorem apply_eq_iff_eq_lambda1 {Di s : ℝ} (hs : 0 < s) :
    μ₁ s = Di ↔ (s : WithTop ℝ) = lambda1 μ₁ m₁ Di := by
  rw [eq_comm (a := (s : WithTop ℝ)), lambda1_coe_eq_iff h₁, and_iff_right hs]

theorem lambda1_eq_top_iff {Di : ℝ} : lambda1 μ₁ m₁ Di = ⊤ ↔ ¬ (0 < Di ∧ Di < m₁) := by
  classical
  rw [lambda1_def]
  constructor
  · intro heq hDi
    obtain ⟨s, ⟨hs0, hsμ⟩, _⟩ := h₁.exists_unique_eq_of_mem_Ico hDi.1.le hDi.2
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦ by
      rw [← h0, h₁.apply_zero] at hsμ; exact hDi.1.ne hsμ
    have hcond : (0 < Di ∧ Di < m₁) ∧ ∃ t : ℝ, 0 < t ∧ μ₁ t = Di := ⟨hDi, s, hs_pos, hsμ⟩
    rw [dite_eq_left hcond] at heq
    exact WithTop.coe_ne_top heq
  · exact lambda1_eq_top_of_not μ₁

theorem lambda1_ne_top_iff {Di : ℝ} : lambda1 μ₁ m₁ Di ≠ ⊤ ↔ 0 < Di ∧ Di < m₁ :=
  (lambda1_eq_top_iff h₁).not.trans not_not

theorem lambda1_eq_coe_untop {Di : ℝ} (hne : lambda1 μ₁ m₁ Di ≠ ⊤) :
    0 < (lambda1 μ₁ m₁ Di).untop hne ∧ μ₁ ((lambda1 μ₁ m₁ Di).untop hne) = Di :=
  (lambda1_coe_eq_iff h₁).mp (WithTop.coe_untop _ hne).symm

/-- Strict monotonicity of `lambda1 μ₁ m₁` on `(0, m₁)`. -/
theorem lambda1_strictMono : StrictMonoOn (lambda1 μ₁ m₁) (Ioo 0 m₁) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have h1 := (lambda1_ne_top_iff h₁).mpr hd₁
  have h2 := (lambda1_ne_top_iff h₁).mpr hd₂
  obtain ⟨hs₁, hμ₁⟩ := lambda1_eq_coe_untop h₁ h1
  obtain ⟨hs₂, hμ₂⟩ := lambda1_eq_coe_untop h₁ h2
  rw [← WithTop.coe_untop _ h1, ← WithTop.coe_untop _ h2, WithTop.coe_lt_coe]
  by_contra hle
  have hle' : (lambda1 μ₁ m₁ d₂).untop h2 ≤ (lambda1 μ₁ m₁ d₁).untop h1 := not_lt.mp hle
  have := h₁.strictMonoOn.monotoneOn hs₂.le hs₁.le hle'
  linarith

/-- Monotonicity of `lambda1 μ₁ m₁` on `(0, ∞)` with values in `WithTop ℝ`. -/
theorem lambda1_monotoneOn : MonotoneOn (lambda1 μ₁ m₁) (Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  by_cases h2 : d₂ < m₁
  · have h1 : d₁ < m₁ := hle.trans_lt h2
    exact (lambda1_strictMono h₁).monotoneOn ⟨hd₁, h1⟩ ⟨hd₂, h2⟩ hle
  · rw [lambda1_eq_top_of_ge μ₁ (not_lt.mp h2)]
    exact le_top

/-- Universal `WithTop ℝ` characterization `(s : WithTop ℝ) < lambda1 μ₁ m₁ Di ↔ μ₁ s < Di`. -/
theorem lt_lambda1_iff_apply_lt {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    (s : WithTop ℝ) < lambda1 μ₁ m₁ Di ↔ μ₁ s < Di := by
  by_cases hlt : Di < m₁
  · have hne := (lambda1_ne_top_iff h₁).mpr ⟨hDi, hlt⟩
    obtain ⟨hl_pos, hl_eq⟩ := lambda1_eq_coe_untop h₁ hne
    rw [← WithTop.coe_untop _ hne, WithTop.coe_lt_coe]
    constructor
    · intro hsl; rw [← hl_eq]; exact h₁.strictMonoOn hs hl_pos.le hsl
    · intro hμ
      by_contra hle
      have := h₁.strictMonoOn.monotoneOn hl_pos.le hs (not_lt.mp hle)
      linarith
  · rw [lambda1_eq_top_of_ge μ₁ (not_lt.mp hlt)]
    exact iff_of_true (WithTop.coe_lt_top s) ((h₁.lt_limit hs).trans_le (not_lt.mp hlt))

/-- Universal `WithTop ℝ` characterization `lambda1 μ₁ m₁ Di < (s : WithTop ℝ) ↔ Di < μ₁ s`. -/
theorem lambda1_lt_iff_apply_gt {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    lambda1 μ₁ m₁ Di < (s : WithTop ℝ) ↔ Di < μ₁ s := by
  by_cases hlt : Di < m₁
  · have hne := (lambda1_ne_top_iff h₁).mpr ⟨hDi, hlt⟩
    obtain ⟨hl_pos, hl_eq⟩ := lambda1_eq_coe_untop h₁ hne
    rw [← WithTop.coe_untop _ hne, WithTop.coe_lt_coe]
    constructor
    · intro hls; rw [← hl_eq]; exact h₁.strictMonoOn hl_pos.le hs hls
    · intro hμ
      by_contra hle
      have := h₁.strictMonoOn.monotoneOn hs hl_pos.le (not_lt.mp hle)
      linarith
  · rw [lambda1_eq_top_of_ge μ₁ (not_lt.mp hlt)]
    exact iff_of_false (not_top_lt) (not_lt_of_ge ((h₁.lt_limit hs).le.trans (not_lt.mp hlt)))

theorem le_lambda1_iff_apply_le {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    (s : WithTop ℝ) ≤ lambda1 μ₁ m₁ Di ↔ μ₁ s ≤ Di := by
  rw [← not_lt, ← not_lt, lambda1_lt_iff_apply_gt h₁ hs hDi]

theorem lambda1_le_iff_apply_ge {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    lambda1 μ₁ m₁ Di ≤ (s : WithTop ℝ) ↔ Di ≤ μ₁ s := by
  rw [← not_lt, ← not_lt, lt_lambda1_iff_apply_lt h₁ hs hDi]

end Lambda1Mono

/-- First-chemostat break-even concentration `\lambda_1^1(D, r)` in `WithTop ℝ`. -/
noncomputable def lambda1One (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) : WithTop ℝ :=
  lambda1 μ₁ m₁ op.D₁

/-- Second-chemostat break-even concentration `\lambda_1^2(D, r)` in `WithTop ℝ`. -/
noncomputable def lambda1Two (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) : WithTop ℝ :=
  lambda1 μ₁ m₁ op.D₂

theorem lambda1One_def (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    lambda1One op μ₁ m₁ = lambda1 μ₁ m₁ op.D₁ := rfl

theorem lambda1Two_def (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    lambda1Two op μ₁ m₁ = lambda1 μ₁ m₁ op.D₂ := rfl

section Lambda1Pair

variable (op : SerialOpParams) {μ₁ : ℝ → ℝ} {m₁ : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
include h₁

theorem lambda1One_eq_top_iff : lambda1One op μ₁ m₁ = ⊤ ↔ op.r₁ * m₁ ≤ op.D := by
  rw [lambda1One_def, lambda1_eq_top_iff h₁, not_and_or, not_lt, not_lt]
  simp only [op.D₁_pos.not_ge, false_or]
  rw [SerialOpParams.D₁_def, le_div_iff₀ op.r₁_pos, mul_comm m₁ op.r₁]

theorem lambda1One_ne_top_iff : lambda1One op μ₁ m₁ ≠ ⊤ ↔ op.D < op.r₁ * m₁ := by
  rw [ne_eq, lambda1One_eq_top_iff op h₁, not_le]

theorem lambda1Two_eq_top_iff : lambda1Two op μ₁ m₁ = ⊤ ↔ op.r₂ * m₁ ≤ op.D := by
  rw [lambda1Two_def, lambda1_eq_top_iff h₁, not_and_or, not_lt, not_lt]
  simp only [op.D₂_pos.not_ge, false_or]
  rw [SerialOpParams.D₂_def, le_div_iff₀ op.r₂_pos, mul_comm m₁ op.r₂]

theorem lambda1Two_ne_top_iff : lambda1Two op μ₁ m₁ ≠ ⊤ ↔ op.D < op.r₂ * m₁ := by
  rw [ne_eq, lambda1Two_eq_top_iff op h₁, not_le]

end Lambda1Pair

/-! ## 2. Inhibited Break-Even Concentrations `\lambda_2^{ij}` -/

/-- Lower inhibited break-even concentration `\lambda_2^{i1}` in `WithTop ℝ`: `⊤` when
`¬ (0 < Di ∧ Di ≤ μ₂ s₂m)`, and the unique `s ∈ (0, s₂m]` with `μ₂ s = Di` otherwise. -/
noncomputable def lambda21 (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) : WithTop ℝ := by
  classical
  exact if h : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ s ∈ Ioc 0 s₂m, μ₂ s = Di then
    (Classical.choose h.2 : ℝ)
  else
    ⊤

/-- Upper inhibited break-even concentration `\lambda_2^{i2}` in `WithTop ℝ`: `⊤` when
`¬ (0 < Di ∧ Di ≤ μ₂ s₂m)`, and the unique `s ∈ [s₂m, ∞)` with `μ₂ s = Di` otherwise. -/
noncomputable def lambda22 (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) : WithTop ℝ := by
  classical
  exact if h : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ s ∈ Ici s₂m, μ₂ s = Di then
    (Classical.choose h.2 : ℝ)
  else
    ⊤

theorem lambda21_def (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) :
    lambda21 μ₂ s₂m Di = by
      classical
      exact if h : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ s ∈ Ioc 0 s₂m, μ₂ s = Di then
        (Classical.choose h.2 : ℝ)
      else ⊤ := rfl

theorem lambda22_def (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) :
    lambda22 μ₂ s₂m Di = by
      classical
      exact if h : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ s ∈ Ici s₂m, μ₂ s = Di then
        (Classical.choose h.2 : ℝ)
      else ⊤ := rfl

@[simp]
theorem lambda21_pos (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) : (0 : WithTop ℝ) < lambda21 μ₂ s₂m Di := by
  classical
  rw [lambda21_def]
  split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (Classical.choose_spec h.2).1.1
  · exact WithTop.coe_lt_top 0

@[simp]
theorem lambda21_ne_zero (μ₂ : ℝ → ℝ) (s₂m Di : ℝ) : lambda21 μ₂ s₂m Di ≠ 0 :=
  (lambda21_pos μ₂ s₂m Di).ne'

@[simp]
theorem lambda22_pos {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) (Di : ℝ) :
    (0 : WithTop ℝ) < lambda22 μ₂ s₂m Di := by
  classical
  rw [lambda22_def]
  split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (h₂.s₂m_pos.trans_le (Classical.choose_spec h.2).1)
  · exact WithTop.coe_lt_top 0

@[simp]
theorem lambda22_ne_zero {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m) (Di : ℝ) :
    lambda22 μ₂ s₂m Di ≠ 0 :=
  (lambda22_pos h₂ Di).ne'

theorem pos_of_lambda21_eq_coe {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ}
    (h : lambda21 μ₂ s₂m Di = (s : WithTop ℝ)) : 0 < s := by
  have hpos : (0 : WithTop ℝ) < (s : WithTop ℝ) := h ▸ lambda21_pos μ₂ s₂m Di
  exact WithTop.coe_lt_coe.mp hpos

theorem pos_of_lambda22_eq_coe {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (h : lambda22 μ₂ s₂m Di = (s : WithTop ℝ)) : 0 < s := by
  have hpos : (0 : WithTop ℝ) < (s : WithTop ℝ) := h ▸ lambda22_pos h₂ Di
  exact WithTop.coe_lt_coe.mp hpos

theorem lambda21_eq_top_of_not (μ₂ : ℝ → ℝ) {s₂m Di : ℝ} (h : ¬ (0 < Di ∧ Di ≤ μ₂ s₂m)) :
    lambda21 μ₂ s₂m Di = ⊤ := by
  classical
  rw [lambda21_def, dite_eq_right (fun h' ↦ (h h'.1).elim)]

theorem lambda22_eq_top_of_not (μ₂ : ℝ → ℝ) {s₂m Di : ℝ} (h : ¬ (0 < Di ∧ Di ≤ μ₂ s₂m)) :
    lambda22 μ₂ s₂m Di = ⊤ := by
  classical
  rw [lambda22_def, dite_eq_right (fun h' ↦ (h h'.1).elim)]

section Lambda2Inhibited

variable {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₂

/-- Equivalence between `lambda21 μ₂ s₂m Di = s` and `s ∈ (0, s₂m] ∧ μ₂ s = Di`. -/
theorem lambda21_coe_eq_iff {Di s : ℝ} :
    lambda21 μ₂ s₂m Di = (s : WithTop ℝ) ↔ s ∈ Ioc 0 s₂m ∧ μ₂ s = Di := by
  classical
  rw [lambda21_def]
  constructor
  · intro heq
    split_ifs at heq with h
    · obtain ⟨hs, hμ⟩ := Classical.choose_spec h.2
      rw [WithTop.coe_eq_coe] at heq
      exact heq ▸ ⟨hs, hμ⟩
    · exact (WithTop.top_ne_coe heq).elim
  · rintro ⟨⟨hs0, hsm⟩, hμ⟩
    have hDi : 0 < Di := hμ ▸ h₂.pos_of_pos hs0
    have hm : Di ≤ μ₂ s₂m := hμ ▸ h₂.le_peak hs0.le
    have hcond : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ t ∈ Ioc 0 s₂m, μ₂ t = Di :=
      ⟨⟨hDi, hm⟩, s, ⟨hs0, hsm⟩, hμ⟩
    rw [dite_eq_left hcond, WithTop.coe_eq_coe]
    obtain ⟨⟨ht0, htm⟩, htμ⟩ := Classical.choose_spec hcond.2
    exact h₂.strictMonoOn_Icc.injOn ⟨ht0.le, htm⟩ ⟨hs0.le, hsm⟩ (htμ.trans hμ.symm)

/-- Equivalence between `lambda22 μ₂ s₂m Di = s` and `s ∈ [s₂m, ∞) ∧ μ₂ s = Di`. -/
theorem lambda22_coe_eq_iff {Di s : ℝ} :
    lambda22 μ₂ s₂m Di = (s : WithTop ℝ) ↔ s ∈ Ici s₂m ∧ μ₂ s = Di := by
  classical
  rw [lambda22_def]
  constructor
  · intro heq
    split_ifs at heq with h
    · obtain ⟨hs, hμ⟩ := Classical.choose_spec h.2
      rw [WithTop.coe_eq_coe] at heq
      exact heq ▸ ⟨hs, hμ⟩
    · exact (WithTop.top_ne_coe heq).elim
  · rintro ⟨hsm, hμ⟩
    have hs0 : 0 < s := h₂.s₂m_pos.trans_le hsm
    have hDi : 0 < Di := hμ ▸ h₂.pos_of_pos hs0
    have hm : Di ≤ μ₂ s₂m := hμ ▸ h₂.le_peak hs0.le
    have hcond : (0 < Di ∧ Di ≤ μ₂ s₂m) ∧ ∃ t ∈ Ici s₂m, μ₂ t = Di := ⟨⟨hDi, hm⟩, s, hsm, hμ⟩
    rw [dite_eq_left hcond, WithTop.coe_eq_coe]
    obtain ⟨htm, htμ⟩ := Classical.choose_spec hcond.2
    exact h₂.strictAntiOn_Ici.injOn htm hsm (htμ.trans hμ.symm)

/-- For `s > 0`, `μ₂ s = Di` iff `(s : WithTop ℝ) = lambda21 μ₂ s₂m Di` or `lambda22 μ₂ s₂m Di`. -/
theorem apply_eq_iff_eq_lambda2 {Di s : ℝ} (hs : 0 < s) :
    μ₂ s = Di ↔ (s : WithTop ℝ) = lambda21 μ₂ s₂m Di ∨ (s : WithTop ℝ) = lambda22 μ₂ s₂m Di := by
  rw [eq_comm (a := (s : WithTop ℝ)), eq_comm (a := (s : WithTop ℝ)),
    lambda21_coe_eq_iff h₂, lambda22_coe_eq_iff h₂]
  constructor
  · intro hμ
    rcases le_total s s₂m with hle | hge
    · left; exact ⟨⟨hs, hle⟩, hμ⟩
    · right; exact ⟨hge, hμ⟩
  · rintro (⟨_, hμ⟩ | ⟨_, hμ⟩) <;> exact hμ

private lemma exists_lambda2_roots {Di : ℝ} (h0 : 0 < Di) (hm : Di ≤ μ₂ s₂m) :
    (∃ s ∈ Ioc 0 s₂m, μ₂ s = Di) ∧ ∃ s ∈ Ici s₂m, μ₂ s = Di := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact ⟨⟨s₂m, ⟨h₂.s₂m_pos, le_rfl⟩, rfl⟩, ⟨s₂m, le_rfl, rfl⟩⟩
  · obtain ⟨⟨s₁, hs₁, -⟩, ⟨s₂, hs₂, -⟩⟩ := h₂.exists_unique_pair_of_mem_Ioo h0 hlt
    exact ⟨⟨s₁, ⟨hs₁.1.1, hs₁.1.2.le⟩, hs₁.2⟩, ⟨s₂, hs₂.1.le, hs₂.2⟩⟩

theorem lambda21_eq_top_iff {Di : ℝ} : lambda21 μ₂ s₂m Di = ⊤ ↔ ¬ (0 < Di ∧ Di ≤ μ₂ s₂m) := by
  classical
  rw [lambda21_def]
  constructor
  · intro heq hDi
    obtain ⟨hs, _⟩ := exists_lambda2_roots h₂ hDi.1 hDi.2
    rw [dite_eq_left ⟨hDi, hs⟩] at heq
    exact WithTop.coe_ne_top heq
  · exact lambda21_eq_top_of_not μ₂

theorem lambda22_eq_top_iff {Di : ℝ} : lambda22 μ₂ s₂m Di = ⊤ ↔ ¬ (0 < Di ∧ Di ≤ μ₂ s₂m) := by
  classical
  rw [lambda22_def]
  constructor
  · intro heq hDi
    obtain ⟨_, hs⟩ := exists_lambda2_roots h₂ hDi.1 hDi.2
    rw [dite_eq_left ⟨hDi, hs⟩] at heq
    exact WithTop.coe_ne_top heq
  · exact lambda22_eq_top_of_not μ₂

theorem lambda21_ne_top_iff {Di : ℝ} : lambda21 μ₂ s₂m Di ≠ ⊤ ↔ 0 < Di ∧ Di ≤ μ₂ s₂m :=
  (lambda21_eq_top_iff h₂).not.trans not_not

theorem lambda22_ne_top_iff {Di : ℝ} : lambda22 μ₂ s₂m Di ≠ ⊤ ↔ 0 < Di ∧ Di ≤ μ₂ s₂m :=
  (lambda22_eq_top_iff h₂).not.trans not_not

theorem lambda21_eq_coe_untop {Di : ℝ} (hne : lambda21 μ₂ s₂m Di ≠ ⊤) :
    (lambda21 μ₂ s₂m Di).untop hne ∈ Ioc 0 s₂m ∧ μ₂ ((lambda21 μ₂ s₂m Di).untop hne) = Di :=
  (lambda21_coe_eq_iff h₂).mp (WithTop.coe_untop _ hne).symm

theorem lambda22_eq_coe_untop {Di : ℝ} (hne : lambda22 μ₂ s₂m Di ≠ ⊤) :
    (lambda22 μ₂ s₂m Di).untop hne ∈ Ici s₂m ∧ μ₂ ((lambda22 μ₂ s₂m Di).untop hne) = Di :=
  (lambda22_coe_eq_iff h₂).mp (WithTop.coe_untop _ hne).symm

theorem lambda21_eq_s2m : lambda21 μ₂ s₂m (μ₂ s₂m) = (s₂m : WithTop ℝ) :=
  (lambda21_coe_eq_iff h₂).mpr ⟨⟨h₂.s₂m_pos, le_rfl⟩, rfl⟩

theorem lambda22_eq_s2m : lambda22 μ₂ s₂m (μ₂ s₂m) = (s₂m : WithTop ℝ) :=
  (lambda22_coe_eq_iff h₂).mpr ⟨le_rfl, rfl⟩

theorem lambda21_lt_s2m {Di : ℝ} (h0 : 0 < Di) (hm : Di < μ₂ s₂m) :
    lambda21 μ₂ s₂m Di < (s₂m : WithTop ℝ) := by
  have hne := (lambda21_ne_top_iff h₂).mpr ⟨h0, hm.le⟩
  obtain ⟨⟨_, hle⟩, hμ⟩ := lambda21_eq_coe_untop h₂ hne
  rw [← WithTop.coe_untop _ hne, WithTop.coe_lt_coe]
  exact lt_of_le_of_ne hle fun heq ↦ hm.ne (hμ.symm.trans (congrArg μ₂ heq))

theorem s2m_lt_lambda22 {Di : ℝ} (h0 : 0 < Di) (hm : Di < μ₂ s₂m) :
    (s₂m : WithTop ℝ) < lambda22 μ₂ s₂m Di := by
  have hne := (lambda22_ne_top_iff h₂).mpr ⟨h0, hm.le⟩
  obtain ⟨hle, hμ⟩ := lambda22_eq_coe_untop h₂ hne
  rw [← WithTop.coe_untop _ hne, WithTop.coe_lt_coe]
  exact lt_of_le_of_ne hle fun heq ↦ hm.ne (hμ.symm.trans (congrArg μ₂ heq.symm))

theorem lambda21_le_s2m {Di : ℝ} (h0 : 0 < Di) (hm : Di ≤ μ₂ s₂m) :
    lambda21 μ₂ s₂m Di ≤ (s₂m : WithTop ℝ) := by
  rcases hm.eq_or_lt with rfl | hlt
  · rw [lambda21_eq_s2m h₂]
  · exact (lambda21_lt_s2m h₂ h0 hlt).le

theorem s2m_le_lambda22 {Di : ℝ} (h0 : 0 < Di) (hm : Di ≤ μ₂ s₂m) :
    (s₂m : WithTop ℝ) ≤ lambda22 μ₂ s₂m Di := by
  rcases hm.eq_or_lt with rfl | hlt
  · rw [lambda22_eq_s2m h₂]
  · exact (s2m_lt_lambda22 h₂ h0 hlt).le

theorem lambda21_lt_lambda22 {Di : ℝ} (h0 : 0 < Di) (hm : Di < μ₂ s₂m) :
    lambda21 μ₂ s₂m Di < lambda22 μ₂ s₂m Di :=
  (lambda21_lt_s2m h₂ h0 hm).trans (s2m_lt_lambda22 h₂ h0 hm)

theorem lambda21_le_lambda22 (Di : ℝ) : lambda21 μ₂ s₂m Di ≤ lambda22 μ₂ s₂m Di := by
  by_cases hDi : 0 < Di ∧ Di ≤ μ₂ s₂m
  · exact (lambda21_le_s2m h₂ hDi.1 hDi.2).trans (s2m_le_lambda22 h₂ hDi.1 hDi.2)
  · rw [lambda22_eq_top_of_not μ₂ hDi]; exact le_top

/-- When `Di < μ₂ s₂m` and `lambda21 μ₂ s₂m Di = s`, `μ₂'(s) > 0`. -/
theorem deriv_pos_of_lambda21_eq_coe {Di s : ℝ} (hDi : Di < μ₂ s₂m)
    (h : lambda21 μ₂ s₂m Di = (s : WithTop ℝ)) : 0 < deriv μ₂ s := by
  obtain ⟨⟨hs0, hsm⟩, hμ⟩ := (lambda21_coe_eq_iff h₂).mp h
  have hne : s ≠ s₂m := fun heq ↦ hDi.ne (hμ.symm.trans (congrArg μ₂ heq))
  exact h₂.deriv_pos_of_mem_Ioo ⟨hs0, lt_of_le_of_ne hsm hne⟩

/-- When `Di < μ₂ s₂m` and `lambda22 μ₂ s₂m Di = s`, `μ₂'(s) < 0`. -/
theorem deriv_neg_of_lambda22_eq_coe {Di s : ℝ} (hDi : Di < μ₂ s₂m)
    (h : lambda22 μ₂ s₂m Di = (s : WithTop ℝ)) : deriv μ₂ s < 0 := by
  obtain ⟨hsm, hμ⟩ := (lambda22_coe_eq_iff h₂).mp h
  have hne : s₂m ≠ s := fun heq ↦ hDi.ne (hμ.symm.trans (congrArg μ₂ heq.symm))
  exact h₂.deriv_neg_of_gt (lt_of_le_of_ne hsm hne)

/-- Strict monotonicity of `lambda21 μ₂ s₂m` on `(0, μ₂ s₂m]`. -/
theorem lambda21_strictMono : StrictMonoOn (lambda21 μ₂ s₂m) (Ioc 0 (μ₂ s₂m)) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have h1 := (lambda21_ne_top_iff h₂).mpr hd₁
  have h2 := (lambda21_ne_top_iff h₂).mpr hd₂
  obtain ⟨hs₁, hμ₁⟩ := lambda21_eq_coe_untop h₂ h1
  obtain ⟨hs₂, hμ₂⟩ := lambda21_eq_coe_untop h₂ h2
  rw [← WithTop.coe_untop _ h1, ← WithTop.coe_untop _ h2, WithTop.coe_lt_coe]
  by_contra hle
  have := h₂.strictMonoOn_Icc.monotoneOn ⟨hs₂.1.le, hs₂.2⟩ ⟨hs₁.1.le, hs₁.2⟩ (not_lt.mp hle)
  linarith

/-- Strict antitonicity of `lambda22 μ₂ s₂m` on `(0, μ₂ s₂m]`. -/
theorem lambda22_strictAnti : StrictAntiOn (lambda22 μ₂ s₂m) (Ioc 0 (μ₂ s₂m)) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have h1 := (lambda22_ne_top_iff h₂).mpr hd₁
  have h2 := (lambda22_ne_top_iff h₂).mpr hd₂
  obtain ⟨hs₁, hμ₁⟩ := lambda22_eq_coe_untop h₂ h1
  obtain ⟨hs₂, hμ₂⟩ := lambda22_eq_coe_untop h₂ h2
  rw [← WithTop.coe_untop _ h1, ← WithTop.coe_untop _ h2, WithTop.coe_lt_coe]
  by_contra hle
  have := h₂.strictAntiOn_Ici.antitoneOn hs₁ hs₂ (not_lt.mp hle)
  linarith

/-- Universal `WithTop ℝ` characterization of `Di < μ₂ s` for all `s ≥ 0` and `Di > 0`. -/
theorem lt_apply_iff_btwn_lambda2 {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    Di < μ₂ s ↔
      lambda21 μ₂ s₂m Di < (s : WithTop ℝ) ∧ (s : WithTop ℝ) < lambda22 μ₂ s₂m Di := by
  by_cases hlt : Di < μ₂ s₂m
  · have h1 := (lambda21_ne_top_iff h₂).mpr ⟨hDi, hlt.le⟩
    have h2 := (lambda22_ne_top_iff h₂).mpr ⟨hDi, hlt.le⟩
    obtain ⟨hl₁, hμ₁⟩ := lambda21_eq_coe_untop h₂ h1
    obtain ⟨hl₂, hμ₂⟩ := lambda22_eq_coe_untop h₂ h2
    have h1_lt : (lambda21 μ₂ s₂m Di).untop h1 < s₂m :=
      WithTop.coe_lt_coe.mp ((WithTop.coe_untop _ h1).symm ▸ lambda21_lt_s2m h₂ hDi hlt)
    have h2_gt : s₂m < (lambda22 μ₂ s₂m Di).untop h2 :=
      WithTop.coe_lt_coe.mp ((WithTop.coe_untop _ h2).symm ▸ s2m_lt_lambda22 h₂ hDi hlt)
    rw [← WithTop.coe_untop _ h1, ← WithTop.coe_untop _ h2, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    rcases le_total s s₂m with hsm | hms
    · constructor
      · intro hD
        refine ⟨?_, hsm.trans_lt h2_gt⟩
        by_contra hle
        have := h₂.strictMonoOn_Icc.monotoneOn ⟨hs, hsm⟩ ⟨hl₁.1.le, hl₁.2⟩ (not_lt.mp hle)
        linarith
      · intro hb
        rw [← hμ₁]
        exact h₂.strictMonoOn_Icc ⟨hl₁.1.le, hl₁.2⟩ ⟨hs, hsm⟩ hb.1
    · constructor
      · intro hD
        refine ⟨h1_lt.trans_le hms, ?_⟩
        by_contra hle
        have := h₂.strictAntiOn_Ici.antitoneOn hl₂ hms (not_lt.mp hle)
        linarith
      · intro hb
        rw [← hμ₂]
        exact h₂.strictAntiOn_Ici hms hl₂ hb.2
  · have hle : μ₂ s₂m ≤ Di := not_lt.mp hlt
    have hnot : ¬ Di < μ₂ s := not_lt_of_ge ((h₂.le_peak hs).trans hle)
    rcases hle.eq_or_lt with rfl | hgt
    · rw [lambda21_eq_s2m h₂, lambda22_eq_s2m h₂, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
      exact iff_of_false hnot fun ⟨h1, h2⟩ ↦ h1.asymm h2
    · rw [lambda21_eq_top_of_not μ₂ (fun h ↦ hgt.not_ge h.2)]
      exact iff_of_false hnot fun ⟨h1, _⟩ ↦ not_top_lt h1

/-- Universal `WithTop ℝ` characterization of `μ₂ s < Di` for all `s ≥ 0` and `Di > 0`. -/
theorem apply_lt_iff_not_mem_lambda2 {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    μ₂ s < Di ↔
      (s : WithTop ℝ) < lambda21 μ₂ s₂m Di ∨ lambda22 μ₂ s₂m Di < (s : WithTop ℝ) := by
  by_cases hle : Di ≤ μ₂ s₂m
  · have h1 := (lambda21_ne_top_iff h₂).mpr ⟨hDi, hle⟩
    have h2 := (lambda22_ne_top_iff h₂).mpr ⟨hDi, hle⟩
    obtain ⟨hl₁, hμ₁⟩ := lambda21_eq_coe_untop h₂ h1
    obtain ⟨hl₂, hμ₂⟩ := lambda22_eq_coe_untop h₂ h2
    rw [← WithTop.coe_untop _ h1, ← WithTop.coe_untop _ h2, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    rcases le_total s s₂m with hsm | hms
    · constructor
      · intro hlt
        left
        by_contra hge
        have := h₂.strictMonoOn_Icc.monotoneOn ⟨hl₁.1.le, hl₁.2⟩ ⟨hs, hsm⟩ (not_lt.mp hge)
        linarith
      · rintro (hlt | hgt)
        · rw [← hμ₁]; exact h₂.strictMonoOn_Icc ⟨hs, hsm⟩ ⟨hl₁.1.le, hl₁.2⟩ hlt
        · exact False.elim (not_lt_of_ge (hsm.trans hl₂) hgt)
    · constructor
      · intro hlt
        right
        by_contra hge
        have := h₂.strictAntiOn_Ici.antitoneOn hms hl₂ (not_lt.mp hge)
        linarith
      · rintro (hlt | hgt)
        · exact False.elim (not_lt_of_ge (hl₁.2.trans hms) hlt)
        · rw [← hμ₂]; exact h₂.strictAntiOn_Ici hl₂ hms hgt
  · have hgt : μ₂ s₂m < Di := not_le.mp hle
    rw [lambda21_eq_top_of_not μ₂ (fun h ↦ hgt.not_ge h.2)]
    exact iff_of_true ((h₂.le_peak hs).trans_lt hgt) (Or.inl (WithTop.coe_lt_top s))

/-- Universal `WithTop ℝ` characterization of `Di ≤ μ₂ s` for all `s ≥ 0` and `Di > 0`. -/
theorem le_apply_iff_mem_Icc_lambda2 {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    Di ≤ μ₂ s ↔
      lambda21 μ₂ s₂m Di ≤ (s : WithTop ℝ) ∧ (s : WithTop ℝ) ≤ lambda22 μ₂ s₂m Di := by
  rw [← not_lt, apply_lt_iff_not_mem_lambda2 h₂ hs hDi, not_or, not_lt, not_lt]

/-- Universal `WithTop ℝ` characterization of `μ₂ s ≤ Di` for all `s ≥ 0` and `Di > 0`. -/
theorem apply_le_iff_lambda2 {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    μ₂ s ≤ Di ↔
      (s : WithTop ℝ) ≤ lambda21 μ₂ s₂m Di ∨ lambda22 μ₂ s₂m Di ≤ (s : WithTop ℝ) := by
  rw [← not_lt, lt_apply_iff_btwn_lambda2 h₂ hs hDi, not_and_or, not_lt, not_lt]

/-- Characterization of `(s : WithTop ℝ) ∉ [λ₂^{i1}, λ₂^{i2}]` as `μ₂ s < Di`. -/
theorem notMem_Icc_lambda2_iff_apply_lt {s Di : ℝ} (hs : 0 ≤ s) (hDi : 0 < Di) :
    (s : WithTop ℝ) ∉ Icc (lambda21 μ₂ s₂m Di) (lambda22 μ₂ s₂m Di) ↔ μ₂ s < Di := by
  rw [mem_Icc, ← le_apply_iff_mem_Icc_lambda2 h₂ hs hDi, not_le]

end Lambda2Inhibited

/-- Lower first-chemostat inhibited break-even concentration `\lambda_2^{11}(D, r)`. -/
noncomputable def lambda21One (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda21 μ₂ s₂m op.D₁

/-- Upper first-chemostat inhibited break-even concentration `\lambda_2^{12}(D, r)`. -/
noncomputable def lambda22One (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda22 μ₂ s₂m op.D₁

/-- Lower second-chemostat inhibited break-even concentration `\lambda_2^{21}(D, r)`. -/
noncomputable def lambda21Two (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda21 μ₂ s₂m op.D₂

/-- Upper second-chemostat inhibited break-even concentration `\lambda_2^{22}(D, r)`. -/
noncomputable def lambda22Two (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) : WithTop ℝ :=
  lambda22 μ₂ s₂m op.D₂

theorem lambda21One_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    lambda21One op μ₂ s₂m = lambda21 μ₂ s₂m op.D₁ := rfl
theorem lambda22One_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    lambda22One op μ₂ s₂m = lambda22 μ₂ s₂m op.D₁ := rfl
theorem lambda21Two_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    lambda21Two op μ₂ s₂m = lambda21 μ₂ s₂m op.D₂ := rfl
theorem lambda22Two_def (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    lambda22Two op μ₂ s₂m = lambda22 μ₂ s₂m op.D₂ := rfl

section Lambda2Pairs

variable (op : SerialOpParams) {μ₂ : ℝ → ℝ} {s₂m : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₂

theorem lambda21One_eq_top_iff : lambda21One op μ₂ s₂m = ⊤ ↔ op.r₁ * μ₂ s₂m < op.D := by
  rw [lambda21One_def, lambda21_eq_top_iff h₂, not_and_or, not_lt, not_le]
  simp only [op.D₁_pos.not_ge, false_or]
  rw [SerialOpParams.D₁_def, lt_div_iff₀ op.r₁_pos, mul_comm (μ₂ s₂m) op.r₁]

theorem lambda22One_eq_top_iff : lambda22One op μ₂ s₂m = ⊤ ↔ op.r₁ * μ₂ s₂m < op.D := by
  rw [lambda22One_def, lambda22_eq_top_iff h₂, not_and_or, not_lt, not_le]
  simp only [op.D₁_pos.not_ge, false_or]
  rw [SerialOpParams.D₁_def, lt_div_iff₀ op.r₁_pos, mul_comm (μ₂ s₂m) op.r₁]

theorem lambda21Two_eq_top_iff : lambda21Two op μ₂ s₂m = ⊤ ↔ op.r₂ * μ₂ s₂m < op.D := by
  rw [lambda21Two_def, lambda21_eq_top_iff h₂, not_and_or, not_lt, not_le]
  simp only [op.D₂_pos.not_ge, false_or]
  rw [SerialOpParams.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm (μ₂ s₂m) op.r₂]

theorem lambda22Two_eq_top_iff : lambda22Two op μ₂ s₂m = ⊤ ↔ op.r₂ * μ₂ s₂m < op.D := by
  rw [lambda22Two_def, lambda22_eq_top_iff h₂, not_and_or, not_lt, not_le]
  simp only [op.D₂_pos.not_ge, false_or]
  rw [SerialOpParams.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm (μ₂ s₂m) op.r₂]

theorem lambda21One_ne_top_iff : lambda21One op μ₂ s₂m ≠ ⊤ ↔ op.D ≤ op.r₁ * μ₂ s₂m := by
  rw [ne_eq, lambda21One_eq_top_iff op h₂, not_lt]

theorem lambda22One_ne_top_iff : lambda22One op μ₂ s₂m ≠ ⊤ ↔ op.D ≤ op.r₁ * μ₂ s₂m := by
  rw [ne_eq, lambda22One_eq_top_iff op h₂, not_lt]

theorem lambda21Two_ne_top_iff : lambda21Two op μ₂ s₂m ≠ ⊤ ↔ op.D ≤ op.r₂ * μ₂ s₂m := by
  rw [ne_eq, lambda21Two_eq_top_iff op h₂, not_lt]

theorem lambda22Two_ne_top_iff : lambda22Two op μ₂ s₂m ≠ ⊤ ↔ op.D ≤ op.r₂ * μ₂ s₂m := by
  rw [ne_eq, lambda22Two_eq_top_iff op h₂, not_lt]

end Lambda2Pairs

end Papers.arxiv_2408_04984
