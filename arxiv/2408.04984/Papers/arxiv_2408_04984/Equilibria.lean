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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.RootAnalysis
public import Papers.arxiv_2408_04984.SimpleZeros

/-!
# Steady-State 8D-to-4D Equivalence and Upper/Lower 2D Subsystem Equilibria

Formalizes the 8D-to-4D steady-state equivalence (`\label{SecRedModel}`, `\mathcal{F}_{ij}^{kl}`)
and the complete steady-state classifications of the upper and lower 2D subsystems of the serial
two-chemostat AM2 model
(`arXiv:2408.04984v1`, `HFH-24-08-09.tex`) under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Reduced and Serial Steady States (`\label{SecRedModel}`, `\mathcal{F}_{ij}^{kl}`) -/

/-- Reduced 4D steady-state predicate: `x ∈ M` and `am2ReducedField sc op μ₁ μ₂ x = 0`. -/
def IsReducedEq (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (x : State4) : Prop :=
  x ∈ reducedDomainM sc op ∧ am2ReducedField sc op μ₁ μ₂ x = 0

theorem isReducedEq_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    IsReducedEq sc op μ₁ μ₂ x =
      (x ∈ reducedDomainM sc op ∧ am2ReducedField sc op μ₁ μ₂ x = 0) := rfl

@[grind =]
theorem isReducedEq_iff {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {x : State4} :
    IsReducedEq sc op μ₁ μ₂ x ↔
      x ∈ reducedDomainM sc op ∧ am2ReducedField sc op μ₁ μ₂ x = 0 := Iff.rfl

/-- Nonnegative 8D serial steady-state predicate: `ξ ∈ ℝ₊⁸` and `am2SerialField = 0`. -/
def IsSerialEq (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) : Prop :=
  (∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧ am2SerialField sc op μ₁ μ₂ ξ = 0

theorem isSerialEq_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    IsSerialEq sc op μ₁ μ₂ ξ =
      ((∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧ am2SerialField sc op μ₁ μ₂ ξ = 0) := rfl

@[grind =]
theorem isSerialEq_iff {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {ξ : State8} :
    IsSerialEq sc op μ₁ μ₂ ξ ↔
      (∀ i : Fin 8, 0 ≤ ξ.ofLp i) ∧ am2SerialField sc op μ₁ μ₂ ξ = 0 := Iff.rfl

private lemma am2ReducedField_eq_zero_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    am2ReducedField sc op μ₁ μ₂ x = 0 ↔
      (μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x = 0 ∧
      (μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x = 0 ∧
      op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x = 0 ∧
      op.D₂ * (x21R x - x22R x) +
        μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x = 0 := by
  rw [state4_ext_iff]
  simp only [x11R_am2ReducedField, x21R_am2ReducedField, x12R_am2ReducedField,
    x22R_am2ReducedField, x11R_zero, x21R_zero, x12R_zero, x22R_zero]

/-- **8D Steady-State Equivalence (`\label{SecRedModel}`, `\mathcal{F}_{ij}^{kl}`)**: `ξ : State8`
is a nonnegative equilibrium of `am2SerialField` iff `ξ ∈ omegaSet sc op`, `projReduced ξ` is an
equilibrium of `am2ReducedField` on `M`, and `ξ = liftToOmega (projReduced ξ)`. -/
theorem isSerialEq_iff_mem_omegaSet_and_isReducedEq (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ : State8) :
    IsSerialEq sc op μ₁ μ₂ ξ ↔
      ξ ∈ omegaSet sc op ∧ IsReducedEq sc op μ₁ μ₂ (projReduced ξ) ∧
        ξ = liftToOmega sc op (projReduced ξ) := by
  constructor
  · rintro ⟨hnn, h0⟩
    rw [state8_ext_iff] at h0
    simp only [s11_am2SerialField, x11_am2SerialField, s21_am2SerialField, x21_am2SerialField,
      s12_am2SerialField, x12_am2SerialField, s22_am2SerialField, x22_am2SerialField,
      s11_zero, x11_zero, s21_zero, x21_zero, s12_zero, x12_zero, s22_zero, x22_zero] at h0
    rcases h0 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have hmul11 : op.D₁ * (op.s1In - s11 ξ - sc.k₁ * x11 ξ) = 0 := by
      linear_combination h0 + sc.k₁ * h1
    have hz11 : s11 ξ + sc.k₁ * x11 ξ = op.s1In := by
      linarith [(mul_eq_zero.mp hmul11).resolve_left op.D₁_ne_zero]
    have hmul21 : op.D₁ * (op.s2In - s21 ξ - sc.k₃ * x21 ξ + sc.k₂ * x11 ξ) = 0 := by
      linear_combination h2 - sc.k₂ * h1 + sc.k₃ * h3
    have hz21 : s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ = op.s2In := by
      linarith [(mul_eq_zero.mp hmul21).resolve_left op.D₁_ne_zero]
    have hmul12 : op.D₂ * ((s11 ξ + sc.k₁ * x11 ξ) - (s12 ξ + sc.k₁ * x12 ξ)) = 0 := by
      linear_combination h4 + sc.k₁ * h5
    have hz12 : s12 ξ + sc.k₁ * x12 ξ = op.s1In := by
      linarith [(mul_eq_zero.mp hmul12).resolve_left op.D₂_ne_zero]
    have hmul22 : op.D₂ * ((s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ) -
        (s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ)) = 0 := by
      linear_combination h6 - sc.k₂ * h5 + sc.k₃ * h7
    have hz22 : s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ = op.s2In := by
      linarith [(mul_eq_zero.mp hmul22).resolve_left op.D₂_ne_zero]
    have hω : ξ ∈ omegaSet sc op := mem_omegaSet_iff.mpr ⟨hnn, hz11, hz21, hz12, hz22⟩
    have hlift := (liftToOmega_projReduced_of_mem_omegaSet hω).symm
    refine ⟨hω, ⟨(liftToOmega_mem_omegaSet_iff sc op _).mp (hlift ▸ hω), ?_⟩, hlift⟩
    rw [am2ReducedField_eq_zero_iff]
    simp only [x11R_projReduced, x21R_projReduced, x12R_projReduced, x22R_projReduced]
    rw [show op.s1In - sc.k₁ * x11 ξ = s11 ξ by linarith,
      show op.s2In + sc.k₂ * x11 ξ - sc.k₃ * x21 ξ = s21 ξ by linarith,
      show op.s1In - sc.k₁ * x12 ξ = s12 ξ by linarith,
      show op.s2In + sc.k₂ * x12 ξ - sc.k₃ * x22 ξ = s22 ξ by linarith]
    exact ⟨h1, h3, h5, h7⟩
  · rintro ⟨hω, ⟨_, hred⟩, hlift⟩
    refine ⟨(mem_omegaSet_iff.mp hω).1, ?_⟩
    rw [am2ReducedField_eq_zero_iff] at hred; rcases hred with ⟨e0, e1, e2, e3⟩
    rw [hlift, state8_ext_iff]
    simp only [s11_am2SerialField, x11_am2SerialField, s21_am2SerialField, x21_am2SerialField,
      s12_am2SerialField, x12_am2SerialField, s22_am2SerialField, x22_am2SerialField,
      s11_liftToOmega, x11_liftToOmega, s21_liftToOmega, x21_liftToOmega, s12_liftToOmega,
      x12_liftToOmega, s22_liftToOmega, x22_liftToOmega, x11R_projReduced, x21R_projReduced,
      x12R_projReduced, x22R_projReduced, s11_zero, x11_zero, s21_zero, x21_zero, s12_zero,
      x12_zero, s22_zero, x22_zero] at e0 e1 e2 e3 ⊢
    exact ⟨by linear_combination -sc.k₁ * e0, e0, by linear_combination sc.k₂ * e0 - sc.k₃ * e1,
      e1, by linear_combination -sc.k₁ * e2, e2, by linear_combination sc.k₂ * e2 - sc.k₃ * e3, e3⟩

/-- `x : State4` is a reduced steady state iff `liftToOmega sc op x` is a serial steady state. -/
theorem isReducedEq_iff_isSerialEq_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    IsReducedEq sc op μ₁ μ₂ x ↔ IsSerialEq sc op μ₁ μ₂ (liftToOmega sc op x) := by
  rw [isSerialEq_iff_mem_omegaSet_and_isReducedEq, liftToOmega_mem_omegaSet_iff,
    projReduced_liftToOmega]
  exact ⟨fun hx ↦ ⟨hx.1, hx, rfl⟩, fun h ↦ h.2.1⟩

/-! ## 2. Upper 2D Subsystem Equilibria -/

/-- Biologically admissible upper-subsystem domain in `ℝ²`. -/
def upperDomain (sc : StoichCoeffs) (op : SerialOpParams) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ sc.k₁ * p.1 ≤ op.s1In ∧ sc.k₃ * p.2 ≤ op.s2In + sc.k₂ * p.1}

theorem upperDomain_def (sc : StoichCoeffs) (op : SerialOpParams) :
    upperDomain sc op = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ sc.k₁ * p.1 ≤ op.s1In ∧
      sc.k₃ * p.2 ≤ op.s2In + sc.k₂ * p.1} := rfl

@[grind =]
theorem mem_upperDomain_iff {sc : StoichCoeffs} {op : SerialOpParams} {a b : ℝ} :
    (a, b) ∈ upperDomain sc op ↔
      0 ≤ a ∧ 0 ≤ b ∧ sc.k₁ * a ≤ op.s1In ∧ sc.k₃ * b ≤ op.s2In + sc.k₂ * a := Iff.rfl

/-- Steady-state predicate for the upper 2D subsystem. -/
def IsUpperEq (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (a b : ℝ) : Prop :=
  (a, b) ∈ upperDomain sc op ∧
    (μ₁ (op.s1In - sc.k₁ * a) - op.D₁) * a = 0 ∧
    (μ₂ (op.s2In + sc.k₂ * a - sc.k₃ * b) - op.D₁) * b = 0

theorem isUpperEq_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (a b : ℝ) :
    IsUpperEq sc op μ₁ μ₂ a b = ((a, b) ∈ upperDomain sc op ∧
      (μ₁ (op.s1In - sc.k₁ * a) - op.D₁) * a = 0 ∧
      (μ₂ (op.s2In + sc.k₂ * a - sc.k₃ * b) - op.D₁) * b = 0) := rfl

@[grind =]
theorem isUpperEq_iff {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {a b : ℝ} :
    IsUpperEq sc op μ₁ μ₂ a b ↔ (a, b) ∈ upperDomain sc op ∧
      (μ₁ (op.s1In - sc.k₁ * a) - op.D₁) * a = 0 ∧
      (μ₂ (op.s2In + sc.k₂ * a - sc.k₃ * b) - op.D₁) * b = 0 := Iff.rfl

/-- Upper 2D equilibrium `E_{00} = (0, 0)`. -/
def upperE00 : ℝ × ℝ := (0, 0)
/-- Upper 2D equilibrium `E_{10}`. -/
noncomputable def upperE10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    ℝ × ℝ := ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁, 0)
/-- Upper 2D equilibrium `E_{01}`. -/
noncomputable def upperE01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    ℝ × ℝ := (0, (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
/-- Upper 2D equilibrium `E_{02}`. -/
noncomputable def upperE02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    ℝ × ℝ := (0, (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
/-- Upper 2D equilibrium `E_{11}`. -/
noncomputable def upperE11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : ℝ × ℝ :=
  ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁,
    (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F11 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
/-- Upper 2D equilibrium `E_{12}`. -/
noncomputable def upperE12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : ℝ × ℝ :=
  ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁,
    (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F12 sc op μ₁ μ₂ m₁ s₂m).untopD 0))

theorem upperE00_def : upperE00 = (0, 0) := rfl
theorem upperE10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    upperE10 sc op μ₁ m₁ = ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁, 0) := rfl
theorem upperE01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    upperE01 sc op μ₂ s₂m = (0, (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) := rfl
theorem upperE02_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    upperE02 sc op μ₂ s₂m = (0, (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) := rfl
theorem upperE11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    upperE11 sc op μ₁ μ₂ m₁ s₂m = ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁,
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F11 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) := rfl
theorem upperE12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    upperE12 sc op μ₁ μ₂ m₁ s₂m = ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁,
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F12 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) := rfl

private lemma lambda1_coe {μ₁ : ℝ → ℝ} {m₁ Di s : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (h : lambda1 μ₁ m₁ Di = (s : WithTop ℝ)) : 0 < s ∧ μ₁ s = Di :=
  (lambda1_coe_eq_iff h₁).mp h
private lemma lambda21_coe {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (h : lambda21 μ₂ s₂m Di = (s : WithTop ℝ)) : 0 < s ∧ μ₂ s = Di :=
  let p := (lambda21_coe_eq_iff h₂).mp h; ⟨p.1.1, p.2⟩
private lemma lambda22_coe {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (h : lambda22 μ₂ s₂m Di = (s : WithTop ℝ)) : 0 < s ∧ μ₂ s = Di :=
  let p := (lambda22_coe_eq_iff h₂).mp h; ⟨h₂.s₂m_pos.trans_le p.1, p.2⟩
private lemma lambda21_ne_of_top {μ₂ : ℝ → ℝ} {s₂m Di : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hDi : 0 < Di) (h : lambda21 μ₂ s₂m Di = ⊤) {c : ℝ} (hc : 0 ≤ c) : μ₂ c ≠ Di :=
  ((h₂.le_peak hc).trans_lt (not_le.mp fun hle ↦ (lambda21_eq_top_iff h₂).mp h ⟨hDi, hle⟩)).ne
private lemma lambda22_ne_of_top {μ₂ : ℝ → ℝ} {s₂m Di : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hDi : 0 < Di) (h : lambda22 μ₂ s₂m Di = ⊤) {c : ℝ} (hc : 0 ≤ c) : μ₂ c ≠ Di :=
  ((h₂.le_peak hc).trans_lt (not_le.mp fun hle ↦ (lambda22_eq_top_iff h₂).mp h ⟨hDi, hle⟩)).ne

private lemma lambda21One_coe {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m s : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda21One op μ₂ s₂m = (s : WithTop ℝ)) :
    0 < s ∧ μ₂ s = op.D₁ := lambda21_coe h₂ h
private lemma lambda22One_coe {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m s : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda22One op μ₂ s₂m = (s : WithTop ℝ)) :
    0 < s ∧ μ₂ s = op.D₁ := lambda22_coe h₂ h
private lemma lambda21Two_coe {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m s : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda21Two op μ₂ s₂m = (s : WithTop ℝ)) :
    0 < s ∧ μ₂ s = op.D₂ := lambda21_coe h₂ h
private lemma lambda22Two_coe {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m s : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda22Two op μ₂ s₂m = (s : WithTop ℝ)) :
    0 < s ∧ μ₂ s = op.D₂ := lambda22_coe h₂ h
private lemma lambda21One_ne_of_top {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda21One op μ₂ s₂m = ⊤) {c : ℝ} (hc : 0 ≤ c) :
    μ₂ c ≠ op.D₁ := lambda21_ne_of_top h₂ op.D₁_pos h hc
private lemma lambda22One_ne_of_top {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda22One op μ₂ s₂m = ⊤) {c : ℝ} (hc : 0 ≤ c) :
    μ₂ c ≠ op.D₁ := lambda22_ne_of_top h₂ op.D₁_pos h hc
private lemma lambda21Two_ne_of_top {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda21Two op μ₂ s₂m = ⊤) {c : ℝ} (hc : 0 ≤ c) :
    μ₂ c ≠ op.D₂ := lambda21_ne_of_top h₂ op.D₂_pos h hc
private lemma lambda22Two_ne_of_top {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (h : lambda22Two op μ₂ s₂m = ⊤) {c : ℝ} (hc : 0 ≤ c) :
    μ₂ c ≠ op.D₂ := lambda22_ne_of_top h₂ op.D₂_pos h hc

private lemma untopD_lt_of_eq {μ : ℝ → ℝ} {Di k c : ℝ} {l : WithTop ℝ} (h0 : μ 0 ≠ Di)
    (hk : 0 < k) (hpos : 0 < (c - l.untopD 0) / k)
    (hμ : μ (c - k * ((c - l.untopD 0) / k)) = Di) : l < (c : WithTop ℝ) := by
  cases l with
  | top => rw [WithTop.untopD_top, sub_zero, mul_div_cancel₀ _ hk.ne', sub_self] at hμ
           exact False.elim (h0 hμ)
  | coe s => rw [WithTop.untopD_coe, div_pos_iff_of_pos_right hk, sub_pos] at hpos
             exact WithTop.coe_lt_coe.mpr hpos

private lemma eq_of_lt_breakEven {μ : ℝ → ℝ} {Di k c : ℝ} {l : WithTop ℝ} (hk : 0 < k)
    (hlt : l < (c : WithTop ℝ)) (h_coe : ∀ {s : ℝ}, l = (s : WithTop ℝ) → 0 < s ∧ μ s = Di) :
    0 < (c - l.untopD 0) / k ∧ (c - l.untopD 0) / k < c / k ∧
      0 < c - k * ((c - l.untopD 0) / k) ∧ μ (c - k * ((c - l.untopD 0) / k)) = Di := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hs_pos, hμ⟩ := h_coe hs.symm
  have hsc : s < c := by rw [← WithTop.coe_lt_coe, hs]; exact hlt
  rw [← hs, WithTop.untopD_coe]
  exact ⟨div_pos (sub_pos.mpr hsc) hk, div_lt_div_of_pos_right (sub_lt_self c hs_pos) hk,
    by rw [mul_div_cancel₀ _ hk.ne']; linarith,
    by rw [mul_div_cancel₀ _ hk.ne', sub_sub_cancel]; exact hμ⟩

private lemma coe_lt_of_eq_breakEven {k c x : ℝ} {l : WithTop ℝ} (hk : 0 < k) (hx : 0 < x)
    (hl : ((c - k * x : ℝ) : WithTop ℝ) = l) :
    l < (c : WithTop ℝ) ∧ x = (c - l.untopD 0) / k :=
  ⟨by rw [← hl, WithTop.coe_lt_coe]; nlinarith,
    by rw [← hl, WithTop.untopD_coe]; field_simp [hk.ne']; ring⟩

private lemma mono_growth_eq_pos_iff {μ₁ : ℝ → ℝ} {m₁ Di k c x : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (hDi : 0 < Di) (hk : 0 < k) (hc : k * x ≤ c) (hx : 0 < x) :
    μ₁ (c - k * x) = Di ↔
      lambda1 μ₁ m₁ Di < (c : WithTop ℝ) ∧ x = (c - (lambda1 μ₁ m₁ Di).untopD 0) / k := by
  constructor
  · intro hμ
    have hs : 0 < c - k * x := lt_of_le_of_ne (sub_nonneg.mpr hc) fun h0 ↦ by
      rw [← h0, h₁.apply_zero] at hμ; exact hDi.ne hμ
    exact coe_lt_of_eq_breakEven hk hx ((apply_eq_iff_eq_lambda1 h₁ hs).mp hμ)
  · rintro ⟨hlt, rfl⟩; exact (eq_of_lt_breakEven hk hlt (lambda1_coe h₁)).2.2.2

private lemma inhib_growth_eq_pos_iff {μ₂ : ℝ → ℝ} {s₂m Di k c x : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hDi : 0 < Di) (hk : 0 < k) (hc : k * x ≤ c) (hx : 0 < x) :
    μ₂ (c - k * x) = Di ↔
      (lambda21 μ₂ s₂m Di < (c : WithTop ℝ) ∧ x = (c - (lambda21 μ₂ s₂m Di).untopD 0) / k) ∨
      (lambda22 μ₂ s₂m Di < (c : WithTop ℝ) ∧ x = (c - (lambda22 μ₂ s₂m Di).untopD 0) / k) := by
  constructor
  · intro hμ
    have hs : 0 < c - k * x := lt_of_le_of_ne (sub_nonneg.mpr hc) fun h0 ↦ by
      rw [← h0, h₂.apply_zero] at hμ; exact hDi.ne hμ
    exact ((apply_eq_iff_eq_lambda2 h₂ hs).mp hμ).imp
      (coe_lt_of_eq_breakEven hk hx) (coe_lt_of_eq_breakEven hk hx)
  · rintro (⟨hlt, rfl⟩ | ⟨hlt, rfl⟩)
    · exact (eq_of_lt_breakEven hk hlt (lambda21_coe h₂)).2.2.2
    · exact (eq_of_lt_breakEven hk hlt (lambda22_coe h₂)).2.2.2

private lemma Fcurve_sub_formula (sc : StoichCoeffs) (s2In l1 l2 s1In : ℝ) :
    (sc.k₂ / (sc.k₁ * sc.k₃)) * (s1In - (l1 + (sc.k₁ / sc.k₂) * (l2 - s2In))) =
      (s2In + sc.k₂ * ((s1In - l1) / sc.k₁) - l2) / sc.k₃ := by
  field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring

private lemma Fcurve_lt_s1In_iff (sc : StoichCoeffs) (s2In l1 l2 s1In : ℝ) :
    Fcurve sc s2In (l1 : WithTop ℝ) (l2 : WithTop ℝ) < (s1In : WithTop ℝ) ↔
      (l2 : WithTop ℝ) < ((s2In + sc.k₂ * ((s1In - l1) / sc.k₁) : ℝ) : WithTop ℝ) := by
  rw [Fcurve_coe_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
  have heq : (s1In - (l1 + (sc.k₁ / sc.k₂) * (l2 - s2In))) * (sc.k₂ / sc.k₁) =
      s2In + sc.k₂ * ((s1In - l1) / sc.k₁) - l2 := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]; ring
  rw [← sub_pos, ← mul_pos_iff_of_pos_right (div_pos sc.k₂_pos sc.k₁_pos), heq, sub_pos]

private lemma Fcurve_lt_of_branch {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {Di2 : ℝ}
    {l1 l2 : WithTop ℝ} (h_top2 : l2 = ⊤ → ∀ {c : ℝ}, 0 ≤ c → μ₂ c ≠ Di2)
    (hl1_lt : l1 < (op.s1In : WithTop ℝ))
    (h0 : 0 ≤ op.s2In + sc.k₂ * ((op.s1In - l1.untopD 0) / sc.k₁) -
      sc.k₃ * ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l1 l2).untopD 0)))
    (hb_pos : 0 < (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l1 l2).untopD 0))
    (hμ₂ : μ₂ (op.s2In + sc.k₂ * ((op.s1In - l1.untopD 0) / sc.k₁) -
      sc.k₃ * ((sc.k₂ / (sc.k₁ * sc.k₃)) *
        (op.s1In - (Fcurve sc op.s2In l1 l2).untopD 0))) = Di2) :
    Fcurve sc op.s2In l1 l2 < (op.s1In : WithTop ℝ) := by
  obtain ⟨l₁, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl1_lt)
  cases l2 with
  | top => exact False.elim (h_top2 rfl h0 hμ₂)
  | coe l₂ =>
    rw [Fcurve_coe_coe, WithTop.coe_lt_coe]
    rw [Fcurve_coe_coe, WithTop.untopD_coe] at hb_pos
    exact sub_pos.mp ((mul_pos_iff_of_pos_left
      (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos))).mp hb_pos)

private lemma Fcurve_solve {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {Di1 Di2 : ℝ} {l1 l2 : WithTop ℝ} (hl1_lt : l1 < (op.s1In : WithTop ℝ))
    (hF_lt : Fcurve sc op.s2In l1 l2 < (op.s1In : WithTop ℝ))
    (h_coe1 : ∀ {s : ℝ}, l1 = (s : WithTop ℝ) → 0 < s ∧ μ₁ s = Di1)
    (h_coe2 : ∀ {s : ℝ}, l2 = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = Di2)
    {a b : ℝ} (ha : a = (op.s1In - l1.untopD 0) / sc.k₁)
    (hb : b = (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l1 l2).untopD 0)) :
    0 < a ∧ 0 < b ∧ 0 < op.s2In + sc.k₂ * a - sc.k₃ * b ∧
      μ₁ (op.s1In - sc.k₁ * a) = Di1 ∧ μ₂ (op.s2In + sc.k₂ * a - sc.k₃ * b) = Di2 ∧
      b = (op.s2In + sc.k₂ * a - l2.untopD 0) / sc.k₃ := by
  subst ha; subst hb
  have ha_all := eq_of_lt_breakEven sc.k₁_pos hl1_lt h_coe1
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In l1 l2).mp (ne_top_of_lt hF_lt)
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨_, hμ₂⟩ := h_coe2 hs₂.symm
  have hsub2 : op.s2In + sc.k₂ * ((op.s1In - s₁) / sc.k₁) - sc.k₃ * ((sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In)))) = s₂ := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
  rw [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.coe_lt_coe] at hF_lt
  rw [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe]
  rw [← hs₁, WithTop.untopD_coe] at ha_all
  refine ⟨ha_all.1, mul_pos (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos)) (sub_pos.mpr hF_lt),
    by rwa [hsub2], ha_all.2.2.2, by rwa [hsub2], Fcurve_sub_formula sc op.s2In s₁ s₂ op.s1In⟩

/-- Upper equilibrium `E_{00} = (0, 0)` always exists on `upperDomain sc op`. -/
theorem isUpperEq_upperE00 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) :
    IsUpperEq sc op μ₁ μ₂ upperE00.1 upperE00.2 := by
  rw [upperE00_def, isUpperEq_iff, mem_upperDomain_iff]
  exact ⟨⟨le_rfl, le_rfl, by simpa using op.s1In_nonneg, by simpa using op.s2In_nonneg⟩,
    mul_zero _, mul_zero _⟩

section EquilibriaParams
variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- Exact existence iff condition for `E_{10}`. -/
theorem upperE10_isUpperEq_iff (h₁ : IsMonoGrowth μ₁ m₁) :
    (IsUpperEq sc op μ₁ μ₂ (upperE10 sc op μ₁ m₁).1 (upperE10 sc op μ₁ m₁).2 ∧
        0 < (upperE10 sc op μ₁ m₁).1) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [upperE10_def, isUpperEq_iff, mem_upperDomain_iff]; dsimp only
  constructor
  · rintro ⟨⟨_, he1, _⟩, ha⟩
    exact untopD_lt_of_eq (by rw [h₁.apply_zero]; exact op.D₁_pos.ne) sc.k₁_pos ha
      (sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right ha.ne'))
  · intro hlt
    obtain ⟨ha, _, _, hμ₁⟩ := eq_of_lt_breakEven sc.k₁_pos hlt (lambda1_coe h₁)
    exact ⟨⟨⟨ha.le, le_rfl, by linarith,
      by linarith [op.s2In_nonneg, mul_nonneg sc.k₂_nonneg ha.le]⟩,
      by rw [hμ₁, sub_self, zero_mul], mul_zero _⟩, ha⟩

private lemma upperE0i_isUpperEq_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {l₂ : WithTop ℝ}
    (h_coe : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁) :
    (IsUpperEq sc op μ₁ μ₂ 0 ((op.s2In - l₂.untopD 0) / sc.k₃) ∧
        0 < (op.s2In - l₂.untopD 0) / sc.k₃) ↔ l₂ < (op.s2In : WithTop ℝ) := by
  rw [isUpperEq_iff, mem_upperDomain_iff]
  constructor
  · rintro ⟨⟨_, _, he2⟩, hb⟩
    have hμ := sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hb.ne')
    simp only [mul_zero, add_zero] at hμ
    exact untopD_lt_of_eq (by rw [h₂.apply_zero]; exact op.D₁_pos.ne) sc.k₃_pos hb hμ
  · intro hlt
    obtain ⟨hb, _, _, hμ₂⟩ := eq_of_lt_breakEven sc.k₃_pos hlt h_coe
    refine ⟨⟨⟨le_rfl, hb.le, by simpa using op.s1In_nonneg, by linarith⟩, mul_zero _, ?_⟩, hb⟩
    simp only [mul_zero, add_zero, hμ₂, sub_self, zero_mul]

/-- Exact existence iff condition for `E_{01}`. -/
theorem upperE01_isUpperEq_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsUpperEq sc op μ₁ μ₂ (upperE01 sc op μ₂ s₂m).1 (upperE01 sc op μ₂ s₂m).2 ∧
        0 < (upperE01 sc op μ₂ s₂m).2) ↔ lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  rw [upperE01_def]; exact upperE0i_isUpperEq_iff h₂ (lambda21One_coe h₂)

/-- Exact existence iff condition for `E_{02}`. -/
theorem upperE02_isUpperEq_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsUpperEq sc op μ₁ μ₂ (upperE02 sc op μ₂ s₂m).1 (upperE02 sc op μ₂ s₂m).2 ∧
        0 < (upperE02 sc op μ₂ s₂m).2) ↔ lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  rw [upperE02_def]; exact upperE0i_isUpperEq_iff h₂ (lambda22One_coe h₂)

private lemma upperE1i_isUpperEq_iff (h₁ : IsMonoGrowth μ₁ m₁) {l₂ : WithTop ℝ}
    (h_coe2 : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁)
    (h_top2 : l₂ = ⊤ → ∀ {c : ℝ}, 0 ≤ c → μ₂ c ≠ op.D₁) :
    (IsUpperEq sc op μ₁ μ₂ ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)
        ((sc.k₂ / (sc.k₁ * sc.k₃)) *
          (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)) ∧
        0 < (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ ∧
        0 < (sc.k₂ / (sc.k₁ * sc.k₃)) *
          (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂ < (op.s1In : WithTop ℝ) := by
  rw [isUpperEq_iff, mem_upperDomain_iff]
  constructor
  · rintro ⟨⟨⟨_, _, _, h3⟩, he1, he2⟩, ha, hb⟩
    have hl1 := untopD_lt_of_eq (by rw [h₁.apply_zero]; exact op.D₁_pos.ne) sc.k₁_pos ha
      (sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right ha.ne'))
    exact ⟨hl1, Fcurve_lt_of_branch h_top2 hl1 (sub_nonneg.mpr h3) hb
      (sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hb.ne'))⟩
  · rintro ⟨hl1, hF⟩
    obtain ⟨ha, hb, _, hμ₁, hμ₂, _⟩ := Fcurve_solve hl1 hF (lambda1_coe h₁) h_coe2 rfl rfl
    refine ⟨⟨⟨ha.le, hb.le, ?_, by linarith⟩, by rw [hμ₁, sub_self, zero_mul],
      by rw [hμ₂, sub_self, zero_mul]⟩, ha, hb⟩
    linarith [(eq_of_lt_breakEven sc.k₁_pos hl1 (lambda1_coe h₁)).2.2.1]

/-- Exact existence iff condition for `E_{11}`. -/
theorem upperE11_isUpperEq_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsUpperEq sc op μ₁ μ₂ (upperE11 sc op μ₁ μ₂ m₁ s₂m).1 (upperE11 sc op μ₁ μ₂ m₁ s₂m).2 ∧
        0 < (upperE11 sc op μ₁ μ₂ m₁ s₂m).1 ∧ 0 < (upperE11 sc op μ₁ μ₂ m₁ s₂m).2) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) := by
  rw [upperE11_def, F11_def]
  exact upperE1i_isUpperEq_iff h₁ (lambda21One_coe h₂) (lambda21One_ne_of_top h₂)

/-- Exact existence iff condition for `E_{12}`. -/
theorem upperE12_isUpperEq_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (IsUpperEq sc op μ₁ μ₂ (upperE12 sc op μ₁ μ₂ m₁ s₂m).1 (upperE12 sc op μ₁ μ₂ m₁ s₂m).2 ∧
        0 < (upperE12 sc op μ₁ μ₂ m₁ s₂m).1 ∧ 0 < (upperE12 sc op μ₁ μ₂ m₁ s₂m).2) ↔
      lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) := by
  rw [upperE12_def, F12_def]
  exact upperE1i_isUpperEq_iff h₁ (lambda22One_coe h₂) (lambda22One_ne_of_top h₂)

private lemma Fcurve_branch_of_eq {a b : ℝ} {l1 l2 : WithTop ℝ}
    (hl1 : l1 < (op.s1In : WithTop ℝ)) (ha_eq : a = (op.s1In - l1.untopD 0) / sc.k₁)
    (hlt : l2 < ((op.s2In + sc.k₂ * a : ℝ) : WithTop ℝ))
    (hb_eq : b = (op.s2In + sc.k₂ * a - l2.untopD 0) / sc.k₃) :
    Fcurve sc op.s2In l1 l2 < (op.s1In : WithTop ℝ) ∧
      b = (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l1 l2).untopD 0) := by
  obtain ⟨l₁, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl1)
  obtain ⟨l₂, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [WithTop.untopD_coe] at ha_eq hb_eq
  exact ⟨by rw [Fcurve_lt_s1In_iff, ← ha_eq]; exact hlt,
    by rw [Fcurve_coe_coe, WithTop.untopD_coe, Fcurve_sub_formula, hb_eq, ha_eq]⟩

/-- Exhaustive classification of upper 2D steady states on `upperDomain sc op`. -/
theorem isUpperEq_classification (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {a b : ℝ} :
    IsUpperEq sc op μ₁ μ₂ a b ↔
      ((a, b) = upperE00) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (a, b) = upperE10 sc op μ₁ m₁) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (a, b) = upperE01 sc op μ₂ s₂m) ∨
      (lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ (a, b) = upperE02 sc op μ₂ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        F11 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (a, b) = upperE11 sc op μ₁ μ₂ m₁ s₂m) ∨
      (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
        (a, b) = upperE12 sc op μ₁ μ₂ m₁ s₂m) := by
  constructor
  · intro h
    rw [isUpperEq_iff, mem_upperDomain_iff] at h
    obtain ⟨⟨ha0, hb0, hk₁, hk₃⟩, he1, he2⟩ := h
    rcases ha0.eq_or_lt with rfl | ha_pos
    · rcases hb0.eq_or_lt with rfl | hb_pos
      · left; rfl
      · have hμ₂ := sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hb_pos.ne')
        simp only [mul_zero, add_zero] at hμ₂ hk₃
        rcases (inhib_growth_eq_pos_iff h₂ op.D₁_pos sc.k₃_pos hk₃ hb_pos).mp hμ₂ with
          ⟨hlt, hb_eq⟩ | ⟨hlt, hb_eq⟩
        · exact Or.inr <| Or.inr <| Or.inl ⟨hlt, by rw [upperE01_def, lambda21One_def, hb_eq]⟩
        · exact Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨hlt, by rw [upperE02_def, lambda22One_def, hb_eq]⟩
    · have hμ₁ := sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right ha_pos.ne')
      obtain ⟨hl1_lt, ha_eq⟩ := (mono_growth_eq_pos_iff h₁ op.D₁_pos sc.k₁_pos hk₁ ha_pos).mp hμ₁
      rw [← lambda1One_def] at hl1_lt ha_eq
      rcases hb0.eq_or_lt with rfl | hb_pos
      · exact Or.inr <| Or.inl ⟨hl1_lt, by rw [upperE10_def, ha_eq]⟩
      · have hμ₂ := sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hb_pos.ne')
        rcases (inhib_growth_eq_pos_iff h₂ op.D₁_pos sc.k₃_pos hk₃ hb_pos).mp hμ₂ with
          ⟨hlt, hb_eq⟩ | ⟨hlt, hb_eq⟩
        · obtain ⟨hF, hb'⟩ := Fcurve_branch_of_eq hl1_lt ha_eq hlt hb_eq
          rw [← lambda21One_def, ← F11_def] at hF hb'
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨hl1_lt, hF, by rw [upperE11_def, ha_eq, hb']⟩
        · obtain ⟨hF, hb'⟩ := Fcurve_branch_of_eq hl1_lt ha_eq hlt hb_eq
          rw [← lambda22One_def, ← F12_def] at hF hb'
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr ⟨hl1_lt, hF, by rw [upperE12_def, ha_eq, hb']⟩
  · rintro (h | ⟨hl1, h⟩ | ⟨hl2, h⟩ | ⟨hl2, h⟩ | ⟨hl1, hF, h⟩ | ⟨hl1, hF, h⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    · exact isUpperEq_upperE00 sc op μ₁ μ₂
    · exact ((upperE10_isUpperEq_iff h₁).mpr hl1).1
    · exact ((upperE01_isUpperEq_iff h₂).mpr hl2).1
    · exact ((upperE02_isUpperEq_iff h₂).mpr hl2).1
    · exact ((upperE11_isUpperEq_iff h₁ h₂).mpr ⟨hl1, hF⟩).1
    · exact ((upperE12_isUpperEq_iff h₁ h₂).mpr ⟨hl1, hF⟩).1

end EquilibriaParams

/-! ## 3. Lower 2D Subsystem Steady-State Equations -/

/-- Lower 2D subsystem steady-state equations. -/
def IsLowerEq (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x11Star x21Star c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ sc.k₁ * c ≤ op.s1In ∧ sc.k₃ * d ≤ op.s2In + sc.k₂ * c ∧
    μ₁ (op.s1In - sc.k₁ * c) * c + op.D₂ * (x11Star - c) = 0 ∧
    μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) * d + op.D₂ * (x21Star - d) = 0

theorem isLowerEq_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x11Star x21Star c d : ℝ) :
    IsLowerEq sc op μ₁ μ₂ x11Star x21Star c d =
      (0 ≤ c ∧ 0 ≤ d ∧ sc.k₁ * c ≤ op.s1In ∧ sc.k₃ * d ≤ op.s2In + sc.k₂ * c ∧
        μ₁ (op.s1In - sc.k₁ * c) * c + op.D₂ * (x11Star - c) = 0 ∧
        μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) * d + op.D₂ * (x21Star - d) = 0) := rfl

@[grind =]
theorem isLowerEq_iff {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x11Star x21Star c d : ℝ} :
    IsLowerEq sc op μ₁ μ₂ x11Star x21Star c d ↔
      0 ≤ c ∧ 0 ≤ d ∧ sc.k₁ * c ≤ op.s1In ∧ sc.k₃ * d ≤ op.s2In + sc.k₂ * c ∧
        μ₁ (op.s1In - sc.k₁ * c) * c + op.D₂ * (x11Star - c) = 0 ∧
        μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) * d + op.D₂ * (x21Star - d) = 0 := Iff.rfl

/-- Decomposition of `IsReducedEq` into `IsUpperEq` and `IsLowerEq`. -/
theorem isReducedEq_iff_isUpperEq_and_isLowerEq {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} (x : State4) :
    IsReducedEq sc op μ₁ μ₂ x ↔
      IsUpperEq sc op μ₁ μ₂ (x11R x) (x21R x) ∧
        IsLowerEq sc op μ₁ μ₂ (x11R x) (x21R x) (x12R x) (x22R x) := by
  rw [isReducedEq_iff, mem_reducedDomainM_iff', am2ReducedField_eq_zero_iff,
    isUpperEq_iff, mem_upperDomain_iff, isLowerEq_iff]
  constructor
  · rintro ⟨⟨hnn, hk11, hk12, hk21, hk22⟩, e0, e1, e2, e3⟩
    exact ⟨⟨⟨hnn 0, hnn 1, hk11, hk21⟩, e0, e1⟩,
      ⟨hnn 2, hnn 3, hk12, hk22, by linarith, by linarith⟩⟩
  · rintro ⟨⟨⟨h0, h1, hk11, hk21⟩, e0, e1⟩, ⟨h2, h3, hk12, hk22, e2, e3⟩⟩
    refine ⟨⟨fun i ↦ ?_, hk11, hk12, hk21, hk22⟩, e0, e1, by linarith, by linarith⟩
    fin_cases i <;> assumption

section LowerSubsystem
variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma eq3Am2s1_zero_iff (h₁ : IsMonoGrowth μ₁ m₁) {c : ℝ} :
    (0 ≤ c ∧ sc.k₁ * c ≤ op.s1In ∧ μ₁ (op.s1In - sc.k₁ * c) * c + op.D₂ * (0 - c) = 0) ↔
      c = 0 ∨ (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        c = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) := by
  constructor
  · rintro ⟨hc0, hkc, heq⟩
    rcases hc0.eq_or_lt with rfl | hc_pos
    · left; rfl
    · right
      have hμ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (μ₁ (op.s1In - sc.k₁ * c) - op.D₂) * c = 0)).resolve_right hc_pos.ne')
      rw [lambda1Two_def]; exact (mono_growth_eq_pos_iff h₁ op.D₂_pos sc.k₁_pos hkc hc_pos).mp hμ
  · rintro (rfl | ⟨hlt, rfl⟩)
    · exact ⟨le_rfl, by simpa using op.s1In_nonneg, by simp⟩
    · obtain ⟨hc, _, _, hμ⟩ := eq_of_lt_breakEven sc.k₁_pos hlt (lambda1_coe h₁)
      exact ⟨hc.le, by linarith, by rw [hμ]; ring⟩

private lemma pos_lower_root_iff {μ : ℝ → ℝ} (h0 : μ 0 = 0)
    (hpos : ∀ {s : ℝ}, 0 < s → 0 < μ s) {c k xStar y : ℝ} (hk : 0 < k) (hx_pos : 0 < xStar)
    (hx_lt : xStar < c / k) :
    (0 ≤ y ∧ k * y ≤ c ∧ μ (c - k * y) * y + op.D₂ * (xStar - y) = 0) ↔
      y ∈ Ioo xStar (c / k) ∧ μ (c - k * y) = op.D₂ * ((y - xStar) / y) := by
  constructor
  · rintro ⟨hy0, hky, heq⟩
    have hy_gt : xStar < y := by
      by_contra hle; have hy_le := not_lt.mp hle
      rcases hy0.eq_or_lt with rfl | hy_pos
      · linarith [mul_pos op.D₂_pos hx_pos]
      · have hs : 0 < c - k * y := by have := (lt_div_iff₀' hk).mp (hy_le.trans_lt hx_lt); linarith
        linarith [mul_pos (hpos hs) hy_pos, mul_nonneg op.D₂_pos.le (sub_nonneg.mpr hy_le)]
    have hy_lt : y < c / k := lt_of_le_of_ne ((le_div_iff₀' hk).mpr hky) fun hyc ↦ by
      have hs : c - k * y = 0 := by rw [hyc, mul_div_cancel₀ _ hk.ne', sub_self]
      rw [hs, h0, zero_mul, zero_add] at heq
      linarith [(mul_eq_zero.mp heq).resolve_left op.D₂_ne_zero]
    have hy_pos : 0 < y := hx_pos.trans hy_gt
    refine ⟨⟨hy_gt, hy_lt⟩, mul_right_cancel₀ hy_pos.ne' ?_⟩
    have hmul : op.D₂ * ((y - xStar) / y) * y = op.D₂ * (y - xStar) := by field_simp [hy_pos.ne']
    linarith
  · rintro ⟨hy_mem, heq⟩
    have hy_pos : 0 < y := hx_pos.trans hy_mem.1
    refine ⟨hy_pos.le, (le_div_iff₀' hk).mp hy_mem.2.le, ?_⟩
    have hmul : op.D₂ * ((y - xStar) / y) * y = op.D₂ * (y - xStar) := by field_simp [hy_pos.ne']
    linarith [congrArg (· * y) heq]

private lemma eq3Am2s1_pos_iff (h₁ : IsMonoGrowth μ₁ m₁) {x11Star c : ℝ} (hx11_pos : 0 < x11Star)
    (hx11_lt : x11Star < op.s1In / sc.k₁) :
    (0 ≤ c ∧ sc.k₁ * c ≤ op.s1In ∧ μ₁ (op.s1In - sc.k₁ * c) * c + op.D₂ * (x11Star - c) = 0) ↔
      c = x12Sol sc op μ₁ x11Star := by
  rw [pos_lower_root_iff (op := op) h₁.apply_zero (fun hs ↦ h₁.pos_of_pos hs) sc.k₁_pos
    hx11_pos hx11_lt]
  exact ⟨fun ⟨hmem, hfg⟩ ↦
      (x12Sol_eq_of_mem_Ioo h₁ hx11_pos hmem (by simpa [f1Fun_def, g1Fun_def] using hfg)).symm,
    fun h ↦ h ▸ ⟨x12Sol_mem_Ioo h₁ hx11_pos hx11_lt,
      by simpa [f1Fun_def, g1Fun_def] using x12Sol_spec h₁ hx11_pos hx11_lt⟩⟩

private lemma eq4Am2s2_zero_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {c d : ℝ} (hc0 : 0 ≤ c) :
    (0 ≤ d ∧ sc.k₃ * d ≤ op.s2In + sc.k₂ * c ∧
        μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) * d + op.D₂ * (0 - d) = 0) ↔
      d = 0 ∨
      (lambda21Two op μ₂ s₂m < ((op.s2In + sc.k₂ * c : ℝ) : WithTop ℝ) ∧
        d = (op.s2In + sc.k₂ * c - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃) ∨
      (lambda22Two op μ₂ s₂m < ((op.s2In + sc.k₂ * c : ℝ) : WithTop ℝ) ∧
        d = (op.s2In + sc.k₂ * c - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃) := by
  have hsum : 0 ≤ op.s2In + sc.k₂ * c := add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hc0)
  constructor
  · rintro ⟨hd0, hkd, heq⟩
    rcases hd0.eq_or_lt with rfl | hd_pos
    · exact Or.inl rfl
    · right
      have hμ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) - op.D₂) * d = 0)).resolve_right hd_pos.ne')
      rw [lambda21Two_def, lambda22Two_def]
      exact (inhib_growth_eq_pos_iff h₂ op.D₂_pos sc.k₃_pos hkd hd_pos).mp hμ
  · rintro (rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩)
    · exact ⟨le_rfl, by simpa using hsum, by simp⟩
    · obtain ⟨hd, _, _, hμ⟩ := eq_of_lt_breakEven sc.k₃_pos hlt (lambda21Two_coe h₂)
      exact ⟨hd.le, by linarith, by rw [hμ]; ring⟩
    · obtain ⟨hd, _, _, hμ⟩ := eq_of_lt_breakEven sc.k₃_pos hlt (lambda22Two_coe h₂)
      exact ⟨hd.le, by linarith, by rw [hμ]; ring⟩

private lemma eq4Am2s2_pos_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {x21Star c d : ℝ}
    (hx21_pos : 0 < x21Star) (hx21_lt : x21Star < (op.s2In + sc.k₂ * c) / sc.k₃) :
    (0 ≤ d ∧ sc.k₃ * d ≤ op.s2In + sc.k₂ * c ∧
        μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) * d + op.D₂ * (x21Star - d) = 0) ↔
      d ∈ Ioo x21Star ((op.s2In + sc.k₂ * c) / sc.k₃) ∧
        μ₂ (op.s2In + sc.k₂ * c - sc.k₃ * d) = g2Fun op x21Star d := by
  simpa [g2Fun_def] using pos_lower_root_iff (op := op) h₂.apply_zero
    (fun hs ↦ h₂.pos_of_pos hs) sc.k₃_pos hx21_pos hx21_lt

private lemma lower_zero_zero_F_eq (h₁ : IsMonoGrowth μ₁ m₁) {l₂ : WithTop ℝ}
    (hmax : max (lambda1Two op μ₁ m₁) (Fcurve sc op.s2In (lambda1Two op μ₁ m₁) l₂) <
      (op.s1In : WithTop ℝ)) (h_coe2 : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₂) :
    IsLowerEq sc op μ₁ μ₂ 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)
      ((sc.k₂ / (sc.k₁ * sc.k₃)) *
        (op.s1In - (Fcurve sc op.s2In (lambda1Two op μ₁ m₁) l₂).untopD 0)) := by
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  obtain ⟨hc, _⟩ := eq_of_lt_breakEven sc.k₁_pos hl1 (lambda1_coe h₁)
  obtain ⟨_, hd, _, hμ₁, hμ₂, _⟩ := Fcurve_solve hl1 hF (lambda1_coe h₁) h_coe2 rfl rfl
  exact ⟨hc.le, hd.le, by linarith, by linarith, by rw [hμ₁]; ring, by rw [hμ₂]; ring⟩

/-- Lower 2D steady states for `(X₁¹*, X₂¹*) = (0, 0)`. -/
theorem isLowerEq_at_zero_zero_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {c d : ℝ} :
    IsLowerEq sc op μ₁ μ₂ 0 0 c d ↔
      (c = 0 ∧ d = 0) ∨
      (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ c = 0 ∧
        d = (op.s2In - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃) ∨
      (lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧ c = 0 ∧
        d = (op.s2In - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        c = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ ∧ d = 0) ∨
      (max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        c = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ ∧
        d = (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F21 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) ∨
      (max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) ∧
        c = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ ∧
        d = (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F22 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) := by
  rw [isLowerEq_iff]
  constructor
  · rintro ⟨hc0, hd0, hkc, hkd, e1, e2⟩
    rcases (eq3Am2s1_zero_iff h₁).mp ⟨hc0, hkc, e1⟩ with rfl | ⟨hl12, rfl⟩
    · rcases (eq4Am2s2_zero_iff h₂ le_rfl).mp ⟨hd0, hkd, e2⟩ with
        rfl | ⟨hlt, hd_eq⟩ | ⟨hlt, hd_eq⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr <| Or.inl ⟨by simpa using hlt, rfl, by simpa using hd_eq⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨by simpa using hlt, rfl, by simpa using hd_eq⟩
    · rcases (eq4Am2s2_zero_iff h₂ hc0).mp ⟨hd0, hkd, e2⟩ with
        rfl | ⟨hlt, hd_eq⟩ | ⟨hlt, hd_eq⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hl12, rfl, rfl⟩
      · obtain ⟨hF, hd'⟩ := Fcurve_branch_of_eq hl12 rfl hlt hd_eq
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨max_lt hl12 hF, rfl, by rw [F21_def, hd']⟩
      · obtain ⟨hF, hd'⟩ := Fcurve_branch_of_eq hl12 rfl hlt hd_eq
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr ⟨max_lt hl12 hF, rfl, by rw [F22_def, hd']⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩ |
        ⟨hmax, rfl, rfl⟩ | ⟨hmax, rfl, rfl⟩)
    · exact ⟨le_rfl, le_rfl, by simpa using op.s1In_nonneg, by simpa using op.s2In_nonneg,
        by simp, by simp⟩
    · have h4 := (eq4Am2s2_zero_iff (sc := sc) (op := op) h₂ (c := 0) le_rfl).mpr
        (Or.inr (Or.inl ⟨by simpa using hlt, rfl⟩))
      exact ⟨le_rfl, by simpa using h4.1, by simpa using op.s1In_nonneg, by simpa using h4.2.1,
        by simp, by simpa using h4.2.2⟩
    · have h4 := (eq4Am2s2_zero_iff (sc := sc) (op := op) h₂ (c := 0) le_rfl).mpr
        (Or.inr (Or.inr ⟨by simpa using hlt, rfl⟩))
      exact ⟨le_rfl, by simpa using h4.1, by simpa using op.s1In_nonneg, by simpa using h4.2.1,
        by simp, by simpa using h4.2.2⟩
    · have h3 := (eq3Am2s1_zero_iff (sc := sc) (op := op) h₁).mpr (Or.inr ⟨hlt, rfl⟩)
      exact ⟨h3.1, le_rfl, h3.2.1, by linarith [op.s2In_nonneg, mul_nonneg sc.k₂_nonneg h3.1],
        h3.2.2, by simp⟩
    · rw [F21_def] at hmax ⊢; exact lower_zero_zero_F_eq h₁ hmax (lambda21Two_coe h₂)
    · rw [F22_def] at hmax ⊢; exact lower_zero_zero_F_eq h₁ hmax (lambda22Two_coe h₂)

/-- Lower 2D steady states for `X₁¹* ∈ (0, S₁^{in}/k₁)` and `X₂¹* = 0`. -/
theorem isLowerEq_at_pos_zero_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x11Star c d : ℝ} (hx11_pos : 0 < x11Star) (hx11_lt : x11Star < op.s1In / sc.k₁) :
    IsLowerEq sc op μ₁ μ₂ x11Star 0 c d ↔
      c = x12Sol sc op μ₁ x11Star ∧
        (d = 0 ∨
          (lambda21Two op μ₂ s₂m <
              ((op.s2In + sc.k₂ * x12Sol sc op μ₁ x11Star : ℝ) : WithTop ℝ) ∧
            d = (op.s2In + sc.k₂ * x12Sol sc op μ₁ x11Star -
              (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃) ∨
          (lambda22Two op μ₂ s₂m <
              ((op.s2In + sc.k₂ * x12Sol sc op μ₁ x11Star : ℝ) : WithTop ℝ) ∧
            d = (op.s2In + sc.k₂ * x12Sol sc op μ₁ x11Star -
              (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃)) := by
  rw [isLowerEq_iff]
  constructor
  · rintro ⟨hc0, hd0, hkc, hkd, e1, e2⟩
    obtain rfl := (eq3Am2s1_pos_iff h₁ hx11_pos hx11_lt).mp ⟨hc0, hkc, e1⟩
    exact ⟨rfl, (eq4Am2s2_zero_iff h₂ hc0).mp ⟨hd0, hkd, e2⟩⟩
  · rintro ⟨rfl, hd⟩
    have h3 := (eq3Am2s1_pos_iff (sc := sc) (op := op) h₁ hx11_pos hx11_lt).mpr rfl
    have h4 := (eq4Am2s2_zero_iff (sc := sc) (op := op) h₂ h3.1).mpr hd
    exact ⟨h3.1, h4.1, h3.2.1, h4.2.1, h3.2.2, h4.2.2⟩

/-- Lower 2D steady states for `X₁¹* = 0` and `X₂¹* ∈ (0, S₂^{in}/k₃)`. -/
theorem isLowerEq_at_zero_pos_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x21Star c d : ℝ} (hx21_pos : 0 < x21Star) (hx21_lt : x21Star < op.s2In / sc.k₃) :
    IsLowerEq sc op μ₁ μ₂ 0 x21Star c d ↔
      (c = 0 ∧ d ∈ Ioo x21Star (op.s2In / sc.k₃) ∧ f2Fun sc op μ₂ d = g2Fun op x21Star d) ∨
      (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
        c = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ ∧
        d ∈ Ioo x21Star ((op.s2In + sc.k₂ * c) / sc.k₃) ∧
        f3Fun sc op μ₂ c d = g2Fun op x21Star d) := by
  have hx21_shift : ∀ {u : ℝ}, 0 < u → x21Star < (op.s2In + sc.k₂ * u) / sc.k₃ := fun hu ↦
    hx21_lt.trans (div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos sc.k₂_pos hu)) sc.k₃_pos)
  rw [isLowerEq_iff]
  constructor
  · rintro ⟨hc0, hd0, hkc, hkd, e1, e2⟩
    rcases (eq3Am2s1_zero_iff h₁).mp ⟨hc0, hkc, e1⟩ with rfl | ⟨hl12, rfl⟩
    · have h4 := (eq4Am2s2_pos_iff h₂ hx21_pos (by simpa using hx21_lt)).mp ⟨hd0, hkd, e2⟩
      exact Or.inl ⟨rfl, by simpa using h4.1, by simpa [f2Fun_def] using h4.2⟩
    · have h4 := (eq4Am2s2_pos_iff h₂ hx21_pos
        (hx21_shift (eq_of_lt_breakEven sc.k₁_pos hl12 (lambda1_coe h₁)).1)).mp ⟨hd0, hkd, e2⟩
      exact Or.inr ⟨hl12, rfl, h4.1, by simpa [f3Fun_def] using h4.2⟩
  · rintro (⟨rfl, hd_mem, heq⟩ | ⟨hl12, rfl, hd_mem, heq⟩)
    · have h4 := (eq4Am2s2_pos_iff (sc := sc) (op := op) h₂ (c := 0) hx21_pos
        (by simpa using hx21_lt)).mpr ⟨by simpa using hd_mem, by simpa [f2Fun_def] using heq⟩
      exact ⟨le_rfl, h4.1, by simpa using op.s1In_nonneg, h4.2.1, by simp, h4.2.2⟩
    · have h3 := (eq3Am2s1_zero_iff (sc := sc) (op := op) h₁).mpr (Or.inr ⟨hl12, rfl⟩)
      have h4 := (eq4Am2s2_pos_iff (sc := sc) (op := op) h₂ hx21_pos
        (hx21_shift (eq_of_lt_breakEven sc.k₁_pos hl12 (lambda1_coe h₁)).1)).mpr
        ⟨hd_mem, by simpa [f3Fun_def] using heq⟩
      exact ⟨h3.1, h4.1, h3.2.1, h4.2.1, h3.2.2, h4.2.2⟩

/-- Lower 2D steady states for `X₁¹* ∈ (0, S₁^{in}/k₁)` and `0 < X₂¹* < d`. -/
theorem isLowerEq_at_pos_pos_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x11Star x21Star c d : ℝ} (hx11_pos : 0 < x11Star) (hx11_lt : x11Star < op.s1In / sc.k₁)
    (hx21_pos : 0 < x21Star)
    (hx21_lt : x21Star < (op.s2In + sc.k₂ * x12Sol sc op μ₁ x11Star) / sc.k₃) :
    IsLowerEq sc op μ₁ μ₂ x11Star x21Star c d ↔
      c = x12Sol sc op μ₁ x11Star ∧
        d ∈ Ioo x21Star ((op.s2In + sc.k₂ * c) / sc.k₃) ∧
        f3Fun sc op μ₂ c d = g2Fun op x21Star d := by
  rw [isLowerEq_iff]
  constructor
  · rintro ⟨hc0, hd0, hkc, hkd, e1, e2⟩
    obtain rfl := (eq3Am2s1_pos_iff h₁ hx11_pos hx11_lt).mp ⟨hc0, hkc, e1⟩
    have h4 := (eq4Am2s2_pos_iff h₂ hx21_pos hx21_lt).mp ⟨hd0, hkd, e2⟩
    exact ⟨rfl, h4.1, by simpa [f3Fun_def] using h4.2⟩
  · rintro ⟨rfl, hd_mem, heq⟩
    have h3 := (eq3Am2s1_pos_iff (sc := sc) (op := op) h₁ hx11_pos hx11_lt).mpr rfl
    have h4 := (eq4Am2s2_pos_iff (sc := sc) (op := op) h₂ hx21_pos hx21_lt).mpr
      ⟨hd_mem, by simpa [f3Fun_def] using heq⟩
    exact ⟨h3.1, h4.1, h3.2.1, h4.2.1, h3.2.2, h4.2.2⟩

end LowerSubsystem

end Papers.arxiv_2408_04984
