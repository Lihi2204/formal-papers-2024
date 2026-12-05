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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WithBot
public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Equilibria
public import Papers.arxiv_2408_04984.RootAnalysis
public import Papers.arxiv_2408_04984.SimpleZeros

/-!
# Steady-State Families and Impossible Patterns for the Serial AM2 Model

Defines all reduced 4D equilibrium constructors and branches and their 8D
lifted counterparts `\mathcal{F}_{ij}^{kl}`, defines the unique root
`X_2^{2*}` for `\mathcal{E}_{01}^{01}` with its specification and uniqueness lemmas, and proves
the impossibility of the 7 absent equilibrium patterns under `IsReducedEq`, under standard Lean
axioms.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984` (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`): `\label{SecRedModel}`, and `\label{lemH2}` (`X_2^{2*}`
for `\mathcal{E}_{01}^{01}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. 4D and 8D Equilibrium Constructors -/

/-- Reduced 4D washout equilibrium `\mathcal{E}_{00}^{00} = (0, 0, 0, 0)`. -/
noncomputable def eqE00_00 : State4 := mkState4 0 0 0 0
theorem eqE00_00_def : eqE00_00 = mkState4 0 0 0 0 := rfl
@[simp] theorem x11R_eqE00_00 : x11R eqE00_00 = 0 := rfl
@[simp] theorem x21R_eqE00_00 : x21R eqE00_00 = 0 := rfl
@[simp] theorem x12R_eqE00_00 : x12R eqE00_00 = 0 := rfl
@[simp] theorem x22R_eqE00_00 : x22R eqE00_00 = 0 := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{00}^{01}`. -/
noncomputable def eqE00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State4 :=
  mkState4 0 0 0 ((op.s2In - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃)
theorem eqE00_01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqE00_01 sc op μ₂ s₂m =
      mkState4 0 0 0 ((op.s2In - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃) := rfl
@[simp] theorem x11R_eqE00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x11R (eqE00_01 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x21R_eqE00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x21R (eqE00_01 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x12R (eqE00_01 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x22R_eqE00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x22R (eqE00_01 sc op μ₂ s₂m) = (op.s2In - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃ := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{00}^{02}`. -/
noncomputable def eqE00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State4 :=
  mkState4 0 0 0 ((op.s2In - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃)
theorem eqE00_02_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqE00_02 sc op μ₂ s₂m =
      mkState4 0 0 0 ((op.s2In - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃) := rfl
@[simp] theorem x11R_eqE00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x11R (eqE00_02 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x21R_eqE00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x21R (eqE00_02 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x12R (eqE00_02 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x22R_eqE00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x22R (eqE00_02 sc op μ₂ s₂m) = (op.s2In - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃ := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{00}^{10}`. -/
noncomputable def eqE00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    State4 :=
  mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) 0
theorem eqE00_10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    eqE00_10 sc op μ₁ m₁ =
      mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) 0 := rfl
@[simp] theorem x11R_eqE00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x11R (eqE00_10 sc op μ₁ m₁) = 0 := rfl
@[simp] theorem x21R_eqE00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x21R (eqE00_10 sc op μ₁ m₁) = 0 := rfl
@[simp] theorem x12R_eqE00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x12R (eqE00_10 sc op μ₁ m₁) = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x22R_eqE00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x22R (eqE00_10 sc op μ₁ m₁) = 0 := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{00}^{11}`. -/
noncomputable def eqE00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State4 :=
  mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)
    ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F21 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
theorem eqE00_11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqE00_11 sc op μ₁ μ₂ m₁ s₂m =
      mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)
        ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F21 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) := rfl
@[simp] theorem x11R_eqE00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x11R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x21R_eqE00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x21R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x22R_eqE00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) =
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F21 sc op μ₁ μ₂ m₁ s₂m).untopD 0) := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{00}^{12}`. -/
noncomputable def eqE00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State4 :=
  mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)
    ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F22 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
theorem eqE00_12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqE00_12 sc op μ₁ μ₂ m₁ s₂m =
      mkState4 0 0 ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)
        ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F22 sc op μ₁ μ₂ m₁ s₂m).untopD 0)) := rfl
@[simp] theorem x11R_eqE00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x11R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x21R_eqE00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x21R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x22R_eqE00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) =
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F22 sc op μ₁ μ₂ m₁ s₂m).untopD 0) := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{10}^{10}`. -/
noncomputable def eqE10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    State4 :=
  mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0 (x12SolE10 sc op μ₁ m₁) 0
theorem eqE10_10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    eqE10_10 sc op μ₁ m₁ = mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0
      (x12SolE10 sc op μ₁ m₁) 0 := rfl
@[simp] theorem x11R_eqE10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x11R (eqE10_10 sc op μ₁ m₁) = (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x21R_eqE10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x21R (eqE10_10 sc op μ₁ m₁) = 0 := rfl
@[simp] theorem x12R_eqE10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x12R (eqE10_10 sc op μ₁ m₁) = x12SolE10 sc op μ₁ m₁ := rfl
@[simp] theorem x22R_eqE10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    x22R (eqE10_10 sc op μ₁ m₁) = 0 := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{10}^{11}`. -/
noncomputable def eqE10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State4 :=
  mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0 (x12SolE10 sc op μ₁ m₁)
    ((phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃)
theorem eqE10_11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqE10_11 sc op μ₁ μ₂ m₁ s₂m =
      mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0 (x12SolE10 sc op μ₁ m₁)
        ((phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃) := rfl
@[simp] theorem x11R_eqE10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) = (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x21R_eqE10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x21R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) = x12SolE10 sc op μ₁ m₁ := rfl
@[simp] theorem x22R_eqE10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) = (phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := rfl

/-- Reduced 4D equilibrium `\mathcal{E}_{10}^{12}`. -/
noncomputable def eqE10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State4 :=
  mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0 (x12SolE10 sc op μ₁ m₁)
    ((phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃)
theorem eqE10_12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqE10_12 sc op μ₁ μ₂ m₁ s₂m =
      mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁) 0 (x12SolE10 sc op μ₁ m₁)
        ((phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃) := rfl
@[simp] theorem x11R_eqE10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x11R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) = (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x21R_eqE10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x21R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) = 0 := rfl
@[simp] theorem x12R_eqE10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) = x12SolE10 sc op μ₁ m₁ := rfl
@[simp] theorem x22R_eqE10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) :
    x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) = (phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := rfl

/-- Reduced 4D family `\mathcal{E}_{01}^{01}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : State4 :=
  mkState4 0 ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) 0 x22
theorem eqE01_01At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m x22 : ℝ) :
    eqE01_01At sc op μ₂ s₂m x22 =
      mkState4 0 ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) 0 x22 := rfl
@[simp] theorem x11R_eqE01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x11R (eqE01_01At sc op μ₂ s₂m x22) = 0 := rfl
@[simp] theorem x21R_eqE01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) :
    x21R (eqE01_01At sc op μ₂ s₂m x22) =
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := rfl
@[simp] theorem x12R_eqE01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x12R (eqE01_01At sc op μ₂ s₂m x22) = 0 := rfl
@[simp] theorem x22R_eqE01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x22R (eqE01_01At sc op μ₂ s₂m x22) = x22 := rfl

/-- Unique root `X_2^{2*}` of `f_2(x) = g_2(x)` for `\mathcal{E}_{01}^{01}` (returning `0` outside
the existence regime). -/
noncomputable def x22E01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m : ℝ) : ℝ := by
  classical
  let x21 := (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃
  exact if h : ∃ x ∈ Ioo x21 (op.s2In / sc.k₃), f2Fun sc op μ₂ x = g2Fun op x21 x then
    Classical.choose h
  else 0
theorem x22E01_01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x22E01_01 sc op μ₂ s₂m = by
      classical
      let x21 := (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃
      exact if h : ∃ x ∈ Ioo x21 (op.s2In / sc.k₃), f2Fun sc op μ₂ x = g2Fun op x21 x then
        Classical.choose h
      else 0 := rfl

private lemma x21_E01_bounds {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hs2 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    let x21 := (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃
    0 < x21 ∧ x21 < op.s2In / sc.k₃ ∧ x1m sc op s₂m ≤ x21 := by
  have hne : lambda21One op μ₂ s₂m ≠ ⊤ := ne_top_of_lt hs2
  obtain ⟨⟨hs_pos, hs_le⟩, _⟩ := lambda21_eq_coe_untop h₂ hne
  have heq : lambda21One op μ₂ s₂m = ((lambda21One op μ₂ s₂m).untop hne : WithTop ℝ) :=
    (WithTop.coe_untop _ hne).symm
  have hs_lt : (lambda21One op μ₂ s₂m).untop hne < op.s2In := by
    rw [← WithTop.coe_lt_coe, ← heq]; exact hs2
  have hu : (lambda21One op μ₂ s₂m).untopD 0 = (lambda21One op μ₂ s₂m).untop hne := by
    conv_lhs => rw [heq]
    exact WithTop.untopD_coe _ _
  rw [hu, x1m_def]
  exact ⟨div_pos (sub_pos.mpr hs_lt) sc.k₃_pos,
    div_lt_div_of_pos_right (sub_lt_self op.s2In hs_pos) sc.k₃_pos,
    div_le_div_of_nonneg_right (sub_le_sub_left hs_le op.s2In) sc.k₃_nonneg⟩

theorem x22E01_01_mem_Ioo {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hs2 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    x22E01_01 sc op μ₂ s₂m ∈
      Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃) := by
  classical
  obtain ⟨hpos, hlt, -⟩ := x21_E01_bounds (sc := sc) h₂ hs2
  obtain ⟨x, hx⟩ := lemH2_exists (sc := sc) h₂ hpos hlt
  have hcond : ∃ y ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃),
      f2Fun sc op μ₂ y = g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) y :=
    ⟨x, hx⟩
  rw [x22E01_01_def]; dsimp only; rw [dite_eq_left hcond]
  exact (Classical.choose_spec hcond).1

theorem x22E01_01_spec {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hs2 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    f2Fun sc op μ₂ (x22E01_01 sc op μ₂ s₂m) =
      g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        (x22E01_01 sc op μ₂ s₂m) := by
  classical
  obtain ⟨hpos, hlt, -⟩ := x21_E01_bounds (sc := sc) h₂ hs2
  obtain ⟨x, hx⟩ := lemH2_exists (sc := sc) h₂ hpos hlt
  have hcond : ∃ y ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃),
      f2Fun sc op μ₂ y = g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) y :=
    ⟨x, hx⟩
  rw [x22E01_01_def]; dsimp only; rw [dite_eq_left hcond]
  exact (Classical.choose_spec hcond).2

theorem x22E01_01_pos {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hs2 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    0 < x22E01_01 sc op μ₂ s₂m :=
  (x21_E01_bounds h₂ hs2).1.trans (x22E01_01_mem_Ioo h₂ hs2).1

theorem x22E01_01_eq_of_mem_Ioo {sc : StoichCoeffs} {op : SerialOpParams} {μ₂ : ℝ → ℝ} {s₂m x : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hs2 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hx_mem : x ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃))
    (heq : f2Fun sc op μ₂ x = g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x) :
    x22E01_01 sc op μ₂ s₂m = x := by
  obtain ⟨hpos, hlt, hxm⟩ := x21_E01_bounds (sc := sc) h₂ hs2
  obtain ⟨u, -, huniq⟩ := lemH2_unique h₂ hpos hlt hxm
  have h1 := huniq _ ⟨x22E01_01_mem_Ioo h₂ hs2, x22E01_01_spec h₂ hs2⟩
  have h2 := huniq x ⟨hx_mem, heq⟩
  exact h1.trans h2.symm

/-- Canonical unique reduced 4D equilibrium `\mathcal{E}_{01}^{01}`. -/
noncomputable def eqE01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State4 :=
  eqE01_01At sc op μ₂ s₂m (x22E01_01 sc op μ₂ s₂m)
theorem eqE01_01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqE01_01 sc op μ₂ s₂m = eqE01_01At sc op μ₂ s₂m (x22E01_01 sc op μ₂ s₂m) := rfl
@[simp] theorem x11R_eqE01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x11R (eqE01_01 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x21R_eqE01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x21R (eqE01_01 sc op μ₂ s₂m) = (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := rfl
@[simp] theorem x12R_eqE01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x12R (eqE01_01 sc op μ₂ s₂m) = 0 := rfl
@[simp] theorem x22R_eqE01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    x22R (eqE01_01 sc op μ₂ s₂m) = x22E01_01 sc op μ₂ s₂m := rfl

/-- Reduced 4D family `\mathcal{E}_{02}^{01}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : State4 :=
  mkState4 0 ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) 0 x22
theorem eqE02_01At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m x22 : ℝ) :
    eqE02_01At sc op μ₂ s₂m x22 =
      mkState4 0 ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) 0 x22 := rfl
@[simp] theorem x11R_eqE02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x11R (eqE02_01At sc op μ₂ s₂m x22) = 0 := rfl
@[simp] theorem x21R_eqE02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) :
    x21R (eqE02_01At sc op μ₂ s₂m x22) =
      (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := rfl
@[simp] theorem x12R_eqE02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x12R (eqE02_01At sc op μ₂ s₂m x22) = 0 := rfl
@[simp] theorem x22R_eqE02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : x22R (eqE02_01At sc op μ₂ s₂m x22) = x22 := rfl

/-- Reduced 4D family `\mathcal{E}_{01}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State4 :=
  mkState4 0 ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
    ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22
theorem eqE01_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22 =
      mkState4 0 ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 := rfl
@[simp] theorem x11R_eqE01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x11R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) = 0 := rfl
@[simp] theorem x21R_eqE01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := rfl
@[simp] theorem x12R_eqE01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x22R_eqE01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x22R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) = x22 := rfl

/-- Reduced 4D family `\mathcal{E}_{02}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State4 :=
  mkState4 0 ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
    ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22
theorem eqE02_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22 =
      mkState4 0 ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 := rfl
@[simp] theorem x11R_eqE02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x11R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) = 0 := rfl
@[simp] theorem x21R_eqE02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := rfl
@[simp] theorem x12R_eqE02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x22R_eqE02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x22R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) = x22 := rfl

/-- Reduced 4D family `\mathcal{E}_{11}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State4 :=
  mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)
    ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F11 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
    (x12SolE10 sc op μ₁ m₁) x22
theorem eqE11_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22 =
      mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)
        ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F11 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
        (x12SolE10 sc op μ₁ m₁) x22 := rfl
@[simp] theorem x11R_eqE11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x21R_eqE11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F11 sc op μ₁ μ₂ m₁ s₂m).untopD 0) := rfl
@[simp] theorem x12R_eqE11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) = x12SolE10 sc op μ₁ m₁ := rfl
@[simp] theorem x22R_eqE11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x22R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) = x22 := rfl

/-- Reduced 4D family `\mathcal{E}_{12}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqE12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State4 :=
  mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)
    ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F12 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
    (x12SolE10 sc op μ₁ m₁) x22
theorem eqE12_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22 =
      mkState4 ((op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁)
        ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F12 sc op μ₁ μ₂ m₁ s₂m).untopD 0))
        (x12SolE10 sc op μ₁ m₁) x22 := rfl
@[simp] theorem x11R_eqE12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := rfl
@[simp] theorem x21R_eqE12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) =
      (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (F12 sc op μ₁ μ₂ m₁ s₂m).untopD 0) := rfl
@[simp] theorem x12R_eqE12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) = x12SolE10 sc op μ₁ m₁ := rfl
@[simp] theorem x22R_eqE12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : x22R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) = x22 := rfl

/-! ### 8D Lifted Equilibrium Constructors `\mathcal{F}_{ij}^{kl}` -/

/-- Lifted 8D washout equilibrium `\mathcal{F}_{00}^{00}`. -/
noncomputable def eqF00_00 (sc : StoichCoeffs) (op : SerialOpParams) : State8 :=
  liftToOmega sc op eqE00_00
/-- Lifted 8D equilibrium `\mathcal{F}_{00}^{01}`. -/
noncomputable def eqF00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State8 :=
  liftToOmega sc op (eqE00_01 sc op μ₂ s₂m)
/-- Lifted 8D equilibrium `\mathcal{F}_{00}^{02}`. -/
noncomputable def eqF00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State8 :=
  liftToOmega sc op (eqE00_02 sc op μ₂ s₂m)
/-- Lifted 8D equilibrium `\mathcal{F}_{00}^{10}`. -/
noncomputable def eqF00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    State8 :=
  liftToOmega sc op (eqE00_10 sc op μ₁ m₁)
/-- Lifted 8D equilibrium `\mathcal{F}_{00}^{11}`. -/
noncomputable def eqF00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State8 :=
  liftToOmega sc op (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)
/-- Lifted 8D equilibrium `\mathcal{F}_{00}^{12}`. -/
noncomputable def eqF00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State8 :=
  liftToOmega sc op (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)
/-- Lifted 8D equilibrium `\mathcal{F}_{10}^{10}`. -/
noncomputable def eqF10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    State8 :=
  liftToOmega sc op (eqE10_10 sc op μ₁ m₁)
/-- Lifted 8D equilibrium `\mathcal{F}_{10}^{11}`. -/
noncomputable def eqF10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State8 :=
  liftToOmega sc op (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)
/-- Lifted 8D equilibrium `\mathcal{F}_{10}^{12}`. -/
noncomputable def eqF10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : State8 :=
  liftToOmega sc op (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)
/-- Lifted 8D family `\mathcal{F}_{01}^{01}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE01_01At sc op μ₂ s₂m x22)
/-- Canonical unique lifted 8D equilibrium `\mathcal{F}_{01}^{01}`. -/
noncomputable def eqF01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    State8 :=
  liftToOmega sc op (eqE01_01 sc op μ₂ s₂m)
/-- Lifted 8D family `\mathcal{F}_{02}^{01}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE02_01At sc op μ₂ s₂m x22)
/-- Lifted 8D family `\mathcal{F}_{01}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)
/-- Lifted 8D family `\mathcal{F}_{02}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)
/-- Lifted 8D family `\mathcal{F}_{11}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)
/-- Lifted 8D family `\mathcal{F}_{12}^{11}` parameterized by `x22 : ℝ`. -/
noncomputable def eqF12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) : State8 :=
  liftToOmega sc op (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)

theorem eqF00_00_def (sc : StoichCoeffs) (op : SerialOpParams) :
    eqF00_00 sc op = liftToOmega sc op eqE00_00 := rfl
theorem eqF00_01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqF00_01 sc op μ₂ s₂m = liftToOmega sc op (eqE00_01 sc op μ₂ s₂m) := rfl
theorem eqF00_02_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqF00_02 sc op μ₂ s₂m = liftToOmega sc op (eqE00_02 sc op μ₂ s₂m) := rfl
theorem eqF00_10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    eqF00_10 sc op μ₁ m₁ = liftToOmega sc op (eqE00_10 sc op μ₁ m₁) := rfl
theorem eqF00_11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqF00_11 sc op μ₁ μ₂ m₁ s₂m = liftToOmega sc op (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) := rfl
theorem eqF00_12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqF00_12 sc op μ₁ μ₂ m₁ s₂m = liftToOmega sc op (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) := rfl
theorem eqF10_10_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (m₁ : ℝ) :
    eqF10_10 sc op μ₁ m₁ = liftToOmega sc op (eqE10_10 sc op μ₁ m₁) := rfl
theorem eqF10_11_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqF10_11 sc op μ₁ μ₂ m₁ s₂m = liftToOmega sc op (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) := rfl
theorem eqF10_12_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    eqF10_12 sc op μ₁ μ₂ m₁ s₂m = liftToOmega sc op (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) := rfl
theorem eqF01_01At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m x22 : ℝ) :
    eqF01_01At sc op μ₂ s₂m x22 = liftToOmega sc op (eqE01_01At sc op μ₂ s₂m x22) := rfl
theorem eqF01_01_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m : ℝ) :
    eqF01_01 sc op μ₂ s₂m = liftToOmega sc op (eqE01_01 sc op μ₂ s₂m) := rfl
theorem eqF02_01At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (s₂m x22 : ℝ) :
    eqF02_01At sc op μ₂ s₂m x22 = liftToOmega sc op (eqE02_01At sc op μ₂ s₂m x22) := rfl
theorem eqF01_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22 = liftToOmega sc op (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  rfl
theorem eqF02_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22 = liftToOmega sc op (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  rfl
theorem eqF11_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22 = liftToOmega sc op (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  rfl
theorem eqF12_11At_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22 = liftToOmega sc op (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  rfl

@[simp] theorem projReduced_eqF00_00 (sc : StoichCoeffs) (op : SerialOpParams) :
    projReduced (eqF00_00 sc op) = eqE00_00 := projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF00_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m : ℝ) : projReduced (eqF00_01 sc op μ₂ s₂m) = eqE00_01 sc op μ₂ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF00_02 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m : ℝ) : projReduced (eqF00_02 sc op μ₂ s₂m) = eqE00_02 sc op μ₂ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF00_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ)
    (m₁ : ℝ) : projReduced (eqF00_10 sc op μ₁ m₁) = eqE00_10 sc op μ₁ m₁ :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF00_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : projReduced (eqF00_11 sc op μ₁ μ₂ m₁ s₂m) = eqE00_11 sc op μ₁ μ₂ m₁ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF00_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : projReduced (eqF00_12 sc op μ₁ μ₂ m₁ s₂m) = eqE00_12 sc op μ₁ μ₂ m₁ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF10_10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ)
    (m₁ : ℝ) : projReduced (eqF10_10 sc op μ₁ m₁) = eqE10_10 sc op μ₁ m₁ :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF10_11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : projReduced (eqF10_11 sc op μ₁ μ₂ m₁ s₂m) = eqE10_11 sc op μ₁ μ₂ m₁ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF10_12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : projReduced (eqF10_12 sc op μ₁ μ₂ m₁ s₂m) = eqE10_12 sc op μ₁ μ₂ m₁ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF01_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : projReduced (eqF01_01At sc op μ₂ s₂m x22) = eqE01_01At sc op μ₂ s₂m x22 :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF01_01 (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m : ℝ) : projReduced (eqF01_01 sc op μ₂ s₂m) = eqE01_01 sc op μ₂ s₂m :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF02_01At (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (s₂m x22 : ℝ) : projReduced (eqF02_01At sc op μ₂ s₂m x22) = eqE02_01At sc op μ₂ s₂m x22 :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF01_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    projReduced (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) = eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22 :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF02_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    projReduced (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) = eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22 :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF11_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    projReduced (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) = eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22 :=
  projReduced_liftToOmega _ _ _
@[simp] theorem projReduced_eqF12_11At (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m x22 : ℝ) :
    projReduced (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) = eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22 :=
  projReduced_liftToOmega _ _ _

/-! ## 2. Impossibility of the Seven Absent Equilibrium Patterns -/

/-- Under `IsReducedEq`, washing out species 1 in reactor 2 forces washout in reactor 1. -/
theorem x11R_eq_zero_of_isReducedEq_of_x12R_eq_zero {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx12 : x12R x = 0) :
    x11R x = 0 := by
  have hlo := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx).2
  rw [isLowerEq_iff] at hlo
  have h := hlo.2.2.2.2.1
  rw [hx12, mul_zero, zero_add, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left op.D₂_ne_zero

/-- Under `IsReducedEq`, washing out species 2 in reactor 2 forces washout in reactor 1. -/
theorem x21R_eq_zero_of_isReducedEq_of_x22R_eq_zero {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx22 : x22R x = 0) :
    x21R x = 0 := by
  have hlo := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx).2
  rw [isLowerEq_iff] at hlo
  have h := hlo.2.2.2.2.2
  rw [hx22, mul_zero, zero_add, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left op.D₂_ne_zero

/-- Impossibility of pattern `\mathcal{E}_{10}^{00}` (`X₁¹>0, X₂¹=0, X₁²=0, X₂²=0`). -/
theorem not_isReducedEq_E10_00 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ x21R x = 0 ∧ x12R x = 0 ∧ x22R x = 0) :=
  fun ⟨hx, hx11, _, hx12, _⟩ ↦
    hx11.ne' (x11R_eq_zero_of_isReducedEq_of_x12R_eq_zero hx hx12)

/-- Impossibility of pattern `\mathcal{E}_{10}^{0i}` (`X₁¹>0, X₂¹=0, X₁²=0, X₂²>0`). -/
theorem not_isReducedEq_E10_0i {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ x21R x = 0 ∧ x12R x = 0 ∧ 0 < x22R x) :=
  fun ⟨hx, hx11, _, hx12, _⟩ ↦
    hx11.ne' (x11R_eq_zero_of_isReducedEq_of_x12R_eq_zero hx hx12)

/-- Impossibility of pattern `\mathcal{E}_{0i}^{00}` (`X₁¹=0, X₂¹>0, X₁²=0, X₂²=0`). -/
theorem not_isReducedEq_E0i_00 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧ x22R x = 0) :=
  fun ⟨hx, _, hx21, _, hx22⟩ ↦
    hx21.ne' (x21R_eq_zero_of_isReducedEq_of_x22R_eq_zero hx hx22)

/-- Impossibility of pattern `\mathcal{E}_{0i}^{10}` (`X₁¹=0, X₂¹>0, X₁²>0, X₂²=0`). -/
theorem not_isReducedEq_E0i_10 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ 0 < x12R x ∧ x22R x = 0) :=
  fun ⟨hx, _, hx21, _, hx22⟩ ↦
    hx21.ne' (x21R_eq_zero_of_isReducedEq_of_x22R_eq_zero hx hx22)

/-- Impossibility of pattern `\mathcal{E}_{1i}^{00}` (`X₁¹>0, X₂¹>0, X₁²=0, X₂²=0`). -/
theorem not_isReducedEq_E1i_00 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ 0 < x21R x ∧ x12R x = 0 ∧ x22R x = 0) :=
  fun ⟨hx, hx11, _, hx12, _⟩ ↦
    hx11.ne' (x11R_eq_zero_of_isReducedEq_of_x12R_eq_zero hx hx12)

/-- Impossibility of pattern `\mathcal{E}_{1i}^{10}` (`X₁¹>0, X₂¹>0, X₁²>0, X₂²=0`). -/
theorem not_isReducedEq_E1i_10 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ 0 < x21R x ∧ 0 < x12R x ∧ x22R x = 0) :=
  fun ⟨hx, _, hx21, _, hx22⟩ ↦
    hx21.ne' (x21R_eq_zero_of_isReducedEq_of_x22R_eq_zero hx hx22)

/-- Impossibility of pattern `\mathcal{E}_{1i}^{01}` (`X₁¹>0, X₂¹>0, X₁²=0, X₂²>0`). -/
theorem not_isReducedEq_E1i_01 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x : State4} :
    ¬ (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ 0 < x21R x ∧ x12R x = 0 ∧ 0 < x22R x) :=
  fun ⟨hx, hx11, _, hx12, _⟩ ↦
    hx11.ne' (x11R_eq_zero_of_isReducedEq_of_x12R_eq_zero hx hx12)

end Papers.arxiv_2408_04984
