module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nektarios Vlahakis, "The Schwarzian
   Approach in Sturm-Liouville Problems", arXiv:2405.12549 (v1),
   https://arxiv.org/abs/2405.12549v1, DOI: https://doi.org/10.3390/sym16060648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12549.Minimalist

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Stability Systems and Symmetrical Schwarzian Formulations

Formalizes **Section 5** (`\label{secstability}`, Eqs. 23–30 & Endnote 4) and **Appendix B**
(`\label{appendixsturmstability}`, Eqs. 40–62) of Vlahakis (`arXiv:2405.12549v1`): $2 \times 2$
linear stability ODEs, index duality `swap`, scalar Sturm–Liouville and oscillator reductions,
minimalist Riccati equations, all four Schwarzian-$g$/$\Phi$ systems with eigenfunction
reconstructions and Schwarzian identities, and the symmetrical $(\mathcal{Y}, \Phi_1, \Phi_2)$
system.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_12549
open Filter Topology Set

/-! ### 1. Core Stability Coefficients, Scalar Invariants, and ODE System Predicates -/

/-- Coefficient functions $(\mathcal{D}, \mathcal{F}_{11}, \mathcal{F}_{12}, \mathcal{F}_{21},
\mathcal{F}_{22})$ of the $2 \times 2$ linear stability system (Eq. 23). -/
@[ext] structure StabilityCoeffs (𝕜 A : Type*) where
  /-- Common denominator function $\mathcal{D}(\varpi)$ of the $2 \times 2$ stability system. -/
  D : 𝕜 → A
  /-- Upper-left matrix entry $\mathcal{F}_{11}(\varpi)$ coupling $y_1'$ to $y_1$. -/
  F₁₁ : 𝕜 → A
  /-- Upper-right matrix entry $\mathcal{F}_{12}(\varpi)$ coupling $y_1'$ to $y_2$. -/
  F₁₂ : 𝕜 → A
  /-- Lower-left matrix entry $\mathcal{F}_{21}(\varpi)$ coupling $y_2'$ to $y_1$. -/
  F₂₁ : 𝕜 → A
  /-- Lower-right matrix entry $\mathcal{F}_{22}(\varpi)$ coupling $y_2'$ to $y_2$. -/
  F₂₂ : 𝕜 → A

section SwapLemmas
variable {𝕜 A : Type*} (c : StabilityCoeffs 𝕜 A)
/-- Index-swap involution exchanging $\mathcal{F}_{11} \leftrightarrow \mathcal{F}_{22}$ and
$\mathcal{F}_{12} \leftrightarrow \mathcal{F}_{21}$ while preserving $\mathcal{D}$. -/
def StabilityCoeffs.swap : StabilityCoeffs 𝕜 A := ⟨c.D, c.F₂₂, c.F₂₁, c.F₁₂, c.F₁₁⟩
theorem StabilityCoeffs.swap_def : c.swap = ⟨c.D, c.F₂₂, c.F₂₁, c.F₁₂, c.F₁₁⟩ := by rfl
@[simp] theorem StabilityCoeffs.swap_D : c.swap.D = c.D := by rfl
@[simp] theorem StabilityCoeffs.swap_F₁₁ : c.swap.F₁₁ = c.F₂₂ := by rfl
@[simp] theorem StabilityCoeffs.swap_F₁₂ : c.swap.F₁₂ = c.F₂₁ := by rfl
@[simp] theorem StabilityCoeffs.swap_F₂₁ : c.swap.F₂₁ = c.F₁₂ := by rfl
@[simp] theorem StabilityCoeffs.swap_F₂₂ : c.swap.F₂₂ = c.F₁₁ := by rfl
@[simp] theorem StabilityCoeffs.swap_swap : c.swap.swap = c := by rfl
end SwapLemmas

section NormedFieldDefs
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- First-order $2 \times 2$ linear stability differential system (Eq. 23). -/
def IsStabilityODESystemOn (c : StabilityCoeffs 𝕜 A) (y₁ y₂ : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt y₁ (-((c.F₁₁ ϖ * y₁ ϖ + c.F₁₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ ∧
    HasDerivAt y₂ (-((c.F₂₁ ϖ * y₁ ϖ + c.F₂₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ
theorem isStabilityODESystemOn_def (c : StabilityCoeffs 𝕜 A) (y₁ y₂ : 𝕜 → A) (S : Set 𝕜) :
    IsStabilityODESystemOn c y₁ y₂ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧
      HasDerivAt y₁ (-((c.F₁₁ ϖ * y₁ ϖ + c.F₁₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ ∧
      HasDerivAt y₂ (-((c.F₂₁ ϖ * y₁ ϖ + c.F₂₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ) := by rfl
@[simp] theorem isStabilityODESystemOn_iff {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityODESystemOn c y₁ y₂ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧
      HasDerivAt y₁ (-((c.F₁₁ ϖ * y₁ ϖ + c.F₁₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ ∧
      HasDerivAt y₂ (-((c.F₂₁ ϖ * y₁ ϖ + c.F₂₂ ϖ * y₂ ϖ) / c.D ϖ)) ϖ := by rfl
theorem IsStabilityODESystemOn.mono {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S T : Set 𝕜}
    (h : IsStabilityODESystemOn c y₁ y₂ S) (hTS : T ⊆ S) : IsStabilityODESystemOn c y₁ y₂ T :=
  fun ϖ hϖ ↦ h ϖ (hTS hϖ)
theorem IsStabilityODESystemOn.const_mul {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S : Set 𝕜}
    (h : IsStabilityODESystemOn c y₁ y₂ S) (K : A) :
    IsStabilityODESystemOn c (fun ϖ ↦ K * y₁ ϖ) (fun ϖ ↦ K * y₂ ϖ) S := fun ϖ hϖ ↦
  let ⟨hD, hy₁, hy₂⟩ := h ϖ hϖ
  ⟨hD, by convert hy₁.const_mul K using 1; ring, by convert hy₂.const_mul K using 1; ring⟩
theorem isStabilityODESystemOn_swap_iff {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityODESystemOn c.swap y₂ y₁ S ↔ IsStabilityODESystemOn c y₁ y₂ S := by
  simp only [isStabilityODESystemOn_iff, StabilityCoeffs.swap_D, StabilityCoeffs.swap_F₁₁,
    StabilityCoeffs.swap_F₁₂, StabilityCoeffs.swap_F₂₁, StabilityCoeffs.swap_F₂₂]
  refine forall₂_congr fun _ _ ↦ ⟨fun ⟨hD, h₂, h₁⟩ ↦ ⟨hD, ?_, ?_⟩, fun ⟨hD, h₁, h₂⟩ ↦ ⟨hD, ?_, ?_⟩⟩
  all_goals first | (convert h₁ using 2; ring) | (convert h₂ using 2; ring)

/-- Second-order linear scalar ODE $y'' + 2 \gamma y' + b y = 0$ on $S$ (Eqs. 24–25, 40, 50). -/
def IsScalarStabilityODEOn (γ b y : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, DifferentiableAt 𝕜 y ϖ ∧ DifferentiableAt 𝕜 (deriv y) ϖ ∧
    deriv (deriv y) ϖ + 2 * γ ϖ * deriv y ϖ + b ϖ * y ϖ = 0
theorem isScalarStabilityODEOn_def (γ b y : 𝕜 → A) (S : Set 𝕜) : IsScalarStabilityODEOn γ b y S =
    (∀ ϖ ∈ S, DifferentiableAt 𝕜 y ϖ ∧ DifferentiableAt 𝕜 (deriv y) ϖ ∧
      deriv (deriv y) ϖ + 2 * γ ϖ * deriv y ϖ + b ϖ * y ϖ = 0) := by rfl
@[simp] theorem isScalarStabilityODEOn_iff {γ b y : 𝕜 → A} {S : Set 𝕜} :
    IsScalarStabilityODEOn γ b y S ↔ ∀ ϖ ∈ S, DifferentiableAt 𝕜 y ϖ ∧
      DifferentiableAt 𝕜 (deriv y) ϖ ∧
      deriv (deriv y) ϖ + 2 * γ ϖ * deriv y ϖ + b ϖ * y ϖ = 0 := by rfl

/-- Damping coefficient $\gamma_1$ for the $y_1$ formulation (Eqs. 24, 41). -/
def stabilityGamma1 (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) + c.F₁₂ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₁₂ z) ϖ
theorem stabilityGamma1_def (c : StabilityCoeffs 𝕜 A) : stabilityGamma1 c = fun ϖ ↦
    (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) +
      c.F₁₂ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₁₂ z) ϖ := by rfl
@[simp] theorem stabilityGamma1_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityGamma1 c ϖ =
    (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) +
      c.F₁₂ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₁₂ z) ϖ := by rfl
/-- Potential coefficient $b_1$ for the $y_1$ formulation (Eqs. 24, 41). -/
def stabilityB1 (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
    c.F₁₂ ϖ / c.D ϖ * deriv (fun z ↦ c.F₁₁ z / c.F₁₂ z) ϖ
theorem stabilityB1_def (c : StabilityCoeffs 𝕜 A) : stabilityB1 c = fun ϖ ↦
    (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
      c.F₁₂ ϖ / c.D ϖ * deriv (fun z ↦ c.F₁₁ z / c.F₁₂ z) ϖ := by rfl
@[simp] theorem stabilityB1_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityB1 c ϖ =
    (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
      c.F₁₂ ϖ / c.D ϖ * deriv (fun z ↦ c.F₁₁ z / c.F₁₂ z) ϖ := by rfl
/-- Oscillator squared wavenumber $\kappa_1^2 = b_1 - \gamma_1^2 - \gamma_1'$ (Eq. 43). -/
def stabilityKappa1Sq (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  stabilityB1 c ϖ - stabilityGamma1 c ϖ ^ 2 - deriv (stabilityGamma1 c) ϖ
theorem stabilityKappa1Sq_def (c : StabilityCoeffs 𝕜 A) : stabilityKappa1Sq c =
    fun ϖ ↦ stabilityB1 c ϖ - stabilityGamma1 c ϖ ^ 2 - deriv (stabilityGamma1 c) ϖ := by rfl
@[simp] theorem stabilityKappa1Sq_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityKappa1Sq c ϖ =
    stabilityB1 c ϖ - stabilityGamma1 c ϖ ^ 2 - deriv (stabilityGamma1 c) ϖ := by rfl
/-- Damping coefficient $\gamma_2$ for the $y_2$ formulation (Eqs. 25, 51). -/
def stabilityGamma2 (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) + c.F₂₁ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₂₁ z) ϖ
theorem stabilityGamma2_def (c : StabilityCoeffs 𝕜 A) : stabilityGamma2 c = fun ϖ ↦
    (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) +
      c.F₂₁ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₂₁ z) ϖ := by rfl
@[simp] theorem stabilityGamma2_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityGamma2 c ϖ =
    (c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ) +
      c.F₂₁ ϖ / (2 * c.D ϖ) * deriv (fun z ↦ c.D z / c.F₂₁ z) ϖ := by rfl
/-- Potential coefficient $b_2$ for the $y_2$ formulation (Eqs. 25, 51). -/
def stabilityB2 (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
    c.F₂₁ ϖ / c.D ϖ * deriv (fun z ↦ c.F₂₂ z / c.F₂₁ z) ϖ
theorem stabilityB2_def (c : StabilityCoeffs 𝕜 A) : stabilityB2 c = fun ϖ ↦
    (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
      c.F₂₁ ϖ / c.D ϖ * deriv (fun z ↦ c.F₂₂ z / c.F₂₁ z) ϖ := by rfl
@[simp] theorem stabilityB2_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityB2 c ϖ =
    (c.F₁₁ ϖ * c.F₂₂ ϖ - c.F₁₂ ϖ * c.F₂₁ ϖ) / c.D ϖ ^ 2 +
      c.F₂₁ ϖ / c.D ϖ * deriv (fun z ↦ c.F₂₂ z / c.F₂₁ z) ϖ := by rfl
/-- Oscillator squared wavenumber $\kappa_2^2 = b_2 - \gamma_2^2 - \gamma_2'$ (Eq. 53). -/
def stabilityKappa2Sq (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : A :=
  stabilityB2 c ϖ - stabilityGamma2 c ϖ ^ 2 - deriv (stabilityGamma2 c) ϖ
theorem stabilityKappa2Sq_def (c : StabilityCoeffs 𝕜 A) : stabilityKappa2Sq c =
    fun ϖ ↦ stabilityB2 c ϖ - stabilityGamma2 c ϖ ^ 2 - deriv (stabilityGamma2 c) ϖ := by rfl
@[simp] theorem stabilityKappa2Sq_apply (c : StabilityCoeffs 𝕜 A) (ϖ : 𝕜) : stabilityKappa2Sq c ϖ =
    stabilityB2 c ϖ - stabilityGamma2 c ϖ ^ 2 - deriv (stabilityGamma2 c) ϖ := by rfl
theorem stabilityGamma1_swap (c : StabilityCoeffs 𝕜 A) :
    stabilityGamma1 c.swap = stabilityGamma2 c := by ext ϖ; simp; ring
theorem stabilityB1_swap (c : StabilityCoeffs 𝕜 A) : stabilityB1 c.swap = stabilityB2 c := by
  ext ϖ; simp; ring
theorem stabilityKappa1Sq_swap (c : StabilityCoeffs 𝕜 A) :
    stabilityKappa1Sq c.swap = stabilityKappa2Sq c := by
  ext ϖ; rw [stabilityKappa1Sq_apply, stabilityKappa2Sq_apply, stabilityGamma1_swap,
    stabilityB1_swap]

/-- Minimalist Riccati equation for $Y = y_1 / y_2$ (Eq. 26). -/
def IsStabilityRiccatiYOn (c : StabilityCoeffs 𝕜 A) (Y : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y
    (c.F₂₁ ϖ / c.D ϖ * Y ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y ϖ - c.F₁₂ ϖ / c.D ϖ) ϖ
theorem isStabilityRiccatiYOn_def (c : StabilityCoeffs 𝕜 A) (Y : 𝕜 → A) (S : Set 𝕜) :
    IsStabilityRiccatiYOn c Y S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y
      (c.F₂₁ ϖ / c.D ϖ * Y ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y ϖ -
        c.F₁₂ ϖ / c.D ϖ) ϖ) := by rfl
@[simp] theorem isStabilityRiccatiYOn_iff {c : StabilityCoeffs 𝕜 A} {Y : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityRiccatiYOn c Y S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y
      (c.F₂₁ ϖ / c.D ϖ * Y ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y ϖ -
        c.F₁₂ ϖ / c.D ϖ) ϖ := by rfl
/-- Reciprocal Riccati equation for $W = 1 / Y = y_2 / y_1$ (Eqs. 30a, 46a). -/
def IsStabilityRiccatiInvYOn (c : StabilityCoeffs 𝕜 A) (W : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt W
    (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * W ϖ + c.F₁₂ ϖ / c.D ϖ * W ϖ ^ 2) ϖ
theorem isStabilityRiccatiInvYOn_def (c : StabilityCoeffs 𝕜 A) (W : 𝕜 → A) (S : Set 𝕜) :
    IsStabilityRiccatiInvYOn c W S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt W
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * W ϖ +
        c.F₁₂ ϖ / c.D ϖ * W ϖ ^ 2) ϖ) := by rfl
@[simp] theorem isStabilityRiccatiInvYOn_iff {c : StabilityCoeffs 𝕜 A} {W : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityRiccatiInvYOn c W S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt W
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * W ϖ +
        c.F₁₂ ϖ / c.D ϖ * W ϖ ^ 2) ϖ := by rfl
theorem isStabilityRiccatiYOn_swap_iff {c : StabilityCoeffs 𝕜 A} {W : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityRiccatiYOn c.swap W S ↔ IsStabilityRiccatiInvYOn c W S := by
  simp only [isStabilityRiccatiYOn_iff, isStabilityRiccatiInvYOn_iff, StabilityCoeffs.swap_D,
    StabilityCoeffs.swap_F₁₁, StabilityCoeffs.swap_F₁₂, StabilityCoeffs.swap_F₂₁,
    StabilityCoeffs.swap_F₂₂]
  refine forall₂_congr fun _ _ ↦ ?_; constructor <;> rintro ⟨hD, hW⟩ <;>
    exact ⟨hD, by convert hW using 1; ring⟩
theorem isStabilityRiccatiInvYOn_swap_iff {c : StabilityCoeffs 𝕜 A} {Y : 𝕜 → A} {S : Set 𝕜} :
    IsStabilityRiccatiInvYOn c.swap Y S ↔ IsStabilityRiccatiYOn c Y S := by
  rw [← isStabilityRiccatiYOn_swap_iff, c.swap_swap]
/-- Bridge from `IsStabilityRiccatiYOn` ($A = \mathbb{K}$) on open $S$ to `ODE.IsRiccatiSolOn`. -/
theorem isStabilityRiccatiYOn_self_iff_isRiccatiSolOn {c : StabilityCoeffs 𝕜 𝕜} {Y : 𝕜 → 𝕜}
    {S : Set 𝕜} (hS : IsOpen S) (hD : ∀ ϖ ∈ S, c.D ϖ ≠ 0) : IsStabilityRiccatiYOn c Y S ↔
      ODE.IsRiccatiSolOn (fun ϖ ↦ -(c.F₁₂ ϖ / c.D ϖ)) (fun ϖ ↦ (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ)
        (fun ϖ ↦ c.F₂₁ ϖ / c.D ϖ) Y S := by
  rw [← isCurveRiccatiOn_self_iff hS, isStabilityRiccatiYOn_iff, isCurveRiccatiOn_iff]
  exact forall₂_congr fun ϖ hϖ ↦ ⟨fun ⟨_, hY⟩ ↦ by convert hY using 1; ring,
    fun hY ↦ ⟨hD ϖ hϖ, by convert hY using 1; ring⟩⟩
end NormedFieldDefs

section SplitDefs
variable {ι : Type*}
/-- Two-part Schwarzian-$g$ decomposition $\mathcal{Y}_p - e^{-2\mathcal{Y}_e} / (g + r)$. -/
def stabilityGSplit (Y_p Y_e g : ι → ℂ) (r : ℂ) (ϖ : ι) : ℂ :=
  Y_p ϖ - Complex.exp (-2 * Y_e ϖ) / (g ϖ + r)
theorem stabilityGSplit_def (Y_p Y_e g : ι → ℂ) (r : ℂ) :
    stabilityGSplit Y_p Y_e g r = fun ϖ ↦ Y_p ϖ - Complex.exp (-2 * Y_e ϖ) / (g ϖ + r) := by rfl
@[simp] theorem stabilityGSplit_apply (Y_p Y_e g : ι → ℂ) (r : ℂ) (ϖ : ι) :
    stabilityGSplit Y_p Y_e g r ϖ = Y_p ϖ - Complex.exp (-2 * Y_e ϖ) / (g ϖ + r) := by rfl
/-- Two-part Schwarzian-$\Phi$ decomposition $\mathcal{Y}_p - \mathcal{Y}_c \cot((\Phi + C)/2)$. -/
def stabilityPhiSplit (Y_p Y_c Φ : ι → ℂ) (C : ℂ) (ϖ : ι) : ℂ :=
  Y_p ϖ - Y_c ϖ * Complex.cot ((Φ ϖ + C) / 2)
theorem stabilityPhiSplit_def (Y_p Y_c Φ : ι → ℂ) (C : ℂ) :
    stabilityPhiSplit Y_p Y_c Φ C = fun ϖ ↦ Y_p ϖ - Y_c ϖ * Complex.cot ((Φ ϖ + C) / 2) := by rfl
@[simp] theorem stabilityPhiSplit_apply (Y_p Y_c Φ : ι → ℂ) (C : ℂ) (ϖ : ι) :
    stabilityPhiSplit Y_p Y_c Φ C ϖ = Y_p ϖ - Y_c ϖ * Complex.cot ((Φ ϖ + C) / 2) := by rfl
/-- Symmetrical ratio formula $Y = \mathcal{Y}\sin((\Phi_1 + C)/2)/\sin((\Phi_2 + C)/2)$. -/
def symmetricalStabilityRatio (Ycal Φ₁ Φ₂ : ι → ℂ) (C : ℂ) (ϖ : ι) : ℂ :=
  Ycal ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) / Complex.sin ((Φ₂ ϖ + C) / 2)
theorem symmetricalStabilityRatio_def (Ycal Φ₁ Φ₂ : ι → ℂ) (C : ℂ) :
    symmetricalStabilityRatio Ycal Φ₁ Φ₂ C =
      fun ϖ ↦ Ycal ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) / Complex.sin ((Φ₂ ϖ + C) / 2) := by rfl
@[simp] theorem symmetricalStabilityRatio_apply (Ycal Φ₁ Φ₂ : ι → ℂ) (C : ℂ) (ϖ : ι) :
    symmetricalStabilityRatio Ycal Φ₁ Φ₂ C ϖ =
      Ycal ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) / Complex.sin ((Φ₂ ϖ + C) / 2) := by rfl
end SplitDefs

section ComplexSchwarzianSystemDefs
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Schwarzian-$g$ stability system in the $y_1$ formulation (Eqs. 30, 46). -/
def IsStabilityY1SchwarzianGOn (c : StabilityCoeffs 𝕜 ℂ) (Y₄ Y₃ g₁ : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄ (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
    c.F₁₂ ϖ / c.D ϖ * Y₄ ϖ ^ 2) ϖ ∧ HasDerivAt Y₃ (-(Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ)) +
    (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
    HasDerivAt g₁ (c.F₁₂ ϖ / c.D ϖ * Complex.exp (-2 * Y₃ ϖ)) ϖ
theorem isStabilityY1SchwarzianGOn_def (c : StabilityCoeffs 𝕜 ℂ) (Y₄ Y₃ g₁ : 𝕜 → ℂ) (S : Set 𝕜) :
    IsStabilityY1SchwarzianGOn c Y₄ Y₃ g₁ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ + c.F₁₂ ϖ / c.D ϖ * Y₄ ϖ ^ 2) ϖ ∧
      HasDerivAt Y₃ (-(Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ)) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
      HasDerivAt g₁ (c.F₁₂ ϖ / c.D ϖ * Complex.exp (-2 * Y₃ ϖ)) ϖ) := by rfl
@[simp] theorem isStabilityY1SchwarzianGOn_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ g₁ : 𝕜 → ℂ}
    {S : Set 𝕜} : IsStabilityY1SchwarzianGOn c Y₄ Y₃ g₁ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ + c.F₁₂ ϖ / c.D ϖ * Y₄ ϖ ^ 2) ϖ ∧
      HasDerivAt Y₃ (-(Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ)) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
      HasDerivAt g₁ (c.F₁₂ ϖ / c.D ϖ * Complex.exp (-2 * Y₃ ϖ)) ϖ := by rfl
/-- Schwarzian-$\Phi$ stability system in the $y_1$ formulation (Eqs. 28, 49). -/
def IsStabilityY1SchwarzianPhiOn (c : StabilityCoeffs 𝕜 ℂ) (Y₄ Y₃ Φ₁ : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄ (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
    (Y₄ ϖ ^ 2 - Y₃ ϖ ^ 2) * (c.F₁₂ ϖ / c.D ϖ)) ϖ ∧ HasDerivAt Y₃ (2 * Y₃ ϖ * Y₄ ϖ *
    (c.F₁₂ ϖ / c.D ϖ) + (c.F₁₁ ϖ - c.F₂₂ ϖ) / c.D ϖ * Y₃ ϖ) ϖ ∧
    HasDerivAt Φ₁ (2 * Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ
theorem isStabilityY1SchwarzianPhiOn_def (c : StabilityCoeffs 𝕜 ℂ) (Y₄ Y₃ Φ₁ : 𝕜 → ℂ) (S : Set 𝕜) :
    IsStabilityY1SchwarzianPhiOn c Y₄ Y₃ Φ₁ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
        (Y₄ ϖ ^ 2 - Y₃ ϖ ^ 2) * (c.F₁₂ ϖ / c.D ϖ)) ϖ ∧ HasDerivAt Y₃ (2 * Y₃ ϖ * Y₄ ϖ *
        (c.F₁₂ ϖ / c.D ϖ) + (c.F₁₁ ϖ - c.F₂₂ ϖ) / c.D ϖ * Y₃ ϖ) ϖ ∧
      HasDerivAt Φ₁ (2 * Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ) := by rfl
@[simp] theorem isStabilityY1SchwarzianPhiOn_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ Φ₁ : 𝕜 → ℂ}
    {S : Set 𝕜} : IsStabilityY1SchwarzianPhiOn c Y₄ Y₃ Φ₁ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₄
      (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
        (Y₄ ϖ ^ 2 - Y₃ ϖ ^ 2) * (c.F₁₂ ϖ / c.D ϖ)) ϖ ∧ HasDerivAt Y₃ (2 * Y₃ ϖ * Y₄ ϖ *
        (c.F₁₂ ϖ / c.D ϖ) + (c.F₁₁ ϖ - c.F₂₂ ϖ) / c.D ϖ * Y₃ ϖ) ϖ ∧
      HasDerivAt Φ₁ (2 * Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ := by rfl
/-- Schwarzian-$g$ stability system in the $y_2$ formulation (Appendix B.2, Eq. 56). -/
def IsStabilityY2SchwarzianGOn (c : StabilityCoeffs 𝕜 ℂ) (Y₂ Y₁ g₂ : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂ (c.F₂₁ ϖ / c.D ϖ * Y₂ ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ *
    Y₂ ϖ - c.F₁₂ ϖ / c.D ϖ) ϖ ∧ HasDerivAt Y₁ (-(Y₂ ϖ * (c.F₂₁ ϖ / c.D ϖ)) -
    (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
    HasDerivAt g₂ (c.F₂₁ ϖ / c.D ϖ * Complex.exp (-2 * Y₁ ϖ)) ϖ
theorem isStabilityY2SchwarzianGOn_def (c : StabilityCoeffs 𝕜 ℂ) (Y₂ Y₁ g₂ : 𝕜 → ℂ) (S : Set 𝕜) :
    IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂
      (c.F₂₁ ϖ / c.D ϖ * Y₂ ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₂ ϖ - c.F₁₂ ϖ / c.D ϖ) ϖ ∧
      HasDerivAt Y₁ (-(Y₂ ϖ * (c.F₂₁ ϖ / c.D ϖ)) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
      HasDerivAt g₂ (c.F₂₁ ϖ / c.D ϖ * Complex.exp (-2 * Y₁ ϖ)) ϖ) := by rfl
@[simp] theorem isStabilityY2SchwarzianGOn_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ g₂ : 𝕜 → ℂ}
    {S : Set 𝕜} : IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂
      (c.F₂₁ ϖ / c.D ϖ * Y₂ ϖ ^ 2 + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₂ ϖ - c.F₁₂ ϖ / c.D ϖ) ϖ ∧
      HasDerivAt Y₁ (-(Y₂ ϖ * (c.F₂₁ ϖ / c.D ϖ)) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / (2 * c.D ϖ)) ϖ ∧
      HasDerivAt g₂ (c.F₂₁ ϖ / c.D ϖ * Complex.exp (-2 * Y₁ ϖ)) ϖ := by rfl
theorem isStabilityY1SchwarzianGOn_swap_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ g₂ : 𝕜 → ℂ}
    {S : Set 𝕜} :
    IsStabilityY1SchwarzianGOn c.swap Y₂ Y₁ g₂ S ↔ IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S := by
  simp only [isStabilityY1SchwarzianGOn_iff, isStabilityY2SchwarzianGOn_iff,
    StabilityCoeffs.swap_D, StabilityCoeffs.swap_F₁₁, StabilityCoeffs.swap_F₁₂,
    StabilityCoeffs.swap_F₂₁, StabilityCoeffs.swap_F₂₂]
  refine forall₂_congr fun _ _ ↦ ?_; constructor <;> rintro ⟨hD, h₂, h₁, hg⟩ <;>
    exact ⟨hD, by convert h₂ using 1; ring, by convert h₁ using 1; ring, hg⟩
/-- Schwarzian-$\Phi$ stability system in the $y_2$ formulation (Eq. 59). -/
def IsStabilityY2SchwarzianPhiOn (c : StabilityCoeffs 𝕜 ℂ) (Y₂ Y₁ Φ₂ : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂ ((Y₂ ϖ ^ 2 - Y₁ ϖ ^ 2) * (c.F₂₁ ϖ / c.D ϖ) +
    (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₂ ϖ - c.F₁₂ ϖ / c.D ϖ) ϖ ∧ HasDerivAt Y₁ (2 * Y₁ ϖ * Y₂ ϖ *
    (c.F₂₁ ϖ / c.D ϖ) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₁ ϖ) ϖ ∧
    HasDerivAt Φ₂ (2 * Y₁ ϖ * (c.F₂₁ ϖ / c.D ϖ)) ϖ
theorem isStabilityY2SchwarzianPhiOn_def (c : StabilityCoeffs 𝕜 ℂ) (Y₂ Y₁ Φ₂ : 𝕜 → ℂ) (S : Set 𝕜) :
    IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂
      ((Y₂ ϖ ^ 2 - Y₁ ϖ ^ 2) * (c.F₂₁ ϖ / c.D ϖ) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₂ ϖ -
        c.F₁₂ ϖ / c.D ϖ) ϖ ∧ HasDerivAt Y₁ (2 * Y₁ ϖ * Y₂ ϖ * (c.F₂₁ ϖ / c.D ϖ) +
        (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₁ ϖ) ϖ ∧ HasDerivAt Φ₂ (2 * Y₁ ϖ * (c.F₂₁ ϖ / c.D ϖ)) ϖ) :=
  by rfl
@[simp] theorem isStabilityY2SchwarzianPhiOn_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} : IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ HasDerivAt Y₂
      ((Y₂ ϖ ^ 2 - Y₁ ϖ ^ 2) * (c.F₂₁ ϖ / c.D ϖ) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₂ ϖ -
        c.F₁₂ ϖ / c.D ϖ) ϖ ∧ HasDerivAt Y₁ (2 * Y₁ ϖ * Y₂ ϖ * (c.F₂₁ ϖ / c.D ϖ) +
        (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₁ ϖ) ϖ ∧ HasDerivAt Φ₂ (2 * Y₁ ϖ * (c.F₂₁ ϖ / c.D ϖ)) ϖ :=
  by rfl
theorem isStabilityY1SchwarzianPhiOn_swap_iff {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} :
    IsStabilityY1SchwarzianPhiOn c.swap Y₂ Y₁ Φ₂ S ↔ IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S := by
  simp only [isStabilityY1SchwarzianPhiOn_iff, isStabilityY2SchwarzianPhiOn_iff,
    StabilityCoeffs.swap_D, StabilityCoeffs.swap_F₁₁, StabilityCoeffs.swap_F₁₂,
    StabilityCoeffs.swap_F₂₁, StabilityCoeffs.swap_F₂₂]
  refine forall₂_congr fun _ _ ↦ ?_; constructor <;> rintro ⟨hD, h₂, h₁, hΦ⟩ <;>
    exact ⟨hD, by convert h₂ using 1; ring, h₁, hΦ⟩
/-- Symmetrical dual Schwarzian-$\Phi$ stability system for $(\mathcal{Y}, \Phi_1, \Phi_2)$
(Appendix B.2, Eqs. 61–62). -/
def IsSymmetricalStabilityPhiOn (c : StabilityCoeffs 𝕜 ℂ) (Ycal Φ₁ Φ₂ : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ Ycal ϖ ≠ 0 ∧
    HasDerivAt Φ₁ (2 * (c.F₁₂ ϖ / c.D ϖ) * (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
    HasDerivAt Φ₂ (-2 * (c.F₂₁ ϖ / c.D ϖ) * Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
    HasDerivAt Ycal ((c.F₂₁ ϖ / c.D ϖ * Ycal ϖ ^ 2 - c.F₁₂ ϖ / c.D ϖ) *
      Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Ycal ϖ) ϖ
theorem isSymmetricalStabilityPhiOn_def (c : StabilityCoeffs 𝕜 ℂ) (Ycal Φ₁ Φ₂ : 𝕜 → ℂ) (S : Set 𝕜) :
    IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S = (∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ Ycal ϖ ≠ 0 ∧
      HasDerivAt Φ₁ (2 * (c.F₁₂ ϖ / c.D ϖ) * (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
      HasDerivAt Φ₂ (-2 * (c.F₂₁ ϖ / c.D ϖ) * Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
      HasDerivAt Ycal ((c.F₂₁ ϖ / c.D ϖ * Ycal ϖ ^ 2 - c.F₁₂ ϖ / c.D ϖ) *
        Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Ycal ϖ) ϖ) := by rfl
@[simp] theorem isSymmetricalStabilityPhiOn_iff {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S ↔ ∀ ϖ ∈ S, c.D ϖ ≠ 0 ∧ Ycal ϖ ≠ 0 ∧
      HasDerivAt Φ₁ (2 * (c.F₁₂ ϖ / c.D ϖ) * (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
      HasDerivAt Φ₂ (-2 * (c.F₂₁ ϖ / c.D ϖ) * Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ ∧
      HasDerivAt Ycal ((c.F₂₁ ϖ / c.D ϖ * Ycal ϖ ^ 2 - c.F₁₂ ϖ / c.D ϖ) *
        Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2) + (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Ycal ϖ) ϖ := by rfl
end ComplexSchwarzianSystemDefs

/-! ### 2. Scalar Sturm–Liouville Reductions and Minimalist Riccati Equations -/

section ScalarAndRiccatiReductions
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- **Eq. (23) $\Leftrightarrow$ Eq. (24) & Eqs. (40)–(42)**: exact scalar reduction for $y_1$. -/
theorem isStabilityODESystemOn_iff_scalarY1 [CharZero A] {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A}
    {S : Set 𝕜} (hS : IsOpen S) (hD : ∀ ϖ ∈ S, c.D ϖ ≠ 0) (hF₁₂ : ∀ ϖ ∈ S, c.F₁₂ ϖ ≠ 0)
    (hdD : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.D ϖ) (hdF₁₁ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.F₁₁ ϖ)
    (hdF₁₂ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.F₁₂ ϖ) : IsStabilityODESystemOn c y₁ y₂ S ↔
      IsScalarStabilityODEOn (stabilityGamma1 c) (stabilityB1 c) y₁ S ∧
        ∀ ϖ ∈ S, y₂ ϖ = -(c.D ϖ * deriv y₁ ϖ + c.F₁₁ ϖ * y₁ ϖ) / c.F₁₂ ϖ := by
  rcases c with ⟨D, F₁₁, F₁₂, F₂₁, F₂₂⟩
  have hy₂_comb (hy₂_eq : ∀ ϖ ∈ S, y₂ ϖ = -(D ϖ * deriv y₁ ϖ + F₁₁ ϖ * y₁ ϖ) / F₁₂ ϖ) {ϖ : 𝕜}
      (hϖ : ϖ ∈ S) (hdy₁ : DifferentiableAt 𝕜 y₁ ϖ) (hddy₁ : DifferentiableAt 𝕜 (deriv y₁) ϖ) :
      HasDerivAt y₂ (-(deriv (fun z ↦ D z / F₁₂ z) ϖ * deriv y₁ ϖ + D ϖ / F₁₂ ϖ *
        deriv (deriv y₁) ϖ + (deriv (fun z ↦ F₁₁ z / F₁₂ z) ϖ * y₁ ϖ +
          F₁₁ ϖ / F₁₂ ϖ * deriv y₁ ϖ))) ϖ := by
    have hy₂_ev : y₂ =ᶠ[𝓝 ϖ] fun z ↦ -(D z / F₁₂ z * deriv y₁ z + F₁₁ z / F₁₂ z * y₁ z) := by
      filter_upwards [hS.mem_nhds hϖ] with z hz; have := hF₁₂ z hz; rw [hy₂_eq z hz]; field_simp
    exact (((((hdD ϖ hϖ).fun_div (hdF₁₂ ϖ hϖ) (hF₁₂ ϖ hϖ)).hasDerivAt.fun_mul
      hddy₁.hasDerivAt).fun_add (((hdF₁₁ ϖ hϖ).fun_div (hdF₁₂ ϖ hϖ)
        (hF₁₂ ϖ hϖ)).hasDerivAt.fun_mul hdy₁.hasDerivAt))).fun_neg.congr_of_eventuallyEq hy₂_ev
  refine ⟨fun hsys ↦ ?_, fun ⟨hscal, hy₂_eq⟩ ϖ hϖ ↦ ?_⟩
  · have hy₂_eq : ∀ ϖ ∈ S, y₂ ϖ = -(D ϖ * deriv y₁ ϖ + F₁₁ ϖ * y₁ ϖ) / F₁₂ ϖ := fun ϖ hϖ ↦ by
      obtain ⟨hD_x, hdy₁, _⟩ := hsys ϖ hϖ; have := hF₁₂ ϖ hϖ; rw [hdy₁.deriv]; field_simp; ring
    refine ⟨fun ϖ hϖ ↦ ?_, hy₂_eq⟩; obtain ⟨hD_x, hdy₁, hdy₂⟩ := hsys ϖ hϖ; have hF₁₂_x := hF₁₂ ϖ hϖ
    have hdy₁_ev : deriv y₁ =ᶠ[𝓝 ϖ] fun z ↦ -((F₁₁ z * y₁ z + F₁₂ z * y₂ z) / D z) := by
      filter_upwards [hS.mem_nhds hϖ] with z hz using (hsys z hz).2.1.deriv
    have hddy₁ := ((((hdF₁₁ ϖ hϖ).fun_mul hdy₁.differentiableAt).fun_add
      ((hdF₁₂ ϖ hϖ).fun_mul hdy₂.differentiableAt)).fun_div (hdD ϖ hϖ)
        hD_x).fun_neg.congr_of_eventuallyEq hdy₁_ev
    have hrel := (hy₂_comb hy₂_eq hϖ hdy₁.differentiableAt hddy₁).unique hdy₂
    refine ⟨hdy₁.differentiableAt, hddy₁, ?_⟩; rw [stabilityGamma1_apply, stabilityB1_apply]
    rw [hy₂_eq ϖ hϖ] at hrel; field_simp at hrel ⊢; linear_combination -hrel
  · obtain ⟨hdy₁, hddy₁, hode⟩ := hscal ϖ hϖ; have hD_x := hD ϖ hϖ; have hF₁₂_x := hF₁₂ ϖ hϖ
    refine ⟨hD_x, by convert hdy₁.hasDerivAt using 1; rw [hy₂_eq ϖ hϖ]; field_simp; ring, ?_⟩
    convert hy₂_comb hy₂_eq hϖ hdy₁ hddy₁ using 1; rw [stabilityGamma1_apply, stabilityB1_apply]
      at hode; rw [hy₂_eq ϖ hϖ]; field_simp at hode ⊢; linear_combination hode

/-- **Eq. (23) $\Leftrightarrow$ Eq. (25) & Eqs. (50)–(52)**: exact scalar reduction for $y_2$. -/
theorem isStabilityODESystemOn_iff_scalarY2 [CharZero A] {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A}
    {S : Set 𝕜} (hS : IsOpen S) (hD : ∀ ϖ ∈ S, c.D ϖ ≠ 0) (hF₂₁ : ∀ ϖ ∈ S, c.F₂₁ ϖ ≠ 0)
    (hdD : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.D ϖ) (hdF₂₂ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.F₂₂ ϖ)
    (hdF₂₁ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 c.F₂₁ ϖ) : IsStabilityODESystemOn c y₁ y₂ S ↔
      IsScalarStabilityODEOn (stabilityGamma2 c) (stabilityB2 c) y₂ S ∧
        ∀ ϖ ∈ S, y₁ ϖ = -(c.D ϖ * deriv y₂ ϖ + c.F₂₂ ϖ * y₂ ϖ) / c.F₂₁ ϖ := by
  rw [← isStabilityODESystemOn_swap_iff,
    isStabilityODESystemOn_iff_scalarY1 (c := c.swap) hS hD hF₂₁ hdD hdF₂₂ hdF₂₁,
    stabilityGamma1_swap, stabilityB1_swap]; rfl

/-- Logarithmic-derivative formulas for $y_2 / y_1$ and $y_1 / y_2$ (lines 617–618, 944, 1009). -/
theorem ratio_eq_logDeriv_of_stabilityODESystem {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A}
    {S : Set 𝕜} (hsys : IsStabilityODESystemOn c y₁ y₂ S) {ϖ : 𝕜} (hϖ : ϖ ∈ S) :
    (c.F₁₂ ϖ ≠ 0 → y₁ ϖ ≠ 0 →
      y₂ ϖ / y₁ ϖ = -(c.D ϖ / c.F₁₂ ϖ) * (deriv y₁ ϖ / y₁ ϖ) - c.F₁₁ ϖ / c.F₁₂ ϖ) ∧
    (c.F₂₁ ϖ ≠ 0 → y₂ ϖ ≠ 0 →
      y₁ ϖ / y₂ ϖ = -(c.D ϖ / c.F₂₁ ϖ) * (deriv y₂ ϖ / y₂ ϖ) - c.F₂₂ ϖ / c.F₂₁ ϖ) := by
  obtain ⟨hD, hdy₁, hdy₂⟩ := hsys ϖ hϖ
  exact ⟨fun _ _ ↦ by rw [hdy₁.deriv]; field_simp; ring,
    fun _ _ ↦ by rw [hdy₂.deriv]; field_simp; ring⟩

/-- **Eqs. (40) & (50) Sturm–Liouville equivalence** for $E \ne 0$ satisfying $E' = 2 \gamma E$. -/
theorem isScalarStabilityODEOn_iff_isGenSturmLiouvilleOn {γ b E y : 𝕜 → A} {S : Set 𝕜}
    (hS : IsOpen S) (hE : ∀ ϖ ∈ S, E ϖ ≠ 0 ∧ HasDerivAt E (2 * γ ϖ * E ϖ) ϖ) :
    IsScalarStabilityODEOn γ b y S ↔ IsGenSturmLiouvilleOn E (fun ϖ ↦ E ϖ * b ϖ) y S := by
  rw [isScalarStabilityODEOn_iff, isGenSturmLiouvilleOn_iff]
  refine ⟨fun hscal ϖ hϖ ↦ ?_, fun hsl ϖ hϖ ↦ ?_⟩
  · obtain ⟨hdy, hddy, hode⟩ := hscal ϖ hϖ; obtain ⟨hE_ne, hdE⟩ := hE ϖ hϖ
    exact ⟨hE_ne, hdy,
      by convert hdE.fun_mul hddy.hasDerivAt using 1; linear_combination -E ϖ * hode⟩
  · obtain ⟨hE_ne, hdy, hdpf⟩ := hsl ϖ hϖ; obtain ⟨_, hdE⟩ := hE ϖ hϖ
    have hdy_ev : deriv y =ᶠ[𝓝 ϖ] fun z ↦ (E z * deriv y z) / E z := by
      filter_upwards [hS.mem_nhds hϖ] with z hz using (mul_div_cancel_left₀ _ (hE z hz).1).symm
    have hddy := (hdpf.differentiableAt.fun_div hdE.differentiableAt hE_ne).congr_of_eventuallyEq
      hdy_ev
    have hmul : E ϖ * (deriv (deriv y) ϖ + 2 * γ ϖ * deriv y ϖ + b ϖ * y ϖ) = 0 := by
      linear_combination (hdE.fun_mul hddy.hasDerivAt).unique hdpf
    exact ⟨hdy, hddy, (mul_eq_zero.mp hmul).resolve_left hE_ne⟩

private theorem isScalarStabilityODEOn_mul {γ b α s y : 𝕜 → A} {S : Set 𝕜} (hS : IsOpen S)
    (hdα : ∀ ϖ ∈ S, DifferentiableAt 𝕜 α ϖ) (hs : ∀ ϖ ∈ S, HasDerivAt s (α ϖ * s ϖ) ϖ)
    (hy : IsScalarStabilityODEOn γ b y S) : IsScalarStabilityODEOn (fun ϖ ↦ γ ϖ - α ϖ)
      (fun ϖ ↦ b ϖ - 2 * α ϖ * γ ϖ + α ϖ ^ 2 - deriv α ϖ) (fun ϖ ↦ s ϖ * y ϖ) S := fun ϖ hϖ ↦ by
  obtain ⟨hdy, hddy, hode⟩ := hy ϖ hϖ
  have hdu_ev : deriv (fun z ↦ s z * y z) =ᶠ[𝓝 ϖ] fun z ↦ α z * s z * y z + s z * deriv y z := by
    filter_upwards [hS.mem_nhds hϖ] with z hz using ((hs z hz).fun_mul (hy z hz).1.hasDerivAt).deriv
  have hddu := ((((hdα ϖ hϖ).hasDerivAt.fun_mul (hs ϖ hϖ)).fun_mul hdy.hasDerivAt).fun_add
    ((hs ϖ hϖ).fun_mul hddy.hasDerivAt)).congr_of_eventuallyEq hdu_ev
  refine ⟨(hs ϖ hϖ).differentiableAt.fun_mul hdy, hddu.differentiableAt, ?_⟩
  rw [hddu.deriv, ((hs ϖ hϖ).fun_mul hdy.hasDerivAt).deriv]; linear_combination s ϖ * hode

/-- **Eqs. (43) & (53) variable-frequency oscillator transformation** for $s' = \gamma s$. -/
theorem isScalarStabilityODEOn_iff_oscillator {γ b s y : 𝕜 → A} {S : Set 𝕜} (hS : IsOpen S)
    (hdγ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 γ ϖ) (hs : ∀ ϖ ∈ S, s ϖ ≠ 0 ∧ HasDerivAt s (γ ϖ * s ϖ) ϖ) :
    IsScalarStabilityODEOn γ b y S ↔ IsScalarStabilityODEOn (fun _ ↦ 0)
      (fun ϖ ↦ b ϖ - γ ϖ ^ 2 - deriv γ ϖ) (fun ϖ ↦ s ϖ * y ϖ) S := by
  refine ⟨fun hy ↦ ?_, fun hosc ϖ hϖ ↦ ?_⟩
  · rw [show (fun _ : 𝕜 ↦ (0 : A)) = fun ϖ ↦ γ ϖ - γ ϖ from funext fun _ ↦ (sub_self _).symm,
      show (fun ϖ ↦ b ϖ - γ ϖ ^ 2 - deriv γ ϖ) =
        fun ϖ ↦ b ϖ - 2 * γ ϖ * γ ϖ + γ ϖ ^ 2 - deriv γ ϖ from funext fun _ ↦ by ring]
    exact isScalarStabilityODEOn_mul hS hdγ (fun ϖ hϖ ↦ (hs ϖ hϖ).2) hy
  · have hsinv : ∀ z ∈ S, HasDerivAt (fun w ↦ (s w)⁻¹) (-γ z * (s z)⁻¹) z := fun z hz ↦ by
      obtain ⟨hs_ne, hds⟩ := hs z hz; convert hds.fun_inv hs_ne using 1; field_simp
    obtain ⟨hdu, hddu, hode⟩ :=
      isScalarStabilityODEOn_mul hS (fun z hz ↦ (hdγ z hz).fun_neg) hsinv hosc ϖ hϖ
    have hprod_ev : y =ᶠ[𝓝 ϖ] fun z ↦ (s z)⁻¹ * (s z * y z) := by
      filter_upwards [hS.mem_nhds hϖ] with z hz using (inv_mul_cancel_left₀ (hs z hz).1 (y z)).symm
    dsimp only at hode; rw [← hprod_ev.deriv.deriv_eq, ← hprod_ev.deriv_eq,
      inv_mul_cancel_left₀ (hs ϖ hϖ).1, deriv.fun_neg] at hode
    exact ⟨hdu.congr_of_eventuallyEq hprod_ev, hddu.congr_of_eventuallyEq hprod_ev.deriv,
      by linear_combination hode⟩

/-- Integrating factor $E_1 = (\mathcal{D}/\mathcal{F}_{12}) e^{2 I_{\mathrm{tr}}}$ satisfying
$E_1' = 2 \gamma_1 E_1$ (Appendix B.1 Eqs. 44 & 47). -/
theorem hasDerivAt_integratingFactorY1 [NormedAlgebra 𝕜 ℂ] {c : StabilityCoeffs 𝕜 ℂ} {I_tr : 𝕜 → ℂ}
    {ϖ : 𝕜} (hD : c.D ϖ ≠ 0) (hF₁₂ : c.F₁₂ ϖ ≠ 0) (hdD : DifferentiableAt 𝕜 c.D ϖ)
    (hdF₁₂ : DifferentiableAt 𝕜 c.F₁₂ ϖ)
    (hI : HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ) :
    HasDerivAt (fun z ↦ c.D z / c.F₁₂ z * Complex.exp (2 * I_tr z))
      (2 * stabilityGamma1 c ϖ * (c.D ϖ / c.F₁₂ ϖ * Complex.exp (2 * I_tr ϖ))) ϖ := by
  have hc := HasDerivAt.scomp ϖ (Complex.hasDerivAt_exp (2 * I_tr ϖ)) (hI.const_mul 2)
  change HasDerivAt (fun z ↦ Complex.exp (2 * I_tr z)) _ ϖ at hc
  convert (hdD.fun_div hdF₁₂ hF₁₂).hasDerivAt.fun_mul hc using 1
  rw [smul_eq_mul, stabilityGamma1_apply]; field_simp; ring

/-- **Eq. (23) $\Rightarrow$ Eq. (26)**: $Y = y_1 / y_2$ solves `IsStabilityRiccatiYOn`. -/
theorem isStabilityRiccatiYOn_div {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S : Set 𝕜}
    (hsys : IsStabilityODESystemOn c y₁ y₂ S) (hy₂ : ∀ ϖ ∈ S, y₂ ϖ ≠ 0) :
    IsStabilityRiccatiYOn c (fun ϖ ↦ y₁ ϖ / y₂ ϖ) S := fun ϖ hϖ ↦
  let ⟨hD, hdy₁, hdy₂⟩ := hsys ϖ hϖ
  ⟨hD, by have := hy₂ ϖ hϖ; convert hdy₁.fun_div hdy₂ this using 1; field_simp; ring⟩
/-- **Eq. (23) $\Rightarrow$ reciprocal Riccati**: $W = y_2 / y_1$ solves
`IsStabilityRiccatiInvYOn`. -/
theorem isStabilityRiccatiInvYOn_div {c : StabilityCoeffs 𝕜 A} {y₁ y₂ : 𝕜 → A} {S : Set 𝕜}
    (hsys : IsStabilityODESystemOn c y₁ y₂ S) (hy₁ : ∀ ϖ ∈ S, y₁ ϖ ≠ 0) :
    IsStabilityRiccatiInvYOn c (fun ϖ ↦ y₂ ϖ / y₁ ϖ) S :=
  isStabilityRiccatiYOn_swap_iff.mp
    (isStabilityRiccatiYOn_div (isStabilityODESystemOn_swap_iff.mpr hsys) hy₁)
/-- **Reciprocal Riccati equivalence**: $Y$ solves Eq. (26) iff $Y^{-1}$ solves
`IsStabilityRiccatiInvYOn`. -/
theorem isStabilityRiccatiYOn_iff_inv {c : StabilityCoeffs 𝕜 A} {Y : 𝕜 → A} {S : Set 𝕜}
    (hY : ∀ ϖ ∈ S, Y ϖ ≠ 0) :
    IsStabilityRiccatiYOn c Y S ↔ IsStabilityRiccatiInvYOn c (fun ϖ ↦ (Y ϖ)⁻¹) S := by
  refine ⟨fun h ϖ hϖ ↦ ?_, fun h ϖ hϖ ↦ ?_⟩
  · obtain ⟨hD, hdY⟩ := h ϖ hϖ; have := hY ϖ hϖ
    exact ⟨hD, by convert hdY.fun_inv this using 1; field_simp; ring⟩
  · obtain ⟨hD, hdW⟩ := h ϖ hϖ; have hdinv := hdW.fun_inv (inv_ne_zero (hY ϖ hϖ))
    rw [show (fun z ↦ ((Y z)⁻¹)⁻¹) = Y from funext fun z ↦ inv_inv (Y z)] at hdinv
    have := hY ϖ hϖ; exact ⟨hD, by convert hdinv using 1; field_simp; ring⟩
end ScalarAndRiccatiReductions

/-! ### 3. Four Schwarzian Stability Systems and Eigenfunction Reconstructions -/

section FourSchwarzianVariants
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

private theorem hasDerivAt_complex_exp_comp {u : 𝕜 → ℂ} {du : ℂ} {ϖ : 𝕜} (hu : HasDerivAt u du ϖ) :
    HasDerivAt (fun z ↦ Complex.exp (u z)) (du * Complex.exp (u ϖ)) ϖ := by
  simpa [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp ϖ (Complex.hasDerivAt_exp (u ϖ)) hu
private theorem hasDerivAt_complex_sin_comp {u : 𝕜 → ℂ} {du : ℂ} {ϖ : 𝕜} (hu : HasDerivAt u du ϖ) :
    HasDerivAt (fun z ↦ Complex.sin (u z)) (du * Complex.cos (u ϖ)) ϖ := by
  simpa [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp ϖ (Complex.hasDerivAt_sin (u ϖ)) hu
private theorem hasDerivAt_complex_cos_comp {u : 𝕜 → ℂ} {du : ℂ} {ϖ : 𝕜} (hu : HasDerivAt u du ϖ) :
    HasDerivAt (fun z ↦ Complex.cos (u z)) (-du * Complex.sin (u ϖ)) ϖ := by
  have hc := HasDerivAt.scomp ϖ (Complex.hasDerivAt_cos (u ϖ)) hu
  change HasDerivAt (fun z ↦ Complex.cos (u z)) _ ϖ at hc
  convert hc using 1; rw [smul_eq_mul]; ring

private theorem curveSchwarzian_y1_core {c : StabilityCoeffs 𝕜 ℂ} {Y₄ u f : 𝕜 → ℂ} {R : ℂ}
    {S : Set 𝕜} {ϖ : 𝕜} (hS : IsOpen S) (hϖ : ϖ ∈ S) (hD : ∀ z ∈ S, c.D z ≠ 0)
    (hF₁₂ : ∀ z ∈ S, c.F₁₂ z ≠ 0)
    (hdY₄ : HasDerivAt Y₄ (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
      c.F₁₂ ϖ / c.D ϖ * Y₄ ϖ ^ 2 - R) ϖ)
    (hu : ∀ z ∈ S, u z ≠ 0 ∧
      HasDerivAt u ((2 * Y₄ z * (c.F₁₂ z / c.D z) - (c.F₂₂ z - c.F₁₁ z) / c.D z) * u z) z)
    (hdf_eq : ∀ z ∈ S, deriv f z = c.F₁₂ z / c.D z * u z)
    (hdD : ∀ z ∈ S, DifferentiableAt 𝕜 c.D z) (hddD : DifferentiableAt 𝕜 (deriv c.D) ϖ)
    (hdF₁₂ : ∀ z ∈ S, DifferentiableAt 𝕜 c.F₁₂ z) (hddF₁₂ : DifferentiableAt 𝕜 (deriv c.F₁₂) ϖ)
    (hdF₁₁ : DifferentiableAt 𝕜 c.F₁₁ ϖ) (hdF₂₂ : DifferentiableAt 𝕜 c.F₂₂ ϖ) :
    ODE.curveSchwarzian f ϖ + 2 * (c.F₁₂ ϖ / c.D ϖ) * R = 2 * stabilityKappa1Sq c ϖ := by
  rcases c with ⟨D, F₁₁, F₁₂, F₂₁, F₂₂⟩
  have hD_x := hD ϖ hϖ; have hF₁₂_x := hF₁₂ ϖ hϖ; have hdD_x := hdD ϖ hϖ; have hdF₁₂_x := hdF₁₂ ϖ hϖ
  have hdf_ev : deriv f =ᶠ[𝓝 ϖ] fun z ↦ F₁₂ z / D z * u z := by
    filter_upwards [hS.mem_nhds hϖ] with z hz using hdf_eq z hz
  have hqα_ev : deriv (fun w ↦ F₁₂ w / D w) =ᶠ[𝓝 ϖ]
      fun z ↦ (deriv F₁₂ z * D z - F₁₂ z * deriv D z) / D z ^ 2 := by
    filter_upwards [hS.mem_nhds hϖ] with z hz
    exact ((hdF₁₂ z hz).hasDerivAt.fun_div (hdD z hz).hasDerivAt (hD z hz)).deriv
  have hddf_ev : deriv (deriv f) =ᶠ[𝓝 ϖ] fun z ↦ (deriv (fun w ↦ F₁₂ w / D w) z +
      F₁₂ z / D z * (2 * Y₄ z * (F₁₂ z / D z) - (F₂₂ z - F₁₁ z) / D z)) * u z :=
    hdf_ev.deriv.trans <| by
      filter_upwards [hS.mem_nhds hϖ] with z hz
      rw [(((hdF₁₂ z hz).fun_div (hdD z hz) (hD z hz)).hasDerivAt.fun_mul (hu z hz).2).deriv]; ring
  have hα_d := hdF₁₂_x.fun_div hdD_x hD_x; have hu_d := (hu ϖ hϖ).2.differentiableAt
  have hqα_d := (((hddF₁₂.fun_mul hdD_x).fun_sub (hdF₁₂_x.fun_mul hddD)).fun_div
    (hdD_x.fun_pow 2) (pow_ne_zero 2 hD_x)).congr_of_eventuallyEq hqα_ev
  have hdf_d := (hα_d.fun_mul hu_d).congr_of_eventuallyEq hdf_ev
  have hddf_d := ((hqα_d.fun_add (hα_d.fun_mul (((hdY₄.differentiableAt.const_mul 2).fun_mul
    hα_d).fun_sub ((hdF₂₂.fun_sub hdF₁₁).fun_div hdD_x hD_x)))).fun_mul hu_d).congr_of_eventuallyEq
      hddf_ev
  have hdf_ne : deriv f ϖ ≠ 0 :=
    (hdf_eq ϖ hϖ).symm ▸ mul_ne_zero (div_ne_zero hF₁₂_x hD_x) (hu ϖ hϖ).1
  have hγ₁_ev : stabilityGamma1 ⟨D, F₁₁, F₁₂, F₂₁, F₂₂⟩ =ᶠ[𝓝 ϖ] fun z ↦ (F₁₁ z + F₂₂ z) /
      (2 * D z) + (deriv D z * F₁₂ z - D z * deriv F₁₂ z) / (2 * D z * F₁₂ z) := by
    filter_upwards [hS.mem_nhds hϖ] with z hz; have := hD z hz; have := hF₁₂ z hz
    rw [stabilityGamma1_apply, ((hdD z hz).hasDerivAt.fun_div (hdF₁₂ z hz).hasDerivAt ‹_›).deriv]
    field_simp
  have hγ₁_d := (((hdF₁₁.fun_add hdF₂₂).fun_div (hdD_x.const_mul 2)
    (mul_ne_zero two_ne_zero hD_x)).fun_add (((hddD.fun_mul hdF₁₂_x).fun_sub
      (hdD_x.fun_mul hddF₁₂)).fun_div ((hdD_x.const_mul 2).fun_mul hdF₁₂_x)
        (mul_ne_zero (mul_ne_zero two_ne_zero hD_x) hF₁₂_x))).congr_of_eventuallyEq hγ₁_ev
  have hpre_ev : (fun z ↦ deriv (deriv f) z / deriv f z) =ᶠ[𝓝 ϖ] fun z ↦
      -2 * stabilityGamma1 ⟨D, F₁₁, F₁₂, F₂₁, F₂₂⟩ z +
        2 * (F₁₁ z / D z + Y₄ z * (F₁₂ z / D z)) := by
    filter_upwards [hS.mem_nhds hϖ, hdf_ev, hddf_ev, hqα_ev, hγ₁_ev] with z hz h1 h2 hqα hγ
    have := hD z hz; have := hF₁₂ z hz; have := (hu z hz).1; rw [h1, h2, hqα, hγ]; field_simp; ring
  have hdM := (hdF₁₁.hasDerivAt.fun_div hdD_x.hasDerivAt hD_x).fun_add
    (hdY₄.fun_mul (hdF₁₂_x.hasDerivAt.fun_div hdD_x.hasDerivAt hD_x))
  rw [ODE.curveSchwarzian_eq_preSchwarzian hdf_d hddf_d hdf_ne, hpre_ev.deriv_eq,
    hpre_ev.eq_of_nhds, ((hγ₁_d.hasDerivAt.const_mul (-2)).fun_add (hdM.const_mul 2)).deriv,
    stabilityKappa1Sq_apply, stabilityB1_apply, (hdF₁₁.hasDerivAt.fun_div hdF₁₂_x.hasDerivAt
      hF₁₂_x).deriv, stabilityGamma1_apply, (hdD_x.hasDerivAt.fun_div hdF₁₂_x.hasDerivAt
      hF₁₂_x).deriv]; field_simp; ring

/-- **Variant 1 Riccati splitting (Eqs. 29a, 45)**. -/
theorem isStabilityRiccatiInvYOn_y1GSplit {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ g₁ : 𝕜 → ℂ} {S : Set 𝕜}
    {r : ℂ} (hsys : IsStabilityY1SchwarzianGOn c Y₄ Y₃ g₁ S) (hg_ne : ∀ ϖ ∈ S, g₁ ϖ + r ≠ 0) :
    IsStabilityRiccatiInvYOn c (stabilityGSplit Y₄ Y₃ g₁ r) S := fun ϖ hϖ ↦ by
  obtain ⟨hD, hdY₄, hdY₃, hdg₁⟩ := hsys ϖ hϖ; have hden := hg_ne ϖ hϖ
  have hsub := hdY₄.fun_sub
    ((hasDerivAt_complex_exp_comp (hdY₃.const_mul (-2))).fun_div (hdg₁.add_const r) hden)
  change HasDerivAt (stabilityGSplit Y₄ Y₃ g₁ r) _ ϖ at hsub
  exact ⟨hD, by convert hsub using 1; rw [stabilityGSplit_apply]; field_simp; ring⟩

/-- **Variant 1 pole-free eigenfunction reconstruction (Section 5.2, Eq. 29)**. -/
theorem isStabilityODESystemOn_of_y1SchwarzianG {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ g₁ I_tr : 𝕜 → ℂ}
    {S : Set 𝕜} (K r : ℂ) (hsys : IsStabilityY1SchwarzianGOn c Y₄ Y₃ g₁ S)
    (hI : ∀ ϖ ∈ S, HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ) :
    let y₁ := fun ϖ ↦ K * (g₁ ϖ + r) / Complex.exp (-Y₃ ϖ + I_tr ϖ)
    let y₂ := fun ϖ ↦ K * (Y₄ ϖ * (g₁ ϖ + r) - Complex.exp (-2 * Y₃ ϖ)) /
      Complex.exp (-Y₃ ϖ + I_tr ϖ)
    IsStabilityODESystemOn c y₁ y₂ S ∧
      ∀ ϖ ∈ S, g₁ ϖ + r ≠ 0 → y₂ ϖ = stabilityGSplit Y₄ Y₃ g₁ r ϖ * y₁ ϖ := by
  refine ⟨fun ϖ hϖ ↦ ?_, fun ϖ _ hne ↦ ?_⟩
  · obtain ⟨hD, hdY₄, hdY₃, hdg₁⟩ := hsys ϖ hϖ
    have hdDexp := hasDerivAt_complex_exp_comp (hdY₃.fun_neg.fun_add (hI ϖ hϖ))
    have hDexp_ne := Complex.exp_ne_zero (-Y₃ ϖ + I_tr ϖ)
    exact ⟨hD, by convert (((hdg₁.add_const r).const_mul K).fun_div hdDexp hDexp_ne) using 1
                  field_simp; ring,
      by convert ((((hdY₄.fun_mul (hdg₁.add_const r)).fun_sub
          (hasDerivAt_complex_exp_comp (hdY₃.const_mul (-2)))).const_mul K).fun_div
            hdDexp hDexp_ne) using 1; field_simp; ring⟩
  · have := Complex.exp_ne_zero (-Y₃ ϖ + I_tr ϖ); rw [stabilityGSplit_apply]; field_simp

/-- **Appendix B.1, Eq. (44)**: $\{g_1, \varpi\} = 2 \kappa_1^2(\varpi)$. -/
theorem curveSchwarzian_of_y1SchwarzianG {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ g₁ : 𝕜 → ℂ} {S : Set 𝕜}
    {ϖ : 𝕜} (hS : IsOpen S) (hϖ : ϖ ∈ S) (hsys : IsStabilityY1SchwarzianGOn c Y₄ Y₃ g₁ S)
    (hF₁₂ : ∀ z ∈ S, c.F₁₂ z ≠ 0) (hdD : ∀ z ∈ S, DifferentiableAt 𝕜 c.D z)
    (hddD : DifferentiableAt 𝕜 (deriv c.D) ϖ) (hdF₁₂ : ∀ z ∈ S, DifferentiableAt 𝕜 c.F₁₂ z)
    (hddF₁₂ : DifferentiableAt 𝕜 (deriv c.F₁₂) ϖ) (hdF₁₁ : DifferentiableAt 𝕜 c.F₁₁ ϖ)
    (hdF₂₂ : DifferentiableAt 𝕜 c.F₂₂ ϖ) : ODE.curveSchwarzian g₁ ϖ = 2 * stabilityKappa1Sq c ϖ :=
  by simpa using curveSchwarzian_y1_core (u := fun z ↦ Complex.exp (-2 * Y₃ z)) (R := 0) hS hϖ
      (fun z hz ↦ (hsys z hz).1) hF₁₂ (by simpa using (hsys ϖ hϖ).2.1)
      (fun z hz ↦ ⟨Complex.exp_ne_zero _, by
        convert hasDerivAt_complex_exp_comp ((hsys z hz).2.2.1.const_mul (-2)) using 1; ring⟩)
      (fun z hz ↦ (hsys z hz).2.2.2.deriv) hdD hddD hdF₁₂ hddF₁₂ hdF₁₁ hdF₂₂

/-- **Variant 2 Riccati splitting (Eqs. 27a, 48)**. -/
theorem isStabilityRiccatiInvYOn_y1PhiSplit {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ Φ₁ : 𝕜 → ℂ} {S : Set 𝕜}
    {C : ℂ} (hsys : IsStabilityY1SchwarzianPhiOn c Y₄ Y₃ Φ₁ S)
    (hsin : ∀ ϖ ∈ S, Complex.sin ((Φ₁ ϖ + C) / 2) ≠ 0) :
    IsStabilityRiccatiInvYOn c (stabilityPhiSplit Y₄ Y₃ Φ₁ C) S := fun ϖ hϖ ↦ by
  obtain ⟨hD, hdY₄, hdY₃, hdΦ₁⟩ := hsys ϖ hϖ; have hs := hsin ϖ hϖ
  have hθ : HasDerivAt (fun z ↦ (Φ₁ z + C) / 2) (Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ := by
    convert (hdΦ₁.add_const C).div_const 2 using 1; ring
  have hc := HasDerivAt.scomp ϖ (hasDerivAt_complex_cot hs) hθ
  change HasDerivAt (fun z ↦ Complex.cot ((Φ₁ z + C) / 2)) _ ϖ at hc
  have hsub := hdY₄.fun_sub (hdY₃.fun_mul hc)
  change HasDerivAt (stabilityPhiSplit Y₄ Y₃ Φ₁ C) _ ϖ at hsub
  refine ⟨hD, ?_⟩; convert hsub using 1
  rw [smul_eq_mul, stabilityPhiSplit_apply, Complex.cot_eq_cos_div_sin]; field_simp
  linear_combination Y₃ ϖ ^ 2 * c.F₁₂ ϖ * Complex.cos_sq_add_sin_sq ((Φ₁ ϖ + C) / 2)

/-- **Variant 2 eigenfunction reconstruction (Section 5.1, Eq. 27)**. -/
theorem isStabilityODESystemOn_of_y1SchwarzianPhi {c : StabilityCoeffs 𝕜 ℂ}
    {Y₄ Y₃ Φ₁ I_tr s : 𝕜 → ℂ} {S : Set 𝕜} (K C : ℂ) (hS : IsOpen S)
    (hsys : IsStabilityY1SchwarzianPhiOn c Y₄ Y₃ Φ₁ S)
    (hI : ∀ ϖ ∈ S, HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ)
    (hs : ∀ ϖ ∈ S, s ϖ ≠ 0 ∧ DifferentiableAt 𝕜 s ϖ ∧ s ϖ ^ 2 = Y₃ ϖ * Complex.exp (2 * I_tr ϖ)) :
    let y₁ := fun ϖ ↦ K * Complex.sin ((Φ₁ ϖ + C) / 2) / s ϖ
    let y₂ := fun ϖ ↦ K * (Y₄ ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) -
      Y₃ ϖ * Complex.cos ((Φ₁ ϖ + C) / 2)) / s ϖ
    IsStabilityODESystemOn c y₁ y₂ S ∧ ∀ ϖ ∈ S, Complex.sin ((Φ₁ ϖ + C) / 2) ≠ 0 →
      y₂ ϖ = stabilityPhiSplit Y₄ Y₃ Φ₁ C ϖ * y₁ ϖ := by
  refine ⟨fun ϖ hϖ ↦ ?_, fun ϖ hϖ hsin ↦ ?_⟩
  · obtain ⟨hD, hdY₄, hdY₃, hdΦ₁⟩ := hsys ϖ hϖ; obtain ⟨hs_ne, hds_diff, hsq_x⟩ := hs ϖ hϖ
    have hsq_ev : (fun z ↦ Y₃ z * Complex.exp (2 * I_tr z)) =ᶠ[𝓝 ϖ] fun z ↦ s z ^ 2 := by
      filter_upwards [hS.mem_nhds hϖ] with z hz using (hs z hz).2.2.symm
    have hds_lhs : HasDerivAt (fun z ↦ s z ^ 2) (2 * s ϖ * deriv s ϖ) ϖ := by
      convert HasDerivAt.fun_pow hds_diff.hasDerivAt 2 using 1; ring
    have hds_eq := (hds_lhs.congr_of_eventuallyEq hsq_ev).unique
      (hdY₃.fun_mul (hasDerivAt_complex_exp_comp ((hI ϖ hϖ).const_mul 2)))
    have hds : HasDerivAt s ((Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ) + c.F₁₁ ϖ / c.D ϖ) * s ϖ) ϖ := by
      convert hds_diff.hasDerivAt using 1
      have hmul : 2 * s ϖ *
          (deriv s ϖ - (Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ) + c.F₁₁ ϖ / c.D ϖ) * s ϖ) = 0 := by
        field_simp at hds_eq ⊢
        linear_combination hds_eq - 2 * (Y₄ ϖ * c.F₁₂ ϖ + c.F₁₁ ϖ) * hsq_x
      exact (eq_of_sub_eq_zero
        ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hs_ne))).symm
    have hθ : HasDerivAt (fun z ↦ (Φ₁ z + C) / 2) (Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ := by
      convert (hdΦ₁.add_const C).div_const 2 using 1; ring
    exact ⟨hD, by convert ((hasDerivAt_complex_sin_comp hθ).const_mul K).fun_div hds hs_ne using 1
                  field_simp; ring,
      by convert (((hdY₄.fun_mul (hasDerivAt_complex_sin_comp hθ)).fun_sub
          (hdY₃.fun_mul (hasDerivAt_complex_cos_comp hθ))).const_mul K).fun_div hds hs_ne using 1
         field_simp; ring⟩
  · have := (hs ϖ hϖ).1; rw [stabilityPhiSplit_apply, Complex.cot_eq_cos_div_sin]; field_simp

/-- **Appendix B.1, Eq. (47)**:
$\{\Phi_1, \varpi\} + \frac{1}{2}(\Phi_1'(\varpi))^2 = 2 \kappa_1^2(\varpi)$. -/
theorem curveSchwarzian_of_y1SchwarzianPhi {c : StabilityCoeffs 𝕜 ℂ} {Y₄ Y₃ Φ₁ : 𝕜 → ℂ} {S : Set 𝕜}
    {ϖ : 𝕜} (hS : IsOpen S) (hϖ : ϖ ∈ S) (hsys : IsStabilityY1SchwarzianPhiOn c Y₄ Y₃ Φ₁ S)
    (hF₁₂ : ∀ z ∈ S, c.F₁₂ z ≠ 0) (hY₃ : ∀ z ∈ S, Y₃ z ≠ 0)
    (hdD : ∀ z ∈ S, DifferentiableAt 𝕜 c.D z) (hddD : DifferentiableAt 𝕜 (deriv c.D) ϖ)
    (hdF₁₂ : ∀ z ∈ S, DifferentiableAt 𝕜 c.F₁₂ z) (hddF₁₂ : DifferentiableAt 𝕜 (deriv c.F₁₂) ϖ)
    (hdF₁₁ : DifferentiableAt 𝕜 c.F₁₁ ϖ) (hdF₂₂ : DifferentiableAt 𝕜 c.F₂₂ ϖ) :
    ODE.curveSchwarzian Φ₁ ϖ + (1 / 2 : ℂ) * deriv Φ₁ ϖ ^ 2 = 2 * stabilityKappa1Sq c ϖ := by
  have hcore := curveSchwarzian_y1_core (u := fun z ↦ 2 * Y₃ z)
    (R := Y₃ ϖ ^ 2 * (c.F₁₂ ϖ / c.D ϖ)) hS hϖ (fun z hz ↦ (hsys z hz).1) hF₁₂
    (by convert (hsys ϖ hϖ).2.1 using 1; ring)
    (fun z hz ↦ ⟨mul_ne_zero two_ne_zero (hY₃ z hz), by
      have := (hsys z hz).1; convert (hsys z hz).2.2.1.const_mul 2 using 1; field_simp; ring⟩)
    (fun z hz ↦ by rw [(hsys z hz).2.2.2.deriv]; ring) hdD hddD hdF₁₂ hddF₁₂ hdF₁₁ hdF₂₂
  rw [(hsys ϖ hϖ).2.2.2.deriv]; linear_combination hcore

/-- **Variant 3 Riccati splitting (Eqs. 55–56)** via `swap`. -/
theorem isStabilityRiccatiYOn_y2GSplit {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ g₂ : 𝕜 → ℂ} {S : Set 𝕜}
    {r : ℂ} (hsys : IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S) (hg_ne : ∀ ϖ ∈ S, g₂ ϖ + r ≠ 0) :
    IsStabilityRiccatiYOn c (stabilityGSplit Y₂ Y₁ g₂ r) S :=
  isStabilityRiccatiInvYOn_swap_iff.mp
    (isStabilityRiccatiInvYOn_y1GSplit (isStabilityY1SchwarzianGOn_swap_iff.mpr hsys) hg_ne)
/-- **Variant 3 pole-free eigenfunction reconstruction (Appendix B.2, Eqs. 54–56)**. -/
theorem isStabilityODESystemOn_of_y2SchwarzianG {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ g₂ I_tr : 𝕜 → ℂ}
    {S : Set 𝕜} (K r : ℂ) (hsys : IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S)
    (hI : ∀ ϖ ∈ S, HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ) :
    let y₁ := fun ϖ ↦ K * (Y₂ ϖ * (g₂ ϖ + r) - Complex.exp (-2 * Y₁ ϖ)) /
      Complex.exp (-Y₁ ϖ + I_tr ϖ)
    let y₂ := fun ϖ ↦ K * (g₂ ϖ + r) / Complex.exp (-Y₁ ϖ + I_tr ϖ)
    IsStabilityODESystemOn c y₁ y₂ S ∧
      ∀ ϖ ∈ S, g₂ ϖ + r ≠ 0 → y₁ ϖ = stabilityGSplit Y₂ Y₁ g₂ r ϖ * y₂ ϖ := by
  obtain ⟨hode, hrat⟩ := isStabilityODESystemOn_of_y1SchwarzianG K r
    (isStabilityY1SchwarzianGOn_swap_iff.mpr hsys) (fun ϖ hϖ ↦ by simpa [add_comm] using hI ϖ hϖ)
  exact ⟨isStabilityODESystemOn_swap_iff.mp hode, hrat⟩
/-- **Appendix B.2, Eq. (54)**: $\{g_2, \varpi\} = 2 \kappa_2^2(\varpi)$. -/
theorem curveSchwarzian_of_y2SchwarzianG {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ g₂ : 𝕜 → ℂ} {S : Set 𝕜}
    {ϖ : 𝕜} (hS : IsOpen S) (hϖ : ϖ ∈ S) (hsys : IsStabilityY2SchwarzianGOn c Y₂ Y₁ g₂ S)
    (hF₂₁ : ∀ z ∈ S, c.F₂₁ z ≠ 0) (hdD : ∀ z ∈ S, DifferentiableAt 𝕜 c.D z)
    (hddD : DifferentiableAt 𝕜 (deriv c.D) ϖ) (hdF₂₁ : ∀ z ∈ S, DifferentiableAt 𝕜 c.F₂₁ z)
    (hddF₂₁ : DifferentiableAt 𝕜 (deriv c.F₂₁) ϖ) (hdF₂₂ : DifferentiableAt 𝕜 c.F₂₂ ϖ)
    (hdF₁₁ : DifferentiableAt 𝕜 c.F₁₁ ϖ) : ODE.curveSchwarzian g₂ ϖ = 2 * stabilityKappa2Sq c ϖ :=
  stabilityKappa1Sq_swap c ▸ curveSchwarzian_of_y1SchwarzianG hS hϖ
    (isStabilityY1SchwarzianGOn_swap_iff.mpr hsys) hF₂₁ hdD hddD hdF₂₁ hddF₂₁ hdF₂₂ hdF₁₁

/-- **Variant 4 Riccati splitting (Eqs. 58–59)** via `swap`. -/
theorem isStabilityRiccatiYOn_y2PhiSplit {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ Φ₂ : 𝕜 → ℂ} {S : Set 𝕜}
    {C : ℂ} (hsys : IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S)
    (hsin : ∀ ϖ ∈ S, Complex.sin ((Φ₂ ϖ + C) / 2) ≠ 0) :
    IsStabilityRiccatiYOn c (stabilityPhiSplit Y₂ Y₁ Φ₂ C) S :=
  isStabilityRiccatiInvYOn_swap_iff.mp
    (isStabilityRiccatiInvYOn_y1PhiSplit (isStabilityY1SchwarzianPhiOn_swap_iff.mpr hsys) hsin)
/-- **Variant 4 eigenfunction reconstruction (Appendix B.2, Eqs. 57–59)**. -/
theorem isStabilityODESystemOn_of_y2SchwarzianPhi {c : StabilityCoeffs 𝕜 ℂ}
    {Y₂ Y₁ Φ₂ I_tr s : 𝕜 → ℂ} {S : Set 𝕜} (K C : ℂ) (hS : IsOpen S)
    (hsys : IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S)
    (hI : ∀ ϖ ∈ S, HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ)
    (hs : ∀ ϖ ∈ S, s ϖ ≠ 0 ∧ DifferentiableAt 𝕜 s ϖ ∧ s ϖ ^ 2 = Y₁ ϖ * Complex.exp (2 * I_tr ϖ)) :
    let y₁ := fun ϖ ↦ K * (Y₂ ϖ * Complex.sin ((Φ₂ ϖ + C) / 2) -
      Y₁ ϖ * Complex.cos ((Φ₂ ϖ + C) / 2)) / s ϖ
    let y₂ := fun ϖ ↦ K * Complex.sin ((Φ₂ ϖ + C) / 2) / s ϖ
    IsStabilityODESystemOn c y₁ y₂ S ∧ ∀ ϖ ∈ S, Complex.sin ((Φ₂ ϖ + C) / 2) ≠ 0 →
      y₁ ϖ = stabilityPhiSplit Y₂ Y₁ Φ₂ C ϖ * y₂ ϖ := by
  obtain ⟨hode, hrat⟩ := isStabilityODESystemOn_of_y1SchwarzianPhi K C hS
    (isStabilityY1SchwarzianPhiOn_swap_iff.mpr hsys)
    (fun ϖ hϖ ↦ by simpa [add_comm] using hI ϖ hϖ) hs
  exact ⟨isStabilityODESystemOn_swap_iff.mp hode, hrat⟩
/-- **Appendix B.2, Eq. (57)**:
$\{\Phi_2, \varpi\} + \frac{1}{2}(\Phi_2'(\varpi))^2 = 2 \kappa_2^2(\varpi)$. -/
theorem curveSchwarzian_of_y2SchwarzianPhi {c : StabilityCoeffs 𝕜 ℂ} {Y₂ Y₁ Φ₂ : 𝕜 → ℂ} {S : Set 𝕜}
    {ϖ : 𝕜} (hS : IsOpen S) (hϖ : ϖ ∈ S) (hsys : IsStabilityY2SchwarzianPhiOn c Y₂ Y₁ Φ₂ S)
    (hF₂₁ : ∀ z ∈ S, c.F₂₁ z ≠ 0) (hY₁ : ∀ z ∈ S, Y₁ z ≠ 0)
    (hdD : ∀ z ∈ S, DifferentiableAt 𝕜 c.D z) (hddD : DifferentiableAt 𝕜 (deriv c.D) ϖ)
    (hdF₂₁ : ∀ z ∈ S, DifferentiableAt 𝕜 c.F₂₁ z) (hddF₂₁ : DifferentiableAt 𝕜 (deriv c.F₂₁) ϖ)
    (hdF₂₂ : DifferentiableAt 𝕜 c.F₂₂ ϖ) (hdF₁₁ : DifferentiableAt 𝕜 c.F₁₁ ϖ) :
    ODE.curveSchwarzian Φ₂ ϖ + (1 / 2 : ℂ) * deriv Φ₂ ϖ ^ 2 = 2 * stabilityKappa2Sq c ϖ :=
  stabilityKappa1Sq_swap c ▸ curveSchwarzian_of_y1SchwarzianPhi hS hϖ
    (isStabilityY1SchwarzianPhiOn_swap_iff.mpr hsys) hF₂₁ hY₁ hdD hddD hdF₂₁ hddF₂₁ hdF₂₂ hdF₁₁

/-- Two-point quantization elimination for Schwarzian-$\Phi$ and Schwarzian-$g$ (lines 660, 684). -/
theorem quantization_two_point_elimination {Φ_inf Φ_axis g_inf g_axis C : ℂ} :
    (Complex.sin ((Φ_inf + C) / 2) = 0 → Complex.sin ((Φ_axis + C) / 2) = 0 →
      Complex.sin ((Φ_inf - Φ_axis) / 2) = 0) ∧
    ((∃ r : ℂ, g_inf + r = 0 ∧ g_axis + r = 0) ↔ g_inf - g_axis = 0) :=
  ⟨fun h₁ h₂ ↦ by rw [show (Φ_inf - Φ_axis) / 2 = (Φ_inf + C) / 2 - (Φ_axis + C) / 2 by ring,
                    Complex.sin_sub, h₁, h₂]; ring,
   ⟨fun ⟨_, h₁, h₂⟩ ↦ by linear_combination h₁ - h₂,
    fun h ↦ ⟨-g_axis, by linear_combination h, add_neg_cancel g_axis⟩⟩⟩
end FourSchwarzianVariants

/-! ### 4. Symmetrical Dual $(\mathcal{Y}, \Phi_1, \Phi_2)$ System and Non-Vacuity Witness -/

section SymmetricalDualSystem
/-- **Appendix B.2, line 1041 & Eq. (60a) trigonometric unification** of Eq. (58), Eq. (48), and
Eq. (60a). -/
theorem symmetricalStabilityRatio_unification {ι : Type*} {Ycal Φ₁ Φ₂ : ι → ℂ} {C : ℂ} {ϖ : ι}
    (hY : Ycal ϖ ≠ 0) (hsin₁ : Complex.sin ((Φ₁ ϖ + C) / 2) ≠ 0)
    (hsin₂ : Complex.sin ((Φ₂ ϖ + C) / 2) ≠ 0) :
    stabilityPhiSplit (fun z ↦ Ycal z * Complex.cos ((Φ₁ z - Φ₂ z) / 2))
        (fun z ↦ -Ycal z * Complex.sin ((Φ₁ z - Φ₂ z) / 2)) Φ₂ C ϖ =
      symmetricalStabilityRatio Ycal Φ₁ Φ₂ C ϖ ∧
    (stabilityPhiSplit (fun z ↦ (Ycal z)⁻¹ * Complex.cos ((Φ₁ z - Φ₂ z) / 2))
        (fun z ↦ (Ycal z)⁻¹ * Complex.sin ((Φ₁ z - Φ₂ z) / 2)) Φ₁ C ϖ)⁻¹ =
      symmetricalStabilityRatio Ycal Φ₁ Φ₂ C ϖ := by
  refine ⟨by rw [stabilityPhiSplit_apply, symmetricalStabilityRatio_apply,
    Complex.cot_eq_cos_div_sin, show (Φ₁ ϖ + C) / 2 = (Φ₁ ϖ - Φ₂ ϖ) / 2 + (Φ₂ ϖ + C) / 2 by ring,
    Complex.sin_add]; field_simp; ring, ?_⟩
  have hinv_split : stabilityPhiSplit (fun z ↦ (Ycal z)⁻¹ * Complex.cos ((Φ₁ z - Φ₂ z) / 2))
      (fun z ↦ (Ycal z)⁻¹ * Complex.sin ((Φ₁ z - Φ₂ z) / 2)) Φ₁ C ϖ =
      (Ycal ϖ)⁻¹ * Complex.sin ((Φ₂ ϖ + C) / 2) / Complex.sin ((Φ₁ ϖ + C) / 2) := by
    rw [stabilityPhiSplit_apply, Complex.cot_eq_cos_div_sin]
    conv_rhs => rw [show (Φ₂ ϖ + C) / 2 = (Φ₁ ϖ + C) / 2 - (Φ₁ ϖ - Φ₂ ϖ) / 2 by ring,
      Complex.sin_sub]
    field_simp
  rw [hinv_split, symmetricalStabilityRatio_apply]; field_simp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Index-swap duality $(c, \mathcal{Y}, \Phi_1, \Phi_2) \mapsto
(c.\mathrm{swap}, \mathcal{Y}^{-1}, \Phi_2, \Phi_1)$ of `IsSymmetricalStabilityPhiOn`. -/
theorem isSymmetricalStabilityPhiOn_swap {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ} {S : Set 𝕜}
    (hsym : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S) :
    IsSymmetricalStabilityPhiOn c.swap (fun ϖ ↦ (Ycal ϖ)⁻¹) Φ₂ Φ₁ S := fun ϖ hϖ ↦ by
  obtain ⟨hD, hY_ne, hdΦ₁, hdΦ₂, hdY⟩ := hsym ϖ hϖ
  have hneg : (Φ₂ ϖ - Φ₁ ϖ) / 2 = -((Φ₁ ϖ - Φ₂ ϖ) / 2) := by ring
  exact ⟨hD, inv_ne_zero hY_ne, by convert hdΦ₂ using 1; simp [hneg, Complex.sin_neg],
    by convert hdΦ₁ using 1; simp [hneg, Complex.sin_neg],
    by convert hdY.fun_inv hY_ne using 1; simp [hneg, Complex.cos_neg]; field_simp; ring⟩

/-- **Appendix B.2, line 1041 & Eqs. (59), (61)–(62) bidirectional equivalence ($y_2$)**. -/
theorem isSymmetricalStabilityPhiOn_iff_y2Phi {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} (hY_ne : ∀ ϖ ∈ S, Ycal ϖ ≠ 0) (hdY : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Ycal ϖ)
    (hdΦ₁ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Φ₁ ϖ) (hdΦ₂ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Φ₂ ϖ) :
    IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S ↔
      IsStabilityY2SchwarzianPhiOn c (fun ϖ ↦ Ycal ϖ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2))
        (fun ϖ ↦ -Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) Φ₂ S := by
  rcases c with ⟨D, F₁₁, F₁₂, F₂₁, F₂₂⟩; refine ⟨fun hsym ϖ hϖ ↦ ?_, fun hy₂ ϖ hϖ ↦ ?_⟩
  · obtain ⟨hD, hY_x, hd₁, hd₂, hdYc⟩ := hsym ϖ hϖ
    have hΔ : HasDerivAt (fun z ↦ (Φ₁ z - Φ₂ z) / 2) (((F₁₂ ϖ / D ϖ) * (Ycal ϖ)⁻¹ +
        (F₂₁ ϖ / D ϖ) * Ycal ϖ) * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) ϖ := by
      convert (hd₁.fun_sub hd₂).div_const 2 using 1; ring
    refine ⟨hD, ?_, ?_, by convert hd₂ using 1; ring⟩
    · convert hdYc.fun_mul (hasDerivAt_complex_cos_comp hΔ) using 1; dsimp only; field_simp
      linear_combination F₁₂ ϖ * Complex.cos_sq_add_sin_sq ((Φ₁ ϖ - Φ₂ ϖ) / 2)
    · convert hdYc.fun_neg.fun_mul (hasDerivAt_complex_sin_comp hΔ) using 1; field_simp; ring
  · obtain ⟨hD, hdY₂, hdY₁, hd₂⟩ := hy₂ ϖ hϖ; have hY_x := hY_ne ϖ hϖ
    have hΔ := ((hdΦ₁ ϖ hϖ).hasDerivAt.fun_sub (hdΦ₂ ϖ hϖ).hasDerivAt).div_const 2
    have hr₂ := ((hdY ϖ hϖ).hasDerivAt.fun_mul (hasDerivAt_complex_cos_comp hΔ)).unique hdY₂
    have hr₁ := ((hdY ϖ hϖ).hasDerivAt.fun_neg.fun_mul (hasDerivAt_complex_sin_comp hΔ)).unique hdY₁
    have hrΦ₂ := (hdΦ₂ ϖ hϖ).hasDerivAt.unique hd₂; dsimp only at hr₂ hr₁ hrΦ₂
    set s := Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2); set cs := Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2)
    have hpyth : cs ^ 2 + s ^ 2 = 1 := Complex.cos_sq_add_sin_sq ((Φ₁ ϖ - Φ₂ ϖ) / 2)
    have hdY_val : deriv Ycal ϖ = (F₂₁ ϖ / D ϖ * Ycal ϖ ^ 2 - F₁₂ ϖ / D ϖ) * cs +
        (F₂₂ ϖ - F₁₁ ϖ) / D ϖ * Ycal ϖ := by
      linear_combination cs * hr₂ - s * hr₁ - (deriv Ycal ϖ - F₂₁ ϖ / D ϖ * Ycal ϖ ^ 2 * cs -
        (F₂₂ ϖ - F₁₁ ϖ) / D ϖ * Ycal ϖ) * hpyth
    have hdΦ₁_val : deriv Φ₁ ϖ = 2 * (F₁₂ ϖ / D ϖ) * (Ycal ϖ)⁻¹ * s := by
      have hmul : Ycal ϖ * (deriv Φ₁ ϖ - 2 * (F₁₂ ϖ / D ϖ) * (Ycal ϖ)⁻¹ * s) = 0 := by
        rw [hrΦ₂] at hr₂ hr₁; linear_combination 2 * (-s * hr₂ - cs * hr₁) -
          (Ycal ϖ * (deriv Φ₁ ϖ - 2 * (-Ycal ϖ * s) * (F₂₁ ϖ / D ϖ)) -
            2 * F₂₁ ϖ / D ϖ * Ycal ϖ ^ 2 * s) * hpyth - 2 * (F₁₂ ϖ / D ϖ) * s * mul_inv_cancel₀ hY_x
      exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left hY_x)
    exact ⟨hD, hY_x, hdΦ₁_val ▸ (hdΦ₁ ϖ hϖ).hasDerivAt, by convert hd₂ using 1; ring,
      hdY_val ▸ (hdY ϖ hϖ).hasDerivAt⟩

/-- Forward reduction from `IsSymmetricalStabilityPhiOn` to `IsStabilityY2SchwarzianPhiOn`. -/
theorem isStabilityY2SchwarzianPhiOn_of_symmetrical {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} (hsym : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S) :
    IsStabilityY2SchwarzianPhiOn c (fun ϖ ↦ Ycal ϖ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2))
      (fun ϖ ↦ -Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) Φ₂ S :=
  (isSymmetricalStabilityPhiOn_iff_y2Phi (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.1)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.2.2.differentiableAt)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.1.differentiableAt)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.2.1.differentiableAt)).mp hsym

/-- **Appendix B.2, line 1041 & Eqs. (49), (61)–(62) bidirectional equivalence ($y_1$)**. -/
theorem isSymmetricalStabilityPhiOn_iff_y1Phi {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} (hY_ne : ∀ ϖ ∈ S, Ycal ϖ ≠ 0) (hdY : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Ycal ϖ)
    (hdΦ₁ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Φ₁ ϖ) (hdΦ₂ : ∀ ϖ ∈ S, DifferentiableAt 𝕜 Φ₂ ϖ) :
    IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S ↔
      IsStabilityY1SchwarzianPhiOn c (fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2))
        (fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) Φ₁ S := by
  have hswap_iff : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S ↔
      IsSymmetricalStabilityPhiOn c.swap (fun ϖ ↦ (Ycal ϖ)⁻¹) Φ₂ Φ₁ S :=
    ⟨isSymmetricalStabilityPhiOn_swap,
      fun h ↦ by simpa [inv_inv] using isSymmetricalStabilityPhiOn_swap h⟩
  rw [hswap_iff, isSymmetricalStabilityPhiOn_iff_y2Phi (fun ϖ hϖ ↦ inv_ne_zero (hY_ne ϖ hϖ))
    (fun ϖ hϖ ↦ (hdY ϖ hϖ).fun_inv (hY_ne ϖ hϖ)) hdΦ₂ hdΦ₁, ← isStabilityY1SchwarzianPhiOn_swap_iff,
    c.swap_swap]
  have hcos : (fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.cos ((Φ₂ ϖ - Φ₁ ϖ) / 2)) =
      fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2) := funext fun ϖ ↦ by
    rw [show (Φ₂ ϖ - Φ₁ ϖ) / 2 = -((Φ₁ ϖ - Φ₂ ϖ) / 2) by ring, Complex.cos_neg]
  have hsin : (fun ϖ ↦ -(Ycal ϖ)⁻¹ * Complex.sin ((Φ₂ ϖ - Φ₁ ϖ) / 2)) =
      fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2) := funext fun ϖ ↦ by
    rw [show (Φ₂ ϖ - Φ₁ ϖ) / 2 = -((Φ₁ ϖ - Φ₂ ϖ) / 2) by ring, Complex.sin_neg]; ring
  rw [hcos, hsin]

/-- Forward reduction from `IsSymmetricalStabilityPhiOn` to `IsStabilityY1SchwarzianPhiOn`. -/
theorem isStabilityY1SchwarzianPhiOn_of_symmetrical {c : StabilityCoeffs 𝕜 ℂ} {Ycal Φ₁ Φ₂ : 𝕜 → ℂ}
    {S : Set 𝕜} (hsym : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S) :
    IsStabilityY1SchwarzianPhiOn c (fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2))
      (fun ϖ ↦ (Ycal ϖ)⁻¹ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) Φ₁ S :=
  (isSymmetricalStabilityPhiOn_iff_y1Phi (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.1)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.2.2.differentiableAt)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.1.differentiableAt)
    (fun ϖ hϖ ↦ (hsym ϖ hϖ).2.2.2.1.differentiableAt)).mp hsym

/-- **Appendix B.2, Eq. (60) symmetrical Riccati & eigenfunction reconstruction**. -/
theorem isStabilityODESystemOn_of_symmetrical {c : StabilityCoeffs 𝕜 ℂ}
    {Ycal Φ₁ Φ₂ I_tr s_sym : 𝕜 → ℂ} {S : Set 𝕜} (K C : ℂ) (hS : IsOpen S)
    (hsym : IsSymmetricalStabilityPhiOn c Ycal Φ₁ Φ₂ S)
    (hI : ∀ ϖ ∈ S, HasDerivAt I_tr ((c.F₁₁ ϖ + c.F₂₂ ϖ) / (2 * c.D ϖ)) ϖ)
    (hs : ∀ ϖ ∈ S, s_sym ϖ ≠ 0 ∧ DifferentiableAt 𝕜 s_sym ϖ ∧
      s_sym ϖ ^ 2 = Complex.exp (2 * I_tr ϖ) * Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) :
    IsStabilityRiccatiYOn c (symmetricalStabilityRatio Ycal Φ₁ Φ₂ C)
        {ϖ ∈ S | Complex.sin ((Φ₂ ϖ + C) / 2) ≠ 0} ∧
      IsStabilityODESystemOn c (fun ϖ ↦ K * Ycal ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) / s_sym ϖ)
        (fun ϖ ↦ K * Complex.sin ((Φ₂ ϖ + C) / 2) / s_sym ϖ) S := by
  have hy₂Phi := isStabilityY2SchwarzianPhiOn_of_symmetrical hsym
  refine ⟨fun ϖ ⟨hϖ, hsin₂⟩ ↦ ?_, ?_⟩
  · have hric := isStabilityRiccatiYOn_y2PhiSplit
      (S := {z ∈ S | Complex.sin ((Φ₂ z + C) / 2) ≠ 0})
      (fun z hz ↦ hy₂Phi z hz.1) (fun _ hz ↦ hz.2) ϖ ⟨hϖ, hsin₂⟩
    have hcont := (hasDerivAt_complex_sin_comp
      (((hsym ϖ hϖ).2.2.2.1.add_const C).div_const 2)).continuousAt
    have hev : symmetricalStabilityRatio Ycal Φ₁ Φ₂ C =ᶠ[𝓝 ϖ]
        stabilityPhiSplit (fun z ↦ Ycal z * Complex.cos ((Φ₁ z - Φ₂ z) / 2))
          (fun z ↦ -Ycal z * Complex.sin ((Φ₁ z - Φ₂ z) / 2)) Φ₂ C := by
      filter_upwards [hcont.eventually_ne hsin₂] with z hz
      rw [symmetricalStabilityRatio_apply, stabilityPhiSplit_apply, Complex.cot_eq_cos_div_sin,
        show (Φ₁ z + C) / 2 = (Φ₁ z - Φ₂ z) / 2 + (Φ₂ z + C) / 2 by ring, Complex.sin_add]
      field_simp; ring
    exact ⟨hric.1, by convert hric.2.congr_of_eventuallyEq hev using 1; rw [hev.eq_of_nhds]⟩
  · set s₂ : 𝕜 → ℂ := fun ϖ ↦ Complex.I * s_sym ϖ
    obtain ⟨hode, _⟩ := isStabilityODESystemOn_of_y2SchwarzianPhi (Complex.I * K) C hS hy₂Phi hI
      (fun ϖ hϖ ↦ ⟨mul_ne_zero Complex.I_ne_zero (hs ϖ hϖ).1, (hs ϖ hϖ).2.1.const_mul Complex.I, by
        rw [show s₂ ϖ ^ 2 = Complex.I ^ 2 * s_sym ϖ ^ 2 by ring, Complex.I_sq, (hs ϖ hϖ).2.2]
        ring⟩)
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hy₁_eq : (fun ϖ ↦ (Complex.I * K) *
          ((Ycal ϖ * Complex.cos ((Φ₁ ϖ - Φ₂ ϖ) / 2)) * Complex.sin ((Φ₂ ϖ + C) / 2) -
            (-Ycal ϖ * Complex.sin ((Φ₁ ϖ - Φ₂ ϖ) / 2)) * Complex.cos ((Φ₂ ϖ + C) / 2)) / s₂ ϖ) =
        fun ϖ ↦ K * Ycal ϖ * Complex.sin ((Φ₁ ϖ + C) / 2) / s_sym ϖ := funext fun ϖ ↦ by
      simp only [s₂, show (Φ₁ ϖ + C) / 2 = (Φ₁ ϖ - Φ₂ ϖ) / 2 + (Φ₂ ϖ + C) / 2 by ring,
        Complex.sin_add]; by_cases hss : s_sym ϖ = 0 <;> [simp [hss]; (field_simp; ring)]
    have hy₂_eq : (fun ϖ ↦ (Complex.I * K) * Complex.sin ((Φ₂ ϖ + C) / 2) / s₂ ϖ) =
        fun ϖ ↦ K * Complex.sin ((Φ₂ ϖ + C) / 2) / s_sym ϖ := funext fun ϖ ↦ by
      simp only [s₂]; by_cases hss : s_sym ϖ = 0 <;> [simp [hss]; field_simp]
    rwa [hy₁_eq, hy₂_eq] at hode

/-- Non-vacuity complex-mode witness on $\mathbb{R} \to \mathbb{C}$ with nonvanishing complex
entries $(1, 1 + i, 1, -1, 1 + i)$, jointly inhabiting the stability predicates. -/
theorem stability_complex_mode_witness :
    let c : StabilityCoeffs ℝ ℂ :=
      ⟨fun _ ↦ 1, fun _ ↦ 1 + Complex.I, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1 + Complex.I⟩
    let φ₁ (ϖ : ℝ) : ℂ := 2 * ϖ
    let φ₂ (ϖ : ℝ) : ℂ := 2 * ϖ - Real.pi
    let s (ϖ : ℝ) : ℂ := Complex.exp ((1 + Complex.I) * ϖ)
    IsSymmetricalStabilityPhiOn c (fun _ ↦ 1) φ₁ φ₂ univ ∧
      IsStabilityY1SchwarzianPhiOn c (fun _ ↦ 0) (fun _ ↦ 1) φ₁ univ ∧
      IsStabilityY2SchwarzianPhiOn c (fun _ ↦ 0) (fun _ ↦ -1) φ₂ univ ∧
      IsStabilityY1SchwarzianGOn c (fun _ ↦ Complex.I) (fun ϖ ↦ -Complex.I * ϖ)
        (fun ϖ ↦ Complex.exp (2 * Complex.I * ϖ) / (2 * Complex.I)) univ ∧
      IsStabilityODESystemOn c (fun ϖ ↦ Complex.sin ϖ / s ϖ)
        (fun ϖ ↦ -Complex.cos ϖ / s ϖ) univ ∧
      IsStabilityRiccatiYOn c (fun ϖ : ℝ ↦ -Complex.tan ϖ) (Ioo 0 (Real.pi / 2)) := by
  intro c φ₁ φ₂ s
  have halg (ϖ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ϖ :=
    by simpa using (hasDerivAt_id ϖ).ofReal_comp
  have hpi (ϖ : ℝ) : (φ₁ ϖ - φ₂ ϖ) / 2 = Real.pi / 2 := by dsimp [φ₁, φ₂]; ring
  have hsin_pi2 : Complex.sin (Real.pi / 2) = 1 := by norm_cast; exact Real.sin_pi_div_two
  have hcos_pi2 : Complex.cos (Real.pi / 2) = 0 := by norm_cast; exact Real.cos_pi_div_two
  have hsym : IsSymmetricalStabilityPhiOn c (fun _ ↦ 1) φ₁ φ₂ univ := fun ϖ _ ↦
    ⟨one_ne_zero, one_ne_zero,
      by rw [hpi, hsin_pi2]; convert (halg ϖ).const_mul (2 : ℂ) using 1; simp [c],
      by rw [hpi, hsin_pi2]
         convert ((halg ϖ).const_mul (2 : ℂ)).sub_const (Real.pi : ℂ) using 1; simp [c],
      by rw [hpi, hcos_pi2]; convert hasDerivAt_const ϖ (1 : ℂ) using 1; simp [c]⟩
  have hy₁Phi := isStabilityY1SchwarzianPhiOn_of_symmetrical hsym
  have hy₂Phi := isStabilityY2SchwarzianPhiOn_of_symmetrical hsym
  simp only [inv_one, one_mul, hpi, hcos_pi2, hsin_pi2, neg_mul] at hy₁Phi hy₂Phi
  have hy₁G : IsStabilityY1SchwarzianGOn c (fun _ ↦ Complex.I) (fun ϖ ↦ -Complex.I * ϖ)
      (fun ϖ ↦ Complex.exp (2 * Complex.I * ϖ) / (2 * Complex.I)) univ := fun ϖ _ ↦
    ⟨one_ne_zero, by convert hasDerivAt_const ϖ Complex.I using 1; simp [c, Complex.I_sq],
      by convert (halg ϖ).const_mul (-Complex.I) using 1; simp [c], by
        convert (hasDerivAt_complex_exp_comp ((halg ϖ).const_mul (2 * Complex.I))).div_const
          (2 * Complex.I) using 1
        rw [show -2 * (-Complex.I * (ϖ : ℂ)) = 2 * Complex.I * ϖ by ring]; simp [c]⟩
  obtain ⟨hric_sym, hode_sym⟩ := isStabilityODESystemOn_of_symmetrical
    (I_tr := fun ϖ : ℝ ↦ (1 + Complex.I) * ϖ) (s_sym := s) 1 0 isOpen_univ hsym
    (fun ϖ _ ↦ by convert (halg ϖ).const_mul (1 + Complex.I) using 1; simp [c])
    (fun ϖ _ ↦ ⟨Complex.exp_ne_zero _,
      (hasDerivAt_complex_exp_comp ((halg ϖ).const_mul (1 + Complex.I))).differentiableAt,
      by dsimp [s]; rw [hpi, hsin_pi2, ← Complex.exp_nat_mul]; push_cast; ring⟩)
  have harg₂ (ϖ : ℝ) : Complex.sin ((φ₂ ϖ + 0) / 2) = -Complex.cos ϖ := by
    dsimp [φ₂]; rw [show (2 * (ϖ : ℂ) - Real.pi + 0) / 2 = ϖ - Real.pi / 2 by ring,
      Complex.sin_sub, hsin_pi2, hcos_pi2]; ring
  have hy₁_w : (fun ϖ : ℝ ↦ 1 * 1 * Complex.sin ((φ₁ ϖ + 0) / 2) / s ϖ) =
      fun ϖ : ℝ ↦ Complex.sin ϖ / s ϖ := funext fun ϖ ↦ by
    dsimp [φ₁]; rw [show (2 * (ϖ : ℂ) + 0) / 2 = ϖ by ring]; ring
  have hy₂_w : (fun ϖ : ℝ ↦ 1 * Complex.sin ((φ₂ ϖ + 0) / 2) / s ϖ) =
      fun ϖ : ℝ ↦ -Complex.cos ϖ / s ϖ := funext fun ϖ ↦ by rw [harg₂]; ring
  have hrat_w : symmetricalStabilityRatio (fun _ : ℝ ↦ (1 : ℂ)) φ₁ φ₂ 0 =
      fun ϖ : ℝ ↦ -Complex.tan ϖ := funext fun ϖ ↦ by
    rw [symmetricalStabilityRatio_apply, harg₂, Complex.tan_eq_sin_div_cos]
    dsimp [φ₁]; rw [show (2 * (ϖ : ℂ) + 0) / 2 = ϖ by ring]; ring
  rw [hy₁_w, hy₂_w] at hode_sym; rw [hrat_w] at hric_sym
  exact ⟨hsym, hy₁Phi, hy₂Phi, hy₁G, hode_sym, fun ϖ hϖ ↦ hric_sym ϖ ⟨trivial, by
    rw [harg₂]; exact neg_ne_zero.mpr (by
      norm_cast; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hϖ.1, Real.pi_pos], hϖ.2⟩).ne')⟩⟩
end SymmetricalDualSystem

end Papers.arxiv_2405_12549
