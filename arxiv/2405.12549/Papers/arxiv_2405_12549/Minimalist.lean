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

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.ODE.Schwarzian
public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Minimalist Approach and Properties of the Schwarzian Derivative

This module formalizes **Section 2** (`\label{secminimalist}`, Equations 1–5) and **Appendix A**
(`\label{appendixschwarzian}`, Equations 32–39) of Nektarios Vlahakis, *"The Schwarzian Approach in
Sturm-Liouville Problems"* (`arXiv:2405.12549v1`), together with the shared core definitions for the
Schwarzian $g$ and $\Phi$ first-order systems used across Sections 3–6:

1. **Generalized Sturm–Liouville & Minimalist Riccati Formulation (Section 2, Eqs. 1–3)**:
   - `IsGenSturmLiouvilleOn`: the Sturm–Liouville equation $(p f')' + q f = 0$ over normed
     $\mathbb{K}$-algebra fields $A$ (covering $\mathbb{R} \to \mathbb{R}$,
     $\mathbb{R} \to \mathbb{C}$, and $\mathbb{C} \to \mathbb{C}$), bridged directly to
     `ODE.IsSturmLiouvilleSolOn` on open real sets when $p > 0$.
   - `minimalistRatio` ($F = p f' / f$, Eq. 2) and `IsMinimalistRiccatiOn` ($F' = -F^2 / p - q$,
     Eq. 3), bridged to `ODE.IsRiccatiSolOn` and `ODE.IsRiccatiSol`, with forward reduction
     (`isMinimalistRiccatiOn_minimalistRatio`), converse reconstruction up to a multiplicative
     normalization constant (`isGenSturmLiouvilleOn_of_minimalistRiccati`), and scale invariance.
2. **Generalized Cotangent Phase Transformation (Section 2, Eqs. 4–5)**:
   - Exact equivalence between the Riccati equation $F' = -F^2 / p - q$ for
     $F(x) = F_1(x) + F_2(x) \cot(\Phi(x)/2)$ and the first-order phase ODE (Eq. 5) over both
     $\mathbb{R}$ and $\mathbb{C}$, plus the specialization
     $F_1 = 0, F_2 = 1$ ($F = \cot(\Phi/2)$) bridged to `ODE.IsPruferSolOn` ($\theta = \Phi/2$).
3. **Shared Schwarzian $g$ and $\Phi$ System Definitions**:
   - `schwarzianGSplitComplex`, `schwarzianGSplitReal`, `IsSchwarzianGSystemComplexOn`,
     `IsSchwarzianGSystemRealOn`, `schwarzianPhiSplitComplex`, `schwarzianPhiSplitReal`, and
     `IsSchwarzianPhiSystemOn`.
4. **Appendix A Schwarzian Identities & Reciprocal-Derivative Basis (Eqs. 32–39)**:
   - Schwarzian formula (Eq. 32), Hill oscillator quotient $\{G_1/G_2, x\} = 2\kappa^2$ (Eqs.
     33–34), reciprocal-derivative basis $G_1 = 1/\sqrt{(1/g)'}$ and $G_2 = 1/\sqrt{g'}$ with
     general solution $G = (C_1 g + C_2)/\sqrt{g'}$ and constant Wronskian (line 873 & Eq. 35), and
     Möbius vanishing, Möbius post-composition invariance, cocycle chain rule, and Möbius
     pre-composition identity (Eqs. 36–39).

All declarations are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_12549

open Filter Topology Set

/-! ### 1. Core Sturm–Liouville, Riccati, and Schwarzian System Predicates -/

section CoreDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- Generalized Sturm–Liouville differential equation $(p f')' + q f = 0$ (Eq. 1) on $S
\subseteq \mathbb{K}$ for curves valued in a normed
$\mathbb{K}$-algebra field $A$: at each $x \in S$, $p(x) \ne 0$, $f$ is differentiable at $x$, and
$y \mapsto p(y) f'(y)$ has derivative $-q(x) f(x)$ at $x$. -/
def IsGenSturmLiouvilleOn (p q f : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, p x ≠ 0 ∧ DifferentiableAt 𝕜 f x ∧
    HasDerivAt (fun y ↦ p y * deriv f y) (-(q x * f x)) x

/-- Definitional unfolding of `IsGenSturmLiouvilleOn`. -/
theorem isGenSturmLiouvilleOn_def (p q f : 𝕜 → A) (S : Set 𝕜) :
    IsGenSturmLiouvilleOn p q f S =
      (∀ x ∈ S, p x ≠ 0 ∧ DifferentiableAt 𝕜 f x ∧
        HasDerivAt (fun y ↦ p y * deriv f y) (-(q x * f x)) x) := by rfl

/-- Pointwise characterization of `IsGenSturmLiouvilleOn`. -/
@[simp]
theorem isGenSturmLiouvilleOn_iff {p q f : 𝕜 → A} {S : Set 𝕜} :
    IsGenSturmLiouvilleOn p q f S ↔
      ∀ x ∈ S, p x ≠ 0 ∧ DifferentiableAt 𝕜 f x ∧
        HasDerivAt (fun y ↦ p y * deriv f y) (-(q x * f x)) x := by rfl

/-- Subset monotonicity of `IsGenSturmLiouvilleOn`. -/
theorem IsGenSturmLiouvilleOn.mono {p q f : 𝕜 → A} {S T : Set 𝕜}
    (h : IsGenSturmLiouvilleOn p q f S) (hTS : T ⊆ S) :
    IsGenSturmLiouvilleOn p q f T :=
  fun x hx ↦ h x (hTS hx)

/-- Linearity under scalar multiplication $f \mapsto c \cdot f$ of `IsGenSturmLiouvilleOn`. -/
theorem IsGenSturmLiouvilleOn.const_mul {p q f : 𝕜 → A} {S : Set 𝕜}
    (h : IsGenSturmLiouvilleOn p q f S) (c : A) :
    IsGenSturmLiouvilleOn p q (fun x ↦ c * f x) S := by
  intro x hx
  obtain ⟨hp, hdf, hdpf⟩ := h x hx
  refine ⟨hp, hdf.const_mul c, ?_⟩
  have hfun : (fun y ↦ p y * deriv (fun z ↦ c * f z) y) = fun y ↦ c * (p y * deriv f y) := by
    ext y
    rw [deriv_const_mul_field]
    ring
  rw [hfun]
  convert hdpf.const_mul c using 1
  ring

/-- Bridge from `IsGenSturmLiouvilleOn` on an open subset $S \subseteq \mathbb{R}$ with $p > 0$ to
the canonical quasi-derivative predicate `ODE.IsSturmLiouvilleSolOn`. -/
theorem isGenSturmLiouvilleOn_iff_isSturmLiouvilleSolOn {p q f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hp : ∀ x ∈ S, 0 < p x) :
    IsGenSturmLiouvilleOn p q f S ↔
      ODE.IsSturmLiouvilleSolOn p q f (fun x ↦ p x * deriv f x) S := by
  rw [isGenSturmLiouvilleOn_iff, ODE.isSturmLiouvilleSolOn_iff]
  constructor
  · intro h x hx
    obtain ⟨hp_ne, hdf, hdpf⟩ := h x hx
    refine ⟨hp x hx, ?_, hdpf.hasDerivWithinAt⟩
    have hdiv : (p x * deriv f x) / p x = deriv f x := mul_div_cancel_left₀ (deriv f x) hp_ne
    rw [hdiv]
    exact hdf.hasDerivAt.hasDerivWithinAt
  · intro h x hx
    obtain ⟨hp_pos, hdf_w, hdpf_w⟩ := h x hx
    have hdf : HasDerivAt f ((p x * deriv f x) / p x) x := hdf_w.hasDerivAt (hS.mem_nhds hx)
    exact ⟨hp_pos.ne', hdf.differentiableAt, hdpf_w.hasDerivAt (hS.mem_nhds hx)⟩

/-- The minimalist ratio $F(x) = p(x) f'(x) / f(x)$ (Eq. 2). -/
def minimalistRatio (p f : 𝕜 → A) (x : 𝕜) : A :=
  p x * deriv f x / f x

/-- Definitional formula for `minimalistRatio`. -/
theorem minimalistRatio_def (p f : 𝕜 → A) :
    minimalistRatio p f = fun x ↦ p x * deriv f x / f x := by rfl

/-- Pointwise evaluation of `minimalistRatio`. -/
@[simp]
theorem minimalistRatio_apply (p f : 𝕜 → A) (x : 𝕜) :
    minimalistRatio p f x = p x * deriv f x / f x := by rfl

/-- Normalization invariance of `minimalistRatio`: scaling $f$ by any nonzero constant $c \in A$
leaves $F = p f' / f$ unchanged (Section 2, line 266). -/
theorem minimalistRatio_const_mul (p f : 𝕜 → A) {c : A} (hc : c ≠ 0) (x : 𝕜) :
    minimalistRatio p (fun y ↦ c * f y) x = minimalistRatio p f x := by
  simp only [minimalistRatio_apply, deriv_const_mul_field]
  by_cases hf : f x = 0
  · simp [hf]
  · field_simp

/-- Curve-valued scalar Riccati differential equation $w' = a_0 + a_1 w + a_2 w^2$ on
$S \subseteq \mathbb{K}$. -/
def IsCurveRiccatiOn (a₀ a₁ a₂ w : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, HasDerivAt w (a₀ x + a₁ x * w x + a₂ x * w x ^ 2) x

/-- Definitional formula for `IsCurveRiccatiOn`. -/
theorem isCurveRiccatiOn_def (a₀ a₁ a₂ w : 𝕜 → A) (S : Set 𝕜) :
    IsCurveRiccatiOn a₀ a₁ a₂ w S =
      (∀ x ∈ S, HasDerivAt w (a₀ x + a₁ x * w x + a₂ x * w x ^ 2) x) := by rfl

/-- Pointwise characterization of `IsCurveRiccatiOn`. -/
@[simp]
theorem isCurveRiccatiOn_iff {a₀ a₁ a₂ w : 𝕜 → A} {S : Set 𝕜} :
    IsCurveRiccatiOn a₀ a₁ a₂ w S ↔
      ∀ x ∈ S, HasDerivAt w (a₀ x + a₁ x * w x + a₂ x * w x ^ 2) x := by rfl

/-- Bridge to canonical `ODE.IsRiccatiSolOn` when $A = \mathbb{K}$ and $S$ is open. -/
theorem isCurveRiccatiOn_self_iff {a₀ a₁ a₂ w : 𝕜 → 𝕜} {S : Set 𝕜} (hS : IsOpen S) :
    IsCurveRiccatiOn a₀ a₁ a₂ w S ↔ ODE.IsRiccatiSolOn a₀ a₁ a₂ w S := by
  rw [isCurveRiccatiOn_iff, ODE.isRiccatiSolOn_iff]
  exact forall₂_congr fun x hx ↦
    ⟨HasDerivAt.hasDerivWithinAt, fun h ↦ h.hasDerivAt (hS.mem_nhds hx)⟩

/-- Bridge to canonical global `ODE.IsRiccatiSol` when $A = \mathbb{K}$ and $S = \mathrm{univ}$. -/
theorem isCurveRiccatiOn_univ_self_iff {a₀ a₁ a₂ w : 𝕜 → 𝕜} :
    IsCurveRiccatiOn a₀ a₁ a₂ w univ ↔ ODE.IsRiccatiSol a₀ a₁ a₂ w := by
  simp [isCurveRiccatiOn_iff, ODE.isRiccatiSol_iff]

/-- Minimalist Sturm–Liouville Riccati equation $F' = -F^2 / p - q$ (Eq. 3) on
$S \subseteq \mathbb{K}$. -/
def IsMinimalistRiccatiOn (p q F : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, p x ≠ 0 ∧ HasDerivAt F (-(F x ^ 2 / p x) - q x) x

/-- Definitional formula for `IsMinimalistRiccatiOn`. -/
theorem isMinimalistRiccatiOn_def (p q F : 𝕜 → A) (S : Set 𝕜) :
    IsMinimalistRiccatiOn p q F S =
      (∀ x ∈ S, p x ≠ 0 ∧ HasDerivAt F (-(F x ^ 2 / p x) - q x) x) := by rfl

/-- Pointwise characterization of `IsMinimalistRiccatiOn`. -/
@[simp]
theorem isMinimalistRiccatiOn_iff {p q F : 𝕜 → A} {S : Set 𝕜} :
    IsMinimalistRiccatiOn p q F S ↔
      ∀ x ∈ S, p x ≠ 0 ∧ HasDerivAt F (-(F x ^ 2 / p x) - q x) x := by rfl

/-- Subset monotonicity of `IsMinimalistRiccatiOn`. -/
theorem IsMinimalistRiccatiOn.mono {p q F : 𝕜 → A} {S T : Set 𝕜}
    (h : IsMinimalistRiccatiOn p q F S) (hTS : T ⊆ S) :
    IsMinimalistRiccatiOn p q F T :=
  fun x hx ↦ h x (hTS hx)

/-- Equivalence between `IsMinimalistRiccatiOn` and `IsCurveRiccatiOn (-q) 0 (-p⁻¹)` when $p \ne 0$
on $S$. -/
theorem isMinimalistRiccatiOn_iff_isCurveRiccatiOn {p q F : 𝕜 → A} {S : Set 𝕜}
    (hp : ∀ x ∈ S, p x ≠ 0) :
    IsMinimalistRiccatiOn p q F S ↔
      IsCurveRiccatiOn (fun x ↦ -q x) (fun _ ↦ 0) (fun x ↦ -(p x)⁻¹) F S := by
  rw [isMinimalistRiccatiOn_iff, isCurveRiccatiOn_iff]
  refine forall₂_congr fun x hx ↦ ⟨fun ⟨_, hd⟩ ↦ ?_, fun hd ↦ ⟨hp x hx, ?_⟩⟩
  · convert hd using 1; ring
  · convert hd using 1; ring

/-- Bridge from `IsMinimalistRiccatiOn` on an open set $S \subseteq \mathbb{K}$ ($A = \mathbb{K}$)
to canonical `ODE.IsRiccatiSolOn`. -/
theorem isMinimalistRiccatiOn_self_iff_isRiccatiSolOn {p q F : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0) :
    IsMinimalistRiccatiOn p q F S ↔
      ODE.IsRiccatiSolOn (fun x ↦ -q x) (fun _ ↦ 0) (fun x ↦ -(p x)⁻¹) F S := by
  rw [isMinimalistRiccatiOn_iff_isCurveRiccatiOn hp, isCurveRiccatiOn_self_iff hS]

/-- Complex Schwarzian-$g$ two-part decomposition $F = F_p + e^{-2\Lambda} / (g + r)$ (Eq. 9,
with ratio $r = C_2 / C_1$). -/
def schwarzianGSplitComplex {ι : Type*} (F_p Λ g : ι → ℂ) (ratio : ℂ) (x : ι) : ℂ :=
  F_p x + Complex.exp (-2 * Λ x) / (g x + ratio)

/-- Definitional formula for `schwarzianGSplitComplex`. -/
theorem schwarzianGSplitComplex_def {ι : Type*} (F_p Λ g : ι → ℂ) (ratio : ℂ) :
    schwarzianGSplitComplex F_p Λ g ratio =
      fun x ↦ F_p x + Complex.exp (-2 * Λ x) / (g x + ratio) := by rfl

/-- Pointwise evaluation of `schwarzianGSplitComplex`. -/
@[simp]
theorem schwarzianGSplitComplex_apply {ι : Type*} (F_p Λ g : ι → ℂ) (ratio : ℂ) (x : ι) :
    schwarzianGSplitComplex F_p Λ g ratio x =
      F_p x + Complex.exp (-2 * Λ x) / (g x + ratio) := by rfl

/-- Real Schwarzian-$g$ two-part decomposition $F = F_p + e^{-2\Lambda} / (g + r)$ (Eq. 9). -/
def schwarzianGSplitReal (F_p Λ g : ℝ → ℝ) (ratio : ℝ) (x : ℝ) : ℝ :=
  F_p x + Real.exp (-2 * Λ x) / (g x + ratio)

/-- Definitional formula for `schwarzianGSplitReal`. -/
theorem schwarzianGSplitReal_def (F_p Λ g : ℝ → ℝ) (ratio : ℝ) :
    schwarzianGSplitReal F_p Λ g ratio =
      fun x ↦ F_p x + Real.exp (-2 * Λ x) / (g x + ratio) := by rfl

/-- Pointwise evaluation of `schwarzianGSplitReal`. -/
@[simp]
theorem schwarzianGSplitReal_apply (F_p Λ g : ℝ → ℝ) (ratio : ℝ) (x : ℝ) :
    schwarzianGSplitReal F_p Λ g ratio x =
      F_p x + Real.exp (-2 * Λ x) / (g x + ratio) := by rfl

/-- Complex Schwarzian-$g$ first-order ODE system (Eq. 10):
$F_p' = -F_p^2 / p - q$, $\Lambda' = F_p / p$, $g' = e^{-2\Lambda} / p$. -/
def IsSchwarzianGSystemComplexOn [NormedAlgebra 𝕜 ℂ] (p q F_p Λ g : 𝕜 → ℂ) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, p x ≠ 0 ∧
    HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
    HasDerivAt Λ (F_p x / p x) x ∧
    HasDerivAt g (Complex.exp (-2 * Λ x) / p x) x

/-- Definitional formula for `IsSchwarzianGSystemComplexOn`. -/
theorem isSchwarzianGSystemComplexOn_def [NormedAlgebra 𝕜 ℂ] (p q F_p Λ g : 𝕜 → ℂ)
    (S : Set 𝕜) :
    IsSchwarzianGSystemComplexOn p q F_p Λ g S =
      (∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
        HasDerivAt Λ (F_p x / p x) x ∧
        HasDerivAt g (Complex.exp (-2 * Λ x) / p x) x) := by rfl

/-- Pointwise characterization of `IsSchwarzianGSystemComplexOn`. -/
@[simp]
theorem isSchwarzianGSystemComplexOn_iff [NormedAlgebra 𝕜 ℂ] {p q F_p Λ g : 𝕜 → ℂ}
    {S : Set 𝕜} :
    IsSchwarzianGSystemComplexOn p q F_p Λ g S ↔
      ∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
        HasDerivAt Λ (F_p x / p x) x ∧
        HasDerivAt g (Complex.exp (-2 * Λ x) / p x) x := by rfl

/-- Real Schwarzian-$g$ first-order ODE system (Eq. 10 over $\mathbb{R}$). -/
def IsSchwarzianGSystemRealOn (p q F_p Λ g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, p x ≠ 0 ∧
    HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
    HasDerivAt Λ (F_p x / p x) x ∧
    HasDerivAt g (Real.exp (-2 * Λ x) / p x) x

/-- Definitional formula for `IsSchwarzianGSystemRealOn`. -/
theorem isSchwarzianGSystemRealOn_def (p q F_p Λ g : ℝ → ℝ) (S : Set ℝ) :
    IsSchwarzianGSystemRealOn p q F_p Λ g S =
      (∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
        HasDerivAt Λ (F_p x / p x) x ∧
        HasDerivAt g (Real.exp (-2 * Λ x) / p x) x) := by rfl

/-- Pointwise characterization of `IsSchwarzianGSystemRealOn`. -/
@[simp]
theorem isSchwarzianGSystemRealOn_iff {p q F_p Λ g : ℝ → ℝ} {S : Set ℝ} :
    IsSchwarzianGSystemRealOn p q F_p Λ g S ↔
      ∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
        HasDerivAt Λ (F_p x / p x) x ∧
        HasDerivAt g (Real.exp (-2 * Λ x) / p x) x := by rfl

/-- Complex Schwarzian-$\Phi$ two-part decomposition $F = F_1 + F_2 \cot((\Phi + C)/2)$ (Eq. 14). -/
def schwarzianPhiSplitComplex {ι : Type*} (F₁ F₂ Φ : ι → ℂ) (C : ℂ) (x : ι) : ℂ :=
  F₁ x + F₂ x * Complex.cot ((Φ x + C) / 2)

/-- Definitional formula for `schwarzianPhiSplitComplex`. -/
theorem schwarzianPhiSplitComplex_def {ι : Type*} (F₁ F₂ Φ : ι → ℂ) (C : ℂ) :
    schwarzianPhiSplitComplex F₁ F₂ Φ C =
      fun x ↦ F₁ x + F₂ x * Complex.cot ((Φ x + C) / 2) := by rfl

/-- Pointwise evaluation of `schwarzianPhiSplitComplex`. -/
@[simp]
theorem schwarzianPhiSplitComplex_apply {ι : Type*} (F₁ F₂ Φ : ι → ℂ) (C : ℂ) (x : ι) :
    schwarzianPhiSplitComplex F₁ F₂ Φ C x =
      F₁ x + F₂ x * Complex.cot ((Φ x + C) / 2) := by rfl

/-- Real Schwarzian-$\Phi$ two-part decomposition $F = F_1 + F_2 \cot((\Phi + C)/2)$ (Eq. 14). -/
def schwarzianPhiSplitReal (F₁ F₂ Φ : ℝ → ℝ) (C : ℝ) (x : ℝ) : ℝ :=
  F₁ x + F₂ x * Real.cot ((Φ x + C) / 2)

/-- Definitional formula for `schwarzianPhiSplitReal`. -/
theorem schwarzianPhiSplitReal_def (F₁ F₂ Φ : ℝ → ℝ) (C : ℝ) :
    schwarzianPhiSplitReal F₁ F₂ Φ C =
      fun x ↦ F₁ x + F₂ x * Real.cot ((Φ x + C) / 2) := by rfl

/-- Pointwise evaluation of `schwarzianPhiSplitReal`. -/
@[simp]
theorem schwarzianPhiSplitReal_apply (F₁ F₂ Φ : ℝ → ℝ) (C : ℝ) (x : ℝ) :
    schwarzianPhiSplitReal F₁ F₂ Φ C x =
      F₁ x + F₂ x * Real.cot ((Φ x + C) / 2) := by rfl

/-- Schwarzian-$\Phi$ first-order ODE system (Eq. 15):
$F_1' = F_2^2 / p - F_1^2 / p - q$, $F_2' = -2 F_1 F_2 / p$, $\Phi' = 2 F_2 / p$. -/
def IsSchwarzianPhiSystemOn (p q F₁ F₂ Φ : 𝕜 → A) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, p x ≠ 0 ∧
    HasDerivAt F₁ (F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x) x ∧
    HasDerivAt F₂ (-(2 * F₁ x * F₂ x / p x)) x ∧
    HasDerivAt Φ (2 * F₂ x / p x) x

/-- Definitional formula for `IsSchwarzianPhiSystemOn`. -/
theorem isSchwarzianPhiSystemOn_def (p q F₁ F₂ Φ : 𝕜 → A) (S : Set 𝕜) :
    IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S =
      (∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F₁ (F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x) x ∧
        HasDerivAt F₂ (-(2 * F₁ x * F₂ x / p x)) x ∧
        HasDerivAt Φ (2 * F₂ x / p x) x) := by rfl

/-- Pointwise characterization of `IsSchwarzianPhiSystemOn`. -/
@[simp]
theorem isSchwarzianPhiSystemOn_iff {p q F₁ F₂ Φ : 𝕜 → A} {S : Set 𝕜} :
    IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S ↔
      ∀ x ∈ S, p x ≠ 0 ∧
        HasDerivAt F₁ (F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x) x ∧
        HasDerivAt F₂ (-(2 * F₁ x * F₂ x / p x)) x ∧
        HasDerivAt Φ (2 * F₂ x / p x) x := by rfl

end CoreDefs

/-! ### 2. Section 2: The Minimalist Approach (Eqs. 1–5) -/

section MinimalistSection2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- **Section 2, Eq. (1) $\Rightarrow$ Eq. (3)**: if $f$ solves $(p f')' + q f = 0$ on $S$ and
$f(x) \ne 0$ for all $x \in S$, then $F = p f' / f$ solves $F' = -F^2 / p - q$ on $S$. -/
theorem isMinimalistRiccatiOn_minimalistRatio {p q f : 𝕜 → A} {S : Set 𝕜}
    (hsl : IsGenSturmLiouvilleOn p q f S) (hf_ne : ∀ x ∈ S, f x ≠ 0) :
    IsMinimalistRiccatiOn p q (minimalistRatio p f) S := by
  intro x hx
  obtain ⟨hp, hdf, hdpf⟩ := hsl x hx
  have hf_x : f x ≠ 0 := hf_ne x hx
  refine ⟨hp, ?_⟩
  have hdiv := hdpf.fun_div hdf.hasDerivAt hf_x
  change HasDerivAt (minimalistRatio p f) _ x at hdiv
  convert hdiv using 1
  simp only [minimalistRatio_apply]
  field_simp
  ring

/-- **Section 2, Eq. (3) $\Rightarrow$ Eq. (1) converse reconstruction**: if $F$ solves
$F' = -F^2 / p - q$ on an open set $S$ and $f : \mathbb{K} \to A$ satisfies $f(x) \ne 0$ and
$f'(x) = (F(x) / p(x)) f(x)$ on $S$ (integrating $f'/f = F/p$, line 266), then
`minimalistRatio p f x = F x` on $S$ and $f$ solves $(p f')' + q f = 0$ on $S$. -/
theorem isGenSturmLiouvilleOn_of_minimalistRiccati {p q F f : 𝕜 → A} {S : Set 𝕜}
    (hS : IsOpen S) (hF : IsMinimalistRiccatiOn p q F S)
    (hf : ∀ x ∈ S, f x ≠ 0 ∧ HasDerivAt f (F x / p x * f x) x) :
    (∀ x ∈ S, minimalistRatio p f x = F x) ∧ IsGenSturmLiouvilleOn p q f S := by
  have hratio : ∀ x ∈ S, minimalistRatio p f x = F x := by
    intro x hx
    obtain ⟨hp, _⟩ := hF x hx
    obtain ⟨hf_ne, hdf⟩ := hf x hx
    rw [minimalistRatio_apply, hdf.deriv]
    field_simp
  refine ⟨hratio, fun x hx ↦ ?_⟩
  obtain ⟨hp, hdF⟩ := hF x hx
  obtain ⟨hf_ne, hdf⟩ := hf x hx
  refine ⟨hp, hdf.differentiableAt, ?_⟩
  have hpf_ev : (fun y ↦ p y * deriv f y) =ᶠ[𝓝 x] fun y ↦ F y * f y := by
    filter_upwards [hS.mem_nhds hx] with y hy
    obtain ⟨hpy, _⟩ := hF y hy
    obtain ⟨_, hdfy⟩ := hf y hy
    rw [hdfy.deriv]
    field_simp
  have hprod : HasDerivAt (fun y ↦ F y * f y) (-(q x * f x)) x := by
    convert hdF.fun_mul hdf using 1
    field_simp
    ring
  exact hprod.congr_of_eventuallyEq hpf_ev

/-- Derivative of `Real.cot` away from zeros of `Real.sin`. -/
theorem hasDerivAt_real_cot {z : ℝ} (hsin : Real.sin z ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin z ^ 2) z := by
  have hfun : Real.cot = fun w ↦ Real.cos w / Real.sin w :=
    funext fun w ↦ Real.cot_eq_cos_div_sin w
  rw [hfun]
  convert (Real.hasDerivAt_cos z).fun_div (Real.hasDerivAt_sin z) hsin using 1
  have hpyth := Real.cos_sq_add_sin_sq z
  field_simp
  linear_combination hpyth

/-- Derivative of `Complex.cot` away from zeros of `Complex.sin`. -/
theorem hasDerivAt_complex_cot {z : ℂ} (hsin : Complex.sin z ≠ 0) :
    HasDerivAt Complex.cot (-1 / Complex.sin z ^ 2) z := by
  have hfun : Complex.cot = fun w ↦ Complex.cos w / Complex.sin w :=
    funext fun w ↦ Complex.cot_eq_cos_div_sin w
  rw [hfun]
  convert (Complex.hasDerivAt_cos z).fun_div (Complex.hasDerivAt_sin z) hsin using 1
  have hpyth := Complex.cos_sq_add_sin_sq z
  field_simp
  linear_combination hpyth

/-- Right-hand side of Section 2, Eq. (5) for real functions:
$\frac{2 F_1 F_2 + p F_2'}{p F_2}\sin\Phi - \frac{p q + p F_1' + F_1^2 - F_2^2}{p F_2}\cos\Phi +
\frac{p q + p F_1' + F_1^2 + F_2^2}{p F_2}$. -/
def cotangentPhaseRHSReal (p q F₁ F₂ dF₁ dF₂ Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Real.sin (Φ x) -
    (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Real.cos (Φ x) +
    (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x)

/-- Definitional formula for `cotangentPhaseRHSReal`. -/
theorem cotangentPhaseRHSReal_def (p q F₁ F₂ dF₁ dF₂ Φ : ℝ → ℝ) :
    cotangentPhaseRHSReal p q F₁ F₂ dF₁ dF₂ Φ = fun x ↦
      (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Real.sin (Φ x) -
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Real.cos (Φ x) +
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x) := by rfl

/-- Pointwise evaluation of `cotangentPhaseRHSReal`. -/
@[simp]
theorem cotangentPhaseRHSReal_apply (p q F₁ F₂ dF₁ dF₂ Φ : ℝ → ℝ) (x : ℝ) :
    cotangentPhaseRHSReal p q F₁ F₂ dF₁ dF₂ Φ x =
      (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Real.sin (Φ x) -
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Real.cos (Φ x) +
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x) := by rfl

/-- Right-hand side of Section 2, Eq. (5) for complex curves
$\iota \to \mathbb{C}$. -/
def cotangentPhaseRHSComplex {ι : Type*} (p q F₁ F₂ dF₁ dF₂ Φ : ι → ℂ) (x : ι) : ℂ :=
  (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Complex.sin (Φ x) -
    (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Complex.cos (Φ x) +
    (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x)

/-- Definitional formula for `cotangentPhaseRHSComplex`. -/
theorem cotangentPhaseRHSComplex_def {ι : Type*} (p q F₁ F₂ dF₁ dF₂ Φ : ι → ℂ) :
    cotangentPhaseRHSComplex p q F₁ F₂ dF₁ dF₂ Φ = fun x ↦
      (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Complex.sin (Φ x) -
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Complex.cos (Φ x) +
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x) := by rfl

/-- Pointwise evaluation of `cotangentPhaseRHSComplex`. -/
@[simp]
theorem cotangentPhaseRHSComplex_apply {ι : Type*} (p q F₁ F₂ dF₁ dF₂ Φ : ι → ℂ) (x : ι) :
    cotangentPhaseRHSComplex p q F₁ F₂ dF₁ dF₂ Φ x =
      (2 * F₁ x * F₂ x + p x * dF₂ x) / (p x * F₂ x) * Complex.sin (Φ x) -
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 - F₂ x ^ 2) / (p x * F₂ x) * Complex.cos (Φ x) +
        (p x * q x + p x * dF₁ x + F₁ x ^ 2 + F₂ x ^ 2) / (p x * F₂ x) := by rfl

/-- **Section 2, Eqs. (4)–(5) equivalence (real case)**: at any point $x \in \mathbb{R}$ where
$p(x) \ne 0$, $F_2(x) \ne 0$, and $\sin(\Phi(x)/2) \ne 0$, for differentiable $F_1, F_2, \Phi$,
the ansatz $F(y) = F_1(y) + F_2(y) \cot(\Phi(y)/2)$ (Eq. 4) satisfies the minimalist Riccati
equation $F'(x) = -F(x)^2 / p(x) - q(x)$ (Eq. 3) if and only if $\Phi'(x)$ satisfies Eq. (5). -/
theorem cotangentAnsatzReal_riccati_iff_phaseODE {p q F₁ F₂ Φ : ℝ → ℝ} {x : ℝ}
    (hp : p x ≠ 0) (hF₂ : F₂ x ≠ 0) (hsin : Real.sin (Φ x / 2) ≠ 0)
    (hdF₁ : DifferentiableAt ℝ F₁ x) (hdF₂ : DifferentiableAt ℝ F₂ x)
    (hdΦ : DifferentiableAt ℝ Φ x) :
    HasDerivAt (fun y ↦ F₁ y + F₂ y * Real.cot (Φ y / 2))
        (-((F₁ x + F₂ x * Real.cot (Φ x / 2)) ^ 2 / p x) - q x) x ↔
      HasDerivAt Φ (cotangentPhaseRHSReal p q F₁ F₂ (deriv F₁) (deriv F₂) Φ x) x := by
  have hcot_d : HasDerivAt (fun y ↦ Real.cot (Φ y / 2))
      (-deriv Φ x / (2 * Real.sin (Φ x / 2) ^ 2)) x := by
    have hhalf : HasDerivAt (fun y ↦ Φ y / 2) (deriv Φ x / 2) x := hdΦ.hasDerivAt.div_const 2
    have hc := (hasDerivAt_real_cot hsin).comp x hhalf
    change HasDerivAt (fun y ↦ Real.cot (Φ y / 2)) _ x at hc
    convert hc using 1; ring
  have hF_d : HasDerivAt (fun y ↦ F₁ y + F₂ y * Real.cot (Φ y / 2))
      (deriv F₁ x + (deriv F₂ x * Real.cot (Φ x / 2) +
        F₂ x * (-deriv Φ x / (2 * Real.sin (Φ x / 2) ^ 2)))) x :=
    hdF₁.hasDerivAt.fun_add (hdF₂.hasDerivAt.fun_mul hcot_d)
  have hdouble : Φ x = 2 * (Φ x / 2) := by ring
  have hsin2 : Real.sin (Φ x) = 2 * Real.sin (Φ x / 2) * Real.cos (Φ x / 2) := by
    conv_lhs => rw [hdouble]; exact Real.sin_two_mul (Φ x / 2)
  have hcos2 : Real.cos (Φ x) = Real.cos (Φ x / 2) ^ 2 - Real.sin (Φ x / 2) ^ 2 := by
    conv_lhs => rw [hdouble]; exact Real.cos_two_mul' (Φ x / 2)
  have hpyth : Real.cos (Φ x / 2) ^ 2 + Real.sin (Φ x / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Φ x / 2)
  have halg : deriv F₁ x + (deriv F₂ x * Real.cot (Φ x / 2) +
        F₂ x * (-deriv Φ x / (2 * Real.sin (Φ x / 2) ^ 2))) =
      -((F₁ x + F₂ x * Real.cot (Φ x / 2)) ^ 2 / p x) - q x ↔
      deriv Φ x = cotangentPhaseRHSReal p q F₁ F₂ (deriv F₁) (deriv F₂) Φ x := by
    rw [cotangentPhaseRHSReal_apply, Real.cot_eq_cos_div_sin, hsin2, hcos2]
    set s := Real.sin (Φ x / 2)
    set c := Real.cos (Φ x / 2)
    have hs2 : 2 * s ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin)
    have hpF₂ : p x * F₂ x ≠ 0 := mul_ne_zero hp hF₂
    constructor <;> intro h <;> field_simp at h ⊢ <;>
      linear_combination -h + (p x * q x + p x * deriv F₁ x + F₁ x ^ 2 + F₂ x ^ 2) * hpyth
  exact ⟨fun h ↦ halg.mp (hF_d.unique h) ▸ hdΦ.hasDerivAt,
    fun h ↦ halg.mpr (hdΦ.hasDerivAt.unique h) ▸ hF_d⟩

/-- **Section 2, Eqs. (4)–(5) equivalence (complex curve case)**: at any $x \in \mathbb{K}$ where
$p(x) \ne 0$, $F_2(x) \ne 0$, and $\sin(\Phi(x)/2) \ne 0$, the ansatz
$F(y) = F_1(y) + F_2(y) \cot(\Phi(y)/2)$ satisfies $F'(x) = -F(x)^2 / p(x) - q(x)$ if and only if
$\Phi'(x)$ satisfies Eq. (5). -/
theorem cotangentAnsatzComplex_riccati_iff_phaseODE [NormedAlgebra 𝕜 ℂ]
    {p q F₁ F₂ Φ : 𝕜 → ℂ} {x : 𝕜}
    (hp : p x ≠ 0) (hF₂ : F₂ x ≠ 0) (hsin : Complex.sin (Φ x / 2) ≠ 0)
    (hdF₁ : DifferentiableAt 𝕜 F₁ x) (hdF₂ : DifferentiableAt 𝕜 F₂ x)
    (hdΦ : DifferentiableAt 𝕜 Φ x) :
    HasDerivAt (fun y ↦ F₁ y + F₂ y * Complex.cot (Φ y / 2))
        (-((F₁ x + F₂ x * Complex.cot (Φ x / 2)) ^ 2 / p x) - q x) x ↔
      HasDerivAt Φ (cotangentPhaseRHSComplex p q F₁ F₂ (deriv F₁) (deriv F₂) Φ x) x := by
  have hcot_d : HasDerivAt (fun y ↦ Complex.cot (Φ y / 2))
      (-deriv Φ x / (2 * Complex.sin (Φ x / 2) ^ 2)) x := by
    have hhalf : HasDerivAt (fun y ↦ Φ y / 2) (deriv Φ x / 2) x := hdΦ.hasDerivAt.div_const 2
    have hc := HasDerivAt.scomp x (hasDerivAt_complex_cot hsin) hhalf
    change HasDerivAt (fun y ↦ Complex.cot (Φ y / 2)) _ x at hc
    convert hc using 1; rw [smul_eq_mul]; ring
  have hF_d : HasDerivAt (fun y ↦ F₁ y + F₂ y * Complex.cot (Φ y / 2))
      (deriv F₁ x + (deriv F₂ x * Complex.cot (Φ x / 2) +
        F₂ x * (-deriv Φ x / (2 * Complex.sin (Φ x / 2) ^ 2)))) x :=
    hdF₁.hasDerivAt.fun_add (hdF₂.hasDerivAt.fun_mul hcot_d)
  have hdouble : Φ x = 2 * (Φ x / 2) := by ring
  have hsin2 : Complex.sin (Φ x) = 2 * Complex.sin (Φ x / 2) * Complex.cos (Φ x / 2) := by
    conv_lhs => rw [hdouble]; exact Complex.sin_two_mul (Φ x / 2)
  have hcos2 : Complex.cos (Φ x) = Complex.cos (Φ x / 2) ^ 2 - Complex.sin (Φ x / 2) ^ 2 := by
    conv_lhs => rw [hdouble]; exact Complex.cos_two_mul' (Φ x / 2)
  have hpyth : Complex.cos (Φ x / 2) ^ 2 + Complex.sin (Φ x / 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (Φ x / 2)
  have halg : deriv F₁ x + (deriv F₂ x * Complex.cot (Φ x / 2) +
        F₂ x * (-deriv Φ x / (2 * Complex.sin (Φ x / 2) ^ 2))) =
      -((F₁ x + F₂ x * Complex.cot (Φ x / 2)) ^ 2 / p x) - q x ↔
      deriv Φ x = cotangentPhaseRHSComplex p q F₁ F₂ (deriv F₁) (deriv F₂) Φ x := by
    rw [cotangentPhaseRHSComplex_apply, Complex.cot_eq_cos_div_sin, hsin2, hcos2]
    set s := Complex.sin (Φ x / 2)
    set c := Complex.cos (Φ x / 2)
    have hs2 : 2 * s ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin)
    have hpF₂ : p x * F₂ x ≠ 0 := mul_ne_zero hp hF₂
    constructor <;> intro h <;> field_simp at h ⊢ <;>
      linear_combination -h + (p x * q x + p x * deriv F₁ x + F₁ x ^ 2 + F₂ x ^ 2) * hpyth
  exact ⟨fun h ↦ halg.mp (hF_d.unique h) ▸ hdΦ.hasDerivAt,
    fun h ↦ halg.mpr (hdΦ.hasDerivAt.unique h) ▸ hF_d⟩

/-- **Prüfer specialization of Section 2, Eq. (5)** ($F_1 = 0, F_2 = 1$, i.e. $F = \cot(\Phi/2)$,
line 250 & Section 4.3): for $p(x) \ne 0$, the right-hand side of Eq. (5) simplifies to twice the
Prüfer phase derivative $2(\cos^2(\Phi(x)/2)/p(x) + q(x)\sin^2(\Phi(x)/2))$, connecting directly to
`ODE.IsPruferSolOn` with Prüfer angle $\theta = \Phi / 2$. -/
theorem cotangentPhaseRHSReal_zero_one {p q Φ : ℝ → ℝ} {x : ℝ} (hp : p x ≠ 0) :
    cotangentPhaseRHSReal p q (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) Φ x =
      2 * (Real.cos (Φ x / 2) ^ 2 / p x + q x * Real.sin (Φ x / 2) ^ 2) := by
  rw [cotangentPhaseRHSReal_apply]
  have hdouble : Φ x = 2 * (Φ x / 2) := by ring
  have hcos2 : Real.cos (Φ x) = Real.cos (Φ x / 2) ^ 2 - Real.sin (Φ x / 2) ^ 2 := by
    conv_lhs => rw [hdouble]; exact Real.cos_two_mul' (Φ x / 2)
  have hpyth := Real.cos_sq_add_sin_sq (Φ x / 2)
  rw [hcos2]
  field_simp
  linear_combination -(p x * q x + 1) * hpyth

/-- Any Prüfer solution $(r, \theta)$ (`ODE.IsPruferSolOn p q r θ S`) yields a solution
$\Phi = 2\theta$ of Section 2, Eq. (5) with $F_1 = 0, F_2 = 1$ within $S$. -/
theorem hasDerivWithinAt_two_mul_phase_of_isPruferSolOn {p q r θ : ℝ → ℝ} {S : Set ℝ}
    (hpruf : ODE.IsPruferSolOn p q r θ S) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (fun y ↦ 2 * θ y)
      (cotangentPhaseRHSReal p q (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun y ↦ 2 * θ y) x) S x := by
  obtain ⟨hp_pos, _, hdθ, _⟩ := ODE.isPruferSolOn_iff.mp hpruf x hx
  rw [cotangentPhaseRHSReal_zero_one hp_pos.ne']
  have hhalf : (2 * θ x) / 2 = θ x := by ring
  rw [hhalf]
  exact hdθ.const_mul 2

end MinimalistSection2

/-! ### 3. Appendix A: Properties of the Schwarzian Derivative (Eqs. 32–39) -/

section AppendixASchwarzian

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- **Appendix A, Eq. (32)** (line 860): defining formula
$\{g, x\} = g'''(x)/g'(x) - \frac{3}{2}(g''(x)/g'(x))^2$ via `ODE.curveSchwarzian`. -/
theorem appendixA_schwarzian_formula (g : 𝕜 → A) (x : 𝕜) :
    ODE.curveSchwarzian g x =
      deriv (deriv (deriv g)) x / deriv g x -
        (3 / 2 : A) * (deriv (deriv g) x / deriv g x) ^ 2 :=
  ODE.curveSchwarzian_eq_deriv g x

/-- **Appendix A, Eqs. (33)–(34)** (lines 865–872): if $G_1, G_2$ solve $G'' + \kappa^2 G = 0$ near
$x$ with $G_2(x) \ne 0$ and nonvanishing Wronskian $G_1 G_2' - G_1' G_2$ at $x$, then $g = G_1/G_2$
has $g'(x) \ne 0$ and satisfies $\{g, x\} = 2 \kappa(x)^2$. -/
theorem appendixA_hill_quotient_schwarzian [CharZero A] {G₁ G₂ κ : 𝕜 → A} {x : 𝕜}
    (hG₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 G₁ y)
    (hG₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 G₂ y)
    (hdG₁ : ∀ᶠ y in 𝓝 x, HasDerivAt (deriv G₁) (-(κ y ^ 2) * G₁ y) y)
    (hdG₂ : ∀ᶠ y in 𝓝 x, HasDerivAt (deriv G₂) (-(κ y ^ 2) * G₂ y) y)
    (hG₂_ne : G₂ x ≠ 0)
    (hW_ne : TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂) x ≠ 0) :
    deriv (fun y ↦ G₁ y / G₂ y) x ≠ 0 ∧
      ODE.curveSchwarzian (fun y ↦ G₁ y / G₂ y) x = 2 * κ x ^ 2 :=
  ODE.curveSchwarzian_div_of_hill (K := fun y ↦ κ y ^ 2) hG₁ hG₂ hdG₁ hdG₂ hG₂_ne hW_ne

/-- **Appendix A, line 873 reciprocal-derivative basis solution $G_1 = 1 / \sqrt{(1/g)'}$**:
conversely, if $\{g, x\} = 2 \kappa(x)^2$, $g(x) \ne 0$, and $s_1 : \mathbb{K} \to A$ is a square
root of $(1/g)'$ near $x$ ($s_1(y)^2 = (1/g)'(y)$) with $s_1(x) \ne 0$, then $G_1(y) = s_1(y)^{-1}$
satisfies $G_1''(x) + \kappa(x)^2 G_1(x) = 0$. Over $\mathbb{C}$, $s_1 = i s / g$ (where
$s^2 = g'$) satisfies $s_1^2 = -g'/g^2 = (1/g)'$ and $1/s_1 = -i g / s \propto g / \sqrt{g'}$. -/
theorem appendixA_reciprocal_deriv_hill [CharZero A] {g s₁ κ : 𝕜 → A} {x : 𝕜}
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hdg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv g) y)
    (hddg : DifferentiableAt 𝕜 (deriv (deriv g)) x)
    (hg_ne : g x ≠ 0)
    (hs₁_sq : (fun y ↦ s₁ y ^ 2) =ᶠ[𝓝 x] deriv (fun z ↦ (g z)⁻¹))
    (hs₁_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s₁ y)
    (hds₁ : DifferentiableAt 𝕜 (deriv s₁) x)
    (hs₁_ne : s₁ x ≠ 0)
    (hsch : ODE.curveSchwarzian g x = 2 * κ x ^ 2) :
    deriv (deriv (fun y ↦ (s₁ y)⁻¹)) x + κ x ^ 2 * (s₁ x)⁻¹ = 0 := by
  have hinv_eq : (fun z : 𝕜 ↦ (g z)⁻¹) = fun z ↦ (0 * g z + 1) / (1 * g z + 0) := by
    ext z; simp
  have hdet : (0 : A) * 0 - 1 * 1 ≠ 0 := by norm_num
  have hden : (1 : A) * g x + 0 ≠ 0 := by simpa using hg_ne
  have hsch_inv : ODE.curveSchwarzian (fun z ↦ (g z)⁻¹) x = 2 * κ x ^ 2 := by
    rw [hinv_eq, ODE.curveSchwarzian_moebius_postcomp hdet hden hg_ev hdg_ev hddg, hsch]
  exact ODE.hill_inv_sqrt_of_curveSchwarzian (K := fun y ↦ κ y ^ 2)
    hs₁_sq hs₁_ev hds₁ hs₁_ne hsch_inv

/-- **Appendix A, Eq. (35) & line 880**: if $\{g, x\} = 2 \kappa(x)^2$ and $s^2 = g'$ near $x$ with
$s(x) \ne 0$, then for every $C_1, C_2 \in A$, $G = (C_1 g + C_2) / s$ solves
$G''(x) + \kappa(x)^2 G(x) = 0$, and the basis solutions $g/s$ and $s^{-1}$ have constant nonzero
Wronskian $-1$. -/
theorem appendixA_hill_general_solution_and_wronskian [CharZero A] (C₁ C₂ : A) {g s κ : 𝕜 → A}
    {x : 𝕜}
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hs_sq : (fun y ↦ s y ^ 2) =ᶠ[𝓝 x] deriv g)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0)
    (hsch : ODE.curveSchwarzian g x = 2 * κ x ^ 2) :
    deriv (deriv (fun y ↦ (C₁ * g y + C₂) / s y)) x + κ x ^ 2 * ((C₁ * g x + C₂) / s x) = 0 ∧
      TauCeti.scalarWronskian (fun y ↦ g y / s y) (deriv (fun y ↦ g y / s y))
        (fun y ↦ (s y)⁻¹) (deriv (fun y ↦ (s y)⁻¹)) x = -1 :=
  ⟨ODE.hill_linear_comb_of_curveSchwarzian (K := fun y ↦ κ y ^ 2)
      C₁ C₂ hg_ev hs_sq hs_ev hds hs_ne hsch,
    ODE.wronskian_hill_basis_of_curveSchwarzian hg_ev.self_of_nhds hs_ev.self_of_nhds
      hs_sq.eq_of_nhds hs_ne⟩

/-- **Appendix A, Eq. (36)** (line 890): $\{(a x + b)/(c x + d), x\} = 0$ for $c x + d \ne 0$. -/
theorem appendixA_schwarzian_moebius_id (a b c d : A) {x : 𝕜}
    (hden : c * algebraMap 𝕜 A x + d ≠ 0) :
    ODE.curveSchwarzian (fun y : 𝕜 ↦ (a * algebraMap 𝕜 A y + b) / (c * algebraMap 𝕜 A y + d)) x =
      0 :=
  ODE.curveSchwarzian_moebius_curve a b c d hden

/-- **Appendix A, Eq. (37)** (line 894): Möbius invariance $\{(a g + b)/(c g + d), x\} = \{g, x\}$
when $a d - b c \ne 0$ and $c g(x) + d \ne 0$. -/
theorem appendixA_schwarzian_moebius_invariance [CharZero A] {a b c d : A} {g : 𝕜 → A} {x : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hden : c * g x + d ≠ 0)
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hdg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv g) y)
    (hddg : DifferentiableAt 𝕜 (deriv (deriv g)) x) :
    ODE.curveSchwarzian (fun y ↦ (a * g y + b) / (c * g y + d)) x = ODE.curveSchwarzian g x :=
  ODE.curveSchwarzian_moebius_postcomp hdet hden hg_ev hdg_ev hddg

/-- **Appendix A, Eq. (38)** (`\label{eqchainrule}`, line 898): cocycle chain rule
$\{g \circ \Phi, x\} = \{g, \Phi(x)\} (\Phi'(x))^2 + \{\Phi, x\}$. -/
theorem appendixA_schwarzian_chain_rule [CompleteSpace A] [CharZero A]
    {g : A → A} {Φ : 𝕜 → A} {x : 𝕜}
    (hg : AnalyticAt A g (Φ x)) (hg' : deriv g (Φ x) ≠ 0)
    (hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 Φ y)
    (hdΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv Φ) y)
    (hddΦ : DifferentiableAt 𝕜 (deriv (deriv Φ)) x) :
    ODE.curveSchwarzian (g ∘ Φ) x =
      Dynamics.schwarzian g (Φ x) * deriv Φ x ^ 2 + ODE.curveSchwarzian Φ x :=
  ODE.curveSchwarzian_comp_analytic hg hg' hΦ_ev hdΦ_ev hddΦ

/-- **Appendix A, Eq. (39)** (line 903): Möbius pre-composition rule
$\{g \circ \frac{a x + b}{c x + d}, x\} = \{g, \frac{a x + b}{c x + d}\}
\frac{(a d - b c)^2}{(c x + d)^4}$. -/
theorem appendixA_schwarzian_moebius_chain_rule (a b c d : ℂ) {x : ℂ} {g : ℂ → ℂ}
    (hden : c * x + d ≠ 0)
    (hg : AnalyticAt ℂ g ((a * x + b) / (c * x + d)))
    (hg' : deriv g ((a * x + b) / (c * x + d)) ≠ 0) :
    TauCeti.schwarzian (fun w ↦ g ((a * w + b) / (c * w + d))) x =
      TauCeti.schwarzian g ((a * x + b) / (c * x + d)) *
        (a * d - b * c) ^ 2 / (c * x + d) ^ 4 :=
  ODE.curveSchwarzian_comp_moebius_complex a b c d hden hg hg'

/-- Non-vacuity witness for Section 2: $f(x) = \sin x$ on $(0, \pi)$ solves $(p f')' + q f = 0$
with $p = 1, q = 1$, its minimalist ratio $F(x) = \cot x = \cot((2x)/2)$ satisfies
$F' = -F^2 - 1$, and $\Phi(x) = 2 x$ satisfies Section 2, Eq. (5) with $F_1 = 0, F_2 = 1$. -/
theorem minimalist_sin_witness_on_Ioo :
    IsGenSturmLiouvilleOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1) Real.sin (Ioo 0 Real.pi) ∧
      IsMinimalistRiccatiOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1)
        (minimalistRatio (fun _ ↦ 1) Real.sin) (Ioo 0 Real.pi) ∧
      ∀ x ∈ Ioo (0 : ℝ) Real.pi,
        HasDerivAt (fun y : ℝ ↦ 2 * y)
          (cotangentPhaseRHSReal (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
            (fun _ ↦ 0) (fun _ ↦ 0) (fun y ↦ 2 * y) x) x := by
  have hsl : IsGenSturmLiouvilleOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1) Real.sin (Ioo 0 Real.pi) := by
    intro x _
    refine ⟨one_ne_zero, Real.differentiableAt_sin, ?_⟩
    have hfun : (fun y : ℝ ↦ (1 : ℝ) * deriv Real.sin y) = Real.cos := by
      ext y; simp [Real.deriv_sin]
    rw [hfun, one_mul]
    exact Real.hasDerivAt_cos x
  have hsin_ne : ∀ x ∈ Ioo (0 : ℝ) Real.pi, Real.sin x ≠ 0 :=
    fun x hx ↦ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  refine ⟨hsl, isMinimalistRiccatiOn_minimalistRatio hsl hsin_ne, fun x _ ↦ ?_⟩
  rw [cotangentPhaseRHSReal_zero_one one_ne_zero]
  have hhalf : (2 * x) / 2 = x := by ring
  rw [hhalf]
  have hrhs : 2 * (Real.cos x ^ 2 / 1 + 1 * Real.sin x ^ 2) = 2 := by
    linear_combination 2 * Real.cos_sq_add_sin_sq x
  rw [hrhs]
  simpa using (hasDerivAt_id x).const_mul (2 : ℝ)

end AppendixASchwarzian

end Papers.arxiv_2405_12549
