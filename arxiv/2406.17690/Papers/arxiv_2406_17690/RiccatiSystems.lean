module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Escorcia, Erwin Suazo, "On Explicit
   Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable
   Coefficients Through a Riccati System", arXiv:2406.17690 (v1),
   https://arxiv.org/abs/2406.17690v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati Systems, Characteristic Equations, and Explicit Integration Formulas

This module formalizes under standard Lean axioms the six-equation Riccati system, its
second-order linear characteristic equation under the logarithmic-derivative substitution, the
seven-equation modified Riccati system, the three-equation reduced Riccati system for coupled
Burgers equations, and the explicit integral-Wronskian solution formulas and initial-value limits
from the appendix of Escorcia and Suazo (`arXiv:2406.17690v1`).

## Main declarations

* `Papers.arxiv_2406_17690.IsRiccatiSystemOn`, `isRiccatiSystemOn_def`,
  `isRiccatiSystemOn_iff`, `IsRiccatiSystemOn.mono`, `IsRiccatiSystemOn.isRiccatiSolOn_alpha`.
* `Papers.arxiv_2406_17690.charEta`, `charSigma`, `IsCharEqSolOn`, `riccatiAlphaOfMu`,
  `isRiccatiSolOn_alpha_iff_isCharEqSolOn`.
* `Papers.arxiv_2406_17690.IsModifiedRiccatiSystemOn`,
  `isModifiedRiccatiSystemOn_iff_isRiccatiSystemOn`, `IsReducedRiccatiSystemOn`,
  `isReducedRiccatiSystemOn_iff_isRiccatiSystemOn`.
* `Papers.arxiv_2406_17690.riccatiW`, `riccatiAlpha0`--`riccatiKappa0`,
  `riccatiMu`--`riccatiKappa`, `wronskian_charEq_eq`, `hasDerivWithinAt_riccatiMu`,
  `riccatiAlpha_eq_riccatiAlphaOfMu_riccatiMu`, `riccatiAlpha_eq_of_wronskian`,
  `mul_riccatiDelta0_eq`, `isRiccatiSystemOn_appendix`, `tendsto_riccatiDelta0_nhdsWithin_zero`,
  `tendsto_riccatiAppendix_nhdsWithin_zero`, `isRiccatiSystemOn_appendix_Ioi`.
* `Papers.arxiv_2406_17690.modifiedRiccatiKappa2`, `modifiedRiccatiKappa1`,
  `modifiedRiccatiKappa2_zero`, `modifiedRiccatiKappa1_zero`,
  `isModifiedRiccatiSystemOn_appendix`, `not_hasDerivAt_modifiedRiccatiKappa2_abs_neg`.

## Source correspondence

- -- / --: `IsRiccatiSystemOn`,
  `IsRiccatiSystemOn.isRiccatiSolOn_alpha`.
- , , : `charEta`, `charSigma`,
  `IsCharEqSolOn`, `riccatiAlphaOfMu`, `isRiccatiSolOn_alpha_iff_isCharEqSolOn`.
- --: `IsModifiedRiccatiSystemOn`,
  `isModifiedRiccatiSystemOn_iff_isRiccatiSystemOn`.
- : `IsReducedRiccatiSystemOn`,
  `isReducedRiccatiSystemOn_iff_isRiccatiSystemOn`.
- -- (Section 5.1): `riccatiW`, `riccatiAlpha0`--`riccatiKappa0`,
  `riccatiMu`--`riccatiKappa`, `wronskian_charEq_eq`, `isRiccatiSystemOn_appendix`,
  `tendsto_riccatiDelta0_nhdsWithin_zero`, `tendsto_riccatiAppendix_nhdsWithin_zero`.
- Section 5.2 (`\kappa_1`, `\kappa_2`): `modifiedRiccatiKappa2`, `modifiedRiccatiKappa1`,
  `isModifiedRiccatiSystemOn_appendix`, `not_hasDerivAt_modifiedRiccatiKappa2_abs_neg`.

## Formalization Notes

- Section 5.2 (`Manuscript.tex`, lines 1025 and 1029): `\kappa_2(t)` is written with an absolute
  value `-\ln \lvert \int_0^t h(s)\,ds + e^{-\kappa_2(0)} \rvert`; this solves
  `d\kappa_2/dt = -h(t)e^{\kappa_2(t)}` on `\int_0^t h(s)\,ds + e^{-\kappa_2(0)} > 0`
  (`isModifiedRiccatiSystemOn_appendix`), whereas on `\int_0^t h(s)\,ds + e^{-\kappa_2(0)} < 0`
  its derivative has the opposite sign (`not_hasDerivAt_modifiedRiccatiKappa2_abs_neg`).
  (Note also the minor typographic subscript `g_0(0)` for `g(0)` in `\delta_0(0) = g(0)/(2a(0))`
  on line 1012; see `tendsto_riccatiDelta0_nhdsWithin_zero`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17690

/-! ### 1. The six-equation Riccati system -/

/-- Six-equation Riccati system satisfied by `(α, β, γ, δ, ε, κ)` on `S ⊆ ℝ` for variable PDE
coefficients `(a, b, c, f, g)`. -/
def IsRiccatiSystemOn (a b c f g α β γ δ ε κ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt α (2 * c t * α t + 4 * a t * α t ^ 2 - b t) S t ∧
    HasDerivWithinAt β ((c t + 4 * a t * α t) * β t) S t ∧
    HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
    HasDerivWithinAt δ ((c t + 4 * a t * α t) * δ t + f t - 2 * α t * g t) S t ∧
    HasDerivWithinAt ε ((2 * a t * δ t - g t) * β t) S t ∧
    HasDerivWithinAt κ (a t * δ t ^ 2 - g t * δ t) S t

/-- Explicit defining formula for `IsRiccatiSystemOn`. -/
theorem isRiccatiSystemOn_def (a b c f g α β γ δ ε κ : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiSystemOn a b c f g α β γ δ ε κ S =
      (∀ t ∈ S,
        HasDerivWithinAt α (2 * c t * α t + 4 * a t * α t ^ 2 - b t) S t ∧
        HasDerivWithinAt β ((c t + 4 * a t * α t) * β t) S t ∧
        HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
        HasDerivWithinAt δ ((c t + 4 * a t * α t) * δ t + f t - 2 * α t * g t) S t ∧
        HasDerivWithinAt ε ((2 * a t * δ t - g t) * β t) S t ∧
        HasDerivWithinAt κ (a t * δ t ^ 2 - g t * δ t) S t) := by rfl

/-- Pointwise differential characterization of `IsRiccatiSystemOn`. -/
@[simp, grind =] theorem isRiccatiSystemOn_iff {a b c f g α β γ δ ε κ : ℝ → ℝ} {S : Set ℝ} :
    IsRiccatiSystemOn a b c f g α β γ δ ε κ S ↔
      ∀ t ∈ S,
        HasDerivWithinAt α (2 * c t * α t + 4 * a t * α t ^ 2 - b t) S t ∧
        HasDerivWithinAt β ((c t + 4 * a t * α t) * β t) S t ∧
        HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
        HasDerivWithinAt δ ((c t + 4 * a t * α t) * δ t + f t - 2 * α t * g t) S t ∧
        HasDerivWithinAt ε ((2 * a t * δ t - g t) * β t) S t ∧
        HasDerivWithinAt κ (a t * δ t ^ 2 - g t * δ t) S t := by rfl

/-- Subset monotonicity for `IsRiccatiSystemOn`. -/
theorem IsRiccatiSystemOn.mono {a b c f g α β γ δ ε κ : ℝ → ℝ} {S T : Set ℝ}
    (h : IsRiccatiSystemOn a b c f g α β γ δ ε κ T) (hST : S ⊆ T) :
    IsRiccatiSystemOn a b c f g α β γ δ ε κ S := fun t ht ↦ by
  obtain ⟨hα, hβ, hγ, hδ, hε, hκ⟩ := h t (hST ht)
  exact ⟨hα.mono hST, hβ.mono hST, hγ.mono hST, hδ.mono hST, hε.mono hST, hκ.mono hST⟩

/-- The first component `α` of `IsRiccatiSystemOn` solves `α' = -b + 2cα + 4aα^2` in the sense of
`ODE.IsRiccatiSolOn`. -/
theorem IsRiccatiSystemOn.isRiccatiSolOn_alpha {a b c f g α β γ δ ε κ : ℝ → ℝ} {S : Set ℝ}
    (h : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) :
    ODE.IsRiccatiSolOn (fun t ↦ -b t) (fun t ↦ 2 * c t) (fun t ↦ 4 * a t) α S := by
  rw [ODE.isRiccatiSolOn_iff]
  exact fun t ht ↦ (h t ht).1.congr_deriv (by ring)

/-! ### 2. Characteristic equation and Cole--Hopf substitution -/

/-- Damping coefficient `η(t) = a'(t)/a(t) + 2c(t) - 4d(t)` of the characteristic ODE. -/
def charEta (a a' c d : ℝ → ℝ) (t : ℝ) : ℝ := a' t / a t + 2 * c t - 4 * d t

/-- Pointwise evaluation of `charEta`. -/
@[simp] theorem charEta_apply (a a' c d : ℝ → ℝ) (t : ℝ) :
    charEta a a' c d t = a' t / a t + 2 * c t - 4 * d t := by rfl

/-- Potential coefficient `σ(t) = a(t)b(t) + c(t)d(t) - d(t)^2 + (d(t)a'(t)/a(t) - d'(t))/2` of
the second-order characteristic ODE. -/
def charSigma (a a' b c d d' : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t * b t + c t * d t - d t ^ 2 + (d t * a' t / a t - d' t) / 2

/-- Pointwise evaluation of `charSigma`. -/
@[simp] theorem charSigma_apply (a a' b c d d' : ℝ → ℝ) (t : ℝ) :
    charSigma a a' b c d d' t =
      a t * b t + c t * d t - d t ^ 2 + (d t * a' t / a t - d' t) / 2 := by rfl

/-- When `d t ≠ 0`, `charSigma` agrees with `a b + c d - d^2 + (d / 2) * (a' / a - d' / d)`. -/
theorem charSigma_eq_div (a a' b c d d' : ℝ → ℝ) {t : ℝ} (hd : d t ≠ 0) :
    charSigma a a' b c d d' t =
      a t * b t + c t * d t - d t ^ 2 + (d t / 2) * (a' t / a t - d' t / d t) := by
  unfold charSigma; field_simp [hd]

/-- Second-order linear characteristic ODE `μ'' - η(t) μ' - 4 σ(t) μ = 0` on `S`, expressed as a
first-order system for `(μ, μ')`. -/
def IsCharEqSolOn (a a' b c d d' μ μ' : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt μ (μ' t) S t ∧
    HasDerivWithinAt μ' (charEta a a' c d t * μ' t + 4 * charSigma a a' b c d d' t * μ t) S t

/-- Pointwise differential characterization of `IsCharEqSolOn`. -/
@[simp, grind =] theorem isCharEqSolOn_iff {a a' b c d d' μ μ' : ℝ → ℝ} {S : Set ℝ} :
    IsCharEqSolOn a a' b c d d' μ μ' S ↔
      ∀ t ∈ S,
        HasDerivWithinAt μ (μ' t) S t ∧
        HasDerivWithinAt μ'
          (charEta a a' c d t * μ' t + 4 * charSigma a a' b c d d' t * μ t) S t := by rfl

/-- Cole--Hopf logarithmic-derivative substitution
`α(t) = -μ'(t)/(4 a(t) μ(t)) - d(t)/(2 a(t))`. -/
def riccatiAlphaOfMu (a d μ μ' : ℝ → ℝ) (t : ℝ) : ℝ := -μ' t / (4 * a t * μ t) - d t / (2 * a t)

/-- Pointwise evaluation of `riccatiAlphaOfMu`. -/
@[simp] theorem riccatiAlphaOfMu_apply (a d μ μ' : ℝ → ℝ) (t : ℝ) :
    riccatiAlphaOfMu a d μ μ' t = -μ' t / (4 * a t * μ t) - d t / (2 * a t) := by rfl

private theorem hasDerivWithinAt_riccatiAlphaOfMu {a a' d d' μ μ' : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (ha : HasDerivWithinAt a (a' t) S t) (ha0 : a t ≠ 0) (hd : HasDerivWithinAt d (d' t) S t)
    (hμ : HasDerivWithinAt μ (μ' t) S t) (hμ0 : μ t ≠ 0) {μ'' : ℝ}
    (hμ' : HasDerivWithinAt μ' μ'' S t) :
    HasDerivWithinAt (riccatiAlphaOfMu a d μ μ')
      ((-μ'' * (4 * a t * μ t) - (-μ' t) * (4 * a' t * μ t + 4 * a t * μ' t)) /
          (4 * a t * μ t) ^ 2 -
        (d' t * (2 * a t) - d t * (2 * a' t)) / (2 * a t) ^ 2) S t := by
  have h1 : HasDerivWithinAt (fun s ↦ 4 * a s * μ s) (4 * a' t * μ t + 4 * a t * μ' t) S t :=
    ((ha.const_mul 4).mul hμ).congr_deriv (by ring)
  have hden1 : 4 * a t * μ t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha0) hμ0
  exact (hμ'.neg.div h1 hden1).sub (hd.div (ha.const_mul 2) (mul_ne_zero (by norm_num) ha0))

/-- Equivalence between the scalar Riccati equation for `α = -μ'/(4aμ) - d/(2a)` and the
second-order characteristic equation `μ'' - η μ' - 4 σ μ = 0` on any subset `S` of unique
differentiability where `a` and `μ` are nonvanishing. -/
theorem isRiccatiSolOn_alpha_iff_isCharEqSolOn {a a' b c d d' μ μ' : ℝ → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S)
    (ha : ∀ t ∈ S, HasDerivWithinAt a (a' t) S t) (ha0 : ∀ t ∈ S, a t ≠ 0)
    (hd : ∀ t ∈ S, HasDerivWithinAt d (d' t) S t)
    (hμ : ∀ t ∈ S, HasDerivWithinAt μ (μ' t) S t) (hμ0 : ∀ t ∈ S, μ t ≠ 0)
    (hμ' : DifferentiableOn ℝ μ' S) :
    ODE.IsRiccatiSolOn (fun t ↦ -b t) (fun t ↦ 2 * c t) (fun t ↦ 4 * a t)
        (riccatiAlphaOfMu a d μ μ') S ↔
      IsCharEqSolOn a a' b c d d' μ μ' S := by
  rw [ODE.isRiccatiSolOn_iff, isCharEqSolOn_iff]
  constructor
  · intro hric t ht
    refine ⟨hμ t ht, ?_⟩
    set μ'' := derivWithin μ' S t
    have hμ'' : HasDerivWithinAt μ' μ'' S t := (hμ' t ht).hasDerivWithinAt
    have hat := ha0 t ht
    have hμt := hμ0 t ht
    have hα := hasDerivWithinAt_riccatiAlphaOfMu (ha t ht) hat (hd t ht) (hμ t ht) hμt hμ''
    have hval := (hα.derivWithin (hS t ht)).symm.trans ((hric t ht).derivWithin (hS t ht))
    have hμ''_eq : μ'' = charEta a a' c d t * μ' t + 4 * charSigma a a' b c d d' t * μ t := by
      unfold riccatiAlphaOfMu at hval
      unfold charEta charSigma
      field_simp [hat, hμt] at hval ⊢
      apply mul_right_cancel₀ hμt
      ring_nf at hval ⊢
      linarith
    rwa [← hμ''_eq]
  · intro hchar t ht
    have hat := ha0 t ht
    have hμt := hμ0 t ht
    refine (hasDerivWithinAt_riccatiAlphaOfMu (ha t ht) hat (hd t ht) (hμ t ht) hμt
      (hchar t ht).2).congr_deriv ?_
    unfold riccatiAlphaOfMu charEta charSigma; field_simp [hat, hμt]; ring

/-! ### 3. Modified and reduced Riccati systems -/

/-- Seven-equation modified Riccati system used to construct exponential-type solutions for the
generalized linear reaction-diffusion system. -/
def IsModifiedRiccatiSystemOn (a b c f g h α β γ δ ε κ₁ κ₂ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt α (2 * c t * α t + 4 * a t * α t ^ 2 - b t) S t ∧
    HasDerivWithinAt β ((c t + 4 * a t * α t) * β t) S t ∧
    HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
    HasDerivWithinAt δ ((c t + 4 * a t * α t) * δ t + f t - 2 * α t * g t) S t ∧
    HasDerivWithinAt ε ((2 * a t * δ t - g t) * β t) S t ∧
    HasDerivWithinAt κ₁ (a t * δ t ^ 2 - g t * δ t + h t * Real.exp (κ₂ t)) S t ∧
    HasDerivWithinAt κ₂ (-h t * Real.exp (κ₂ t)) S t

/-- Pointwise differential characterization of `IsModifiedRiccatiSystemOn`. -/
@[simp, grind =]
theorem isModifiedRiccatiSystemOn_iff {a b c f g h α β γ δ ε κ₁ κ₂ : ℝ → ℝ} {S : Set ℝ} :
    IsModifiedRiccatiSystemOn a b c f g h α β γ δ ε κ₁ κ₂ S ↔
      ∀ t ∈ S,
        HasDerivWithinAt α (2 * c t * α t + 4 * a t * α t ^ 2 - b t) S t ∧
        HasDerivWithinAt β ((c t + 4 * a t * α t) * β t) S t ∧
        HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
        HasDerivWithinAt δ ((c t + 4 * a t * α t) * δ t + f t - 2 * α t * g t) S t ∧
        HasDerivWithinAt ε ((2 * a t * δ t - g t) * β t) S t ∧
        HasDerivWithinAt κ₁ (a t * δ t ^ 2 - g t * δ t + h t * Real.exp (κ₂ t)) S t ∧
        HasDerivWithinAt κ₂ (-h t * Real.exp (κ₂ t)) S t := by rfl

/-- `(α, β, γ, δ, ε, κ₁, κ₂)` solves `IsModifiedRiccatiSystemOn` on `S` iff
`(α, β, γ, δ, ε, κ₁ + κ₂)` solves `IsRiccatiSystemOn` on `S` and `κ₂' = -h(t) exp(κ₂(t))` on `S`. -/
theorem isModifiedRiccatiSystemOn_iff_isRiccatiSystemOn
    {a b c f g h α β γ δ ε κ₁ κ₂ : ℝ → ℝ} {S : Set ℝ} :
    IsModifiedRiccatiSystemOn a b c f g h α β γ δ ε κ₁ κ₂ S ↔
      IsRiccatiSystemOn a b c f g α β γ δ ε (fun t ↦ κ₁ t + κ₂ t) S ∧
        ∀ t ∈ S, HasDerivWithinAt κ₂ (-h t * Real.exp (κ₂ t)) S t := by
  constructor
  · intro hm
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ (hm t ht).2.2.2.2.2.2⟩
    obtain ⟨hα, hβ, hγ, hδ, hε, hκ₁, hκ₂⟩ := hm t ht
    exact ⟨hα, hβ, hγ, hδ, hε, (hκ₁.add hκ₂).congr_deriv (by ring)⟩
  · rintro ⟨hr, hκ₂⟩ t ht
    obtain ⟨hα, hβ, hγ, hδ, hε, hκ⟩ := hr t ht
    have hsub := hκ.sub (hκ₂ t ht)
    rw [show ((fun t ↦ κ₁ t + κ₂ t) - κ₂) = κ₁ from funext fun _ ↦ add_sub_cancel_right _ _]
      at hsub
    exact ⟨hα, hβ, hγ, hδ, hε, hsub.congr_deriv (by ring), hκ₂ t ht⟩

/-- Collapsed three-equation Riccati system governing the generalized coupled Burgers system. -/
def IsReducedRiccatiSystemOn (a c g β γ ε : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt β (c t * β t) S t ∧
    HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
    HasDerivWithinAt ε (-g t * β t) S t

/-- Pointwise differential characterization of `IsReducedRiccatiSystemOn`. -/
@[simp, grind =] theorem isReducedRiccatiSystemOn_iff {a c g β γ ε : ℝ → ℝ} {S : Set ℝ} :
    IsReducedRiccatiSystemOn a c g β γ ε S ↔
      ∀ t ∈ S,
        HasDerivWithinAt β (c t * β t) S t ∧
        HasDerivWithinAt γ (a t * β t ^ 2) S t ∧
        HasDerivWithinAt ε (-g t * β t) S t := by rfl

/-- `IsReducedRiccatiSystemOn` is the specialization `α = δ = κ = b = f = 0` of
`IsRiccatiSystemOn`. -/
theorem isReducedRiccatiSystemOn_iff_isRiccatiSystemOn {a c g β γ ε : ℝ → ℝ} {S : Set ℝ} :
    IsReducedRiccatiSystemOn a c g β γ ε S ↔
      IsRiccatiSystemOn a (fun _ ↦ 0) c (fun _ ↦ 0) g
        (fun _ ↦ 0) β γ (fun _ ↦ 0) ε (fun _ ↦ 0) S := by
  constructor
  · intro hr t ht
    obtain ⟨hβ, hγ, hε⟩ := hr t ht
    exact ⟨(hasDerivWithinAt_const t S (0 : ℝ)).congr_deriv (by ring),
      hβ.congr_deriv (by ring), hγ,
      (hasDerivWithinAt_const t S (0 : ℝ)).congr_deriv (by ring),
      hε.congr_deriv (by ring),
      (hasDerivWithinAt_const t S (0 : ℝ)).congr_deriv (by ring)⟩
  · intro hr t ht
    obtain ⟨_, hβ, hγ, _, hε, _⟩ := hr t ht
    exact ⟨hβ.congr_deriv (by ring), hγ, hε.congr_deriv (by ring)⟩

/-! ### 4. Appendix 5.1: Explicit solution via fundamental solutions -/

/-- Integrating factor `W(t) = exp(∫_0^t (c(s) - 2 d(s)) ds)`. -/
def riccatiW (c d : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..t, (c s - 2 * d s))

/-- Pointwise evaluation of `riccatiW`. -/
@[simp] theorem riccatiW_apply (c d : ℝ → ℝ) (t : ℝ) :
    riccatiW c d t = Real.exp (∫ s in (0 : ℝ)..t, (c s - 2 * d s)) := by rfl

/-- Particular solution component `α₀(t) = -μ₀'(t)/(4 a(t) μ₀(t)) - d(t)/(2 a(t))`. -/
def riccatiAlpha0 (a d μ₀ μ₀' : ℝ → ℝ) (t : ℝ) : ℝ := -μ₀' t / (4 * a t * μ₀ t) - d t / (2 * a t)

/-- Pointwise evaluation of `riccatiAlpha0`. -/
@[simp] theorem riccatiAlpha0_apply (a d μ₀ μ₀' : ℝ → ℝ) (t : ℝ) :
    riccatiAlpha0 a d μ₀ μ₀' t = -μ₀' t / (4 * a t * μ₀ t) - d t / (2 * a t) := by rfl

/-- Particular solution component `β₀(t) = W(t) / μ₀(t)`. -/
def riccatiBeta0 (c d μ₀ : ℝ → ℝ) (t : ℝ) : ℝ := riccatiW c d t / μ₀ t

/-- Pointwise evaluation of `riccatiBeta0`. -/
@[simp] theorem riccatiBeta0_apply (c d μ₀ : ℝ → ℝ) (t : ℝ) :
    riccatiBeta0 c d μ₀ t = riccatiW c d t / μ₀ t := by rfl

/-- Particular solution component `γ₀(t) = -μ₁(t)/(2 μ₁(0) μ₀(t)) + d(0)/(2 a(0))`. -/
def riccatiGamma0 (a d μ₀ μ₁ : ℝ → ℝ) (t : ℝ) : ℝ := -μ₁ t / (2 * μ₁ 0 * μ₀ t) + d 0 / (2 * a 0)

/-- Pointwise evaluation of `riccatiGamma0`. -/
@[simp] theorem riccatiGamma0_apply (a d μ₀ μ₁ : ℝ → ℝ) (t : ℝ) :
    riccatiGamma0 a d μ₀ μ₁ t = -μ₁ t / (2 * μ₁ 0 * μ₀ t) + d 0 / (2 * a 0) := by rfl

/-- Particular solution component `δ₀(t)`. -/
def riccatiDelta0 (a c d f g μ₀ μ₀' : ℝ → ℝ) (t : ℝ) : ℝ :=
  riccatiBeta0 c d μ₀ t * (∫ s in (0 : ℝ)..t,
    ((f s + d s / a s * g s) * μ₀ s + g s / (2 * a s) * μ₀' s) / riccatiW c d s)

/-- Particular solution component `ε₀(t)`. -/
def riccatiEpsilon0 (a a' b c d d' f g μ₀ μ₀' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(2 * a t * riccatiW c d t / μ₀' t) * riccatiDelta0 a c d f g μ₀ μ₀' t -
    8 * (∫ s in (0 : ℝ)..t, a s * charSigma a a' b c d d' s * riccatiW c d s / (μ₀' s) ^ 2 *
      (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s)) +
    2 * (∫ s in (0 : ℝ)..t, a s * riccatiW c d s / μ₀' s * (f s + d s / a s * g s))

/-- Particular solution component `κ₀(t)`. -/
def riccatiKappa0 (a a' b c d d' f g μ₀ μ₀' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(a t * μ₀ t / μ₀' t) * riccatiDelta0 a c d f g μ₀ μ₀' t ^ 2 -
    4 * (∫ s in (0 : ℝ)..t, a s * charSigma a a' b c d d' s / (μ₀' s) ^ 2 *
      (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) ^ 2) +
    2 * (∫ s in (0 : ℝ)..t,
      a s / μ₀' s * (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) * (f s + d s / a s * g s))

/-- General solution function `μ(t) = -2 μ(0) μ₀(t) (α(0) + γ₀(t))`. -/
def riccatiMu (a d μ₀ μ₁ : ℝ → ℝ) (μinit αinit t : ℝ) : ℝ :=
  -2 * μinit * μ₀ t * (αinit + riccatiGamma0 a d μ₀ μ₁ t)

/-- Pointwise evaluation of `riccatiMu`. -/
@[simp] theorem riccatiMu_apply (a d μ₀ μ₁ : ℝ → ℝ) (μinit αinit t : ℝ) :
    riccatiMu a d μ₀ μ₁ μinit αinit t =
      -2 * μinit * μ₀ t * (αinit + riccatiGamma0 a d μ₀ μ₁ t) := by rfl

/-- General Riccati solution `α(t)`. -/
def riccatiAlpha (a c d μ₀ μ₀' μ₁ : ℝ → ℝ) (αinit t : ℝ) : ℝ :=
  riccatiAlpha0 a d μ₀ μ₀' t - riccatiBeta0 c d μ₀ t ^ 2 / (4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

/-- Pointwise evaluation of `riccatiAlpha`. -/
@[simp] theorem riccatiAlpha_apply (a c d μ₀ μ₀' μ₁ : ℝ → ℝ) (αinit t : ℝ) :
    riccatiAlpha a c d μ₀ μ₀' μ₁ αinit t = riccatiAlpha0 a d μ₀ μ₀' t -
      riccatiBeta0 c d μ₀ t ^ 2 / (4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t)) := by rfl

/-- General Riccati solution `β(t)`. -/
def riccatiBeta (a c d μ₀ μ₁ : ℝ → ℝ) (αinit βinit t : ℝ) : ℝ :=
  -(βinit * riccatiBeta0 c d μ₀ t) / (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

/-- Pointwise evaluation of `riccatiBeta`. -/
@[simp] theorem riccatiBeta_apply (a c d μ₀ μ₁ : ℝ → ℝ) (αinit βinit t : ℝ) :
    riccatiBeta a c d μ₀ μ₁ αinit βinit t =
      -(βinit * riccatiBeta0 c d μ₀ t) / (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t)) := by rfl

/-- General Riccati solution `γ(t)`. -/
def riccatiGamma (a d μ₀ μ₁ : ℝ → ℝ) (αinit βinit γinit t : ℝ) : ℝ :=
  γinit - βinit ^ 2 / (4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

/-- Pointwise evaluation of `riccatiGamma`. -/
@[simp] theorem riccatiGamma_apply (a d μ₀ μ₁ : ℝ → ℝ) (αinit βinit γinit t : ℝ) :
    riccatiGamma a d μ₀ μ₁ αinit βinit γinit t =
      γinit - βinit ^ 2 / (4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t)) := by rfl

/-- General Riccati solution `δ(t)`. -/
def riccatiDelta (a a' b c d d' f g μ₀ μ₀' μ₁ : ℝ → ℝ) (αinit δinit t : ℝ) : ℝ :=
  riccatiDelta0 a c d f g μ₀ μ₀' t - riccatiBeta0 c d μ₀ t *
    (δinit + riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀' t) / (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

/-- General Riccati solution `ε(t)`. -/
def riccatiEpsilon (a a' b c d d' f g μ₀ μ₀' μ₁ : ℝ → ℝ) (αinit βinit δinit εinit t : ℝ) : ℝ :=
  εinit - βinit * (δinit + riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀' t) /
    (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

/-- General Riccati solution `κ(t)`. -/
def riccatiKappa (a a' b c d d' f g μ₀ μ₀' μ₁ : ℝ → ℝ) (αinit δinit κinit t : ℝ) : ℝ :=
  κinit + riccatiKappa0 a a' b c d d' f g μ₀ μ₀' t -
    (δinit + riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀' t) ^ 2 /
      (4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))

private theorem hasDerivAt_integral_of_continuousOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hφ : ContinuousOn φ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hφ.mono (hI.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
    (hφ.stronglyMeasurableAtFilter hI_open t ht)
    (hφ.continuousAt (hI_open.mem_nhds ht))

private theorem hasDerivAt_riccatiW {c d : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (riccatiW c d) ((c t - 2 * d t) * riccatiW c d t) t := by
  have hc2d : ContinuousOn (fun s ↦ c s - 2 * d s) I := hc.sub (continuousOn_const.mul hd)
  have hint := hasDerivAt_integral_of_continuousOn hI hI_open h0 hc2d ht
  exact ((Real.hasDerivAt_exp _).comp t hint).congr_deriv (by unfold riccatiW; ring)

private theorem riccatiW_pos (c d : ℝ → ℝ) (t : ℝ) : 0 < riccatiW c d t := by
  unfold riccatiW; exact Real.exp_pos _

private theorem continuousOn_riccatiW {c d : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I) :
    ContinuousOn (riccatiW c d) I :=
  fun _ ht ↦ (hasDerivAt_riccatiW hI hI_open h0 hc hd ht).continuousAt.continuousWithinAt

/-- **Abel--Liouville Wronskian identity for the characteristic equation**: if `(μ₀, μ₀')` and
`(μ₁, μ₁')` solve the characteristic ODE on an open convex interval `I` containing `0` with
`μ₀(0) = 0`, `μ₀'(0) = 2 a(0)`, and `μ₁'(0) = 0`, then
`Wronskian(μ₁, μ₀)(t) = 2 μ₁(0) a(t) W(t)^2` for every `t ∈ I`. -/
theorem wronskian_charEq_eq {a a' b c d d' μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁'0 : μ₁' 0 = 0) :
    ∀ t ∈ I,
      TauCeti.scalarWronskian μ₁ μ₁' μ₀ μ₀' t = 2 * μ₁ 0 * a t * riccatiW c d t ^ 2 := by
  let Φ : ℝ → ℝ := fun t ↦ TauCeti.scalarWronskian μ₁ μ₁' μ₀ μ₀' t / (a t * riccatiW c d t ^ 2)
  have hΦ_deriv : ∀ t ∈ I, HasDerivWithinAt Φ 0 I t := by
    intro t ht
    obtain ⟨hd₁, hd₁'⟩ := hμ₁ t ht
    obtain ⟨hd₀, hd₀'⟩ := hμ₀ t ht
    have hnum : HasDerivWithinAt (TauCeti.scalarWronskian μ₁ μ₁' μ₀ μ₀')
        (charEta a a' c d t * TauCeti.scalarWronskian μ₁ μ₁' μ₀ μ₀' t) I t := by
      rw [TauCeti.scalarWronskian_def]
      exact ((hd₁.mul hd₀').sub (hd₁'.mul hd₀)).congr_deriv (by dsimp only; ring)
    have hW := (hasDerivAt_riccatiW hI hI_open h0 hc hd ht).hasDerivWithinAt (s := I)
    have hden_deriv : HasDerivWithinAt (fun s ↦ a s * riccatiW c d s ^ 2)
        (charEta a a' c d t * (a t * riccatiW c d t ^ 2)) I t := by
      refine ((ha t ht).mul (hW.pow 2)).congr_deriv ?_
      unfold charEta
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [ha0 t ht]; ring
    have hden0 := mul_ne_zero (ha0 t ht) (pow_ne_zero 2 (riccatiW_pos c d t).ne')
    exact (hnum.div hden_deriv hden0).congr_deriv (by ring)
  have hΦ_diff : DifferentiableOn ℝ Φ I := fun t ht ↦ (hΦ_deriv t ht).differentiableWithinAt
  have hΦ_zero : I.EqOn (deriv Φ) 0 :=
    fun t ht ↦ ((hΦ_deriv t ht).hasDerivAt (hI_open.mem_nhds ht)).deriv
  intro t ht
  have heq := hI_open.is_const_of_deriv_eq_zero hI.isPreconnected hΦ_diff hΦ_zero h0 ht
  have hW0 : riccatiW c d 0 = 1 := by simp [riccatiW]
  have hdent := mul_ne_zero (ha0 t ht) (pow_ne_zero 2 (riccatiW_pos c d t).ne')
  have hΦ0 : Φ 0 = 2 * μ₁ 0 := by
    simp only [Φ, TauCeti.scalarWronskian_apply, hμ₀0, hμ₀'0, hμ₁'0, hW0]
    field_simp [ha0 0 h0]; ring
  have hΦt : Φ t = 2 * μ₁ 0 := heq.symm.trans hΦ0
  simp only [Φ] at hΦt; rw [div_eq_iff hdent] at hΦt; linarith

private theorem hasDerivWithinAt_riccatiGamma0
    {a a' b c d d' μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I S : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I) (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : μ₁' 0 = 0)
    (hSI : S ⊆ I) {t : ℝ} (ht : t ∈ S) (hμ₀t : μ₀ t ≠ 0) :
    HasDerivWithinAt (riccatiGamma0 a d μ₀ μ₁) (a t * riccatiBeta0 c d μ₀ t ^ 2) S t := by
  have htI := hSI ht
  have hden0 : 2 * μ₁ 0 * μ₀ t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hμ₁0) hμ₀t
  have hq := (((hμ₁ t htI).1.mono hSI).neg.div (((hμ₀ t htI).1.mono hSI).const_mul (2 * μ₁ 0))
    hden0).add_const (d 0 / (2 * a 0))
  refine hq.congr_deriv ?_
  have hwr := wronskian_charEq_eq hI hI_open h0 hc hd ha ha0 hμ₀ hμ₁ hμ₀0 hμ₀'0 hμ₁'0 t htI
  rw [TauCeti.scalarWronskian_apply] at hwr
  unfold riccatiBeta0; simp only [Pi.neg_apply]
  have hnum_eq : -μ₁' t * (2 * μ₁ 0 * μ₀ t) - -μ₁ t * (2 * μ₁ 0 * μ₀' t) =
      2 * μ₁ 0 * (μ₁ t * μ₀' t - μ₁' t * μ₀ t) := by ring
  rw [hnum_eq, hwr]; field_simp [hμ₁0, hμ₀t]

/-- Time derivative of `μ(t)` along any `S ⊆ I` where `μ₀(t) ≠ 0` and `α(0) + γ₀(t) ≠ 0`,
satisfying `μ'(t) = -2 μ(t) (2 a(t) α(t) + d(t))`. -/
theorem hasDerivWithinAt_riccatiMu
    {a a' b c d d' μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I S : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : μ₁' 0 = 0)
    (hSI : S ⊆ I) (μinit αinit : ℝ) {t : ℝ} (ht : t ∈ S)
    (hμ₀t : μ₀ t ≠ 0) (hden : αinit + riccatiGamma0 a d μ₀ μ₁ t ≠ 0) :
    HasDerivWithinAt (riccatiMu a d μ₀ μ₁ μinit αinit)
      (-2 * riccatiMu a d μ₀ μ₁ μinit αinit t *
        (2 * a t * riccatiAlpha a c d μ₀ μ₀' μ₁ αinit t + d t)) S t := by
  have hd₀ := (hμ₀ t (hSI ht)).1.mono hSI
  have hD := (hasDerivWithinAt_riccatiGamma0 hI hI_open h0 hc hd ha ha0 hμ₀ hμ₁
    hμ₀0 hμ₀'0 hμ₁0 hμ₁'0 hSI ht hμ₀t).const_add αinit
  refine ((hd₀.const_mul (-2 * μinit)).mul hD).congr_deriv ?_
  unfold riccatiMu riccatiAlpha riccatiAlpha0
  field_simp [ha0 t (hSI ht), hμ₀t, hden]; ring

/-- When `μ(0) ≠ 0`, `α(t)` coincides with `riccatiAlphaOfMu` applied to `μ(t)` and its derivative
`-2 μ(t) (2 a(t) α(t) + d(t))`. -/
theorem riccatiAlpha_eq_riccatiAlphaOfMu_riccatiMu
    (a c d μ₀ μ₀' μ₁ : ℝ → ℝ) {μinit αinit t : ℝ}
    (ha0 : a t ≠ 0) (hμinit : μinit ≠ 0) (hμ₀t : μ₀ t ≠ 0)
    (hden : αinit + riccatiGamma0 a d μ₀ μ₁ t ≠ 0) :
    riccatiAlpha a c d μ₀ μ₀' μ₁ αinit t =
      riccatiAlphaOfMu a d (riccatiMu a d μ₀ μ₁ μinit αinit)
        (fun s ↦ -2 * riccatiMu a d μ₀ μ₁ μinit αinit s *
          (2 * a s * riccatiAlpha a c d μ₀ μ₀' μ₁ αinit s + d s)) t := by
  have hμt : riccatiMu a d μ₀ μ₁ μinit αinit t ≠ 0 := by
    unfold riccatiMu
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμinit) hμ₀t) hden
  unfold riccatiAlphaOfMu
  field_simp [ha0, hμt]; ring

/-- Wronskian representation `α(t) = -(μ₁' - 2 μ₁(0)(α(0) + d(0)/(2a(0))) μ₀') /
(4 a(t) (μ₁ - 2 μ₁(0)(α(0) + d(0)/(2a(0))) μ₀)) - d(t)/(2a(t))`, regular at `t = 0` and reducing
to `α(0)` at `t = 0`. -/
theorem riccatiAlpha_eq_of_wronskian {a a' b c d d' μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc : ContinuousOn c I) (hd : ContinuousOn d I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : μ₁' 0 = 0)
    {αinit t : ℝ} (ht : t ∈ I) (hμ₀t : μ₀ t ≠ 0)
    (hden : αinit + riccatiGamma0 a d μ₀ μ₁ t ≠ 0) :
    riccatiAlpha a c d μ₀ μ₀' μ₁ αinit t =
      -(μ₁' t - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀' t) /
          (4 * a t * (μ₁ t - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀ t)) -
        d t / (2 * a t) := by
  have hwr := wronskian_charEq_eq hI hI_open h0 hc hd ha ha0 hμ₀ hμ₁ hμ₀0 hμ₀'0 hμ₁'0 t ht
  rw [TauCeti.scalarWronskian_apply] at hwr
  have hden1 : μ₁ t - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀ t ≠ 0 := by
    intro h0eq
    apply hden
    unfold riccatiGamma0
    have hμ₁eq : μ₁ t = 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀ t := sub_eq_zero.mp h0eq
    rw [hμ₁eq]; field_simp [hμ₁0, hμ₀t]; ring
  unfold riccatiAlpha riccatiAlpha0 riccatiBeta0 riccatiGamma0
  rw [sub_right_comm]
  refine congrArg (· - d t / (2 * a t)) ?_
  let k := αinit + d 0 / (2 * a 0)
  have hk_ne : 2 * μ₁ 0 * k * μ₀ t - μ₁ t ≠ 0 := fun h0eq ↦ hden1 (by linarith)
  have hsum : αinit + (-μ₁ t / (2 * μ₁ 0 * μ₀ t) + d 0 / (2 * a 0)) =
      (2 * μ₁ 0 * k * μ₀ t - μ₁ t) / (2 * μ₁ 0 * μ₀ t) := by
    field_simp [hμ₁0, hμ₀t]; ring
  have h2_ne : 4 * a t * μ₀ t * (2 * μ₁ 0 * k * μ₀ t - μ₁ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ha0 t ht)) hμ₀t) hk_ne
  have h3_ne : 4 * a t * (μ₁ t - 2 * μ₁ 0 * k * μ₀ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ha0 t ht)) hden1
  rw [hsum]
  have hL : -μ₀' t / (4 * a t * μ₀ t) -
        (riccatiW c d t / μ₀ t) ^ 2 / (4 * ((2 * μ₁ 0 * k * μ₀ t - μ₁ t) / (2 * μ₁ 0 * μ₀ t))) =
      (-μ₀' t * (2 * μ₁ 0 * k * μ₀ t - μ₁ t) - 2 * μ₁ 0 * a t * riccatiW c d t ^ 2) /
        (4 * a t * μ₀ t * (2 * μ₁ 0 * k * μ₀ t - μ₁ t)) := by
    have h4 : 4 * ((2 * μ₁ 0 * k * μ₀ t - μ₁ t) / (2 * μ₁ 0 * μ₀ t)) ≠ 0 :=
      mul_ne_zero (by norm_num)
        (div_ne_zero hk_ne (mul_ne_zero (mul_ne_zero (by norm_num) hμ₁0) hμ₀t))
    have h4a : 4 * a t * μ₀ t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ha0 t ht)) hμ₀t
    rw [div_sub_div _ _ h4a h4, div_eq_div_iff (mul_ne_zero h4a h4) h2_ne]
    field_simp [hμ₁0, hμ₀t]
  rw [hL, ← hwr, div_eq_div_iff h2_ne h3_ne]
  dsimp [k]; ring

/-- On any interval `I` where `μ₀(0) = 0` and `μ₀(t) ≠ 0` for `t ≠ 0`, the product `μ₀(t) δ₀(t)`
equals `W(t) ∫_0^t (((f + (d/a) g) μ₀ + (g/(2a)) μ₀') / W)` everywhere on `I` (including at
`t = 0`). -/
theorem mul_riccatiDelta0_eq {a c d f g μ₀ μ₀' : ℝ → ℝ} {I : Set ℝ}
    (hμ₀0 : μ₀ 0 = 0) (hμ₀_ne : ∀ t ∈ I, t ≠ 0 → μ₀ t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    μ₀ t * riccatiDelta0 a c d f g μ₀ μ₀' t =
      riccatiW c d t *
        (∫ s in (0 : ℝ)..t,
          ((f s + d s / a s * g s) * μ₀ s + g s / (2 * a s) * μ₀' s) / riccatiW c d s) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [hμ₀0]
  · unfold riccatiDelta0 riccatiBeta0
    rw [← mul_assoc, mul_div_cancel₀ _ (hμ₀_ne t ht ht0)]

/-- **Appendix Main Theorem**: given fundamental solutions `(μ₀, μ₀')` and `(μ₁, μ₁')` of the
characteristic equation on an open convex interval `I` containing `0` with `μ₀(0) = 0`,
`μ₀'(0) = 2 a(0)`, `μ₁(0) ≠ 0`, `μ₁'(0) = 0`, and `μ₀(t) ≠ 0` on `I \ {0}`, the explicit functions
`(α, β, γ, δ, ε, κ)` solve `IsRiccatiSystemOn` on any `S ⊆ I` where `t ≠ 0` and
`α(0) + γ₀(t) ≠ 0`. -/
theorem isRiccatiSystemOn_appendix
    {a a' b c d d' f g μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I S : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (ha'_cont : ContinuousOn a' I) (hb_cont : ContinuousOn b I)
    (hc_cont : ContinuousOn c I) (hd'_cont : ContinuousOn d' I)
    (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hd : ∀ t ∈ I, HasDerivWithinAt d (d' t) I t)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : μ₁' 0 = 0)
    (hμ₀_ne : ∀ t ∈ I, t ≠ 0 → μ₀ t ≠ 0) (hμ₀'_ne : ∀ t ∈ I, μ₀' t ≠ 0)
    (hSI : S ⊆ I) (hS0 : ∀ t ∈ S, t ≠ 0)
    (αinit βinit γinit δinit εinit κinit : ℝ)
    (hdenom : ∀ t ∈ S, αinit + riccatiGamma0 a d μ₀ μ₁ t ≠ 0) :
    IsRiccatiSystemOn a b c f g
      (riccatiAlpha a c d μ₀ μ₀' μ₁ αinit)
      (riccatiBeta a c d μ₀ μ₁ αinit βinit)
      (riccatiGamma a d μ₀ μ₁ αinit βinit γinit)
      (riccatiDelta a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit)
      (riccatiEpsilon a a' b c d d' f g μ₀ μ₀' μ₁ αinit βinit δinit εinit)
      (riccatiKappa a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit κinit) S := by
  have ha_cont : ContinuousOn a I := fun t ht ↦ (ha t ht).continuousWithinAt
  have hd_cont : ContinuousOn d I := fun t ht ↦ (hd t ht).continuousWithinAt
  have hμ₀_cont : ContinuousOn μ₀ I := fun t ht ↦ (hμ₀ t ht).1.continuousWithinAt
  have hμ₀'_cont : ContinuousOn μ₀' I := fun t ht ↦ (hμ₀ t ht).2.continuousWithinAt
  have hW_cont := continuousOn_riccatiW hI hI_open h0 hc_cont hd_cont
  have hW_ne : ∀ t, riccatiW c d t ≠ 0 := fun t ↦ (riccatiW_pos c d t).ne'
  have hα₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiAlpha0 a d μ₀ μ₀')
      (2 * c t * riccatiAlpha0 a d μ₀ μ₀' t +
        4 * a t * riccatiAlpha0 a d μ₀ μ₀' t ^ 2 - b t) S t := by
    intro t ht
    have htI := hSI ht
    obtain ⟨hd₀, hd₀'⟩ := hμ₀ t htI
    have hμ₀t := hμ₀_ne t htI (hS0 t ht)
    refine (hasDerivWithinAt_riccatiAlphaOfMu ((ha t htI).mono hSI) (ha0 t htI)
      ((hd t htI).mono hSI) (hd₀.mono hSI) hμ₀t (hd₀'.mono hSI)).congr_deriv ?_
    unfold riccatiAlpha0 charEta charSigma
    field_simp [ha0 t htI, hμ₀t]; ring
  have hβ₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiBeta0 c d μ₀)
      ((c t + 4 * a t * riccatiAlpha0 a d μ₀ μ₀' t) * riccatiBeta0 c d μ₀ t) S t := by
    intro t ht
    have htI := hSI ht
    have hW := (hasDerivAt_riccatiW hI hI_open h0 hc_cont hd_cont htI).hasDerivWithinAt (s := S)
    have hμ₀t := hμ₀_ne t htI (hS0 t ht)
    refine (hW.div ((hμ₀ t htI).1.mono hSI) hμ₀t).congr_deriv ?_
    unfold riccatiBeta0 riccatiAlpha0
    field_simp [ha0 t htI, hμ₀t]; ring
  have hγ₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiGamma0 a d μ₀ μ₁)
      (a t * riccatiBeta0 c d μ₀ t ^ 2) S t :=
    fun t ht ↦ hasDerivWithinAt_riccatiGamma0 hI hI_open h0 hc_cont hd_cont ha ha0 hμ₀ hμ₁
      hμ₀0 hμ₀'0 hμ₁0 hμ₁'0 hSI ht (hμ₀_ne t (hSI ht) (hS0 t ht))
  let Iδ : ℝ → ℝ := fun s ↦
    ((f s + d s / a s * g s) * μ₀ s + g s / (2 * a s) * μ₀' s) / riccatiW c d s
  have hIδ_cont : ContinuousOn Iδ I :=
    (((hf_cont.add ((hd_cont.div ha_cont ha0).mul hg_cont)).mul hμ₀_cont).add
      ((hg_cont.div (continuousOn_const.mul ha_cont)
        (fun s hs ↦ mul_ne_zero (by norm_num) (ha0 s hs))).mul hμ₀'_cont)).div
      hW_cont (fun s _ ↦ hW_ne s)
  have hint_Iδ_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, Iδ u) I := fun _ hs ↦
    (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIδ_cont
      hs).continuousAt.continuousWithinAt
  have hμδ₀_cont : ContinuousOn (fun s ↦ μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) I :=
    (hW_cont.mul hint_Iδ_cont).congr fun _ hs ↦ mul_riccatiDelta0_eq hμ₀0 hμ₀_ne hs
  have hδ₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiDelta0 a c d f g μ₀ μ₀')
      ((c t + 4 * a t * riccatiAlpha0 a d μ₀ μ₀' t) * riccatiDelta0 a c d f g μ₀ μ₀' t +
        f t - 2 * riccatiAlpha0 a d μ₀ μ₀' t * g t) S t := by
    intro t ht
    have htI := hSI ht
    have hint :=
      (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIδ_cont htI).hasDerivWithinAt (s := S)
    refine ((hβ₀ t ht).mul hint).congr_deriv ?_
    unfold riccatiDelta0 riccatiBeta0 riccatiAlpha0 Iδ
    field_simp [ha0 t htI, hμ₀_ne t htI (hS0 t ht), hW_ne t]; ring
  have hσ_cont : ContinuousOn (charSigma a a' b c d d') I := by
    unfold charSigma
    exact ((ha_cont.mul hb_cont).add (hc_cont.mul hd_cont)).sub (hd_cont.pow 2) |>.add
      (((hd_cont.mul ha'_cont).div ha_cont ha0).sub hd'_cont |>.div_const 2)
  let Iε₁ : ℝ → ℝ := fun s ↦
    a s * charSigma a a' b c d d' s * riccatiW c d s / (μ₀' s) ^ 2 *
      (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s)
  let Iε₂ : ℝ → ℝ := fun s ↦ a s * riccatiW c d s / μ₀' s * (f s + d s / a s * g s)
  have hIε₁_cont : ContinuousOn Iε₁ I :=
    (((ha_cont.mul hσ_cont).mul hW_cont).div (hμ₀'_cont.pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hμ₀'_ne s hs))).mul hμδ₀_cont
  have hIε₂_cont : ContinuousOn Iε₂ I :=
    ((ha_cont.mul hW_cont).div hμ₀'_cont hμ₀'_ne).mul
      (hf_cont.add ((hd_cont.div ha_cont ha0).mul hg_cont))
  have hε₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀')
      ((2 * a t * riccatiDelta0 a c d f g μ₀ μ₀' t - g t) * riccatiBeta0 c d μ₀ t) S t := by
    intro t ht
    have htI := hSI ht
    have hW := (hasDerivAt_riccatiW hI hI_open h0 hc_cont hd_cont htI).hasDerivWithinAt (s := S)
    have hquot := ((((ha t htI).mono hSI).const_mul 2).mul hW).div
      ((hμ₀ t htI).2.mono hSI) (hμ₀'_ne t htI)
    have hint1 := (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIε₁_cont
      htI).hasDerivWithinAt (s := S) |>.const_mul 8
    have hint2 := (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIε₂_cont
      htI).hasDerivWithinAt (s := S) |>.const_mul 2
    refine (((hquot.neg.mul (hδ₀ t ht)).sub hint1).add hint2).congr_deriv ?_
    unfold Iε₁ Iε₂ riccatiBeta0 riccatiAlpha0 charEta
    simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply]
    field_simp [ha0 t htI, hμ₀_ne t htI (hS0 t ht), hμ₀'_ne t htI]; ring
  let Iκ₁ : ℝ → ℝ := fun s ↦
    a s * charSigma a a' b c d d' s / (μ₀' s) ^ 2 *
      (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) ^ 2
  let Iκ₂ : ℝ → ℝ := fun s ↦
    a s / μ₀' s * (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) * (f s + d s / a s * g s)
  have hIκ₁_cont : ContinuousOn Iκ₁ I :=
    ((ha_cont.mul hσ_cont).div (hμ₀'_cont.pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hμ₀'_ne s hs))).mul (hμδ₀_cont.pow 2)
  have hIκ₂_cont : ContinuousOn Iκ₂ I :=
    ((ha_cont.div hμ₀'_cont hμ₀'_ne).mul hμδ₀_cont).mul
      (hf_cont.add ((hd_cont.div ha_cont ha0).mul hg_cont))
  have hκ₀ : ∀ t ∈ S, HasDerivWithinAt (riccatiKappa0 a a' b c d d' f g μ₀ μ₀')
      (a t * riccatiDelta0 a c d f g μ₀ μ₀' t ^ 2 -
        g t * riccatiDelta0 a c d f g μ₀ μ₀' t) S t := by
    intro t ht
    have htI := hSI ht
    obtain ⟨hd₀, hd₀'⟩ := hμ₀ t htI
    have hquot := (((ha t htI).mono hSI).mul (hd₀.mono hSI)).div (hd₀'.mono hSI) (hμ₀'_ne t htI)
    have hint1 := (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIκ₁_cont
      htI).hasDerivWithinAt (s := S) |>.const_mul 4
    have hint2 := (hasDerivAt_integral_of_continuousOn hI hI_open h0 hIκ₂_cont
      htI).hasDerivWithinAt (s := S) |>.const_mul 2
    refine (((hquot.neg.mul ((hδ₀ t ht).pow 2)).sub hint1).add hint2).congr_deriv ?_
    unfold Iκ₁ Iκ₂ riccatiAlpha0 charEta
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    field_simp [ha0 t htI, hμ₀_ne t htI (hS0 t ht), hμ₀'_ne t htI]; ring
  intro t ht
  have hden := hdenom t ht
  have hden4 : 4 * (αinit + riccatiGamma0 a d μ₀ μ₁ t) ≠ 0 := mul_ne_zero (by norm_num) hden
  have hden2 : 2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t) ≠ 0 := mul_ne_zero (by norm_num) hden
  have hD := (hγ₀ t ht).const_add αinit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hα₀ t ht).sub (((hβ₀ t ht).pow 2).div (hD.const_mul 4) hden4)).congr_deriv ?_
    unfold riccatiAlpha
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hden]; ring
  · refine (((hβ₀ t ht).const_mul βinit).neg.div (hD.const_mul 2) hden2).congr_deriv ?_
    unfold riccatiBeta riccatiAlpha; simp only [Pi.neg_apply]; field_simp [hden]; ring
  · refine (((hasDerivWithinAt_const t S (βinit ^ 2)).div (hD.const_mul 4) hden4).const_sub
      γinit).congr_deriv ?_
    unfold riccatiBeta; field_simp [hden]; ring
  · refine ((hδ₀ t ht).sub (((hβ₀ t ht).mul ((hε₀ t ht).const_add δinit)).div
      (hD.const_mul 2) hden2)).congr_deriv ?_
    unfold riccatiDelta riccatiAlpha; simp only [Pi.mul_apply]; field_simp [hden]; ring
  · refine (((((hε₀ t ht).const_add δinit).const_mul βinit).div (hD.const_mul 2)
      hden2).const_sub εinit).congr_deriv ?_
    unfold riccatiDelta riccatiBeta; field_simp [hden]; ring
  · refine (((hκ₀ t ht).const_add κinit).sub
      ((((hε₀ t ht).const_add δinit).pow 2).div (hD.const_mul 4) hden4)).congr_deriv ?_
    unfold riccatiDelta
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hden]; ring

/-- Concrete non-vacuity instantiation of `isRiccatiSystemOn_appendix` on `I = Set.univ` and the
open positive half-line `S = Set.Ioi 0` with `μ₀(t) = 2 t`, `μ₁(t) = 1`, `α(0) = -1`, `β(0) = 1`,
`δ(0) = 1`, yielding a non-constant six-component Riccati solution on `(0, ∞)`. -/
theorem isRiccatiSystemOn_appendix_Ioi :
    IsRiccatiSystemOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (riccatiAlpha (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 2)
        (fun _ ↦ 1) (-1))
      (riccatiBeta (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 1) (-1) 1)
      (riccatiGamma (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 1) (-1) 1 0)
      (riccatiDelta (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 2) (fun _ ↦ 1) (-1) 1)
      (riccatiEpsilon (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 2) (fun _ ↦ 1) (-1) 1 1 0)
      (riccatiKappa (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 2) (fun _ ↦ 1) (-1) 1 0)
      (Set.Ioi 0) ∧
    riccatiBeta (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 1) (-1) 1 1 ≠
      riccatiBeta (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ 2 * t) (fun _ ↦ 1) (-1) 1 2 := by
  refine ⟨isRiccatiSystemOn_appendix (I := Set.univ) (μ₀ := fun t ↦ 2 * t)
    convex_univ isOpen_univ (Set.mem_univ 0)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t Set.univ 1) (fun _ _ ↦ one_ne_zero)
    (fun t _ ↦ hasDerivWithinAt_const t Set.univ 0)
    (fun t _ ↦ ⟨((hasDerivWithinAt_id t Set.univ).const_mul 2).congr_deriv (by ring),
      (hasDerivWithinAt_const t Set.univ 2).congr_deriv (by simp [charEta, charSigma])⟩)
    (fun t _ ↦ ⟨hasDerivWithinAt_const t Set.univ 1,
      (hasDerivWithinAt_const t Set.univ 0).congr_deriv (by simp [charEta, charSigma])⟩)
    (by ring) (by ring) one_ne_zero rfl
    (fun _ _ ht ↦ mul_ne_zero two_ne_zero ht) (fun _ _ ↦ two_ne_zero)
    (Set.subset_univ _) (fun _ ht ↦ (Set.mem_Ioi.mp ht).ne') (-1) 1 0 1 0 0 ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [riccatiGamma0_apply]
    have hneg : -1 / (2 * (1 : ℝ) * (2 * t)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith [show (0 : ℝ) / (2 * 1) = 0 by norm_num]
  · simp only [riccatiBeta_apply, riccatiBeta0_apply, riccatiGamma0_apply, riccatiW_apply, sub_zero,
      mul_zero, intervalIntegral.integral_zero, Real.exp_zero]
    norm_num

/-- Limit of `δ₀(t)` as `t → 0` (`t ≠ 0`): `δ₀(t) → g(0) / (2 a(0))` (repairing the printed
subscript typo `g_0(0)`). -/
theorem tendsto_riccatiDelta0_nhdsWithin_zero {a a' b c d d' f g μ₀ μ₀' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hc_cont : ContinuousOn c I) (hd_cont : ContinuousOn d I)
    (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) :
    Filter.Tendsto (riccatiDelta0 a c d f g μ₀ μ₀') (nhdsWithin 0 {0}ᶜ)
      (nhds (g 0 / (2 * a 0))) := by
  let φ : ℝ → ℝ := fun s ↦
    ((f s + d s / a s * g s) * μ₀ s + g s / (2 * a s) * μ₀' s) / riccatiW c d s
  have ha_cont : ContinuousOn a I := fun t ht ↦ (ha t ht).continuousWithinAt
  have hμ₀_cont : ContinuousOn μ₀ I := fun t ht ↦ (hμ₀ t ht).1.continuousWithinAt
  have hμ₀'_cont : ContinuousOn μ₀' I := fun t ht ↦ (hμ₀ t ht).2.continuousWithinAt
  have hW_cont := continuousOn_riccatiW hI hI_open h0 hc_cont hd_cont
  have hφ_cont : ContinuousOn φ I :=
    (((hf_cont.add ((hd_cont.div ha_cont ha0).mul hg_cont)).mul hμ₀_cont).add
      ((hg_cont.div (continuousOn_const.mul ha_cont)
        (fun s hs ↦ mul_ne_zero (by norm_num) (ha0 s hs))).mul hμ₀'_cont)).div
      hW_cont (fun s _ ↦ (riccatiW_pos c d s).ne')
  have hint_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) (φ 0) 0 :=
    hasDerivAt_integral_of_continuousOn hI hI_open h0 hφ_cont h0
  have hslope_int : Filter.Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, φ s) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (φ 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hint_deriv
    refine hs.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [slope, sub_zero, intervalIntegral.integral_same, smul_eq_mul, div_eq_inv_mul]
  have hslope_μ₀ : Filter.Tendsto (fun t ↦ μ₀ t / t) (nhdsWithin 0 {0}ᶜ) (nhds (2 * a 0)) := by
    have hμ₀_at : HasDerivAt μ₀ (2 * a 0) 0 :=
      hμ₀'0 ▸ (hμ₀ 0 h0).1.hasDerivAt (hI_open.mem_nhds h0)
    have hs := hasDerivAt_iff_tendsto_slope.mp hμ₀_at
    refine hs.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [slope, hμ₀0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hW_lim : Filter.Tendsto (riccatiW c d) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hWc := (hasDerivAt_riccatiW hI hI_open h0 hc_cont hd_cont h0).continuousAt.tendsto
    simpa [riccatiW] using hWc.mono_left nhdsWithin_le_nhds
  have hφ0 : φ 0 = g 0 := by
    simp only [φ, riccatiW_apply, intervalIntegral.integral_same, Real.exp_zero, hμ₀0, mul_zero,
      zero_add, hμ₀'0, div_one]
    field_simp [ha0 0 h0]
  have hcomb := (hW_lim.mul hslope_int).div hslope_μ₀ (mul_ne_zero two_ne_zero (ha0 0 h0))
  rw [one_mul, hφ0] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  unfold riccatiDelta0 riccatiBeta0
  change riccatiW c d t * ((∫ s in (0 : ℝ)..t, φ s) / t) / (μ₀ t / t) =
    riccatiW c d t / μ₀ t * ∫ s in (0 : ℝ)..t, φ s
  field_simp [ht0]

/-- Limit of the Appendix explicit formulas `(μ, α, β, γ, δ, ε, κ)` as `t → 0` (`t ≠ 0`),
verifying that they attain their prescribed initial values `(μinit, αinit, βinit, γinit, δinit,
εinit, κinit)`. -/
theorem tendsto_riccatiAppendix_nhdsWithin_zero
    {a a' b c d d' f g μ₀ μ₀' μ₁ μ₁' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (ha'_cont : ContinuousOn a' I) (hb_cont : ContinuousOn b I)
    (hc_cont : ContinuousOn c I) (hd_cont : ContinuousOn d I) (hd'_cont : ContinuousOn d' I)
    (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (ha : ∀ t ∈ I, HasDerivWithinAt a (a' t) I t) (ha0 : ∀ t ∈ I, a t ≠ 0)
    (hμ₀ : IsCharEqSolOn a a' b c d d' μ₀ μ₀' I)
    (hμ₁ : IsCharEqSolOn a a' b c d d' μ₁ μ₁' I)
    (hμ₀0 : μ₀ 0 = 0) (hμ₀'0 : μ₀' 0 = 2 * a 0) (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : μ₁' 0 = 0)
    (hμ₀_ne : ∀ t ∈ I, t ≠ 0 → μ₀ t ≠ 0)
    (μinit αinit βinit γinit δinit εinit κinit : ℝ) :
    let δfun := riccatiDelta a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit
    let εfun := riccatiEpsilon a a' b c d d' f g μ₀ μ₀' μ₁ αinit βinit δinit εinit
    let κfun := riccatiKappa a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit κinit
    Filter.Tendsto (riccatiMu a d μ₀ μ₁ μinit αinit) (nhdsWithin 0 {0}ᶜ) (nhds μinit) ∧
    Filter.Tendsto (riccatiAlpha a c d μ₀ μ₀' μ₁ αinit) (nhdsWithin 0 {0}ᶜ) (nhds αinit) ∧
    Filter.Tendsto (riccatiBeta a c d μ₀ μ₁ αinit βinit) (nhdsWithin 0 {0}ᶜ) (nhds βinit) ∧
    Filter.Tendsto (riccatiGamma a d μ₀ μ₁ αinit βinit γinit) (nhdsWithin 0 {0}ᶜ) (nhds γinit) ∧
    Filter.Tendsto δfun (nhdsWithin 0 {0}ᶜ) (nhds δinit) ∧
    Filter.Tendsto εfun (nhdsWithin 0 {0}ᶜ) (nhds εinit) ∧
    Filter.Tendsto κfun (nhdsWithin 0 {0}ᶜ) (nhds κinit) := by
  have ha_cont : ContinuousOn a I := fun t ht ↦ (ha t ht).continuousWithinAt
  have hμ₀_cont : ContinuousOn μ₀ I := fun t ht ↦ (hμ₀ t ht).1.continuousWithinAt
  have hμ₀'_cont : ContinuousOn μ₀' I := fun t ht ↦ (hμ₀ t ht).2.continuousWithinAt
  have hμ₁_cont : ContinuousOn μ₁ I := fun t ht ↦ (hμ₁ t ht).1.continuousWithinAt
  have hμ₁'_cont : ContinuousOn μ₁' I := fun t ht ↦ (hμ₁ t ht).2.continuousWithinAt
  have hW_cont := continuousOn_riccatiW hI hI_open h0 hc_cont hd_cont
  have hW_lim : Filter.Tendsto (riccatiW c d) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hWc := (hasDerivAt_riccatiW hI hI_open h0 hc_cont hd_cont h0).continuousAt.tendsto
    simpa [riccatiW] using hWc.mono_left nhdsWithin_le_nhds
  have hslope_μ₀ : Filter.Tendsto (fun t ↦ μ₀ t / t) (nhdsWithin 0 {0}ᶜ) (nhds (2 * a 0)) := by
    have hμ₀_at : HasDerivAt μ₀ (2 * a 0) 0 :=
      hμ₀'0 ▸ (hμ₀ 0 h0).1.hasDerivAt (hI_open.mem_nhds h0)
    have hs := hasDerivAt_iff_tendsto_slope.mp hμ₀_at
    refine hs.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [slope, hμ₀0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hμ₀_lim : Filter.Tendsto μ₀ (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    ((hμ₀_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans (by rw [hμ₀0])
  have hμ₀'_lim : Filter.Tendsto μ₀' (nhdsWithin 0 {0}ᶜ) (nhds (2 * a 0)) :=
    ((hμ₀'_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans (by rw [hμ₀'0])
  have hμ₁_lim : Filter.Tendsto μ₁ (nhdsWithin 0 {0}ᶜ) (nhds (μ₁ 0)) :=
    ((hμ₁_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
  have hμ₁'_lim : Filter.Tendsto μ₁' (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    ((hμ₁'_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans (by rw [hμ₁'0])
  have ha_lim : Filter.Tendsto a (nhdsWithin 0 {0}ᶜ) (nhds (a 0)) :=
    ((ha_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
  have hd_lim : Filter.Tendsto d (nhdsWithin 0 {0}ᶜ) (nhds (d 0)) :=
    ((hd_cont 0 h0).continuousAt (hI_open.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Filter.Tendsto (fun t ↦ μ₀ t * riccatiGamma0 a d μ₀ μ₁ t) (nhdsWithin 0 {0}ᶜ)
      (nhds (-(1 / 2))) := by
    have hlim := ((hμ₁_lim.neg.div_const (2 * μ₁ 0)).add (hμ₀_lim.const_mul (d 0 / (2 * a 0))))
    have hlim_val : -μ₁ 0 / (2 * μ₁ 0) + d 0 / (2 * a 0) * 0 = -(1 / 2) := by
      field_simp [hμ₁0]; ring
    rw [hlim_val] at hlim
    have hμ₀_ev : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, μ₀ t ≠ 0 := by
      have hdiv : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, μ₀ t / t ≠ 0 :=
        hslope_μ₀.eventually_ne (mul_ne_zero two_ne_zero (ha0 0 h0))
      filter_upwards [hdiv, self_mem_nhdsWithin] with t hdt ht0 h0t
      exact hdt (by simp [h0t])
    refine hlim.congr' ?_
    filter_upwards [hμ₀_ev] with t hμ₀t
    unfold riccatiGamma0; field_simp [hμ₀t]
  have hμ_lim : Filter.Tendsto (riccatiMu a d μ₀ μ₁ μinit αinit) (nhdsWithin 0 {0}ᶜ)
      (nhds μinit) := by
    have h1 := ((hμ₀_lim.const_mul αinit).add hprod).const_mul (-2 * μinit)
    rw [show -2 * μinit * (αinit * 0 + -(1 / 2)) = μinit by ring] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [riccatiMu_apply]; ring
  have hμ₀_mul_den : Filter.Tendsto (fun t ↦ μ₀ t * (αinit + riccatiGamma0 a d μ₀ μ₁ t))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(1 / 2))) := by
    have h1 := (hμ₀_lim.const_mul αinit).add hprod
    rw [show αinit * 0 + -(1 / 2) = -(1 / 2) by ring] at h1
    exact h1.congr' (Filter.Eventually.of_forall fun t ↦ by ring)
  have hμ₀_ev : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, t ∈ I ∧ t ≠ 0 ∧ μ₀ t ≠ 0 := by
    have hI_ev : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, t ∈ I :=
      nhdsWithin_le_nhds (hI_open.mem_nhds h0)
    filter_upwards [hI_ev, self_mem_nhdsWithin] with t htI ht0
    have ht0' : t ≠ 0 := by simpa using ht0
    exact ⟨htI, ht0', hμ₀_ne t htI ht0'⟩
  have hden_ev : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, αinit + riccatiGamma0 a d μ₀ μ₁ t ≠ 0 := by
    have hne : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, μ₀ t * (αinit + riccatiGamma0 a d μ₀ μ₁ t) ≠ 0 :=
      hμ₀_mul_den.eventually_ne (by norm_num)
    filter_upwards [hne] with t hne0 h0d
    exact hne0 (by rw [h0d, mul_zero])
  have hα_lim : Filter.Tendsto (riccatiAlpha a c d μ₀ μ₀' μ₁ αinit) (nhdsWithin 0 {0}ᶜ)
      (nhds αinit) := by
    let gnum : ℝ → ℝ := fun t ↦ -(μ₁' t - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀' t)
    let gden : ℝ → ℝ := fun t ↦ 4 * a t * (μ₁ t - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * μ₀ t)
    have hnum_lim : Filter.Tendsto gnum (nhdsWithin 0 {0}ᶜ)
        (nhds (-(0 - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * (2 * a 0)))) :=
      (hμ₁'_lim.sub (hμ₀'_lim.const_mul (2 * μ₁ 0 * (αinit + d 0 / (2 * a 0))))).neg
    have hden_lim : Filter.Tendsto gden (nhdsWithin 0 {0}ᶜ)
        (nhds (4 * a 0 * (μ₁ 0 - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * 0))) :=
      (ha_lim.const_mul 4).mul (hμ₁_lim.sub (hμ₀_lim.const_mul
        (2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)))))
    have hden0 : 4 * a 0 * (μ₁ 0 - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * 0) ≠ 0 := by
      rw [mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ha0 0 h0)) hμ₁0
    have hfrac := ((hnum_lim.div hden_lim hden0).sub (hd_lim.div (ha_lim.const_mul 2)
      (mul_ne_zero two_ne_zero (ha0 0 h0))))
    have hval : -(0 - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * (2 * a 0)) /
          (4 * a 0 * (μ₁ 0 - 2 * μ₁ 0 * (αinit + d 0 / (2 * a 0)) * 0)) - d 0 / (2 * a 0) =
        αinit := by
      field_simp [ha0 0 h0, hμ₁0]; ring
    rw [hval] at hfrac
    refine hfrac.congr' ?_
    filter_upwards [hμ₀_ev, hden_ev] with t ⟨htI, _, hμ₀t⟩ hden
    exact (riccatiAlpha_eq_of_wronskian hI hI_open h0 hc_cont hd_cont ha ha0 hμ₀ hμ₁ hμ₀0 hμ₀'0
      hμ₁0 hμ₁'0 htI hμ₀t hden).symm
  have hβ_lim : Filter.Tendsto (riccatiBeta a c d μ₀ μ₁ αinit βinit) (nhdsWithin 0 {0}ᶜ)
      (nhds βinit) := by
    have h1 := ((hW_lim.const_mul βinit).neg.div
      (hμ₀_mul_den.const_mul 2) (mul_ne_zero two_ne_zero (by norm_num)))
    rw [show -(βinit * 1) / (2 * -(1 / 2)) = βinit by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hμ₀_ev] with t ⟨_, _, hμ₀t⟩
    rw [riccatiBeta_apply, riccatiBeta0_apply]
    change -(βinit * riccatiW c d t) / (2 * (μ₀ t * (αinit + riccatiGamma0 a d μ₀ μ₁ t))) =
      -(βinit * (riccatiW c d t / μ₀ t)) / (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))
    field_simp [hμ₀t]
  have hγ_inv : Filter.Tendsto (fun t ↦ (αinit + riccatiGamma0 a d μ₀ μ₁ t)⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t ↦ (αinit + riccatiGamma0 a d μ₀ μ₁ t)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds (0 / -(1 / 2))) := by
      refine (hμ₀_lim.div hμ₀_mul_den (by norm_num)).congr' ?_
      filter_upwards [hμ₀_ev] with t ⟨_, _, hμ₀t⟩; dsimp; field_simp [hμ₀t]
    simpa using h1
  have hγ_lim : Filter.Tendsto (riccatiGamma a d μ₀ μ₁ αinit βinit γinit)
      (nhdsWithin 0 {0}ᶜ) (nhds γinit) := by
    have h1 := (tendsto_const_nhds (x := γinit)).sub ((hγ_inv.div_const 4).const_mul (βinit ^ 2))
    rw [show γinit - βinit ^ 2 * (0 / 4) = γinit by ring] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [riccatiGamma_apply, div_eq_mul_inv, mul_inv_rev]
  have hδ₀_lim : Filter.Tendsto (riccatiDelta0 a c d f g μ₀ μ₀') (nhdsWithin 0 {0}ᶜ)
      (nhds (g 0 / (2 * a 0))) :=
    tendsto_riccatiDelta0_nhdsWithin_zero hI hI_open h0 hc_cont hd_cont hf_cont hg_cont ha ha0 hμ₀
      hμ₀0 hμ₀'0
  have hμδ₀_cont : ContinuousOn (fun s ↦ μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) I := by
    let φ : ℝ → ℝ := fun s ↦
      ((f s + d s / a s * g s) * μ₀ s + g s / (2 * a s) * μ₀' s) / riccatiW c d s
    have hφ_cont : ContinuousOn φ I :=
      (((hf_cont.add ((hd_cont.div ha_cont ha0).mul hg_cont)).mul hμ₀_cont).add
        ((hg_cont.div (continuousOn_const.mul ha_cont)
          (fun s hs ↦ mul_ne_zero (by norm_num) (ha0 s hs))).mul hμ₀'_cont)).div
        hW_cont (fun s _ ↦ (riccatiW_pos c d s).ne')
    have hint_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, φ u) I := fun _ hs ↦
      (hasDerivAt_integral_of_continuousOn hI hI_open h0 hφ_cont hs).continuousAt.continuousWithinAt
    exact (hW_cont.mul hint_cont).congr fun _ hs ↦ mul_riccatiDelta0_eq hμ₀0 hμ₀_ne hs
  have hball_exists : ∃ r > 0, ∀ t ∈ Metric.ball (0 : ℝ) r, t ∈ I ∧ μ₀' t ≠ 0 := by
    have hnb : ∀ᶠ t in nhdsWithin 0 I, μ₀' t ≠ 0 :=
      (hμ₀'_cont 0 h0).eventually_ne (hμ₀'0 ▸ mul_ne_zero two_ne_zero (ha0 0 h0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnb
    obtain ⟨r₁, hr₁, hball₁⟩ := hnb
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hI_open 0 h0
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ↦ by
      have htI : t ∈ I := hball₂ (Metric.mem_ball.mp ht |>.trans_le (min_le_right _ _))
      exact ⟨htI, hball₁ (Metric.mem_ball.mp ht |>.trans_le (min_le_left _ _)) htI⟩⟩
  obtain ⟨r, hr, hball⟩ := hball_exists
  let J := Metric.ball (0 : ℝ) r
  have hJ_open : IsOpen J := Metric.isOpen_ball
  have hJ_conv : Convex ℝ J := convex_ball 0 r
  have h0J : (0 : ℝ) ∈ J := Metric.mem_ball_self hr
  have hJI : J ⊆ I := fun t ht ↦ (hball t ht).1
  have hμ₀'J : ∀ t ∈ J, μ₀' t ≠ 0 := fun t ht ↦ (hball t ht).2
  have hσ_cont : ContinuousOn (charSigma a a' b c d d') J := by
    unfold charSigma
    exact (((ha_cont.mono hJI).mul (hb_cont.mono hJI)).add
      ((hc_cont.mono hJI).mul (hd_cont.mono hJI))).sub ((hd_cont.mono hJI).pow 2) |>.add
      ((((hd_cont.mono hJI).mul (ha'_cont.mono hJI)).div (ha_cont.mono hJI)
        (fun t ht ↦ ha0 t (hJI ht))).sub (hd'_cont.mono hJI) |>.div_const 2)
  have hint_zero : ∀ {φ : ℝ → ℝ}, ContinuousOn φ J →
      Filter.Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, φ s) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    intro φ hφ
    have hd0 := hasDerivAt_integral_of_continuousOn hJ_conv hJ_open h0J hφ h0J
    simpa [intervalIntegral.integral_same] using
      hd0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hε₀_lim : Filter.Tendsto (riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀')
      (nhdsWithin 0 {0}ᶜ) (nhds (-(g 0 / (2 * a 0)))) := by
    have hterm1 : Filter.Tendsto
        (fun t ↦ -(2 * a t * riccatiW c d t / μ₀' t) * riccatiDelta0 a c d f g μ₀ μ₀' t)
        (nhdsWithin 0 {0}ᶜ) (nhds (-(g 0 / (2 * a 0)))) := by
      have hpre := ((((ha_lim.const_mul 2).mul hW_lim).div hμ₀'_lim
        (hμ₀'0 ▸ mul_ne_zero two_ne_zero (ha0 0 h0))).neg).mul hδ₀_lim
      rw [show -(2 * a 0 * 1 / (2 * a 0)) * (g 0 / (2 * a 0)) = -(g 0 / (2 * a 0)) by
        field_simp [ha0 0 h0]] at hpre
      exact hpre
    have hterm2 := (hint_zero (φ := fun s ↦
      a s * charSigma a a' b c d d' s * riccatiW c d s / (μ₀' s) ^ 2 *
        (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s))
      ((((((ha_cont.mono hJI).mul hσ_cont).mul (hW_cont.mono hJI)).div
        ((hμ₀'_cont.mono hJI).pow 2) (fun s hs ↦ pow_ne_zero 2 (hμ₀'J s hs)))).mul
        (hμδ₀_cont.mono hJI))).const_mul 8
    have hterm3 := (hint_zero (φ := fun s ↦
      a s * riccatiW c d s / μ₀' s * (f s + d s / a s * g s))
      ((((ha_cont.mono hJI).mul (hW_cont.mono hJI)).div (hμ₀'_cont.mono hJI) hμ₀'J).mul
        ((hf_cont.mono hJI).add (((hd_cont.mono hJI).div (ha_cont.mono hJI)
          (fun s hs ↦ ha0 s (hJI hs))).mul (hg_cont.mono hJI))))).const_mul 2
    have hcomb := (hterm1.sub hterm2).add hterm3
    rw [mul_zero, sub_zero, mul_zero, add_zero] at hcomb
    exact hcomb
  have hκ₀_lim : Filter.Tendsto (riccatiKappa0 a a' b c d d' f g μ₀ μ₀')
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hterm1 : Filter.Tendsto
        (fun t ↦ -(a t * μ₀ t / μ₀' t) * riccatiDelta0 a c d f g μ₀ μ₀' t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hpre := (((ha_lim.mul hμ₀_lim).div hμ₀'_lim
        (hμ₀'0 ▸ mul_ne_zero two_ne_zero (ha0 0 h0))).neg).mul (hδ₀_lim.pow 2)
      simpa using hpre
    have hterm2 := (hint_zero (φ := fun s ↦
      a s * charSigma a a' b c d d' s / (μ₀' s) ^ 2 *
        (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) ^ 2)
      ((((ha_cont.mono hJI).mul hσ_cont).div ((hμ₀'_cont.mono hJI).pow 2)
        (fun s hs ↦ pow_ne_zero 2 (hμ₀'J s hs))).mul ((hμδ₀_cont.mono hJI).pow 2))).const_mul 4
    have hterm3 := (hint_zero (φ := fun s ↦
      a s / μ₀' s * (μ₀ s * riccatiDelta0 a c d f g μ₀ μ₀' s) * (f s + d s / a s * g s))
      ((((ha_cont.mono hJI).div (hμ₀'_cont.mono hJI) hμ₀'J).mul (hμδ₀_cont.mono hJI)).mul
        ((hf_cont.mono hJI).add (((hd_cont.mono hJI).div (ha_cont.mono hJI)
          (fun s hs ↦ ha0 s (hJI hs))).mul (hg_cont.mono hJI))))).const_mul 2
    have hcomb := (hterm1.sub hterm2).add hterm3
    rw [mul_zero, sub_zero, mul_zero, add_zero] at hcomb
    exact hcomb
  have hδ_lim : Filter.Tendsto (riccatiDelta a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit)
      (nhdsWithin 0 {0}ᶜ) (nhds δinit) := by
    have hquot : Filter.Tendsto (fun t ↦ riccatiBeta0 c d μ₀ t *
        (δinit + riccatiEpsilon0 a a' b c d d' f g μ₀ μ₀' t) /
        (2 * (αinit + riccatiGamma0 a d μ₀ μ₁ t))) (nhdsWithin 0 {0}ᶜ)
        (nhds (-(δinit - g 0 / (2 * a 0)))) := by
      have h1 := (hW_lim.mul ((tendsto_const_nhds (x := δinit)).add hε₀_lim)).div
        (hμ₀_mul_den.const_mul 2) (mul_ne_zero two_ne_zero (by norm_num))
      rw [show 1 * (δinit + -(g 0 / (2 * a 0))) / (2 * -(1 / 2)) = -(δinit - g 0 / (2 * a 0)) by
        ring] at h1
      refine h1.congr' ?_
      filter_upwards [hμ₀_ev] with t ⟨_, _, hμ₀t⟩
      simp only [Pi.div_apply, riccatiBeta0]; field_simp [hμ₀t]
    have h1 := hδ₀_lim.sub hquot
    rw [show g 0 / (2 * a 0) - -(δinit - g 0 / (2 * a 0)) = δinit by ring] at h1
    exact h1
  have hε_lim : Filter.Tendsto
      (riccatiEpsilon a a' b c d d' f g μ₀ μ₀' μ₁ αinit βinit δinit εinit)
      (nhdsWithin 0 {0}ᶜ) (nhds εinit) := by
    have h1 := (tendsto_const_nhds (x := εinit)).sub
      ((((tendsto_const_nhds (x := δinit)).add hε₀_lim).const_mul βinit).mul
        (hγ_inv.div_const 2))
    rw [show εinit - βinit * (δinit + -(g 0 / (2 * a 0))) * (0 / 2) = εinit by ring] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [riccatiEpsilon, div_eq_mul_inv, mul_inv_rev]
  have hκ_lim : Filter.Tendsto (riccatiKappa a a' b c d d' f g μ₀ μ₀' μ₁ αinit δinit κinit)
      (nhdsWithin 0 {0}ᶜ) (nhds κinit) := by
    have h1 := ((tendsto_const_nhds (x := κinit)).add hκ₀_lim).sub
      (((((tendsto_const_nhds (x := δinit)).add hε₀_lim).pow 2).mul (hγ_inv.div_const 4)))
    rw [show κinit + 0 - (δinit + -(g 0 / (2 * a 0))) ^ 2 * (0 / 4) = κinit by ring] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [riccatiKappa, div_eq_mul_inv, mul_inv_rev]
  exact ⟨hμ_lim, hα_lim, hβ_lim, hγ_lim, hδ_lim, hε_lim, hκ_lim⟩

/-! ### 5. Appendix 5.2: Explicit solution of the modified Riccati system -/

/-- Explicit solution `κ₂(t) = -log(∫_0^t h(s) ds + exp(-κ₂(0)))` on the positivity domain
`∫_0^t h(s) ds + exp(-κ₂(0)) > 0`. -/
def modifiedRiccatiKappa2 (h : ℝ → ℝ) (κ₂₀ t : ℝ) : ℝ :=
  -Real.log ((∫ s in (0 : ℝ)..t, h s) + Real.exp (-κ₂₀))

/-- Pointwise evaluation of `modifiedRiccatiKappa2`. -/
@[simp] theorem modifiedRiccatiKappa2_apply (h : ℝ → ℝ) (κ₂₀ t : ℝ) :
    modifiedRiccatiKappa2 h κ₂₀ t = -Real.log ((∫ s in (0 : ℝ)..t, h s) + Real.exp (-κ₂₀)) := by
  rfl

/-- Initial value `κ₂(0) = κ₂₀` of `modifiedRiccatiKappa2`. -/
theorem modifiedRiccatiKappa2_zero (h : ℝ → ℝ) (κ₂₀ : ℝ) :
    modifiedRiccatiKappa2 h κ₂₀ 0 = κ₂₀ := by
  simp [modifiedRiccatiKappa2]

/-- Explicit solution `κ₁(t) = κ(t) - κ₂(t)` for the modified Riccati system. -/
def modifiedRiccatiKappa1 (κ h : ℝ → ℝ) (κ₂₀ t : ℝ) : ℝ := κ t - modifiedRiccatiKappa2 h κ₂₀ t

/-- Pointwise evaluation of `modifiedRiccatiKappa1`. -/
@[simp] theorem modifiedRiccatiKappa1_apply (κ h : ℝ → ℝ) (κ₂₀ t : ℝ) :
    modifiedRiccatiKappa1 κ h κ₂₀ t = κ t - modifiedRiccatiKappa2 h κ₂₀ t := by rfl

/-- Initial value `κ₁(0) = κ(0) - κ₂(0)` of `modifiedRiccatiKappa1`. -/
theorem modifiedRiccatiKappa1_zero (κ h : ℝ → ℝ) (κ₂₀ : ℝ) :
    modifiedRiccatiKappa1 κ h κ₂₀ 0 = κ 0 - κ₂₀ := by
  simp [modifiedRiccatiKappa1]

/-- **Appendix Main Theorem (Modified Riccati)**: given an open convex interval `I` containing `0`,
a continuous coupling `h` on `I`, and a solution `(α, β, γ, δ, ε, κ)` of `IsRiccatiSystemOn` on
`S ⊆ I` where `∫_0^t h(s) ds + exp(-κ₂(0)) > 0`, `(α, β, γ, δ, ε, κ - κ₂, κ₂)` solves
`IsModifiedRiccatiSystemOn` on `S`. -/
theorem isModifiedRiccatiSystemOn_appendix
    {a b c f g h α β γ δ ε κ : ℝ → ℝ} {I S : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hh_cont : ContinuousOn h I)
    (hSI : S ⊆ I) (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (κ₂₀ : ℝ)
    (hpos : ∀ t ∈ S, 0 < (∫ s in (0 : ℝ)..t, h s) + Real.exp (-κ₂₀)) :
    IsModifiedRiccatiSystemOn a b c f g h α β γ δ ε
      (modifiedRiccatiKappa1 κ h κ₂₀) (modifiedRiccatiKappa2 h κ₂₀) S := by
  rw [isModifiedRiccatiSystemOn_iff_isRiccatiSystemOn]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rwa [show (fun t ↦ modifiedRiccatiKappa1 κ h κ₂₀ t + modifiedRiccatiKappa2 h κ₂₀ t) = κ from
      funext fun _ ↦ sub_add_cancel _ _]
  · have hint := ((hasDerivAt_integral_of_continuousOn hI hI_open h0 hh_cont
      (hSI ht)).hasDerivWithinAt (s := S)).add_const (Real.exp (-κ₂₀))
    refine ((Real.hasDerivAt_log (hpos t ht).ne').comp_hasDerivWithinAt t hint).neg.congr_deriv ?_
    have hexp : Real.exp (modifiedRiccatiKappa2 h κ₂₀ t) =
        ((∫ s in (0 : ℝ)..t, h s) + Real.exp (-κ₂₀))⁻¹ := by
      unfold modifiedRiccatiKappa2; rw [Real.exp_neg, Real.exp_log (hpos t ht)]
    rw [hexp]; ring

/-- Counterexample showing that the literal printed absolute-value formula
`κ₂(t) = -log |∫_0^t h(s) ds + exp(-κ₂(0))|` fails `dκ₂/dt = -h(t) exp(κ₂(t))` whenever
`∫_0^t h(s) ds + exp(-κ₂(0)) < 0` and `h(t) ≠ 0` (for instance `h ≡ -1, κ₂(0) = 0, t = 2`). -/
theorem not_hasDerivAt_modifiedRiccatiKappa2_abs_neg :
    let κ₂abs : ℝ → ℝ := fun t ↦ -Real.log |(-t : ℝ) + Real.exp 0|
    ¬ HasDerivAt κ₂abs (-(-1 : ℝ) * Real.exp (κ₂abs 2)) 2 := by
  intro κ₂abs hderiv
  have hev : κ₂abs =ᶠ[nhds 2] fun t : ℝ ↦ -Real.log (t - 1) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
    have hneg : -t + Real.exp 0 < 0 := by rw [Real.exp_zero]; linarith
    dsimp [κ₂abs]; rw [abs_of_neg hneg, Real.exp_zero]; ring_nf
  have hactual : HasDerivAt κ₂abs (-((2 - 1 : ℝ)⁻¹)) 2 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
    have hcomp : HasDerivAt (fun t : ℝ ↦ -Real.log (t - 1)) (-((2 - 1 : ℝ)⁻¹)) 2 :=
      ((Real.hasDerivAt_log (by norm_num : (2 - 1 : ℝ) ≠ 0)).comp (h := fun t : ℝ ↦ t - 1)
        2 hlin).neg.congr_deriv (by ring)
    exact hcomp.congr_of_eventuallyEq hev
  have heq := hderiv.unique hactual
  have hval : Real.exp (κ₂abs 2) = 1 := by
    dsimp [κ₂abs]; rw [Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hval] at heq; norm_num at heq

end Papers.arxiv_2406_17690
