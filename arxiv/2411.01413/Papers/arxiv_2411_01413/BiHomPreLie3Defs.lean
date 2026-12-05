module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.DirectSum.GradedExtension
public import Papers.arxiv_2411_01413.BiHomLie3Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# 3-BiHom-Pre-Lie Color Algebras, Sub-Adjacent Algebras, Morphisms, and Yau Twisting

Formalization of `3`-BiHom-pre-Lie color algebras `(g, {·,·,·}, ε, α, β)`, the
`3`-BiHom-`ε`-commutator `[x, y, z]^C`, specialization predicates (`IsPreLie3Color`,
`IsHomPreLie3Color`), the sub-adjacent multiplicative `3`-BiHom-Lie color algebra `g^c`
(Proposition `\label{pro:subadj}`), weak and full morphisms of `3`-BiHom-pre-Lie color algebras,
and untwisted `3`-pre-Lie color algebras and Yau twisting (`ofPreLie3Twist`, Theorem
`\label{3-BiH-pre-Lie-twis-thm}`) from Section 4 of Othmen Ncib and Sergei Silvestrov
(`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.preLie3Commutator` (`preLie3Commutator_of_mem`,
  `preLie3Commutator_isEvenTrilinear`).
- `Papers.arxiv_2411_01413.BiHomPreLie3ColorAlg` (`ext`, `commutator`, `commutator_of_mem`,
  `IsPreLie3Color`, `IsHomPreLie3Color`, `subAdjacent`, `subAdjacent_isMultiplicative`,
  `subAdjacent_isRegular`).
- `Papers.arxiv_2411_01413.IsWeakBiHomPreLie3Hom`,
  `Papers.arxiv_2411_01413.IsBiHomPreLie3Hom` (`isBiHomPreLie3Hom_id`, `comp`,
  `toSubAdjacentHom`).
- `Papers.arxiv_2411_01413.PreLie3ColorAlg`,
  `Papers.arxiv_2411_01413.BiHomPreLie3ColorAlg.ofPreLie3Twist` (`_brace`, `_alpha`, `_beta`,
  `_commutator`).

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 852–990):
  - Definition (lines 852–873), `\eqref{3-BiHom-pre-Lie-color1}`–`\eqref{3-BiHom-pre-Lie-color4}`,
    `\eqref{eq:3cc}`, Remark (lines 874–876): `BiHomPreLie3ColorAlg`, `preLie3Commutator`,
    `IsPreLie3Color`, `IsHomPreLie3Color`.
  - Proposition `\label{pro:subadj}` (lines 877–944): `BiHomPreLie3ColorAlg.subAdjacent`,
    `subAdjacent_isMultiplicative`.
  - Morphism Definition (lines 945–953): `IsWeakBiHomPreLie3Hom`, `IsBiHomPreLie3Hom`.
  - Theorem `\label{3-BiH-pre-Lie-twis-thm}` (lines 954–990): `PreLie3ColorAlg`,
    `BiHomPreLie3ColorAlg.ofPreLie3Twist`.

## Formalization notes

- **Statement discrepancy in `\eqref{3-BiHom-pre-Lie-color3}` and `\eqref{3-BiHom-pre-Lie-color4}`
  (`main.tex` lines 858–866)**: Line 860 writes `ε(x₁, x₄ + x₅)`, line 861 writes
  `ε(x₁ + x₂, x₄ + x₅)`, and line 865 writes `ε(x₁, x₄ + x₅)` — the exact same reversed argument
  order as `\eqref{cond-rep-3-BiHom-Lie3}`–`\eqref{cond-rep-3-BiHom-Lie4}` (`main.tex` lines
  459–463).
  Both the sub-adjacent `3`-BiHom-Lie color algebra `g^c` (Proposition `\label{pro:subadj}`) and the
  Kupershmidt-induced `3`-BiHom-pre-Lie color algebra (Theorem `\label{3-BiH-pre-Lie-idu-Kup}`)
  require `ε(x₄ + x₅, x₁)`, `ε(x₄ + x₅, x₁ + x₂)`, and `ε(x₄ + x₅, x₁)` respectively (which agree
  with the literal formulas whenever `ε` is symmetric); see `BiHomPreLie3Counterexamples` for the
  explicit counterexample over a non-symmetric `ε`. Also:
  - Definition (lines 852–873) uses `α⁻¹` and `β⁻¹` in `\eqref{eq:3cc}` while omitting the implicit
    bijectivity of `α, β` from the tuple header (and assumes `α, β` even in proofs).
  - Definition (lines 945–953) writes "`3`-BiHom-Lie color algebras" instead of
    "`3`-BiHom-pre-Lie color algebras" while using the pre-Lie brace `{·,·,·}`.
  - The proof of Proposition `\label{pro:subadj}` contains intermediate typos: lines 899, 902, 916,
    918, 920 write `β³ α⁻¹` instead of `β α⁻¹`, line 909 inserts a stray `(-1)^{|x₂||x₃|}`, and
    line 915 writes `ε(x₁ + x₂ + x₄, x₃ + x₅)` instead of `ε(x₁ + x₂, x₃ + x₅)`.
  - Theorem `\label{3-BiH-pre-Lie-twis-thm}` proof line 961 cites
    `Theorem \ref{thm-twist-assoc-color}` (BiHom-associative twisting) instead of the `3`-BiHom-Lie
    twisting theorem.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

private lemma eps_swap_inv_pl {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ε : CommutationFactor Γ R) (x y : Γ) : ε x y = (ε y x)⁻¹ :=
  (ε.inv_eq_swap y x).symm

private lemma units_inv_cancel_left_pl {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * ((u⁻¹ : Rˣ) * x) = x := by
  rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma inv_mem_pl {R Γ M : Type*} [CommRing R] [DecidableEq Γ]
    [AddCommGroup M] [Module R M] {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    (f : M →ₗ[R] M) (hf : IsEvenLinear ℳ ℳ f) (hbij : Function.Bijective f)
    {a : Γ} {x : M} (hx : x ∈ ℳ a) : (LinearEquiv.ofBijective f hbij).symm x ∈ ℳ a :=
  hf.symm_of_linearEquiv (e := LinearEquiv.ofBijective f hbij) hx

private lemma neg_units_smul_pl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : Rˣ) (x : M) : (-u) • x = -(u • x) := by
  rw [Units.smul_def, Units.val_neg, neg_smul, Units.smul_def]

private lemma smul_units_mul_toMul_pl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u v : Rˣ) (x : M) :
    (u * v) • x = (Additive.toMul (Additive.ofMul u + Additive.ofMul v)) • x := rfl

private lemma add2_smul_comb {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {xL yL x1 y1 x2 y2 x3 y3 : M} {c1 c2 c3 : Rˣ}
    (hx : xL = c1 • x1 - c2 • x2 + c3 • x3)
    (hy : yL = c1 • y1 - c2 • y2 + c3 • y3) :
    xL + yL =
      c1 • (x1 + y1) - c2 • (x2 + y2) + c3 • (x3 + y3) := by
  rw [hx, hy]
  simp only [smul_add]
  abel

/-! ### 1. The 3-BiHom-`ε`-commutator and 3-BiHom-pre-Lie color algebras -/

section Definitions

variable {R Γ g g' g'' : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup g'] [Module R g'] [AddCommGroup g''] [Module R g'']

section Commutator

variable [DecidableEq Γ] (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
  (ε : CommutationFactor Γ R)

/-- The `3`-BiHom-`ε`-commutator (`\eqref{eq:3cc}`, `main.tex` line 870) associated to a trilinear
operation `brace` and bijective twisting maps `α, β`:
`[x, y, z]^C = {x, y, z} - ε(b, c) • {x, β(α⁻¹ z), α(β⁻¹ y)} +
ε(a, b + c) • {y, β(α⁻¹ z), α(β⁻¹ x)}` for `x ∈ 𝒢 a`, `y ∈ 𝒢 b`, `z ∈ 𝒢 c`. -/
noncomputable def preLie3Commutator (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g)
    (α β : g →ₗ[R] g) (hα : Function.Bijective α) (hβ : Function.Bijective β) :
    g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  let eα := LinearEquiv.ofBijective α hα
  let eβ := LinearEquiv.ofBijective β hβ
  let β_αinv : g →ₗ[R] g := β.comp eα.symm.toLinearMap
  let α_βinv : g →ₗ[R] g := α.comp eβ.symm.toLinearMap
  let term2_raw : g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
    LinearMap.mk₂ R
      (fun x y ↦ (brace x).flip (α_βinv y) ∘ₗ β_αinv)
      (fun x₁ x₂ y ↦ by ext z; simp)
      (fun r x y ↦ by ext z; simp)
      (fun x y₁ y₂ ↦ by ext z; simp)
      (fun r x y ↦ by ext z; simp)
  let term3_raw : g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
    LinearMap.mk₂ R
      (fun x y ↦ (brace y).flip (α_βinv x) ∘ₗ β_αinv)
      (fun x₁ x₂ y ↦ by ext z; simp)
      (fun r x y ↦ by ext z; simp)
      (fun x y₁ y₂ ↦ by ext z; simp)
      (fun r x y ↦ by ext z; simp)
  brace -
    gradedTwist₃ 𝒢 𝒢 𝒢 (fun _ b c ↦ (ε b c : R)) term2_raw +
    gradedTwist₃ 𝒢 𝒢 𝒢 (fun a b c ↦ (ε a (b + c) : R)) term3_raw

/-- Evaluation of `preLie3Commutator` on homogeneous elements `x ∈ 𝒢 a`, `y ∈ 𝒢 b`, `z ∈ 𝒢 c`. -/
theorem preLie3Commutator_of_mem (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g)
    (α β : g →ₗ[R] g) (hα : Function.Bijective α) (hβ : Function.Bijective β)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    preLie3Commutator 𝒢 ε brace α β hα hβ x y z =
      brace x y z -
        ε b c • brace x (β ((LinearEquiv.ofBijective α hα).symm z))
          (α ((LinearEquiv.ofBijective β hβ).symm y)) +
        ε a (b + c) • brace y (β ((LinearEquiv.ofBijective α hα).symm z))
          (α ((LinearEquiv.ofBijective β hβ).symm x)) := by
  simp only [preLie3Commutator, LinearMap.add_apply, LinearMap.sub_apply,
    gradedTwist₃_of_mem 𝒢 𝒢 𝒢 _ _ hx hy hz, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, Units.smul_def]

/-- `preLie3Commutator` is an even trilinear map whenever `brace`, `α`, `β` are even. -/
theorem preLie3Commutator_isEvenTrilinear {brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g}
    {α β : g →ₗ[R] g} (hbrace : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 brace)
    (hα_even : IsEvenLinear 𝒢 𝒢 α) (hβ_even : IsEvenLinear 𝒢 𝒢 β)
    (hα : Function.Bijective α) (hβ : Function.Bijective β) :
    IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 (preLie3Commutator 𝒢 ε brace α β hα hβ) := by
  intro a b c x y z hx hy hz
  rw [preLie3Commutator_of_mem 𝒢 ε brace α β hα hβ hx hy hz]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (hbrace hx hy hz) ?_) ?_
  · rw [Units.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hmem := hbrace hx (hβ_even (inv_mem_pl α hα_even hα hz))
      (hα_even (inv_mem_pl β hβ_even hβ hy))
    rwa [show a + c + b = a + b + c by abel] at hmem
  · rw [Units.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hmem := hbrace hy (hβ_even (inv_mem_pl α hα_even hα hz))
      (hα_even (inv_mem_pl β hβ_even hβ hx))
    rwa [show b + c + a = a + b + c by abel] at hmem

end Commutator

/-- A `3`-BiHom-pre-Lie color algebra `(g, {·,·,·}, ε, α, β)` (`main.tex` Definition lines 852–873,
with bijective even commuting automorphisms `α, β` and repaired `ε`-signs in
`\eqref{3-BiHom-pre-Lie-color3}` and `\eqref{3-BiHom-pre-Lie-color4}`). -/
structure BiHomPreLie3ColorAlg [DecidableEq Γ] (𝒢 : Γ → Submodule R g)
    [DirectSum.Decomposition 𝒢] (ε : CommutationFactor Γ R) where
  /-- The ternary pre-Lie operation `{·, ·, ·}`. -/
  brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- First even twisting automorphism `α`. -/
  alpha : g →ₗ[R] g
  /-- Second even twisting automorphism `β`. -/
  beta : g →ₗ[R] g
  /-- Degree-zero homogeneity of `brace`. -/
  brace_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 brace
  /-- Degree-zero homogeneity of `alpha`. -/
  alpha_even : IsEvenLinear 𝒢 𝒢 alpha
  /-- Degree-zero homogeneity of `beta`. -/
  beta_even : IsEvenLinear 𝒢 𝒢 beta
  /-- Commutation of `alpha` and `beta`. -/
  comm : alpha.comp beta = beta.comp alpha
  /-- Bijectivity of `alpha` (required by `\eqref{eq:3cc}`). -/
  alpha_bijective : Function.Bijective alpha
  /-- Bijectivity of `beta` (required by `\eqref{eq:3cc}`). -/
  beta_bijective : Function.Bijective beta
  /-- Multiplicativity of `alpha` (`\eqref{3-BiHom-pre-Lie-color1}`). -/
  alpha_brace : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    alpha (brace x y z) = brace (alpha x) (alpha y) (alpha z)
  /-- Multiplicativity of `beta` (`\eqref{3-BiHom-pre-Lie-color1}`). -/
  beta_brace : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    beta (brace x y z) = brace (beta x) (beta y) (beta z)
  /-- BiHom-`ε`-skew-symmetry in the first two slots (`\eqref{3-BiHom-pre-Lie-color2}`). -/
  brace_skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    brace (beta x) (beta y) (alpha z) = -(ε a b • brace (beta y) (beta x) (alpha z))
  /-- First `3`-BiHom-pre-Lie identity (`\eqref{3-BiHom-pre-Lie-color3}`, repaired `ε`-order):
  `{αβ x₄, αβ x₅, {x₁, x₂, x₃}} =
     {[β x₄, β x₅, x₁]^C, β x₂, β x₃} +
     ε(a₄ + a₅, a₁) • {β x₁, [β x₄, β x₅, x₂]^C, β x₃} +
     ε(a₄ + a₅, a₁ + a₂) • {β x₁, β x₂, {α x₄, α x₅, x₃}}`. -/
  preLie_id1 : ∀ ⦃a₁ a₂ a₃ a₄ a₅ : Γ⦄ ⦃x₁ x₂ x₃ x₄ x₅ : g⦄,
    x₁ ∈ 𝒢 a₁ → x₂ ∈ 𝒢 a₂ → x₃ ∈ 𝒢 a₃ → x₄ ∈ 𝒢 a₄ → x₅ ∈ 𝒢 a₅ →
    brace (alpha (beta x₄)) (alpha (beta x₅)) (brace x₁ x₂ x₃) =
      brace (preLie3Commutator 𝒢 ε brace alpha beta alpha_bijective beta_bijective
          (beta x₄) (beta x₅) x₁) (beta x₂) (beta x₃) +
        ε (a₄ + a₅) a₁ • brace (beta x₁)
          (preLie3Commutator 𝒢 ε brace alpha beta alpha_bijective beta_bijective
            (beta x₄) (beta x₅) x₂) (beta x₃) +
        ε (a₄ + a₅) (a₁ + a₂) • brace (beta x₁) (beta x₂)
          (brace (alpha x₄) (alpha x₅) x₃)
  /-- Second `3`-BiHom-pre-Lie identity (`\eqref{3-BiHom-pre-Lie-color4}`, repaired `ε`-order):
  `{[β x₄, β x₅, x₁]^C, β x₂, β x₃} =
     ε(a₄, a₅ + a₁) • {αβ x₅, β x₁, {α x₄, x₂, x₃}} +
     ε(a₄ + a₅, a₁) • {β x₁, αβ x₄, {α x₅, x₂, x₃}} +
     {αβ x₄, αβ x₅, {x₁, x₂, x₃}}`. -/
  preLie_id2 : ∀ ⦃a₁ a₂ a₃ a₄ a₅ : Γ⦄ ⦃x₁ x₂ x₃ x₄ x₅ : g⦄,
    x₁ ∈ 𝒢 a₁ → x₂ ∈ 𝒢 a₂ → x₃ ∈ 𝒢 a₃ → x₄ ∈ 𝒢 a₄ → x₅ ∈ 𝒢 a₅ →
    brace (preLie3Commutator 𝒢 ε brace alpha beta alpha_bijective beta_bijective
        (beta x₄) (beta x₅) x₁) (beta x₂) (beta x₃) =
      ε a₄ (a₅ + a₁) • brace (alpha (beta x₅)) (beta x₁) (brace (alpha x₄) x₂ x₃) +
        ε (a₄ + a₅) a₁ • brace (beta x₁) (alpha (beta x₄)) (brace (alpha x₅) x₂ x₃) +
        brace (alpha (beta x₄)) (alpha (beta x₅)) (brace x₁ x₂ x₃)

namespace BiHomPreLie3ColorAlg

variable [DecidableEq Γ] {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢]
  {ε : CommutationFactor Γ R}

/-- Extensionality for `BiHomPreLie3ColorAlg`. -/
@[ext]
theorem ext {A₁ A₂ : BiHomPreLie3ColorAlg 𝒢 ε}
    (hbr : A₁.brace = A₂.brace) (hα : A₁.alpha = A₂.alpha) (hβ : A₁.beta = A₂.beta) :
    A₁ = A₂ := by
  cases A₁; cases A₂; cases hbr; cases hα; cases hβ; rfl

/-- Pointwise commutation `α(β x) = β(α x)`. -/
theorem alpha_beta_comm (A : BiHomPreLie3ColorAlg 𝒢 ε) (x : g) :
    A.alpha (A.beta x) = A.beta (A.alpha x) :=
  LinearMap.congr_fun A.comm x

/-- The `3`-BiHom-`ε`-commutator `[·, ·, ·]^C` of `A`. -/
noncomputable def commutator (A : BiHomPreLie3ColorAlg 𝒢 ε) : g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  preLie3Commutator 𝒢 ε A.brace A.alpha A.beta A.alpha_bijective A.beta_bijective

/-- Evaluation of `A.commutator` on homogeneous elements. -/
theorem commutator_of_mem (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.commutator x y z =
      A.brace x y z -
        ε b c • A.brace x (A.beta ((LinearEquiv.ofBijective A.alpha A.alpha_bijective).symm z))
          (A.alpha ((LinearEquiv.ofBijective A.beta A.beta_bijective).symm y)) +
        ε a (b + c) • A.brace y
          (A.beta ((LinearEquiv.ofBijective A.alpha A.alpha_bijective).symm z))
          (A.alpha ((LinearEquiv.ofBijective A.beta A.beta_bijective).symm x)) :=
  preLie3Commutator_of_mem 𝒢 ε A.brace A.alpha A.beta A.alpha_bijective A.beta_bijective hx hy hz

/-- `A.commutator` is an even trilinear map. -/
theorem commutator_even (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 A.commutator :=
  preLie3Commutator_isEvenTrilinear 𝒢 ε A.brace_even A.alpha_even A.beta_even
    A.alpha_bijective A.beta_bijective

/-- `A.brace` is `ε`-skew-symmetric in the first two slots on all homogeneous triples (since `α` and
`β` are bijective even endomorphisms). -/
theorem brace_skew_12_general (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.brace x y z = -(ε a b • A.brace y x z) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta A.beta_bijective
  have hαz : A.alpha (eα.symm z) = z := eα.apply_symm_apply z
  have hβx : A.beta (eβ.symm x) = x := eβ.apply_symm_apply x
  have hβy : A.beta (eβ.symm y) = y := eβ.apply_symm_apply y
  have h := A.brace_skew_12 (inv_mem_pl A.beta A.beta_even A.beta_bijective hx)
    (inv_mem_pl A.beta A.beta_even A.beta_bijective hy)
    (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective hz)
  dsimp only [eα, eβ] at hαz hβx hβy
  simpa only [hαz, hβx, hβy] using h

/-- Evaluation of `A.commutator` on `(β x, β y, α z)` clears both `α⁻¹` and `β⁻¹`. -/
theorem commutator_beta_beta_alpha (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.commutator (A.beta x) (A.beta y) (A.alpha z) =
      A.brace (A.beta x) (A.beta y) (A.alpha z) -
        ε b c • A.brace (A.beta x) (A.beta z) (A.alpha y) +
        ε a (b + c) • A.brace (A.beta y) (A.beta z) (A.alpha x) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta A.beta_bijective
  rw [A.commutator_of_mem (A.beta_even hx) (A.beta_even hy) (A.alpha_even hz)]
  have hαz : eα.symm (A.alpha z) = z := eα.symm_apply_apply z
  have hβy : eβ.symm (A.beta y) = y := eβ.symm_apply_apply y
  have hβx : eβ.symm (A.beta x) = x := eβ.symm_apply_apply x
  dsimp only [eα, eβ] at hαz hβy hβx
  rw [hαz, hβy, hβx]

/-- `A.alpha` preserves `A.commutator`. -/
theorem alpha_commutator (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.alpha (A.commutator x y z) = A.commutator (A.alpha x) (A.alpha y) (A.alpha z) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta A.beta_bijective
  have hα_apply : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hβ_apply : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
  have hα_eαs : ∀ s, A.alpha (eα.symm s) = eα.symm (A.alpha s) := fun s ↦ by
    apply A.alpha_bijective.1
    rw [hα_apply, hα_apply]
  have hα_eβs : ∀ s, A.alpha (eβ.symm s) = eβ.symm (A.alpha s) := fun s ↦ by
    apply A.beta_bijective.1
    rw [← A.alpha_beta_comm, hβ_apply, hβ_apply]
  have hz' := A.beta_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective hz)
  have hy' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hy)
  have hx' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hx)
  rw [A.commutator_of_mem hx hy hz,
    A.commutator_of_mem (A.alpha_even hx) (A.alpha_even hy) (A.alpha_even hz)]
  simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
    A.alpha_brace hx hy hz, A.alpha_brace hx hz' hy', A.alpha_brace hy hz' hx']
  dsimp only [eα, eβ] at hα_eαs hα_eβs
  rw [A.alpha_beta_comm, hα_eαs z, hα_eβs y, hα_eβs x]

/-- `A.beta` preserves `A.commutator`. -/
theorem beta_commutator (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.beta (A.commutator x y z) = A.commutator (A.beta x) (A.beta y) (A.beta z) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta A.beta_bijective
  have hα_apply : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hβ_apply : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
  have hβ_eαs : ∀ s, A.beta (eα.symm s) = eα.symm (A.beta s) := fun s ↦ by
    apply A.alpha_bijective.1
    rw [A.alpha_beta_comm, hα_apply, hα_apply]
  have hβ_eβs : ∀ s, A.beta (eβ.symm s) = eβ.symm (A.beta s) := fun s ↦ by
    apply A.beta_bijective.1
    rw [hβ_apply, hβ_apply]
  have hz' := A.beta_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective hz)
  have hy' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hy)
  have hx' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hx)
  rw [A.commutator_of_mem hx hy hz,
    A.commutator_of_mem (A.beta_even hx) (A.beta_even hy) (A.beta_even hz)]
  simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
    A.beta_brace hx hy hz, A.beta_brace hx hz' hy', A.beta_brace hy hz' hx']
  dsimp only [eα, eβ] at hβ_eαs hβ_eβs
  rw [← A.alpha_beta_comm, ← A.alpha_beta_comm, hβ_eαs z, hβ_eβs y, hβ_eβs x]

/-- When `ε` is symmetric, `preLie_id1` agrees with the literal `ε`-order of
`\eqref{3-BiHom-pre-Lie-color3}`. -/
theorem preLie_id1_of_isSymmetric (A : BiHomPreLie3ColorAlg 𝒢 ε) (hsym : ε.IsSymmetric)
    {a₁ a₂ a₃ a₄ a₅ : Γ} {x₁ x₂ x₃ x₄ x₅ : g}
    (hx₁ : x₁ ∈ 𝒢 a₁) (hx₂ : x₂ ∈ 𝒢 a₂) (hx₃ : x₃ ∈ 𝒢 a₃) (hx₄ : x₄ ∈ 𝒢 a₄) (hx₅ : x₅ ∈ 𝒢 a₅) :
    A.brace (A.alpha (A.beta x₄)) (A.alpha (A.beta x₅)) (A.brace x₁ x₂ x₃) =
      A.brace (A.commutator (A.beta x₄) (A.beta x₅) x₁) (A.beta x₂) (A.beta x₃) +
        ε a₁ (a₄ + a₅) • A.brace (A.beta x₁)
          (A.commutator (A.beta x₄) (A.beta x₅) x₂) (A.beta x₃) +
        ε (a₁ + a₂) (a₄ + a₅) • A.brace (A.beta x₁) (A.beta x₂)
          (A.brace (A.alpha x₄) (A.alpha x₅) x₃) := by
  rw [hsym a₁ (a₄ + a₅), hsym (a₁ + a₂) (a₄ + a₅)]
  exact A.preLie_id1 hx₁ hx₂ hx₃ hx₄ hx₅

/-- When `ε` is symmetric, `preLie_id2` agrees with the literal `ε`-order of
`\eqref{3-BiHom-pre-Lie-color4}`. -/
theorem preLie_id2_of_isSymmetric (A : BiHomPreLie3ColorAlg 𝒢 ε) (hsym : ε.IsSymmetric)
    {a₁ a₂ a₃ a₄ a₅ : Γ} {x₁ x₂ x₃ x₄ x₅ : g}
    (hx₁ : x₁ ∈ 𝒢 a₁) (hx₂ : x₂ ∈ 𝒢 a₂) (hx₃ : x₃ ∈ 𝒢 a₃) (hx₄ : x₄ ∈ 𝒢 a₄) (hx₅ : x₅ ∈ 𝒢 a₅) :
    A.brace (A.commutator (A.beta x₄) (A.beta x₅) x₁) (A.beta x₂) (A.beta x₃) =
      ε a₄ (a₅ + a₁) • A.brace (A.alpha (A.beta x₅)) (A.beta x₁) (A.brace (A.alpha x₄) x₂ x₃) +
        ε a₁ (a₄ + a₅) • A.brace (A.beta x₁) (A.alpha (A.beta x₄)) (A.brace (A.alpha x₅) x₂ x₃) +
        A.brace (A.alpha (A.beta x₄)) (A.alpha (A.beta x₅)) (A.brace x₁ x₂ x₃) := by
  rw [hsym a₁ (a₄ + a₅)]
  exact A.preLie_id2 hx₁ hx₂ hx₃ hx₄ hx₅

/-- `A` recovers a `3`-pre-Lie color algebra when `α = β = id` (`main.tex` Remark line 875). -/
def IsPreLie3Color (A : BiHomPreLie3ColorAlg 𝒢 ε) : Prop :=
  A.alpha = LinearMap.id ∧ A.beta = LinearMap.id

@[simp, grind =]
theorem isPreLie3Color_iff (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.IsPreLie3Color ↔ A.alpha = LinearMap.id ∧ A.beta = LinearMap.id := Iff.rfl

/-- `A` recovers a `3`-Hom-pre-Lie color algebra when `α = β` (`main.tex` Remark line 875;
surjectivity is already implied by `alpha_bijective`). -/
def IsHomPreLie3Color (A : BiHomPreLie3ColorAlg 𝒢 ε) : Prop :=
  A.alpha = A.beta

@[simp, grind =]
theorem isHomPreLie3Color_iff (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.IsHomPreLie3Color ↔ A.alpha = A.beta := Iff.rfl

/-! ### 2. Sub-adjacent 3-BiHom-Lie color algebra `g^c` (Proposition `\label{pro:subadj}`) -/

/-- `A.commutator` is BiHom-`ε`-skew-symmetric in the first two slots. -/
theorem subAdjacent_skew_12 (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.commutator (A.beta x) (A.beta y) (A.alpha z) =
      -(ε a b • A.commutator (A.beta y) (A.beta x) (A.alpha z)) := by
  rw [A.commutator_beta_beta_alpha hx hy hz, A.commutator_beta_beta_alpha hy hx hz,
    A.brace_skew_12 hx hy hz, ε.map_add_right a b c, ε.map_add_right b a c]
  simp only [smul_add, smul_sub, neg_add, neg_sub, smul_smul]
  have hc1 : ε a b * (ε b a * ε b c) = ε b c := by
    rw [← mul_assoc, ε.mul_swap, one_mul]
  rw [hc1]
  abel

/-- `A.commutator` is BiHom-`ε`-skew-symmetric in the last two slots. -/
theorem subAdjacent_skew_23 (A : BiHomPreLie3ColorAlg 𝒢 ε) {a b c : Γ} {x y z : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.commutator (A.beta x) (A.beta y) (A.alpha z) =
      -(ε b c • A.commutator (A.beta x) (A.beta z) (A.alpha y)) := by
  rw [A.commutator_beta_beta_alpha hx hy hz, A.commutator_beta_beta_alpha hx hz hy,
    A.brace_skew_12 hy hz hx, ε.map_add_right a b c, ε.map_add_right a c b]
  simp only [smul_add, smul_sub, smul_neg, neg_add, neg_sub, smul_smul]
  have hc1 : ε b c * ε c b = 1 := ε.mul_swap b c
  have hc2 : ε b c * (ε a c * ε a b) = ε a b * ε a c * ε b c := by
    simp only [mul_assoc, mul_comm]
  rw [hc1, one_smul, hc2]

private lemma subAdjacent_step2 (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {p₁ p₂ p₃ p₄ p₅ : Γ} {v₁ v₂ v₃ v₄ v₅ : g}
    (hv₁ : v₁ ∈ 𝒢 p₁) (hv₂ : v₂ ∈ 𝒢 p₂) (hv₃ : v₃ ∈ 𝒢 p₃) (hv₄ : v₄ ∈ 𝒢 p₄) (hv₅ : v₅ ∈ 𝒢 p₅) :
    let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
    A.brace (A.commutator (A.beta (eα.symm (A.beta v₄))) (A.beta (eα.symm (A.beta v₅)))
        (A.beta v₁)) (A.beta (A.beta v₂)) (A.alpha (A.beta v₃)) =
      ε p₄ (p₅ + p₁) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₁))
          (A.brace (A.beta v₄) (A.beta v₂) (A.alpha v₃)) +
        ε (p₄ + p₅) p₁ • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₄))
          (A.brace (A.beta v₅) (A.beta v₂) (A.alpha v₃)) +
        A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
          (A.brace (A.beta v₁) (A.beta v₂) (A.alpha v₃)) := by
  intro eα
  have hα_s : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hαβ : ∀ s, A.alpha (A.beta (eα.symm (A.beta s))) = A.beta (A.beta s) := fun s ↦ by
    rw [A.alpha_beta_comm, hα_s]
  have h2 := A.preLie_id2 (A.beta_even hv₁) (A.beta_even hv₂) (A.alpha_even hv₃)
    (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄))
    (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₅))
  dsimp only [eα] at hαβ hα_s ⊢
  change A.brace (A.commutator _ _ _) _ _ = _ at h2
  rw [hαβ v₄, hαβ v₅, hα_s, hα_s, ← A.alpha_beta_comm v₃] at h2
  exact h2

private lemma subAdjacent_step2_flip (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {p₁ p₂ p₃ p₄ p₅ : Γ} {v₁ v₂ v₃ v₄ v₅ : g}
    (hv₁ : v₁ ∈ 𝒢 p₁) (hv₂ : v₂ ∈ 𝒢 p₂) (hv₃ : v₃ ∈ 𝒢 p₃) (hv₄ : v₄ ∈ 𝒢 p₄) (hv₅ : v₅ ∈ 𝒢 p₅) :
    let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
    A.brace (A.beta (A.beta v₂))
        (A.commutator (A.beta (eα.symm (A.beta v₄))) (A.beta (eα.symm (A.beta v₅))) (A.beta v₁))
        (A.alpha (A.beta v₃)) =
      -(ε p₂ (p₄ + p₅ + p₁) •
        (ε p₄ (p₅ + p₁) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₁))
            (A.brace (A.beta v₄) (A.beta v₂) (A.alpha v₃)) +
          ε (p₄ + p₅) p₁ • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₄))
            (A.brace (A.beta v₅) (A.beta v₂) (A.alpha v₃)) +
          A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
            (A.brace (A.beta v₁) (A.beta v₂) (A.alpha v₃)))) := by
  intro eα
  have hc_mem : A.commutator (A.beta (eα.symm (A.beta v₄)))
      (A.beta (eα.symm (A.beta v₅))) (A.beta v₁) ∈ 𝒢 (p₄ + p₅ + p₁) :=
    A.commutator_even
      (A.beta_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄)))
      (A.beta_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₅)))
      (A.beta_even hv₁)
  rw [A.brace_skew_12_general (A.beta_even (A.beta_even hv₂)) hc_mem
    (A.alpha_even (A.beta_even hv₃))]
  exact congrArg (fun w ↦ -(ε p₂ (p₄ + p₅ + p₁) • w)) (subAdjacent_step2 A hv₁ hv₂ hv₃ hv₄ hv₅)

private lemma subAdjacent_double_brace_rel (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {p₁ p₂ p₃ p₄ p₅ : Γ} {v₁ v₂ v₃ v₄ v₅ : g}
    (hv₁ : v₁ ∈ 𝒢 p₁) (hv₂ : v₂ ∈ 𝒢 p₂) (hv₃ : v₃ ∈ 𝒢 p₃) (hv₄ : v₄ ∈ 𝒢 p₄) (hv₅ : v₅ ∈ 𝒢 p₅) :
    A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
        (A.brace (A.beta v₄) (A.beta v₅) (A.alpha v₃)) =
      ε (p₁ + p₂) (p₄ + p₅) • (
        -(ε p₄ (p₅ + p₁) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₁))
            (A.brace (A.beta v₄) (A.beta v₂) (A.alpha v₃))) -
        ε (p₄ + p₅) p₁ • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₄))
          (A.brace (A.beta v₅) (A.beta v₂) (A.alpha v₃)) +
        (ε (p₄ + p₅) p₁ * ε p₁ (p₄ + p₅ + p₂)) • (
          ε p₄ (p₅ + p₂) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₂))
              (A.brace (A.beta v₄) (A.beta v₁) (A.alpha v₃)) +
          ε (p₄ + p₅) p₂ • A.brace (A.beta (A.beta v₂)) (A.beta (A.beta v₄))
              (A.brace (A.beta v₅) (A.beta v₁) (A.alpha v₃)) +
          A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
              (A.brace (A.beta v₂) (A.beta v₁) (A.alpha v₃)))) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  have hα_s : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hαβ : ∀ s, A.alpha (A.beta (eα.symm (A.beta s))) = A.beta (A.beta s) := fun s ↦ by
    rw [A.alpha_beta_comm, hα_s]
  have h1 := A.preLie_id1 (A.beta_even hv₁) (A.beta_even hv₂) (A.alpha_even hv₃)
    (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄))
    (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₅))
  dsimp only [eα] at hαβ hα_s
  change A.brace _ _ _ = A.brace (A.commutator _ _ _) _ _ +
    ε (p₄ + p₅) p₁ • A.brace _ (A.commutator _ _ _) _ + _ at h1
  rw [hαβ v₄, hαβ v₅, hα_s, hα_s, ← A.alpha_beta_comm v₃] at h1
  have hs2 := subAdjacent_step2 A hv₁ hv₂ hv₃ hv₄ hv₅
  have hs2f := subAdjacent_step2_flip A hv₂ hv₁ hv₃ hv₄ hv₅
  dsimp only at hs2 hs2f
  rw [hs2, hs2f, smul_neg, smul_smul] at h1
  -- Solve `h1` for `ε (p₄ + p₅) (p₁ + p₂) • LHS`:
  have hcancel :
      ε (p₄ + p₅) (p₁ + p₂) • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
          (A.brace (A.beta v₄) (A.beta v₅) (A.alpha v₃)) =
        -(ε p₄ (p₅ + p₁) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₁))
            (A.brace (A.beta v₄) (A.beta v₂) (A.alpha v₃))) -
          ε (p₄ + p₅) p₁ • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₄))
            (A.brace (A.beta v₅) (A.beta v₂) (A.alpha v₃)) +
          (ε (p₄ + p₅) p₁ * ε p₁ (p₄ + p₅ + p₂)) • (
            ε p₄ (p₅ + p₂) • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₂))
                (A.brace (A.beta v₄) (A.beta v₁) (A.alpha v₃)) +
            ε (p₄ + p₅) p₂ • A.brace (A.beta (A.beta v₂)) (A.beta (A.beta v₄))
                (A.brace (A.beta v₅) (A.beta v₁) (A.alpha v₃)) +
            A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
                (A.brace (A.beta v₂) (A.beta v₁) (A.alpha v₃))) := by
    have hzero := sub_eq_zero.mpr h1
    calc ε (p₄ + p₅) (p₁ + p₂) • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
            (A.brace (A.beta v₄) (A.beta v₅) (A.alpha v₃))
        = ε (p₄ + p₅) (p₁ + p₂) • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
            (A.brace (A.beta v₄) (A.beta v₅) (A.alpha v₃)) + 0 := (add_zero _).symm
      _ = _ := by rw [← hzero]; abel
  have hmul := congrArg (fun w ↦ ε (p₁ + p₂) (p₄ + p₅) • w) hcancel
  simpa only [smul_smul, ε.mul_swap, one_smul] using hmul

private lemma subAdjacent_outer_commutator_expand (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {p₁ p₂ p₃ p₄ p₅ : Γ} {v₁ v₂ v₃ v₄ v₅ : g}
    (hv₁ : v₁ ∈ 𝒢 p₁) (hv₂ : v₂ ∈ 𝒢 p₂) (hv₃ : v₃ ∈ 𝒢 p₃) (hv₄ : v₄ ∈ 𝒢 p₄) (hv₅ : v₅ ∈ 𝒢 p₅) :
    A.commutator (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
        (A.commutator (A.beta v₃) (A.beta v₄) (A.alpha v₅)) =
      (A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
          (A.brace (A.beta v₃) (A.beta v₄) (A.alpha v₅)) -
        ε p₄ p₅ • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
          (A.brace (A.beta v₃) (A.beta v₅) (A.alpha v₄)) +
        ε p₃ (p₄ + p₅) • A.brace (A.beta (A.beta v₁)) (A.beta (A.beta v₂))
          (A.brace (A.beta v₄) (A.beta v₅) (A.alpha v₃))) +
      ((ε p₂ (p₃ + p₄ + p₅) * ε p₁ (p₃ + p₄ + p₅)) • (
          ε p₃ (p₄ + p₅) • A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
            (A.brace (A.beta v₃) (A.beta v₁) (A.alpha v₂)) +
          ε (p₃ + p₄) p₅ • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₃))
            (A.brace (A.beta v₄) (A.beta v₁) (A.alpha v₂)) +
          A.brace (A.beta (A.beta v₃)) (A.beta (A.beta v₄))
            (A.brace (A.beta v₅) (A.beta v₁) (A.alpha v₂))) -
        (ε p₁ (p₂ + (p₃ + p₄ + p₅)) * ε p₂ (p₃ + p₄ + p₅)) • (
          ε p₃ (p₄ + p₅) • A.brace (A.beta (A.beta v₄)) (A.beta (A.beta v₅))
            (A.brace (A.beta v₃) (A.beta v₂) (A.alpha v₁)) +
          ε (p₃ + p₄) p₅ • A.brace (A.beta (A.beta v₅)) (A.beta (A.beta v₃))
            (A.brace (A.beta v₄) (A.beta v₂) (A.alpha v₁)) +
          A.brace (A.beta (A.beta v₃)) (A.beta (A.beta v₄))
            (A.brace (A.beta v₅) (A.beta v₂) (A.alpha v₁)))) := by
  let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
  have hα_s : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hα_inv_comm :
      A.commutator (A.beta v₃) (A.beta v₄) (A.alpha v₅) =
        A.alpha (A.commutator (eα.symm (A.beta v₃)) (eα.symm (A.beta v₄)) v₅) := by
    rw [A.alpha_commutator (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₃))
      (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄)) hv₅, hα_s, hα_s]
  have hcomm_mem : A.commutator (eα.symm (A.beta v₃)) (eα.symm (A.beta v₄)) v₅ ∈
      𝒢 (p₃ + p₄ + p₅) :=
    A.commutator_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₃))
      (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄)) hv₅
  have hβ_c : A.beta (A.commutator (eα.symm (A.beta v₃)) (eα.symm (A.beta v₄)) v₅) =
      A.commutator (A.beta (eα.symm (A.beta v₃))) (A.beta (eα.symm (A.beta v₄))) (A.beta v₅) :=
    A.beta_commutator (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₃))
      (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective (A.beta_even hv₄)) hv₅
  rw [hα_inv_comm,
    A.commutator_beta_beta_alpha (A.beta_even hv₁) (A.beta_even hv₂) hcomm_mem,
    ← hα_inv_comm, hβ_c, A.commutator_beta_beta_alpha hv₃ hv₄ hv₅]
  have hf1 := subAdjacent_step2_flip A hv₅ hv₁ hv₂ hv₃ hv₄
  have hf2 := subAdjacent_step2_flip A hv₅ hv₂ hv₁ hv₃ hv₄
  dsimp only [eα] at hf1 hf2 ⊢
  rw [hf1, hf2, map_add, map_sub, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  simp only [smul_add, smul_neg, neg_add, smul_smul, ε.map_add_left, ε.map_add_right,
    Units.smul_def, Units.val_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  module

private lemma subAdjacent_outer_lhs_expand (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    A.commutator (A.beta (A.beta x)) (A.beta (A.beta y))
        (A.commutator (A.beta z) (A.beta u) (A.alpha v)) =
      (-(ε (a + b) (c + d) * ε c (d + a)) • P u x z y v +
      -(ε (a + b) (c + d) * ε (c + d) a) • P x z u y v +
      (-ε d e * -(ε (a + b) (c + e) * ε c (e + a))) • P v x z y u +
      (-ε d e * -(ε (a + b) (c + e) * ε (c + e) a)) • P x z v y u +
      (ε c (d + e) * -(ε (a + b) (d + e) * ε d (e + a))) • P v x u y z +
      (ε c (d + e) * -(ε (a + b) (d + e) * ε (d + e) a)) • P x u v y z) +
      (((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) * ε c (d + b)) • P u y z x v +
      ((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) * ε (c + d) b) • P y z u x v +
      (-ε d e * ((ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b))) * ε c (e + b))) •
        P v y z x u +
      (-ε d e * ((ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b))) * ε (c + e) b)) •
        P y z v x u +
      (ε c (d + e) * ((ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b))) * ε d (e + b))) •
        P v y u x z +
      (ε c (d + e) * ((ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b))) * ε (d + e) b)) •
        P y u v x z) +
      ((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) • P z u y x v +
      (-ε d e * (ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b)))) • P z v y x u +
      (ε c (d + e) * (ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b)))) • P u v y x z +
      ((ε b (c + d + e) * ε a (c + d + e)) * ε c (d + e)) • P u v z x y +
      ((ε b (c + d + e) * ε a (c + d + e)) * ε (c + d) e) • P v z u x y +
      (ε b (c + d + e) * ε a (c + d + e)) • P z u v x y +
      (-(ε a (b + (c + d + e)) * ε b (c + d + e)) * ε c (d + e)) • P u v z y x +
      (-(ε a (b + (c + d + e)) * ε b (c + d + e)) * ε (c + d) e) • P v z u y x +
      -(ε a (b + (c + d + e)) * ε b (c + d + e)) • P z u v y x)
  := by
  intro P
  rw [subAdjacent_outer_commutator_expand A hx hy hz hu hv,
    subAdjacent_double_brace_rel A hx hy hv hz hu,
    subAdjacent_double_brace_rel A hx hy hu hz hv,
    subAdjacent_double_brace_rel A hx hy hz hu hv]
  dsimp only [P]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, Units.smul_def, Units.val_mul,
    Units.val_neg]
  module

private lemma subAdjacent_outer_rhs1_split (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    A.commutator (A.beta (A.beta u)) (A.beta (A.beta v))
        (A.commutator (A.beta x) (A.beta y) (A.alpha z)) =
      (-((ε e (a + b + c) * ε d (a + b + c)) * ε (a + b) c * ε c a) • P x z y u v +
      ((ε e (a + b + c) * ε d (a + b + c)) * -(ε (a + b) (c + d) * ε c (d + a))) • P u x z y v +
      ((ε e (a + b + c) * ε d (a + b + c)) * -(ε (a + b) (c + d) * ε (c + d) a)) • P x z u y v +
      -(-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ε (a + b) c * ε c a) • P x z y v u +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * -(ε (a + b) (c + e) * ε c (e + a))) •
        P v x z y u +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * -(ε (a + b) (c + e) * ε (c + e) a)) •
        P x z v y u) +
      (((ε e (a + b + c) * ε d (a + b + c)) * ε a (b + c)) • P y z x u v +
      ((ε e (a + b + c) * ε d (a + b + c)) * ((ε (a + b) (c + d) * (ε (c + d) a *
        ε a (c + d + b))) * ε c (d + b))) •
        P u y z x v +
      ((ε e (a + b + c) * ε d (a + b + c)) * ((ε (a + b) (c + d) * (ε (c + d) a *
        ε a (c + d + b))) * ε (c + d) b)) •
        P y z u x v +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ε a (b + c)) • P y z x v u +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ((ε (a + b) (c + e) * (ε (c + e) a *
        ε a (c + e + b))) * ε c (e + b))) •
        P v y z x u +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ((ε (a + b) (c + e) * (ε (c + e) a *
        ε a (c + e + b))) * ε (c + e) b)) •
        P y z v x u) +
      (P u v x y z +
      -ε b c • P u v x z y +
      ε a (b + c) • P u v y z x +
      ((ε e (a + b + c) * ε d (a + b + c)) * (ε (a + b) (c + d) * (ε (c + d) a *
        ε a (c + d + b)))) •
        P z u y x v +
      (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * (ε (a + b) (c + e) * (ε (c + e) a *
        ε a (c + e + b)))) •
        P z v y x u)
  := by
  intro P
  rw [subAdjacent_outer_commutator_expand A hu hv hx hy hz]
  have hd1 := subAdjacent_double_brace_rel A hx hy hv hz hu
  have hd2 := subAdjacent_double_brace_rel A hx hy hu hz hv
  change _ = _
  rw [hd1, hd2,
    A.brace_skew_12_general (A.beta_even (A.beta_even hz)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hu) (A.alpha_even hv)),
    A.brace_skew_12_general (A.beta_even (A.beta_even hz)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hv) (A.alpha_even hu))]
  dsimp only [P]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, Units.smul_def, Units.val_mul,
    Units.val_neg]
  module

private lemma subAdjacent_outer_rhs2_split (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    A.commutator (A.beta (A.beta z)) (A.beta (A.beta v))
        (A.commutator (A.beta x) (A.beta y) (A.alpha u)) =
      (-((ε e (a + b + d) * ε c (a + b + d)) * ε (a + b) d * ε d a) • P x u y z v +
      ((ε e (a + b + d) * ε c (a + b + d)) * -(ε (a + b) (d + c) * ε d (c + a))) • P z x u y v +
      ((ε e (a + b + d) * ε c (a + b + d)) * -(ε (a + b) (d + c) * ε (d + c) a)) • P x u z y v +
      -(-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ε (a + b) d * ε d a) • P x u y v z +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * -(ε (a + b) (d + e) * ε d (e + a))) •
        P v x u y z +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * -(ε (a + b) (d + e) * ε (d + e) a)) •
        P x u v y z) +
      (((ε e (a + b + d) * ε c (a + b + d)) * ε a (b + d)) • P y u x z v +
      ((ε e (a + b + d) * ε c (a + b + d)) * ((ε (a + b) (d + c) * (ε (d + c) a *
        ε a (d + c + b))) * ε d (c + b))) •
        P z y u x v +
      ((ε e (a + b + d) * ε c (a + b + d)) * ((ε (a + b) (d + c) * (ε (d + c) a *
        ε a (d + c + b))) * ε (d + c) b)) •
        P y u z x v +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ε a (b + d)) • P y u x v z +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ((ε (a + b) (d + e) * (ε (d + e) a *
        ε a (d + e + b))) * ε d (e + b))) •
        P v y u x z +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ((ε (a + b) (d + e) * (ε (d + e) a *
        ε a (d + e + b))) * ε (d + e) b)) •
        P y u v x z) +
      (P z v x y u +
      -ε b d • P z v x u y +
      ε a (b + d) • P z v y u x +
      ((ε e (a + b + d) * ε c (a + b + d)) * (ε (a + b) (d + c) * (ε (d + c) a *
        ε a (d + c + b)))) •
        P u z y x v +
      (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * (ε (a + b) (d + e) * (ε (d + e) a *
        ε a (d + e + b)))) •
        P u v y x z)
  := by
  intro P
  rw [subAdjacent_outer_commutator_expand A hz hv hx hy hu]
  have hd1 := subAdjacent_double_brace_rel A hx hy hv hu hz
  have hd2 := subAdjacent_double_brace_rel A hx hy hz hu hv
  change _ = _
  rw [hd1, hd2,
    A.brace_skew_12_general (A.beta_even (A.beta_even hu)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hz) (A.alpha_even hv)),
    A.brace_skew_12_general (A.beta_even (A.beta_even hu)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hv) (A.alpha_even hz))]
  dsimp only [P]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, Units.smul_def, Units.val_mul,
    Units.val_neg]
  module

private lemma subAdjacent_outer_rhs3_split (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    A.commutator (A.beta (A.beta z)) (A.beta (A.beta u))
        (A.commutator (A.beta x) (A.beta y) (A.alpha v)) =
      (-((ε d (a + b + e) * ε c (a + b + e)) * ε (a + b) e * ε e a) • P x v y z u +
      ((ε d (a + b + e) * ε c (a + b + e)) * -(ε (a + b) (e + c) * ε e (c + a))) • P z x v y u +
      ((ε d (a + b + e) * ε c (a + b + e)) * -(ε (a + b) (e + c) * ε (e + c) a)) • P x v z y u +
      -(-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ε (a + b) e * ε e a) • P x v y u z +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * -(ε (a + b) (e + d) * ε e (d + a))) •
        P u x v y z +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * -(ε (a + b) (e + d) * ε (e + d) a)) •
        P x v u y z) +
      (((ε d (a + b + e) * ε c (a + b + e)) * ε a (b + e)) • P y v x z u +
      ((ε d (a + b + e) * ε c (a + b + e)) * ((ε (a + b) (e + c) * (ε (e + c) a *
        ε a (e + c + b))) * ε e (c + b))) •
        P z y v x u +
      ((ε d (a + b + e) * ε c (a + b + e)) * ((ε (a + b) (e + c) * (ε (e + c) a *
        ε a (e + c + b))) * ε (e + c) b)) •
        P y v z x u +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ε a (b + e)) • P y v x u z +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ((ε (a + b) (e + d) * (ε (e + d) a *
        ε a (e + d + b))) * ε e (d + b))) •
        P u y v x z +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ((ε (a + b) (e + d) * (ε (e + d) a *
        ε a (e + d + b))) * ε (e + d) b)) •
        P y v u x z) +
      (P z u x y v +
      -ε b e • P z u x v y +
      ε a (b + e) • P z u y v x +
      ((ε d (a + b + e) * ε c (a + b + e)) * (ε (a + b) (e + c) * (ε (e + c) a *
        ε a (e + c + b)))) •
        P v z y x u +
      (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * (ε (a + b) (e + d) * (ε (e + d) a *
        ε a (e + d + b)))) •
        P v u y x z)
  := by
  intro P
  rw [subAdjacent_outer_commutator_expand A hz hu hx hy hv]
  have hd1 := subAdjacent_double_brace_rel A hx hy hu hv hz
  have hd2 := subAdjacent_double_brace_rel A hx hy hz hv hu
  change _ = _
  rw [hd1, hd2,
    A.brace_skew_12_general (A.beta_even (A.beta_even hv)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hz) (A.alpha_even hu)),
    A.brace_skew_12_general (A.beta_even (A.beta_even hv)) (A.beta_even (A.beta_even hx))
      (A.brace_even (A.beta_even hy) (A.beta_even hu) (A.alpha_even hz))]
  dsimp only [P]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, Units.smul_def, Units.val_mul,
    Units.val_neg]
  module

private lemma subAdjacent_norm_inner_left (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {q₃ q₄ q₅ : Γ} {w₁ w₂ w₃ w₄ w₅ : g}
    (hw₃ : w₃ ∈ 𝒢 q₃) (hw₄ : w₄ ∈ 𝒢 q₄) (hw₅ : w₅ ∈ 𝒢 q₅) :
    A.brace (A.beta (A.beta w₁)) (A.beta (A.beta w₂))
        (A.brace (A.beta w₄) (A.beta w₃) (A.alpha w₅)) =
      -(ε q₄ q₃ • A.brace (A.beta (A.beta w₁)) (A.beta (A.beta w₂))
          (A.brace (A.beta w₃) (A.beta w₄) (A.alpha w₅))) := by
  rw [A.brace_skew_12 hw₄ hw₃ hw₅, map_neg, LinearMap.map_smul_of_tower]

private lemma subAdjacent_norm_outer_left (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {q₁ q₂ q₃ q₄ q₅ : Γ} {w₁ w₂ w₃ w₄ w₅ : g}
    (hw₁ : w₁ ∈ 𝒢 q₁) (hw₂ : w₂ ∈ 𝒢 q₂) (hw₃ : w₃ ∈ 𝒢 q₃) (hw₄ : w₄ ∈ 𝒢 q₄) (hw₅ : w₅ ∈ 𝒢 q₅) :
    A.brace (A.beta (A.beta w₂)) (A.beta (A.beta w₁))
        (A.brace (A.beta w₃) (A.beta w₄) (A.alpha w₅)) =
      -(ε q₂ q₁ • A.brace (A.beta (A.beta w₁)) (A.beta (A.beta w₂))
          (A.brace (A.beta w₃) (A.beta w₄) (A.alpha w₅))) :=
  A.brace_skew_12_general (A.beta_even (A.beta_even hw₂)) (A.beta_even (A.beta_even hw₁))
    (A.brace_even (A.beta_even hw₃) (A.beta_even hw₄) (A.alpha_even hw₅))

private lemma subAdjacent_norm_both (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {q₁ q₂ q₃ q₄ q₅ : Γ} {w₁ w₂ w₃ w₄ w₅ : g}
    (hw₁ : w₁ ∈ 𝒢 q₁) (hw₂ : w₂ ∈ 𝒢 q₂) (hw₃ : w₃ ∈ 𝒢 q₃) (hw₄ : w₄ ∈ 𝒢 q₄) (hw₅ : w₅ ∈ 𝒢 q₅) :
    A.brace (A.beta (A.beta w₂)) (A.beta (A.beta w₁))
        (A.brace (A.beta w₄) (A.beta w₃) (A.alpha w₅)) =
      (ε q₂ q₁ * ε q₄ q₃) • A.brace (A.beta (A.beta w₁)) (A.beta (A.beta w₂))
          (A.brace (A.beta w₃) (A.beta w₄) (A.alpha w₅)) := by
  rw [subAdjacent_norm_inner_left A hw₃ hw₄ hw₅,
    subAdjacent_norm_outer_left A hw₁ hw₂ hw₃ hw₄ hw₅, smul_neg, neg_neg, smul_smul,
    mul_comm (ε q₄ q₃)]

private lemma subAdjacent_groupXY (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    (-(ε (a + b) (c + d) * ε c (d + a)) • P u x z y v +
    -(ε (a + b) (c + d) * ε (c + d) a) • P x z u y v +
    (-ε d e * -(ε (a + b) (c + e) * ε c (e + a))) • P v x z y u +
    (-ε d e * -(ε (a + b) (c + e) * ε (c + e) a)) • P x z v y u +
    (ε c (d + e) * -(ε (a + b) (d + e) * ε d (e + a))) • P v x u y z +
    (ε c (d + e) * -(ε (a + b) (d + e) * ε (d + e) a)) • P x u v y z) +
      (((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) * ε c (d + b)) • P u y z x v +
      ((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) * ε (c + d) b) • P y z u x v +
      (-ε d e * ((ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b))) * ε c (e + b))) •
        P v y z x u +
      (-ε d e * ((ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b))) * ε (c + e) b)) •
        P y z v x u +
      (ε c (d + e) * ((ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b))) * ε d (e + b))) •
        P v y u x z +
      (ε c (d + e) * ((ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b))) * ε (d + e) b)) •
        P y u v x z) =
      ε (a + b + c) (d + e) •
          ((-((ε e (a + b + c) * ε d (a + b + c)) * ε (a + b) c * ε c a) • P x z y u v +
          ((ε e (a + b + c) * ε d (a + b + c)) * -(ε (a + b) (c + d) * ε c (d + a))) • P u x z y v +
          ((ε e (a + b + c) * ε d (a + b + c)) * -(ε (a + b) (c + d) * ε (c + d) a)) • P x z u y v +
          -(-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ε (a + b) c * ε c a) • P x z y v u +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * -(ε (a + b) (c + e) * ε c (e + a))) •
            P v x z y u +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * -(ε (a + b) (c + e) * ε (c + e) a)) •
            P x z v y u) +
          (((ε e (a + b + c) * ε d (a + b + c)) * ε a (b + c)) • P y z x u v +
          ((ε e (a + b + c) * ε d (a + b + c)) * ((ε (a + b) (c + d) * (ε (c + d) a *
            ε a (c + d + b))) * ε c (d + b))) •
            P u y z x v +
          ((ε e (a + b + c) * ε d (a + b + c)) * ((ε (a + b) (c + d) * (ε (c + d) a *
            ε a (c + d + b))) * ε (c + d) b)) •
            P y z u x v +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ε a (b + c)) • P y z x v u +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ((ε (a + b) (c + e) * (ε (c + e) a *
            ε a (c + e + b))) * ε c (e + b))) •
            P v y z x u +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * ((ε (a + b) (c + e) * (ε (c + e) a *
            ε a (c + e + b))) * ε (c + e) b)) •
            P y z v x u)) -
        (ε (a + b) (c + e) * ε d e) •
          ((-((ε e (a + b + d) * ε c (a + b + d)) * ε (a + b) d * ε d a) • P x u y z v +
          ((ε e (a + b + d) * ε c (a + b + d)) * -(ε (a + b) (d + c) * ε d (c + a))) • P z x u y v +
          ((ε e (a + b + d) * ε c (a + b + d)) * -(ε (a + b) (d + c) * ε (d + c) a)) • P x u z y v +
          -(-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ε (a + b) d * ε d a) • P x u y v z +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * -(ε (a + b) (d + e) * ε d (e + a))) •
            P v x u y z +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * -(ε (a + b) (d + e) * ε (d + e) a)) •
            P x u v y z) +
          (((ε e (a + b + d) * ε c (a + b + d)) * ε a (b + d)) • P y u x z v +
          ((ε e (a + b + d) * ε c (a + b + d)) * ((ε (a + b) (d + c) * (ε (d + c) a *
            ε a (d + c + b))) * ε d (c + b))) •
            P z y u x v +
          ((ε e (a + b + d) * ε c (a + b + d)) * ((ε (a + b) (d + c) * (ε (d + c) a *
            ε a (d + c + b))) * ε (d + c) b)) •
            P y u z x v +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ε a (b + d)) • P y u x v z +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ((ε (a + b) (d + e) * (ε (d + e) a *
            ε a (d + e + b))) * ε d (e + b))) •
            P v y u x z +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * ((ε (a + b) (d + e) * (ε (d + e) a *
            ε a (d + e + b))) * ε (d + e) b)) •
            P y u v x z)) +
        ε (a + b) (c + d) •
          ((-((ε d (a + b + e) * ε c (a + b + e)) * ε (a + b) e * ε e a) • P x v y z u +
          ((ε d (a + b + e) * ε c (a + b + e)) * -(ε (a + b) (e + c) * ε e (c + a))) • P z x v y u +
          ((ε d (a + b + e) * ε c (a + b + e)) * -(ε (a + b) (e + c) * ε (e + c) a)) • P x v z y u +
          -(-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ε (a + b) e * ε e a) • P x v y u z +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * -(ε (a + b) (e + d) * ε e (d + a))) •
            P u x v y z +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * -(ε (a + b) (e + d) * ε (e + d) a)) •
            P x v u y z) +
          (((ε d (a + b + e) * ε c (a + b + e)) * ε a (b + e)) • P y v x z u +
          ((ε d (a + b + e) * ε c (a + b + e)) * ((ε (a + b) (e + c) * (ε (e + c) a *
            ε a (e + c + b))) * ε e (c + b))) •
            P z y v x u +
          ((ε d (a + b + e) * ε c (a + b + e)) * ((ε (a + b) (e + c) * (ε (e + c) a *
            ε a (e + c + b))) * ε (e + c) b)) •
            P y v z x u +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ε a (b + e)) • P y v x u z +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ((ε (a + b) (e + d) * (ε (e + d) a *
            ε a (e + d + b))) * ε e (d + b))) •
            P u y v x z +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * ((ε (a + b) (e + d) * (ε (e + d) a *
            ε a (e + d + b))) * ε (e + d) b)) •
            P y v u x z)) := by
  intro P
  dsimp only [P]
  rw [subAdjacent_norm_both A hx hu hy hz hv, subAdjacent_norm_both A hx hv hy hz hu,
    subAdjacent_norm_both A hx hv hy hu hz, subAdjacent_norm_both A hx hz hy hu hv,
    subAdjacent_norm_both A hx hz hy hv hu, subAdjacent_norm_both A hx hu hy hv hz,
    subAdjacent_norm_both A hy hu hx hv hz, subAdjacent_norm_both A hy hu hx hz hv,
    subAdjacent_norm_both A hy hv hx hu hz, subAdjacent_norm_both A hy hv hx hz hu,
    subAdjacent_norm_both A hy hz hx hu hv, subAdjacent_norm_both A hy hz hx hv hu,
    subAdjacent_norm_inner_left A hy hu hv (w₁ := x) (w₂ := z),
    subAdjacent_norm_inner_left A hy hv hu (w₁ := x) (w₂ := z),
    subAdjacent_norm_inner_left A hy hz hu (w₁ := x) (w₂ := v),
    subAdjacent_norm_inner_left A hy hz hv (w₁ := x) (w₂ := u),
    subAdjacent_norm_inner_left A hy hu hz (w₁ := x) (w₂ := v),
    subAdjacent_norm_inner_left A hy hv hz (w₁ := x) (w₂ := u),
    subAdjacent_norm_inner_left A hx hu hv (w₁ := y) (w₂ := z),
    subAdjacent_norm_inner_left A hx hv hu (w₁ := y) (w₂ := z),
    subAdjacent_norm_inner_left A hx hu hz (w₁ := y) (w₂ := v),
    subAdjacent_norm_inner_left A hx hv hz (w₁ := y) (w₂ := u),
    subAdjacent_norm_inner_left A hx hz hu (w₁ := y) (w₂ := v),
    subAdjacent_norm_inner_left A hx hz hv (w₁ := y) (w₂ := u)]
  simp only [smul_add, smul_neg, smul_smul, ε.map_add_left, ε.map_add_right,
    eps_swap_inv_pl ε c a, eps_swap_inv_pl ε d a, eps_swap_inv_pl ε e a,
    eps_swap_inv_pl ε c b, eps_swap_inv_pl ε d b, eps_swap_inv_pl ε e b,
    eps_swap_inv_pl ε d c, eps_swap_inv_pl ε e c, eps_swap_inv_pl ε e d,
    neg_mul, mul_neg, neg_neg, neg_units_smul_pl,
    smul_units_mul_toMul_pl, ofMul_mul, ofMul_inv, ofMul_toMul]
  abel_nf

private lemma subAdjacent_groupZ (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    let P (p q r s t : g) :=
      A.brace (A.beta (A.beta p)) (A.beta (A.beta q)) (A.brace (A.beta r) (A.beta s) (A.alpha t))
    ((ε (a + b) (c + d) * (ε (c + d) a * ε a (c + d + b))) • P z u y x v +
    (-ε d e * (ε (a + b) (c + e) * (ε (c + e) a * ε a (c + e + b)))) • P z v y x u +
    (ε c (d + e) * (ε (a + b) (d + e) * (ε (d + e) a * ε a (d + e + b)))) • P u v y x z +
    ((ε b (c + d + e) * ε a (c + d + e)) * ε c (d + e)) • P u v z x y +
    ((ε b (c + d + e) * ε a (c + d + e)) * ε (c + d) e) • P v z u x y +
    (ε b (c + d + e) * ε a (c + d + e)) • P z u v x y +
    (-(ε a (b + (c + d + e)) * ε b (c + d + e)) * ε c (d + e)) • P u v z y x +
    (-(ε a (b + (c + d + e)) * ε b (c + d + e)) * ε (c + d) e) • P v z u y x +
    -(ε a (b + (c + d + e)) * ε b (c + d + e)) • P z u v y x) =
      ε (a + b + c) (d + e) •
          (P u v x y z +
          -ε b c • P u v x z y +
          ε a (b + c) • P u v y z x +
          ((ε e (a + b + c) * ε d (a + b + c)) * (ε (a + b) (c + d) * (ε (c + d) a *
            ε a (c + d + b)))) •
            P z u y x v +
          (-(ε d (e + (a + b + c)) * ε e (a + b + c)) * (ε (a + b) (c + e) * (ε (c + e) a *
            ε a (c + e + b)))) •
            P z v y x u) -
        (ε (a + b) (c + e) * ε d e) •
          (P z v x y u +
          -ε b d • P z v x u y +
          ε a (b + d) • P z v y u x +
          ((ε e (a + b + d) * ε c (a + b + d)) * (ε (a + b) (d + c) * (ε (d + c) a *
            ε a (d + c + b)))) •
            P u z y x v +
          (-(ε c (e + (a + b + d)) * ε e (a + b + d)) * (ε (a + b) (d + e) * (ε (d + e) a *
            ε a (d + e + b)))) •
            P u v y x z) +
        ε (a + b) (c + d) •
          (P z u x y v +
          -ε b e • P z u x v y +
          ε a (b + e) • P z u y v x +
          ((ε d (a + b + e) * ε c (a + b + e)) * (ε (a + b) (e + c) * (ε (e + c) a *
            ε a (e + c + b)))) •
            P v z y x u +
          (-(ε c (d + (a + b + e)) * ε d (a + b + e)) * (ε (a + b) (e + d) * (ε (e + d) a *
            ε a (e + d + b)))) •
            P v u y x z) := by
  intro P
  dsimp only [P]
  rw [subAdjacent_norm_both A hz hu hx hy hv, subAdjacent_norm_both A hz hv hx hy hu,
    subAdjacent_norm_both A hz hv hy hu hx, subAdjacent_norm_both A hu hv hx hy hz,
    subAdjacent_norm_both A hz hv hx hu hy,
    subAdjacent_norm_inner_left A hx hy hv (w₁ := z) (w₂ := u),
    subAdjacent_norm_inner_left A hx hy hu (w₁ := z) (w₂ := v),
    subAdjacent_norm_inner_left A hx hy hz (w₁ := u) (w₂ := v),
    subAdjacent_norm_inner_left A hx hz hy (w₁ := u) (w₂ := v),
    subAdjacent_norm_inner_left A hx hv hy (w₁ := z) (w₂ := u),
    subAdjacent_norm_inner_left A hy hz hx (w₁ := u) (w₂ := v),
    subAdjacent_norm_inner_left A hy hv hx (w₁ := z) (w₂ := u)]
  simp only [smul_add, smul_neg, smul_smul, ε.map_add_left, ε.map_add_right,
    eps_swap_inv_pl ε b a, eps_swap_inv_pl ε c a, eps_swap_inv_pl ε d a, eps_swap_inv_pl ε e a,
    eps_swap_inv_pl ε c b, eps_swap_inv_pl ε d b, eps_swap_inv_pl ε e b,
    eps_swap_inv_pl ε d c, eps_swap_inv_pl ε e c, eps_swap_inv_pl ε e d,
    neg_mul, neg_neg, neg_units_smul_pl,
    smul_units_mul_toMul_pl, ofMul_mul, ofMul_inv, ofMul_toMul]
  abel_nf

private lemma subAdjacent_bihom_jacobi (A : BiHomPreLie3ColorAlg 𝒢 ε)
    {a b c d e : Γ} {x y z u v : g}
    (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (hu : u ∈ 𝒢 d) (hv : v ∈ 𝒢 e) :
    A.commutator (A.beta (A.beta x)) (A.beta (A.beta y))
        (A.commutator (A.beta z) (A.beta u) (A.alpha v)) =
      ε (a + b + c) (d + e) •
          A.commutator (A.beta (A.beta u)) (A.beta (A.beta v))
            (A.commutator (A.beta x) (A.beta y) (A.alpha z)) -
        (ε (a + b) (c + e) * ε d e) •
          A.commutator (A.beta (A.beta z)) (A.beta (A.beta v))
            (A.commutator (A.beta x) (A.beta y) (A.alpha u)) +
        ε (a + b) (c + d) •
          A.commutator (A.beta (A.beta z)) (A.beta (A.beta u))
            (A.commutator (A.beta x) (A.beta y) (A.alpha v)) := by
  rw [subAdjacent_outer_lhs_expand A hx hy hz hu hv,
    subAdjacent_outer_rhs1_split A hx hy hz hu hv,
    subAdjacent_outer_rhs2_split A hx hy hz hu hv,
    subAdjacent_outer_rhs3_split A hx hy hz hu hv]
  exact add2_smul_comb (subAdjacent_groupXY A hx hy hz hu hv)
    (subAdjacent_groupZ A hx hy hz hu hv)

/-- Every `3`-BiHom-pre-Lie color algebra `A` induces its sub-adjacent `3`-BiHom-Lie color algebra
`g^c = (g, [·,·,·]^C, ε, α, β)` (Proposition `\label{pro:subadj}`, `main.tex` lines 881–943). -/
noncomputable def subAdjacent (A : BiHomPreLie3ColorAlg 𝒢 ε) : BiHomLie3ColorAlg 𝒢 ε where
  bracket := A.commutator
  alpha := A.alpha
  beta := A.beta
  bracket_even := A.commutator_even
  alpha_even := A.alpha_even
  beta_even := A.beta_even
  skew_12 _ _ _ _ _ _ hx hy hz := A.subAdjacent_skew_12 hx hy hz
  skew_23 _ _ _ _ _ _ hx hy hz := A.subAdjacent_skew_23 hx hy hz
  bihom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv := by
    exact subAdjacent_bihom_jacobi A hx hy hz hu hv

@[simp]
theorem subAdjacent_bracket (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.subAdjacent.bracket = A.commutator := rfl

@[simp]
theorem subAdjacent_alpha (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.subAdjacent.alpha = A.alpha := rfl

@[simp]
theorem subAdjacent_beta (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.subAdjacent.beta = A.beta := rfl

/-- The sub-adjacent `3`-BiHom-Lie color algebra `A.subAdjacent` is multiplicative
(Proposition `\label{pro:subadj}`, `main.tex` lines 881–883). -/
theorem subAdjacent_isMultiplicative (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.subAdjacent.IsMultiplicative where
  comm := A.comm
  alpha_bracket _ _ _ _ _ _ hx hy hz := A.alpha_commutator hx hy hz
  beta_bracket _ _ _ _ _ _ hx hy hz := A.beta_commutator hx hy hz

/-- The sub-adjacent `3`-BiHom-Lie color algebra `A.subAdjacent` is regular. -/
theorem subAdjacent_isRegular (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    A.subAdjacent.IsRegular where
  toIsMultiplicative := A.subAdjacent_isMultiplicative
  alpha_bijective := A.alpha_bijective
  beta_bijective := A.beta_bijective

end BiHomPreLie3ColorAlg

/-! ### 3. Weak and full morphisms of 3-BiHom-pre-Lie color algebras (`main.tex` lines 945–953) -/

section Morphisms

variable [DecidableEq Γ] {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
  {𝒢'' : Γ → Submodule R g''}
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒢'] [DirectSum.Decomposition 𝒢'']
  {ε : CommutationFactor Γ R}

/-- Weak morphism of `3`-BiHom-pre-Lie color algebras (`main.tex` lines 948–949): an even linear
map preserving the pre-Lie brace `{·,·,·}` on homogeneous triples. -/
structure IsWeakBiHomPreLie3Hom (A : BiHomPreLie3ColorAlg 𝒢 ε) (B : BiHomPreLie3ColorAlg 𝒢' ε)
    (f : g →ₗ[R] g') : Prop where
  /-- Degree-zero homogeneity of `f`. -/
  even : IsEvenLinear 𝒢 𝒢' f
  /-- Preservation of the pre-Lie brace on homogeneous elements. -/
  map_brace : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    f (A.brace x y z) = B.brace (f x) (f y) (f z)

/-- Full morphism of `3`-BiHom-pre-Lie color algebras (`main.tex` lines 950–951): a weak morphism
intertwining `(α₁, β₁)` with `(α₂, β₂)`. -/
structure IsBiHomPreLie3Hom (A : BiHomPreLie3ColorAlg 𝒢 ε) (B : BiHomPreLie3ColorAlg 𝒢' ε)
    (f : g →ₗ[R] g') : Prop extends IsWeakBiHomPreLie3Hom A B f where
  /-- Intertwining with `alpha`. -/
  map_alpha : f.comp A.alpha = B.alpha.comp f
  /-- Intertwining with `beta`. -/
  map_beta : f.comp A.beta = B.beta.comp f

/-- The identity map is a morphism of `3`-BiHom-pre-Lie color algebras. -/
theorem isBiHomPreLie3Hom_id (A : BiHomPreLie3ColorAlg 𝒢 ε) :
    IsBiHomPreLie3Hom A A LinearMap.id where
  even := isEvenLinear_id 𝒢
  map_brace _ _ _ _ _ _ _ _ _ := rfl
  map_alpha := rfl
  map_beta := rfl

/-- Composition of morphisms of `3`-BiHom-pre-Lie color algebras. -/
theorem IsBiHomPreLie3Hom.comp {A : BiHomPreLie3ColorAlg 𝒢 ε} {B : BiHomPreLie3ColorAlg 𝒢' ε}
    {C : BiHomPreLie3ColorAlg 𝒢'' ε} {f : g →ₗ[R] g'} {h : g' →ₗ[R] g''}
    (hh : IsBiHomPreLie3Hom B C h) (hf : IsBiHomPreLie3Hom A B f) :
    IsBiHomPreLie3Hom A C (h.comp f) where
  even := hh.even.comp hf.even
  map_brace _ _ _ x y z hx hy hz := by
    simp only [LinearMap.comp_apply, hf.map_brace hx hy hz,
      hh.map_brace (hf.even hx) (hf.even hy) (hf.even hz)]
  map_alpha := by
    ext x
    have hfα := LinearMap.congr_fun hf.map_alpha x
    have hhα := LinearMap.congr_fun hh.map_alpha (f x)
    simp only [LinearMap.comp_apply] at hfα hhα ⊢
    rw [hfα, hhα]
  map_beta := by
    ext x
    have hfβ := LinearMap.congr_fun hf.map_beta x
    have hhβ := LinearMap.congr_fun hh.map_beta (f x)
    simp only [LinearMap.comp_apply] at hfβ hhβ ⊢
    rw [hfβ, hhβ]

/-- Every morphism of `3`-BiHom-pre-Lie color algebras induces a morphism of their sub-adjacent
`3`-BiHom-Lie color algebras `A.subAdjacent → B.subAdjacent`. -/
theorem IsBiHomPreLie3Hom.toSubAdjacentHom {A : BiHomPreLie3ColorAlg 𝒢 ε}
    {B : BiHomPreLie3ColorAlg 𝒢' ε} {f : g →ₗ[R] g'} (hf : IsBiHomPreLie3Hom A B f) :
    IsBiHomLie3ColorHom A.subAdjacent B.subAdjacent f where
  even := hf.even
  map_alpha := hf.map_alpha
  map_beta := hf.map_beta
  map_bracket a b c x y z hx hy hz := by
    let eαA := LinearEquiv.ofBijective A.alpha A.alpha_bijective
    let eβA := LinearEquiv.ofBijective A.beta A.beta_bijective
    let eαB := LinearEquiv.ofBijective B.alpha B.alpha_bijective
    let eβB := LinearEquiv.ofBijective B.beta B.beta_bijective
    have hαA : ∀ s, A.alpha (eαA.symm s) = s := fun s ↦ eαA.apply_symm_apply s
    have hβA : ∀ s, A.beta (eβA.symm s) = s := fun s ↦ eβA.apply_symm_apply s
    have hαB : ∀ s, B.alpha (eαB.symm s) = s := fun s ↦ eαB.apply_symm_apply s
    have hβB : ∀ s, B.beta (eβB.symm s) = s := fun s ↦ eβB.apply_symm_apply s
    have hαf : ∀ s, B.alpha (f s) = f (A.alpha s) :=
      fun s ↦ (LinearMap.congr_fun hf.map_alpha s).symm
    have hβf : ∀ s, B.beta (f s) = f (A.beta s) :=
      fun s ↦ (LinearMap.congr_fun hf.map_beta s).symm
    have hf_αs : ∀ s, f (eαA.symm s) = eαB.symm (f s) := fun s ↦ by
      apply B.alpha_bijective.1
      rw [hαf, hαA, hαB]
    have hf_βs : ∀ s, f (eβA.symm s) = eβB.symm (f s) := fun s ↦ by
      apply B.beta_bijective.1
      rw [hβf, hβA, hβB]
    have hz' := A.beta_even (inv_mem_pl A.alpha A.alpha_even A.alpha_bijective hz)
    have hy' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hy)
    have hx' := A.alpha_even (inv_mem_pl A.beta A.beta_even A.beta_bijective hx)
    change f (A.commutator x y z) = B.commutator (f x) (f y) (f z)
    rw [A.commutator_of_mem hx hy hz,
      B.commutator_of_mem (hf.even hx) (hf.even hy) (hf.even hz)]
    simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
      hf.map_brace hx hy hz, hf.map_brace hx hz' hy', hf.map_brace hy hz' hx']
    dsimp only [eαA, eβA, eαB, eβB] at hf_αs hf_βs
    rw [← hβf, ← hαf, ← hαf, hf_αs z, hf_βs y, hf_βs x]

end Morphisms

/-! ### 4. Untwisted 3-pre-Lie color algebras and Yau twisting -/

section YauTwisting

variable [DecidableEq Γ]

/-- Untwisted `3`-pre-Lie color commutator `[x, y, z]^C = {x, y, z} - ε(b, c) • {x, z, y} +
ε(a, b + c) • {y, z, x}`. -/
noncomputable def untwistedPreLie3Comm (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
    (ε : CommutationFactor Γ R) (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g) :
    g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  preLie3Commutator 𝒢 ε brace LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id

theorem untwistedPreLie3Comm_of_mem (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
    (ε : CommutationFactor Γ R) (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    untwistedPreLie3Comm 𝒢 ε brace x y z =
      brace x y z - ε b c • brace x z y + ε a (b + c) • brace y z x := by
  have hid : ∀ s : g,
      (LinearEquiv.ofBijective (LinearMap.id : g →ₗ[R] g) Function.bijective_id).symm s = s :=
    fun s ↦
      (LinearEquiv.ofBijective (LinearMap.id : g →ₗ[R] g) Function.bijective_id).apply_symm_apply s
  have h := preLie3Commutator_of_mem 𝒢 ε brace LinearMap.id LinearMap.id
    Function.bijective_id Function.bijective_id hx hy hz
  simpa only [untwistedPreLie3Comm, LinearMap.id_apply, hid] using h

/-- An untwisted `3`-pre-Lie color algebra `(g, {·,·,·}, ε)` (with repaired `ε`-order matching
`\eqref{3-BiHom-pre-Lie-color3}`–`\eqref{3-BiHom-pre-Lie-color4}` at `α = β = id`). -/
structure PreLie3ColorAlg (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
    (ε : CommutationFactor Γ R) where
  /-- The untwisted ternary pre-Lie brace `{·, ·, ·}`. -/
  brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g
  /-- Degree-zero homogeneity of `brace`. -/
  brace_even : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 brace
  /-- `ε`-skew-symmetry in the first two slots. -/
  brace_skew_12 : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    brace x y z = -(ε a b • brace y x z)
  /-- First untwisted `3`-pre-Lie color identity. -/
  preLie_id1 : ∀ ⦃a₁ a₂ a₃ a₄ a₅ : Γ⦄ ⦃x₁ x₂ x₃ x₄ x₅ : g⦄,
    x₁ ∈ 𝒢 a₁ → x₂ ∈ 𝒢 a₂ → x₃ ∈ 𝒢 a₃ → x₄ ∈ 𝒢 a₄ → x₅ ∈ 𝒢 a₅ →
    brace x₄ x₅ (brace x₁ x₂ x₃) =
      brace (untwistedPreLie3Comm 𝒢 ε brace x₄ x₅ x₁) x₂ x₃ +
        ε (a₄ + a₅) a₁ • brace x₁ (untwistedPreLie3Comm 𝒢 ε brace x₄ x₅ x₂) x₃ +
        ε (a₄ + a₅) (a₁ + a₂) • brace x₁ x₂ (brace x₄ x₅ x₃)
  /-- Second untwisted `3`-pre-Lie color identity. -/
  preLie_id2 : ∀ ⦃a₁ a₂ a₃ a₄ a₅ : Γ⦄ ⦃x₁ x₂ x₃ x₄ x₅ : g⦄,
    x₁ ∈ 𝒢 a₁ → x₂ ∈ 𝒢 a₂ → x₃ ∈ 𝒢 a₃ → x₄ ∈ 𝒢 a₄ → x₅ ∈ 𝒢 a₅ →
    brace (untwistedPreLie3Comm 𝒢 ε brace x₄ x₅ x₁) x₂ x₃ =
      ε a₄ (a₅ + a₁) • brace x₅ x₁ (brace x₄ x₂ x₃) +
        ε (a₄ + a₅) a₁ • brace x₁ x₄ (brace x₅ x₂ x₃) +
        brace x₄ x₅ (brace x₁ x₂ x₃)

variable {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}

/-- Twisted ternary pre-Lie brace `{x, y, z}_{α,β} = {α x, α y, β z}`
(`\eqref{3-BiH-pre-Lie-twis-cro}`). -/
def twistPreLieBrace (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) :
    g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  LinearMap.mk₂ R
    (fun x y ↦ brace (α x) (α y) ∘ₗ β)
    (fun x₁ x₂ y ↦ by ext z; simp)
    (fun r x y ↦ by ext z; simp)
    (fun x y₁ y₂ ↦ by ext z; simp)
    (fun r x y ↦ by ext z; simp)

@[simp, grind =]
theorem twistPreLieBrace_apply (brace : g →ₗ[R] g →ₗ[R] g →ₗ[R] g) (α β : g →ₗ[R] g) (x y z : g) :
    twistPreLieBrace brace α β x y z = brace (α x) (α y) (β z) := rfl

/-- Twisting a `3`-pre-Lie color algebra `P` by two commuting even automorphisms `(α, β)` produces
a `3`-BiHom-pre-Lie color algebra `(g, {·,·,·}_{α,β}, ε, α, β)`
(Theorem `\label{3-BiH-pre-Lie-twis-thm}`, `main.tex` lines 954–990). -/
noncomputable def BiHomPreLie3ColorAlg.ofPreLie3Twist (P : PreLie3ColorAlg 𝒢 ε)
    (α β : g →ₗ[R] g) (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.brace x y z) = P.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.brace x y z) = P.brace (β x) (β y) (β z)) :
    BiHomPreLie3ColorAlg 𝒢 ε := by
  have hcomm_pt : ∀ s, α (β s) = β (α s) := fun s ↦ LinearMap.congr_fun hcomm s
  have hcomm_eq : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      preLie3Commutator 𝒢 ε (twistPreLieBrace P.brace α β) α β hα_bij hβ_bij x y z =
        untwistedPreLie3Comm 𝒢 ε P.brace (α x) (α y) (β z) := by
    intro a b c x y z hx hy hz
    let eα := LinearEquiv.ofBijective α hα_bij
    let eβ := LinearEquiv.ofBijective β hβ_bij
    have hα_s : ∀ s, α (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hβ_s : ∀ s, β (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
    rw [preLie3Commutator_of_mem 𝒢 ε (twistPreLieBrace P.brace α β) α β hα_bij hβ_bij hx hy hz,
      untwistedPreLie3Comm_of_mem 𝒢 ε P.brace (hα hx) (hα hy) (hβ hz)]
    simp only [twistPreLieBrace_apply]
    have h1 : α (β (eα.symm z)) = β z := by rw [hcomm_pt, hα_s]
    have h2 : β (α (eβ.symm y)) = α y := by rw [← hcomm_pt, hβ_s]
    have h3 : β (α (eβ.symm x)) = α x := by rw [← hcomm_pt, hβ_s]
    dsimp only [eα, eβ] at h1 h2 h3
    rw [h1, h2, h3]
  have hα_untw : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (untwistedPreLie3Comm 𝒢 ε P.brace x y z) =
        untwistedPreLie3Comm 𝒢 ε P.brace (α x) (α y) (α z) := by
    intro a b c x y z hx hy hz
    rw [untwistedPreLie3Comm_of_mem 𝒢 ε P.brace hx hy hz,
      untwistedPreLie3Comm_of_mem 𝒢 ε P.brace (hα hx) (hα hy) (hα hz)]
    simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
      hα_br hx hy hz, hα_br hx hz hy, hα_br hy hz hx]
  refine
    { brace := twistPreLieBrace P.brace α β
      alpha := α
      beta := β
      brace_even := fun _ _ _ _ _ _ hx hy hz ↦ P.brace_even (hα hx) (hα hy) (hβ hz)
      alpha_even := hα
      beta_even := hβ
      comm := hcomm
      alpha_bijective := hα_bij
      beta_bijective := hβ_bij
      alpha_brace := fun _ _ _ x y z hx hy hz ↦ by
        simp only [twistPreLieBrace_apply]; rw [hα_br (hα hx) (hα hy) (hβ hz), hcomm_pt z]
      beta_brace := fun _ _ _ x y z hx hy hz ↦ by
        simp only [twistPreLieBrace_apply]
        rw [hβ_br (hα hx) (hα hy) (hβ hz), ← hcomm_pt x, ← hcomm_pt y]
      brace_skew_12 := fun _ _ _ x y z hx hy hz ↦ by
        simp only [twistPreLieBrace_apply]
        exact P.brace_skew_12 (hα (hβ hx)) (hα (hβ hy)) (hβ (hα hz))
      preLie_id1 := fun a₁ a₂ a₃ a₄ a₅ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        simp only [twistPreLieBrace_apply]
        rw [hβ_br (hα hx₁) (hα hx₂) (hβ hx₃),
          hcomm_eq (hβ hx₄) (hβ hx₅) hx₁, hcomm_eq (hβ hx₄) (hβ hx₅) hx₂,
          hα_untw (hα (hβ hx₄)) (hα (hβ hx₅)) (hβ hx₁),
          hα_untw (hα (hβ hx₄)) (hα (hβ hx₅)) (hβ hx₂),
          hβ_br (hα (hα hx₄)) (hα (hα hx₅)) (hβ hx₃),
          ← hcomm_pt x₁, ← hcomm_pt x₂,
          ← hcomm_pt (α x₄), ← hcomm_pt x₄, ← hcomm_pt (α x₅), ← hcomm_pt x₅]
        exact P.preLie_id1 (hα (hβ hx₁)) (hα (hβ hx₂)) (hβ (hβ hx₃))
          (hα (hα (hβ hx₄))) (hα (hα (hβ hx₅)))
      preLie_id2 := fun a₁ a₂ a₃ a₄ a₅ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        simp only [twistPreLieBrace_apply]
        rw [hcomm_eq (hβ hx₄) (hβ hx₅) hx₁,
          hα_untw (hα (hβ hx₄)) (hα (hβ hx₅)) (hβ hx₁),
          hβ_br (hα (hα hx₄)) (hα hx₂) (hβ hx₃),
          hβ_br (hα (hα hx₅)) (hα hx₂) (hβ hx₃),
          hβ_br (hα hx₁) (hα hx₂) (hβ hx₃),
          ← hcomm_pt x₁, ← hcomm_pt x₂,
          ← hcomm_pt (α x₄), ← hcomm_pt x₄, ← hcomm_pt (α x₅), ← hcomm_pt x₅]
        exact P.preLie_id2 (hα (hβ hx₁)) (hα (hβ hx₂)) (hβ (hβ hx₃))
          (hα (hα (hβ hx₄))) (hα (hα (hβ hx₅))) }

@[simp]
theorem BiHomPreLie3ColorAlg.ofPreLie3Twist_brace (P : PreLie3ColorAlg 𝒢 ε)
    (α β : g →ₗ[R] g) (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α) (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.brace x y z) = P.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.brace x y z) = P.brace (β x) (β y) (β z)) :
    (BiHomPreLie3ColorAlg.ofPreLie3Twist P α β hα hβ hcomm hα_bij hβ_bij hα_br hβ_br).brace =
      twistPreLieBrace P.brace α β := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofPreLie3Twist_alpha (P : PreLie3ColorAlg 𝒢 ε)
    (α β : g →ₗ[R] g) (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α) (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.brace x y z) = P.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.brace x y z) = P.brace (β x) (β y) (β z)) :
    (BiHomPreLie3ColorAlg.ofPreLie3Twist P α β hα hβ hcomm hα_bij hβ_bij hα_br hβ_br).alpha =
      α := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofPreLie3Twist_beta (P : PreLie3ColorAlg 𝒢 ε)
    (α β : g →ₗ[R] g) (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α) (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.brace x y z) = P.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.brace x y z) = P.brace (β x) (β y) (β z)) :
    (BiHomPreLie3ColorAlg.ofPreLie3Twist P α β hα hβ hcomm hα_bij hβ_bij hα_br hβ_br).beta =
      β := rfl

/-- On homogeneous elements, the commutator of `ofPreLie3Twist` equals the twisted untwisted
commutator `[α x, α y, β z]^C`. -/
theorem BiHomPreLie3ColorAlg.ofPreLie3Twist_commutator (P : PreLie3ColorAlg 𝒢 ε)
    (α β : g →ₗ[R] g) (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α) (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.brace x y z) = P.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.brace x y z) = P.brace (β x) (β y) (β z))
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    (BiHomPreLie3ColorAlg.ofPreLie3Twist P α β hα hβ hcomm hα_bij hβ_bij
        hα_br hβ_br).commutator x y z =
      untwistedPreLie3Comm 𝒢 ε P.brace (α x) (α y) (β z) := by
  let eα := LinearEquiv.ofBijective α hα_bij
  let eβ := LinearEquiv.ofBijective β hβ_bij
  have hα_s : ∀ s, α (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hβ_s : ∀ s, β (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
  have hcomm_pt : ∀ s, α (β s) = β (α s) := fun s ↦ LinearMap.congr_fun hcomm s
  rw [BiHomPreLie3ColorAlg.commutator_of_mem _ hx hy hz,
    untwistedPreLie3Comm_of_mem 𝒢 ε P.brace (hα hx) (hα hy) (hβ hz)]
  simp only [ofPreLie3Twist_brace, ofPreLie3Twist_alpha, ofPreLie3Twist_beta,
    twistPreLieBrace_apply]
  have h1 : α (β (eα.symm z)) = β z := by rw [hcomm_pt, hα_s]
  have h2 : β (α (eβ.symm y)) = α y := by rw [← hcomm_pt, hβ_s]
  have h3 : β (α (eβ.symm x)) = α x := by rw [← hcomm_pt, hβ_s]
  dsimp only [eα, eβ] at h1 h2 h3
  rw [h1, h2, h3]

end YauTwisting

end Definitions

end Papers.arxiv_2411_01413
