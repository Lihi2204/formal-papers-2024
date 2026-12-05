module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munther A. Dahleh, Thibaut Horel, M. Umar
   B. Niazi, "Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents",
   arXiv:2406.12648 (v1), https://arxiv.org/abs/2406.12648. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.IsContractSetting.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Preliminaries for Two-Stage Contracts with Non-Myopic Agents

Convex conjugates on open real domains, Bregman divergences, standing structural assumptions on
action and type spaces, derivative homeomorphisms, and canonical cost-function instantiations,
reusing `PaperLib.Optimization.Convex.IsContractSetting.Basic`.

## Main declarations

- `Papers.arxiv_2406_12648.phiExt`, `Papers.arxiv_2406_12648.convexConj`: extended-real cost
  extension and Legendre–Fenchel conjugate on `A ⊆ ℝ` via `Optimization.phiExt` and
  `Optimization.convexConj`.
- `Papers.arxiv_2406_12648.bregmanDiv`,
  `Papers.arxiv_2406_12648.add_deriv_mul_sub_le_of_convexOn`,
  `Papers.arxiv_2406_12648.add_deriv_mul_sub_lt_of_strictConvexOn`,
  `Papers.arxiv_2406_12648.counterexample_bregmanSign`: Bregman divergence `D_φ(x, y)` via
  `Optimization.scalarBregmanDiv`, first-order tangent lower bounds, and sign-convention
  counterexample.
- `Papers.arxiv_2406_12648.IsContractSetting`: standing assumptions on `(A, U, Θ, φ)` via
  `Optimization.IsContractSetting`.
- `Papers.arxiv_2406_12648.derivInv`,
  `Papers.arxiv_2406_12648.IsContractSetting.derivHomeomorph`: continuous inverse `(φ')⁻¹`
  and bundled homeomorphism `A ≃ₜ U`.
- `Papers.arxiv_2406_12648.isContractSetting_halfSq_pos`,
  `Papers.arxiv_2406_12648.isContractSetting_halfSq_univ`,
  `Papers.arxiv_2406_12648.isContractSetting_exp`: canonical cost-function instantiations.

## Source correspondence

- `main.tex` (`arXiv:2406.12648v1`, Section 2.1–2.2):
  `\label{eq:conjugate}`, Bregman divergence `D_\phi`, and Assumption `\label{assume:main}`.

## Formalization Notes

- In Section 2.1 of `arXiv:2406.12648v1`, the display defining `D_\phi(x, y)` writes
  `\phi(x) - \phi(y) - \phi'(y) \cdot (y - x)` with `(y - x)` instead of `(x - y)`, whereas the
  immediately following claim `D_\phi \ge 0` for convex `\phi` and the proofs of Propositions 1 and
  3 use the standard definition `\phi(x) - \phi(y) - \phi'(y) \cdot (x - y)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2406_12648

/-! ### Extended-real cost, convex conjugate, and Bregman divergence -/

/-- Extended-real extension of `φ : ℝ → ℝ` by `⊤` outside `A ⊆ ℝ`. -/
abbrev phiExt (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) : EReal :=
  Optimization.phiExt A φ a

theorem phiExt_def (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) [DecidablePred (· ∈ A)] :
    phiExt A φ a = if a ∈ A then (φ a : EReal) else ⊤ :=
  Optimization.phiExt_def A φ a

theorem phiExt_of_mem {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) :
    phiExt A φ a = (φ a : EReal) :=
  Optimization.phiExt_of_mem φ ha

theorem phiExt_of_notMem {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∉ A) :
    phiExt A φ a = ⊤ :=
  Optimization.phiExt_of_notMem φ ha

theorem phiExt_ne_bot (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) : phiExt A φ a ≠ ⊥ :=
  Optimization.phiExt_ne_bot A φ a

/-- The convex conjugate (Fenchel–Legendre transform) of `φ` restricted to `A ⊆ ℝ`,
`φ⋆(u) = sup_{a ∈ A} [u * a - φ(a)]`, defined via `Optimization.convexConj`. -/
abbrev convexConj (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) : EReal :=
  Optimization.convexConj A φ u

theorem convexConj_def (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    convexConj A φ u = TauCeti.fenchelConjugate (innerₗ ℝ) (phiExt A φ) u :=
  Optimization.convexConj_def A φ u

theorem convexConj_apply (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    convexConj A φ u = ⨆ a : ℝ, ((u * a : ℝ) : EReal) - phiExt A φ a :=
  Optimization.convexConj_apply A φ u

/-- Fenchel–Young inequality on `A`: for every `a ∈ A` and `u : ℝ`,
`u * a ≤ φ a + convexConj A φ u` in `EReal`. -/
theorem fenchelYoung_le {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) (u : ℝ) :
    ((u * a : ℝ) : EReal) ≤ (φ a : EReal) + convexConj A φ u :=
  Optimization.fenchelYoung_le φ ha u

/-- Real-valued Fenchel–Young inequality whenever `convexConj A φ u ≠ ⊤`. -/
theorem mul_le_add_toReal_convexConj {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) {u : ℝ}
    (hu : convexConj A φ u ≠ ⊤) :
    u * a ≤ φ a + (convexConj A φ u).toReal :=
  Optimization.mul_le_add_toReal_convexConj φ ha hu

/-- The Bregman divergence `D_φ(x, y) = φ x - φ y - fderiv ℝ φ y (x - y)` of `φ : ℝ → ℝ`,
defined directly via `Optimization.scalarBregmanDiv`. -/
abbrev bregmanDiv (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Optimization.scalarBregmanDiv φ x y

theorem bregmanDiv_def (φ : ℝ → ℝ) (x y : ℝ) :
    bregmanDiv φ x y = φ x - φ y - fderiv ℝ φ y (x - y) :=
  Optimization.scalarBregmanDiv_def φ x y

theorem bregmanDiv_self (φ : ℝ → ℝ) (x : ℝ) : bregmanDiv φ x x = 0 :=
  Optimization.scalarBregmanDiv_self φ x

/-- Explicit derivative formula for `bregmanDiv φ x y` when `φ` is differentiable at `y`. -/
theorem bregmanDiv_eq_of_differentiableAt {φ : ℝ → ℝ} {y : ℝ} (hy : DifferentiableAt ℝ φ y)
    (x : ℝ) :
    bregmanDiv φ x y = φ x - φ y - deriv φ y * (x - y) :=
  Optimization.scalarBregmanDiv_eq_of_differentiableAt hy x

/-- First-order tangent lower bound for a convex differentiable function on an open set `A ⊆ ℝ`. -/
theorem add_deriv_mul_sub_le_of_convexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) :
    φ y + deriv φ y * (x - y) ≤ φ x :=
  Optimization.add_deriv_mul_sub_le_of_convexOn hA hconv hdiff hx hy

/-- Strict first-order tangent lower bound for a strictly convex differentiable function on an
open set `A ⊆ ℝ`. -/
theorem add_deriv_mul_sub_lt_of_strictConvexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    φ y + deriv φ y * (x - y) < φ x :=
  Optimization.add_deriv_mul_sub_lt_of_strictConvexOn hA hconv hdiff hx hy hne

/-- Non-negativity of the Bregman divergence `D_φ(x, y)` on an open set where `φ` is convex
and differentiable. -/
theorem bregmanDiv_nonneg {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ} (hconv : ConvexOn ℝ A φ)
    (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    0 ≤ bregmanDiv φ x y :=
  Optimization.scalarBregmanDiv_nonneg_of_convexOn hA hconv hdiff hx hy

/-- Strict positivity of `D_φ(x, y)` for `x ≠ y` when `φ` is strictly convex and differentiable
on an open set `A ⊆ ℝ`. -/
theorem bregmanDiv_pos {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ} (hconv : StrictConvexOn ℝ A φ)
    (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    0 < bregmanDiv φ x y :=
  Optimization.scalarBregmanDiv_pos_of_strictConvexOn hA hconv hdiff hx hy hne

/-- Counterexample illustrating the Bregman divergence sign typo in Section 2.1: for
`φ(x) = x ^ 2` at `(x, y) = (0, 1)`, the reversed-sign expression `φ x - φ y - φ' y * (y - x)`
equals `-3 < 0`, whereas the standard Bregman divergence `bregmanDiv φ 0 1` equals `1 ≥ 0`. -/
theorem counterexample_bregmanSign :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    φ 0 - φ 1 - deriv φ 1 * (1 - 0) < 0 ∧ 0 ≤ bregmanDiv φ 0 1 := by
  dsimp only
  have hd : deriv (fun x : ℝ ↦ x ^ 2) 1 = 2 := by simp
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2) 1 := by fun_prop
  rw [bregmanDiv_eq_of_differentiableAt hdiff 0, hd]
  norm_num

/-! ### Standing structural assumptions and derivative homeomorphism -/

/-- Standing assumptions on action spaces `A, U ⊆ ℝ`, type space `Θ ⊆ ℝ`, and agent cost `φ`:
`A` is open, `Θ ⊆ (0, ∞)`, `U ∈ {ℝ, (0, ∞)}`, and `φ` is differentiable and strictly convex on `A`
with `deriv φ '' A = U`. -/
abbrev IsContractSetting (A U Θ : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  Optimization.IsContractSetting A U Θ φ

theorem isContractSetting_def (A U Θ : Set ℝ) (φ : ℝ → ℝ) :
    IsContractSetting A U Θ φ ↔
      IsOpen A ∧ Θ ⊆ Set.Ioi 0 ∧ (U = Set.univ ∨ U = Set.Ioi 0) ∧
        DifferentiableOn ℝ φ A ∧ StrictConvexOn ℝ A φ ∧ deriv φ '' A = U :=
  Optimization.isContractSetting_def A U Θ φ

theorem isContractSetting_iff (A U Θ : Set ℝ) (φ : ℝ → ℝ) :
    IsContractSetting A U Θ φ ↔
      IsOpen A ∧ Θ ⊆ Set.Ioi 0 ∧ (U = Set.univ ∨ U = Set.Ioi 0) ∧
        DifferentiableOn ℝ φ A ∧ StrictConvexOn ℝ A φ ∧ deriv φ '' A = U :=
  Optimization.isContractSetting_iff A U Θ φ

/-- Inverse of `deriv φ` on `A`, mapping `U` onto `A`. -/
abbrev derivInv (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Optimization.derivInv A φ u

theorem derivInv_def (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    derivInv A φ u = by classical exact Function.invFunOn (deriv φ) A u :=
  Optimization.derivInv_def A φ u

namespace IsContractSetting

theorem convex_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    Convex ℝ A :=
  Optimization.IsContractSetting.convex_A h

theorem ordConnected_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    A.OrdConnected :=
  Optimization.IsContractSetting.ordConnected_A h

theorem isOpen_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    IsOpen U :=
  Optimization.IsContractSetting.isOpen_U h

theorem ordConnected_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    U.OrdConnected :=
  Optimization.IsContractSetting.ordConnected_U h

theorem one_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    (1 : ℝ) ∈ U :=
  Optimization.IsContractSetting.one_mem_U h

theorem nonempty_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    U.Nonempty :=
  Optimization.IsContractSetting.nonempty_U h

theorem nonempty_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    A.Nonempty :=
  Optimization.IsContractSetting.nonempty_A h

theorem differentiableAt_phi {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : DifferentiableAt ℝ φ a :=
  Optimization.IsContractSetting.differentiableAt_phi h ha

theorem strictMonoOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    StrictMonoOn (deriv φ) A :=
  Optimization.IsContractSetting.strictMonoOn_deriv h

theorem injOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    InjOn (deriv φ) A :=
  Optimization.IsContractSetting.injOn_deriv h

theorem deriv_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : deriv φ a ∈ U :=
  Optimization.IsContractSetting.deriv_mem_U h ha

theorem div_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u θ : ℝ} (hu : u ∈ U) (hθ : θ ∈ Θ) : u / θ ∈ U :=
  Optimization.IsContractSetting.div_mem_U h hu hθ

theorem derivInv_mem_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : derivInv A φ u ∈ A :=
  Optimization.IsContractSetting.derivInv_mem_A h hu

theorem deriv_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : deriv φ (derivInv A φ u) = u :=
  Optimization.IsContractSetting.deriv_derivInv h hu

theorem derivInv_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : derivInv A φ (deriv φ a) = a :=
  Optimization.IsContractSetting.derivInv_deriv h ha

theorem strictMonoOn_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    StrictMonoOn (derivInv A φ) U :=
  Optimization.IsContractSetting.strictMonoOn_derivInv h

theorem derivInv_lt_derivInv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ < derivInv A φ u₂ ↔ u₁ < u₂ :=
  Optimization.IsContractSetting.derivInv_lt_derivInv_iff h hu₁ hu₂

theorem derivInv_le_derivInv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ ≤ derivInv A φ u₂ ↔ u₁ ≤ u₂ :=
  Optimization.IsContractSetting.derivInv_le_derivInv_iff h hu₁ hu₂

theorem continuousOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    ContinuousOn (deriv φ) A :=
  Optimization.IsContractSetting.continuousOn_deriv h

theorem continuousOn_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    ContinuousOn (derivInv A φ) U :=
  Optimization.IsContractSetting.continuousOn_derivInv h

/-- Bundled homeomorphism `A ≃ₜ U` induced by `deriv φ` and its inverse `derivInv A φ`. -/
abbrev derivHomeomorph {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) : A ≃ₜ U :=
  Optimization.IsContractSetting.derivHomeomorph h

theorem derivHomeomorph_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (a : A) : (h.derivHomeomorph a : ℝ) = deriv φ a.1 :=
  Optimization.IsContractSetting.derivHomeomorph_apply h a

theorem derivHomeomorph_symm_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u : U) : (h.derivHomeomorph.symm u : ℝ) = derivInv A φ u.1 :=
  Optimization.IsContractSetting.derivHomeomorph_symm_apply h u

/-! ### Convex conjugate evaluation and Bregman divergence identities -/

theorem convexConj_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) :
    convexConj A φ (deriv φ a) = ((deriv φ a * a - φ a : ℝ) : EReal) :=
  Optimization.IsContractSetting.convexConj_deriv h ha

theorem convexConj_eq_of_mem {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    convexConj A φ u = ((u * derivInv A φ u - φ (derivInv A φ u) : ℝ) : EReal) :=
  Optimization.IsContractSetting.convexConj_eq_of_mem h hu

theorem convexConj_ne_top {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : convexConj A φ u ≠ ⊤ :=
  Optimization.IsContractSetting.convexConj_ne_top h hu

theorem convexConj_ne_bot {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u : ℝ) : convexConj A φ u ≠ ⊥ :=
  Optimization.IsContractSetting.convexConj_ne_bot h u

theorem coe_toReal_convexConj {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    ((convexConj A φ u).toReal : EReal) = convexConj A φ u :=
  Optimization.IsContractSetting.coe_toReal_convexConj h hu

theorem toReal_convexConj_eq {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    (convexConj A φ u).toReal = u * derivInv A φ u - φ (derivInv A φ u) :=
  Optimization.IsContractSetting.toReal_convexConj_eq h hu

theorem toReal_convexConj_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) :
    (convexConj A φ (deriv φ a)).toReal = deriv φ a * a - φ a :=
  Optimization.IsContractSetting.toReal_convexConj_deriv h ha

/-- Key algebraic bridge between conjugate increments and Bregman divergence: for `u₁, u₂ ∈ U`
with `a₁ = derivInv A φ u₁`,
`(convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal = a₁ * (u₂ - u₁) + bregmanDiv φ a₁ a₂`
where `a₂ = derivInv A φ u₂`. -/
theorem toReal_convexConj_sub_eq_bregmanDiv {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    (convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal =
      derivInv A φ u₁ * (u₂ - u₁) + bregmanDiv φ (derivInv A φ u₁) (derivInv A φ u₂) :=
  Optimization.IsContractSetting.toReal_convexConj_sub_eq_scalarBregmanDiv h hu₁ hu₂

theorem mul_sub_le_toReal_convexConj_sub {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ * (u₂ - u₁) ≤
      (convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal :=
  Optimization.IsContractSetting.mul_sub_le_toReal_convexConj_sub h hu₁ hu₂

theorem monotoneOn_toReal_convexConj_of_nonneg {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (hAnonneg : A ⊆ Set.Ici 0) :
    MonotoneOn (fun u ↦ (convexConj A φ u).toReal) U :=
  Optimization.IsContractSetting.monotoneOn_toReal_convexConj_of_nonneg h hAnonneg

theorem tendsto_bregmanDiv_div_sub_zero {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ bregmanDiv φ x a / (x - a)) (𝓝[≠] a) (𝓝 0) :=
  Optimization.IsContractSetting.tendsto_scalarBregmanDiv_div_sub_zero h ha

theorem tendsto_bregmanDiv_symm_div_sub_zero {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ bregmanDiv φ a x / (x - a)) (𝓝[≠] a) (𝓝 0) :=
  Optimization.IsContractSetting.tendsto_scalarBregmanDiv_symm_div_sub_zero h ha

end IsContractSetting

/-! ### Canonical cost-function instantiations -/

/-- Canonical quadratic effort cost `φ(a) = a ^ 2 / 2` on `A = (0, ∞)` with `U = (0, ∞)`. -/
theorem isContractSetting_halfSq_pos :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) (Set.Ioi 0) (fun a ↦ a ^ 2 / 2) :=
  Optimization.isContractSetting_halfSq_pos

/-- Canonical quadratic effort cost `φ(a) = a ^ 2 / 2` on `A = ℝ` with `U = ℝ`. -/
theorem isContractSetting_halfSq_univ :
    IsContractSetting Set.univ Set.univ (Set.Ioi 0) (fun a ↦ a ^ 2 / 2) :=
  Optimization.isContractSetting_halfSq_univ

/-- Canonical exponential effort cost `φ(a) = exp a` on `A = ℝ` with `U = (0, ∞)`. -/
theorem isContractSetting_exp :
    IsContractSetting Set.univ (Set.Ioi 0) (Set.Ioi 0) Real.exp :=
  Optimization.isContractSetting_exp

end Papers.arxiv_2406_12648
