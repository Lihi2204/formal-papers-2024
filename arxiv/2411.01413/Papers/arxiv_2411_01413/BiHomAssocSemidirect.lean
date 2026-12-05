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
public import Papers.arxiv_2411_01413.BiHomAssocDefs

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Bimodules, Regular Representations, and Semidirect Products of BiHom-Associative Color Algebras

Formalization of left/right representations, bimodules, the regular bimodule, the semidirect
product `g ⋉ V` (including the bimodule equivalence), and the non-symmetric counterexample to the
literal degree-swapped semidirect formula from Section 2 of Othmen Ncib and Sergei Silvestrov
(`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.BiHomAssocLeftRep`,
  `Papers.arxiv_2411_01413.BiHomAssocRightRep`,
  `Papers.arxiv_2411_01413.BiHomAssocBimodule`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.rightMulAction`,
  `Papers.arxiv_2411_01413.BiHomAssocBimodule.regular`.
- `Papers.arxiv_2411_01413.semidirectMul`,
  `Papers.arxiv_2411_01413.literalSemidirectMul`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.semidirect`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.semidirect_isMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.semidirect_bihom_assoc_iff`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.semidirect_iff_bimodule`.
- `Papers.arxiv_2411_01413.counterexample_literal_semidirect_not_assoc`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 272–319):
  - `\label{cond-left-mod-asso-color1}`–`\label{cond-left-mod-asso-color3}`,
    `\label{cond-rep-BiH-ass1}`–`\label{cond-rep-BiH-ass3}`: `BiHomAssocLeftRep`,
    `BiHomAssocRightRep`, `BiHomAssocBimodule`, `BiHomAssocBimodule.regular`.
  - `\label{3-BiHom-ass-direct-sum}`, `\label{mu-direct-sum}`–`\label{beta-direct-sum}`:
    `semidirectMul`, `semidirect`, `semidirect_isMultiplicative`, `semidirect_bihom_assoc_iff`,
    `semidirect_iff_bimodule`.

## Formalization notes

- **Statement discrepancy in Proposition `\label{3-BiHom-ass-direct-sum}`, eq.
  `\label{mu-direct-sum}` (`arXiv:2411.01413v1`)**: Eq. `(2.16)` writes the right-action term on
  `g ⊕ V` as `ε(y, u) r(y) u` rather than `ε(u, y) r(y) u` (whereas lines `307`, `309`, and
  `\label{cond-O-op-BiH-ass-color2}` use `ε(x+y, z)`, `ε(u, y+z)`, and `ε(u, v)`). For symmetric
  `ε` they coincide, whereas for non-symmetric `ε` the literal formula fails BiHom-associativity
  (`counterexample_literal_semidirect_not_assoc`). Using `ε(u, y) r(y) u` restores
  BiHom-associativity and the bimodule equivalence (`semidirect_iff_bimodule`).
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2411_01413

private lemma linearMap_map_units_smul {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (u : Rˣ) (x : M) : f (u • x) = u • f x := by
  rw [Units.smul_def, Units.smul_def, map_smul]

/-! ### 1. Representations, bimodules, and the regular bimodule -/

section Representations

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]
  {𝒢 : Γ → Submodule R g} {ε : ColorAlgebra.CommutationFactor Γ R}

/-- A left representation `(V, l, α_V, β_V)` of a BiHom-associative color algebra `A`. -/
structure BiHomAssocLeftRep (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (V : Type*) [AddCommGroup V] [Module R V] (𝒱 : Γ → Submodule R V) where
  /-- Left action `l : g →ₗ[R] V →ₗ[R] V`. -/
  l : g →ₗ[R] V →ₗ[R] V
  /-- First twisting endomorphism `α_V : V →ₗ[R] V`. -/
  alphaV : V →ₗ[R] V
  /-- Second twisting endomorphism `β_V : V →ₗ[R] V`. -/
  betaV : V →ₗ[R] V
  /-- Degree-zero homogeneity of `l`. -/
  l_even : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 l
  /-- Degree-zero homogeneity of `alphaV`. -/
  alphaV_even : ColorAlgebra.IsEvenLinear 𝒱 𝒱 alphaV
  /-- Degree-zero homogeneity of `betaV`. -/
  betaV_even : ColorAlgebra.IsEvenLinear 𝒱 𝒱 betaV
  /-- Commutativity of `alphaV` and `betaV`. -/
  alphaV_betaV_comm : ∀ v : V, alphaV (betaV v) = betaV (alphaV v)
  /-- Multiplicativity of `alphaV` wrt `l`: `α_V(l(x) u) = l(α(x)) (α_V(u))`. -/
  alphaV_l : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄,
    x ∈ 𝒢 a → u ∈ 𝒱 b → alphaV (l x u) = l (A.alpha x) (alphaV u)
  /-- Multiplicativity of `betaV` wrt `l`: `β_V(l(x) u) = l(β(x)) (β_V(u))`. -/
  betaV_l : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄,
    x ∈ 𝒢 a → u ∈ 𝒱 b → betaV (l x u) = l (A.beta x) (betaV u)

/-- Two left representations of `A` are equal iff their actions and twisting maps coincide. -/
@[ext]
theorem BiHomAssocLeftRep.ext {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    {V : Type*} [AddCommGroup V] [Module R V] {𝒱 : Γ → Submodule R V}
    {L₁ L₂ : BiHomAssocLeftRep A V 𝒱}
    (hl : L₁.l = L₂.l) (hα : L₁.alphaV = L₂.alphaV) (hβ : L₁.betaV = L₂.betaV) : L₁ = L₂ := by
  cases L₁; cases L₂; cases hl; cases hα; cases hβ; rfl

/-- A right representation `(V, r, α_V, β_V)` of a BiHom-associative color algebra `A`. -/
structure BiHomAssocRightRep (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (V : Type*) [AddCommGroup V] [Module R V] (𝒱 : Γ → Submodule R V) where
  /-- Right action `r : g →ₗ[R] V →ₗ[R] V`. -/
  r : g →ₗ[R] V →ₗ[R] V
  /-- First twisting endomorphism `α_V : V →ₗ[R] V`. -/
  alphaV : V →ₗ[R] V
  /-- Second twisting endomorphism `β_V : V →ₗ[R] V`. -/
  betaV : V →ₗ[R] V
  /-- Degree-zero homogeneity of `r`. -/
  r_even : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 r
  /-- Degree-zero homogeneity of `alphaV`. -/
  alphaV_even : ColorAlgebra.IsEvenLinear 𝒱 𝒱 alphaV
  /-- Degree-zero homogeneity of `betaV`. -/
  betaV_even : ColorAlgebra.IsEvenLinear 𝒱 𝒱 betaV
  /-- Commutativity of `alphaV` and `betaV`. -/
  alphaV_betaV_comm : ∀ v : V, alphaV (betaV v) = betaV (alphaV v)
  /-- Multiplicativity of `alphaV` wrt `r`: `α_V(r(x) u) = r(α(x)) (α_V(u))`. -/
  alphaV_r : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄,
    x ∈ 𝒢 a → u ∈ 𝒱 b → alphaV (r x u) = r (A.alpha x) (alphaV u)
  /-- Multiplicativity of `betaV` wrt `r`: `β_V(r(x) u) = r(β(x)) (β_V(u))`. -/
  betaV_r : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄,
    x ∈ 𝒢 a → u ∈ 𝒱 b → betaV (r x u) = r (A.beta x) (betaV u)

/-- Two right representations of `A` are equal iff their actions and twisting maps coincide. -/
@[ext]
theorem BiHomAssocRightRep.ext {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    {V : Type*} [AddCommGroup V] [Module R V] {𝒱 : Γ → Submodule R V}
    {R₁ R₂ : BiHomAssocRightRep A V 𝒱}
    (hr : R₁.r = R₂.r) (hα : R₁.alphaV = R₂.alphaV) (hβ : R₁.betaV = R₂.betaV) : R₁ = R₂ := by
  cases R₁; cases R₂; cases hr; cases hα; cases hβ; rfl

/-- A bimodule `(V, l, r, α_V, β_V)` of a BiHom-associative color algebra `A`. -/
structure BiHomAssocBimodule (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (V : Type*) [AddCommGroup V] [Module R V] (𝒱 : Γ → Submodule R V) extends
    BiHomAssocLeftRep A V 𝒱, BiHomAssocRightRep A V 𝒱 where
  /-- Left associativity: `l(α(x))(l(y)(v)) = l(μ(x, y))(β_V(v))`. -/
  l_mul : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (l y v) = l (A.mul x y) (betaV v)
  /-- Bimodule compatibility: `l(α(x))(r(y)(v)) = ε(a, b) • r(β(y))(l(x)(v))`. -/
  l_r_comm : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (r y v) = ε a b • r (A.beta y) (l x v)
  /-- Right associativity: `r(μ(x, y))(α_V(v)) = ε(a, b) • r(β(y))(r(x)(v))`. -/
  r_mul : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → r (A.mul x y) (alphaV v) = ε a b • r (A.beta y) (r x v)

/-- Underlying right representation of `A` on `V`. -/
add_decl_doc BiHomAssocBimodule.toBiHomAssocRightRep

/-- Two bimodules of `A` are equal iff their left/right actions and twisting maps coincide. -/
@[ext]
theorem BiHomAssocBimodule.ext {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    {V : Type*} [AddCommGroup V] [Module R V] {𝒱 : Γ → Submodule R V}
    {B₁ B₂ : BiHomAssocBimodule A V 𝒱} (hl : B₁.l = B₂.l) (hr : B₁.r = B₂.r)
    (hα : B₁.alphaV = B₂.alphaV) (hβ : B₁.betaV = B₂.betaV) : B₁ = B₂ := by
  cases B₁ with
  | mk L₁ r₁ _ _ _ _ _ _ =>
    cases B₂ with
    | mk L₂ r₂ _ _ _ _ _ _ =>
      have hL : L₁ = L₂ := BiHomAssocLeftRep.ext hl hα hβ; cases hL; cases hr; rfl

section Regular

variable [DecidableEq Γ] [DirectSum.Decomposition 𝒢]

/-- Graded right multiplication action `R(y)(v) = ε(b, c) • μ(v, y)` for `y ∈ 𝒢 b`, `v ∈ 𝒢 c`. -/
noncomputable def BiHomAssocColorAlg.rightMulAction (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    g →ₗ[R] g →ₗ[R] g :=
  ColorAlgebra.gradedTwist₂ 𝒢 𝒢 (fun b c ↦ (ε b c : R)) A.mul.flip

/-- Definitional unfolding of `BiHomAssocColorAlg.rightMulAction`. -/
theorem BiHomAssocColorAlg.rightMulAction_def (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    A.rightMulAction = ColorAlgebra.gradedTwist₂ 𝒢 𝒢 (fun b c ↦ (ε b c : R)) A.mul.flip := rfl

/-- Evaluating `A.rightMulAction` on homogeneous elements `y ∈ 𝒢 b` and `v ∈ 𝒢 c`. -/
theorem BiHomAssocColorAlg.rightMulAction_of_mem (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    {b c : Γ} {y v : g} (hy : y ∈ 𝒢 b) (hv : v ∈ 𝒢 c) :
    A.rightMulAction y v = ε b c • A.mul v y := by
  rw [rightMulAction_def, ColorAlgebra.gradedTwist₂_of_mem 𝒢 𝒢 _ _ hy hv, LinearMap.flip_apply,
    Units.smul_def]

/-- Graded right multiplication `A.rightMulAction` is an even bilinear map. -/
theorem BiHomAssocColorAlg.rightMulAction_isEvenBilinear (A : BiHomAssocColorAlg R Γ g 𝒢 ε) :
    ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 A.rightMulAction :=
  A.mul_even.flip.gradedTwist₂ (fun b c ↦ (ε b c : R))

/-- The regular bimodule `(g, L, R, α, β)` of a multiplicative BiHom-associative color algebra `A`,
with left multiplication `L(x)(v) = μ(x, v)` and graded right multiplication
`R(y)(v) = ε(b, c) • μ(v, y)` for `y ∈ 𝒢 b`, `v ∈ 𝒢 c`. -/
noncomputable def BiHomAssocBimodule.regular (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) : BiHomAssocBimodule A g 𝒢 where
  l := A.mul
  r := A.rightMulAction
  alphaV := A.alpha
  betaV := A.beta
  l_even := A.mul_even
  r_even := A.rightMulAction_isEvenBilinear
  alphaV_even := A.alpha_even
  betaV_even := A.beta_even
  alphaV_betaV_comm := A.alpha_beta_comm
  alphaV_l := fun _ _ _ _ hx hu ↦ (hA.mul_alpha hx hu).symm
  betaV_l := fun _ _ _ _ hx hu ↦ (hA.mul_beta hx hu).symm
  alphaV_r := fun _ _ _ _ hx hu ↦ by
    rw [A.rightMulAction_of_mem hx hu, A.rightMulAction_of_mem (A.alpha_even.map_mem hx)
      (A.alpha_even.map_mem hu), linearMap_map_units_smul, hA.mul_alpha hu hx]
  betaV_r := fun _ _ _ _ hx hu ↦ by
    rw [A.rightMulAction_of_mem hx hu, A.rightMulAction_of_mem (A.beta_even.map_mem hx)
      (A.beta_even.map_mem hu), linearMap_map_units_smul, hA.mul_beta hu hx]
  l_mul := fun _ _ _ _ _ _ hx hy hv ↦ A.bihom_assoc hx hy hv
  l_r_comm := fun a b c x y v hx hy hv ↦ by
    rw [A.rightMulAction_of_mem hy hv, A.rightMulAction_of_mem (A.beta_even.map_mem hy)
      (A.mul_even.map_mem hx hv), linearMap_map_units_smul, A.bihom_assoc hx hv hy,
      smul_smul, ε.map_add_right, ← mul_assoc, ε.mul_swap, one_mul]
  r_mul := fun a b c x y v hx hy hv ↦ by
    rw [A.rightMulAction_of_mem (A.mul_even.map_mem hx hy) (A.alpha_even.map_mem hv),
      A.rightMulAction_of_mem hx hv, linearMap_map_units_smul,
      A.rightMulAction_of_mem (A.beta_even.map_mem hy) (A.mul_even.map_mem hv hx),
      A.bihom_assoc hv hx hy, smul_smul, smul_smul, ε.map_add_left, ε.map_add_right]
    congr 1
    rw [← one_mul (ε a c * ε b c), ← ε.mul_swap a b]
    simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Left action of `BiHomAssocBimodule.regular`. -/
@[simp]
theorem BiHomAssocBimodule.regular_l (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) : (BiHomAssocBimodule.regular A hA).l = A.mul := rfl

/-- Right action of `BiHomAssocBimodule.regular`. -/
@[simp]
theorem BiHomAssocBimodule.regular_r (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) : (BiHomAssocBimodule.regular A hA).r = A.rightMulAction := rfl

/-- First twisting map of `BiHomAssocBimodule.regular`. -/
@[simp]
theorem BiHomAssocBimodule.regular_alphaV (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) : (BiHomAssocBimodule.regular A hA).alphaV = A.alpha := rfl

/-- Second twisting map of `BiHomAssocBimodule.regular`. -/
@[simp]
theorem BiHomAssocBimodule.regular_betaV (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) : (BiHomAssocBimodule.regular A hA).betaV = A.beta := rfl

end Regular

end Representations

/-! ### 2. Semidirect product `g ⋉ V` -/

section Semidirect

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

section SemidirectOps

variable (𝒢 : Γ → Submodule R g) (𝒱 : Γ → Submodule R V)
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
  (ε : ColorAlgebra.CommutationFactor Γ R) (μ : g →ₗ[R] g →ₗ[R] g) (l r : g →ₗ[R] V →ₗ[R] V)

/-- The semidirect product multiplication on `g × V`, acting on `(x, u)` and `(y, v)` with
`u ∈ 𝒱 a` and `y ∈ 𝒢 b` by `(μ x y, l x v + ε a b • r y u)`. -/
noncomputable def semidirectMul : (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  let rTwisted := ColorAlgebra.gradedTwist₂ 𝒱 𝒢 (fun a b ↦ (ε a b : R)) r.flip
  LinearMap.mk₂ R (fun p q : g × V ↦ (μ p.1 q.1, l p.1 q.2 + rTwisted p.2 q.1))
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])

/-- Definitional evaluation of `semidirectMul` on arbitrary pairs `(x, u)` and `(y, v)`. -/
theorem semidirectMul_def (x y : g) (u v : V) :
    semidirectMul 𝒢 𝒱 ε μ l r (x, u) (y, v) =
      (μ x y, l x v + ColorAlgebra.gradedTwist₂ 𝒱 𝒢 (fun a b ↦ (ε a b : R)) r.flip u y) := rfl

/-- Evaluating `semidirectMul 𝒢 𝒱 ε μ l r` on `(x, u)` and `(y, v)` when `u ∈ 𝒱 a` and `y ∈ 𝒢 b`
yields `(μ x y, l x v + ε a b • r y u)`. -/
theorem semidirectMul_of_mem {a b : Γ} {x y : g} {u v : V} (hu : u ∈ 𝒱 a) (hy : y ∈ 𝒢 b) :
    semidirectMul 𝒢 𝒱 ε μ l r (x, u) (y, v) = (μ x y, l x v + ε a b • r y u) := by
  rw [semidirectMul_def, ColorAlgebra.gradedTwist₂_of_mem 𝒱 𝒢 _ _ hu hy, LinearMap.flip_apply,
    Units.smul_def]

/-- The literal degree-swapped semidirect product multiplication on `g × V`, acting on `(x, u)` and
`(y, v)` with `u ∈ 𝒱 a` and `y ∈ 𝒢 b` by `(μ x y, l x v + ε b a • r y u)`. -/
noncomputable def literalSemidirectMul : (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  let rTwisted := ColorAlgebra.gradedTwist₂ 𝒱 𝒢 (fun a b ↦ (ε b a : R)) r.flip
  LinearMap.mk₂ R (fun p q : g × V ↦ (μ p.1 q.1, l p.1 q.2 + rTwisted p.2 q.1))
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])

/-- Evaluating `literalSemidirectMul 𝒢 𝒱 ε μ l r` on `(x, u)` and `(y, v)` when `u ∈ 𝒱 a` and
`y ∈ 𝒢 b` yields `(μ x y, l x v + ε b a • r y u)`. -/
theorem literalSemidirectMul_of_mem {a b : Γ} {x y : g} {u v : V} (hu : u ∈ 𝒱 a) (hy : y ∈ 𝒢 b) :
    literalSemidirectMul 𝒢 𝒱 ε μ l r (x, u) (y, v) = (μ x y, l x v + ε b a • r y u) := by
  change (μ x y, l x v + ColorAlgebra.gradedTwist₂ 𝒱 𝒢 (fun a b ↦ (ε b a : R)) r.flip u y) = _
  rw [ColorAlgebra.gradedTwist₂_of_mem 𝒱 𝒢 _ _ hu hy, LinearMap.flip_apply, Units.smul_def]

private lemma literalSemidirectMul_zero_fst (x y : g) (v : V) :
    literalSemidirectMul 𝒢 𝒱 ε μ l r (x, 0) (y, v) = (μ x y, l x v) := by
  change (μ x y, l x v + ColorAlgebra.gradedTwist₂ 𝒱 𝒢 (fun a b ↦ (ε b a : R)) r.flip 0 y) = _
  rw [map_zero, LinearMap.zero_apply, add_zero]

private lemma semidirectMul_zero_fst (x y : g) (v : V) :
    semidirectMul 𝒢 𝒱 ε μ l r (x, 0) (y, v) = (μ x y, l x v) := by
  rw [semidirectMul_def, map_zero, LinearMap.zero_apply, add_zero]

private lemma semidirectMul_snd_zero (x : g) (u v : V) :
    semidirectMul 𝒢 𝒱 ε μ l r (x, u) (0, v) = (0, l x v) := by
  rw [semidirectMul_def, map_zero, map_zero, add_zero]

private lemma semidirectMul_zero_zero_right {a b : Γ} {x y : g} {u : V}
    (hu : u ∈ 𝒱 a) (hy : y ∈ 𝒢 b) :
    semidirectMul 𝒢 𝒱 ε μ l r (x, u) (y, 0) = (μ x y, ε a b • r y u) := by
  rw [semidirectMul_of_mem 𝒢 𝒱 ε μ l r hu hy, map_zero, zero_add]

end SemidirectOps

/-- The semidirect product multiplication is even for `ColorAlgebra.prodGrading 𝒢 𝒱` whenever `μ`,
`l`, and `r` are even bilinear maps. -/
theorem semidirectMul_isEvenBilinear {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    (ε : ColorAlgebra.CommutationFactor Γ R)
    {μ : g →ₗ[R] g →ₗ[R] g} {l r : g →ₗ[R] V →ₗ[R] V}
    (hμ : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 μ) (hl : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 l)
    (hr : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 r) :
    ColorAlgebra.IsEvenBilinear (ColorAlgebra.prodGrading 𝒢 𝒱) (ColorAlgebra.prodGrading 𝒢 𝒱)
      (ColorAlgebra.prodGrading 𝒢 𝒱) (semidirectMul 𝒢 𝒱 ε μ l r) := by
  rintro a b ⟨x, u⟩ ⟨y, v⟩ hp hq
  rcases ColorAlgebra.mem_prodGrading_iff.mp hp with ⟨hx, hu⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hq with ⟨hy, hv⟩
  rw [semidirectMul_of_mem 𝒢 𝒱 ε μ l r hu hy, ColorAlgebra.mem_prodGrading_iff]
  refine ⟨hμ.map_mem hx hy, Submodule.add_mem _ (hl.map_mem hx hv) ?_⟩
  rw [Units.smul_def]
  exact Submodule.smul_mem _ (ε a b : R) (by rw [add_comm a b]; exact hr.map_mem hy hu)

/-- BiHom-associativity of `semidirectMul 𝒢 𝒱 ε A.mul l r` on homogeneous triples from the three
bimodule associativity axioms. -/
theorem semidirectMul_bihom_assoc {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : ColorAlgebra.CommutationFactor Γ R} (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    {l r : g →ₗ[R] V →ₗ[R] V} {αV βV : V →ₗ[R] V}
    (hl : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 l) (hr : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 r)
    (hαV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 αV)
    (hl_mul : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (l y v) = l (A.mul x y) (βV v))
    (hl_r : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (r y v) = ε a b • r (A.beta y) (l x v))
    (hr_mul : ∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → r (A.mul x y) (αV v) = ε a b • r (A.beta y) (r x v))
    {a b c : Γ} {p q s : g × V}
    (hp : p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a) (hq : q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b)
    (hs : s ∈ ColorAlgebra.prodGrading 𝒢 𝒱 c) :
    semidirectMul 𝒢 𝒱 ε A.mul l r (A.alpha.prodMap αV p)
        (semidirectMul 𝒢 𝒱 ε A.mul l r q s) =
      semidirectMul 𝒢 𝒱 ε A.mul l r (semidirectMul 𝒢 𝒱 ε A.mul l r p q)
        (A.beta.prodMap βV s) := by
  rcases p with ⟨x, u⟩; rcases q with ⟨y, v⟩; rcases s with ⟨z, w⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hp with ⟨hx, hu⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hq with ⟨hy, hv⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hs with ⟨hz, hw⟩
  have hsum_mem : l x v + ε a b • r y u ∈ 𝒱 (a + b) := by
    refine Submodule.add_mem _ (hl.map_mem hx hv) ?_
    rw [Units.smul_def]
    exact Submodule.smul_mem _ (ε a b : R) (by rw [add_comm a b]; exact hr.map_mem hy hu)
  rw [semidirectMul_of_mem 𝒢 𝒱 ε A.mul l r hv hz, semidirectMul_of_mem 𝒢 𝒱 ε A.mul l r hu hy]
  change semidirectMul 𝒢 𝒱 ε A.mul l r (A.alpha x, αV u) (A.mul y z, l y w + ε b c • r z v) =
    semidirectMul 𝒢 𝒱 ε A.mul l r (A.mul x y, l x v + ε a b • r y u) (A.beta z, βV w)
  rw [semidirectMul_of_mem 𝒢 𝒱 ε A.mul l r (hαV.map_mem hu) (A.mul_even.map_mem hy hz),
    semidirectMul_of_mem 𝒢 𝒱 ε A.mul l r hsum_mem (A.beta_even.map_mem hz)]
  ext
  · exact A.bihom_assoc hx hy hz
  · simp only [map_add, linearMap_map_units_smul]
    rw [hl_mul hx hy hw, hl_r hx hz hv, hr_mul hy hz hu]
    simp only [smul_add, smul_smul, ε.map_add_left, ε.map_add_right]
    have h1 : ε b c * ε a c = ε a c * ε b c := mul_comm _ _
    have h2 : ε a b * ε a c * ε b c = ε a c * ε b c * ε a b := by simp only [mul_assoc, mul_comm]
    rw [h1, h2, add_assoc]

section SemidirectBundle

variable {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
  {ε : ColorAlgebra.CommutationFactor Γ R}

/-- The semidirect product BiHom-associative color algebra `g ⋉ V` associated with a bimodule `B`
of `A`, equipped with `ColorAlgebra.prodGrading 𝒢 𝒱`, `semidirectMul 𝒢 𝒱 ε A.mul B.l B.r`, and
twisting maps `A.alpha.prodMap B.alphaV` and `A.beta.prodMap B.betaV`. -/
noncomputable def BiHomAssocColorAlg.semidirect (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) :
    BiHomAssocColorAlg R Γ (g × V) (ColorAlgebra.prodGrading 𝒢 𝒱) ε where
  mul := semidirectMul 𝒢 𝒱 ε A.mul B.l B.r
  alpha := A.alpha.prodMap B.alphaV
  beta := A.beta.prodMap B.betaV
  mul_even := semidirectMul_isEvenBilinear ε A.mul_even B.l_even B.r_even
  alpha_even := A.alpha_even.prodMap B.alphaV_even
  beta_even := A.beta_even.prodMap B.betaV_even
  alpha_beta_comm := fun ⟨x, u⟩ ↦ Prod.ext (A.alpha_beta_comm x) (B.alphaV_betaV_comm u)
  bihom_assoc := fun _ _ _ _ _ _ hp hq hs ↦
    semidirectMul_bihom_assoc A B.l_even B.r_even B.alphaV_even
      B.l_mul B.l_r_comm B.r_mul hp hq hs

/-- Multiplication of `BiHomAssocColorAlg.semidirect`. -/
@[simp]
theorem BiHomAssocColorAlg.semidirect_mul (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) :
    (A.semidirect B).mul = semidirectMul 𝒢 𝒱 ε A.mul B.l B.r := rfl

/-- First twisting map of `BiHomAssocColorAlg.semidirect`. -/
@[simp]
theorem BiHomAssocColorAlg.semidirect_alpha (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) :
    (A.semidirect B).alpha = A.alpha.prodMap B.alphaV := rfl

/-- Second twisting map of `BiHomAssocColorAlg.semidirect`. -/
@[simp]
theorem BiHomAssocColorAlg.semidirect_beta (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) :
    (A.semidirect B).beta = A.beta.prodMap B.betaV := rfl

private lemma semidirectMul_prodMap_eq {μ : g →ₗ[R] g →ₗ[R] g} {l r : g →ₗ[R] V →ₗ[R] V}
    {f : g →ₗ[R] g} {fV : V →ₗ[R] V}
    (hf : ColorAlgebra.IsEvenLinear 𝒢 𝒢 f) (hfV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 fV)
    (hfμ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ (f x) (f y) = f (μ x y))
    (hfl : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄, x ∈ 𝒢 a → u ∈ 𝒱 b → fV (l x u) = l (f x) (fV u))
    (hfr : ∀ ⦃a b : Γ⦄ ⦃x : g⦄ ⦃u : V⦄, x ∈ 𝒢 a → u ∈ 𝒱 b → fV (r x u) = r (f x) (fV u))
    {a b : Γ} {p q : g × V}
    (hp : p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a) (hq : q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b) :
    semidirectMul 𝒢 𝒱 ε μ l r (f.prodMap fV p) (f.prodMap fV q) =
      f.prodMap fV (semidirectMul 𝒢 𝒱 ε μ l r p q) := by
  rcases p with ⟨x, u⟩; rcases q with ⟨y, v⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hp with ⟨hx, hu⟩
  rcases ColorAlgebra.mem_prodGrading_iff.mp hq with ⟨hy, hv⟩
  change semidirectMul 𝒢 𝒱 ε μ l r (f x, fV u) (f y, fV v) =
    f.prodMap fV (semidirectMul 𝒢 𝒱 ε μ l r (x, u) (y, v))
  rw [semidirectMul_of_mem 𝒢 𝒱 ε μ l r (hfV.map_mem hu) (hf.map_mem hy),
    semidirectMul_of_mem 𝒢 𝒱 ε μ l r hu hy]
  ext
  · exact hfμ hx hy
  · simp only [LinearMap.prodMap_apply, map_add, linearMap_map_units_smul, hfl hx hv, hfr hy hu]

/-- The semidirect product `A.semidirect B` is multiplicative whenever `A` is multiplicative. -/
theorem BiHomAssocColorAlg.semidirect_isMultiplicative (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) (hA : A.IsMultiplicative) :
    (A.semidirect B).IsMultiplicative :=
  ⟨fun _ _ _ _ hp hq ↦
      semidirectMul_prodMap_eq A.alpha_even B.alphaV_even hA.1 B.alphaV_l B.alphaV_r hp hq,
    fun _ _ _ _ hp hq ↦
      semidirectMul_prodMap_eq A.beta_even B.betaV_even hA.2 B.betaV_l B.betaV_r hp hq⟩

/-- Equivalence between BiHom-associativity of `semidirectMul 𝒢 𝒱 ε A.mul l r` on
`ColorAlgebra.prodGrading 𝒢 𝒱` and the bimodule axioms `l_mul`, `l_r_comm`, and `r_mul`. -/
theorem BiHomAssocColorAlg.semidirect_bihom_assoc_iff (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (l r : g →ₗ[R] V →ₗ[R] V) (αV βV : V →ₗ[R] V)
    (hl : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 l) (hr : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 r)
    (hαV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 αV) :
    (∀ ⦃a b c : Γ⦄ ⦃p q s : g × V⦄,
        p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a → q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b →
        s ∈ ColorAlgebra.prodGrading 𝒢 𝒱 c →
        semidirectMul 𝒢 𝒱 ε A.mul l r (A.alpha.prodMap αV p)
            (semidirectMul 𝒢 𝒱 ε A.mul l r q s) =
          semidirectMul 𝒢 𝒱 ε A.mul l r (semidirectMul 𝒢 𝒱 ε A.mul l r p q)
            (A.beta.prodMap βV s)) ↔
      (∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
          x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (l y v) = l (A.mul x y) (βV v)) ∧
        (∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
          x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c → l (A.alpha x) (r y v) = ε a b • r (A.beta y) (l x v)) ∧
        (∀ ⦃a b c : Γ⦄ ⦃x y : g⦄ ⦃v : V⦄,
          x ∈ 𝒢 a → y ∈ 𝒢 b → v ∈ 𝒱 c →
            r (A.mul x y) (αV v) = ε a b • r (A.beta y) (r x v)) := by
  constructor
  · intro hassoc
    refine ⟨?_, ?_, ?_⟩
    · intro a b c x y v hx hy hv
      have h2 := congrArg Prod.snd <| hassoc (a := a) (b := b) (c := c)
        (p := (x, 0)) (q := (y, 0)) (s := (0, v))
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hv⟩)
      simpa only [LinearMap.prodMap_apply, map_zero, semidirectMul_zero_fst] using h2
    · intro a b c x y v hx hy hv
      have h2 := congrArg Prod.snd <| hassoc (a := a) (b := c) (c := b)
        (p := (x, 0)) (q := (0, v)) (s := (y, 0))
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hv⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
      simp only [LinearMap.prodMap_apply, map_zero, semidirectMul_snd_zero] at h2
      rw [semidirectMul_of_mem 𝒢 𝒱 ε A.mul l r hv hy,
        semidirectMul_zero_fst, semidirectMul_zero_zero_right 𝒢 𝒱 ε A.mul l r
          (hl.map_mem hx hv) (A.beta_even.map_mem hy)] at h2
      have h3 : ε c b • l (A.alpha x) (r y v) = ε (a + c) b • r (A.beta y) (l x v) := by
        simpa [Units.smul_def] using h2
      rw [ε.map_add_left, mul_comm (ε a b) (ε c b), mul_smul] at h3
      simpa only [ε.smul_swap_smul] using congrArg (fun m ↦ ε b c • m) h3
    · intro a b c x y v hx hy hv
      have h2 := congrArg Prod.snd <| hassoc (a := c) (b := a) (c := b)
        (p := (0, v)) (q := (x, 0)) (s := (y, 0))
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hv⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
        (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
      simp only [LinearMap.prodMap_apply, semidirectMul_zero_fst, map_zero] at h2
      have hrxv : ε c a • r x v ∈ 𝒱 (c + a) := by
        rw [Units.smul_def]
        exact Submodule.smul_mem _ _ (by rw [add_comm c a]; exact hr.map_mem hx hv)
      rw [semidirectMul_zero_zero_right 𝒢 𝒱 ε A.mul l r
          (hαV.map_mem hv) (A.mul_even.map_mem hx hy),
        semidirectMul_zero_zero_right 𝒢 𝒱 ε A.mul l r hv hx,
        semidirectMul_zero_zero_right 𝒢 𝒱 ε A.mul l r hrxv (A.beta_even.map_mem hy)] at h2
      have h3 : (ε c a * ε c b) • r (A.mul x y) (αV v) =
          (ε c a * ε c b) • (ε a b • r (A.beta y) (r x v)) := by
        have h' : ε c (a + b) • r (A.mul x y) (αV v) =
            ε (c + a) b • (ε c a • r (A.beta y) (r x v)) := by
          simpa only [linearMap_map_units_smul] using h2
        rw [smul_smul, ε.map_add_left, ε.map_add_right] at h'
        rw [h', smul_smul]; congr 1; simp only [mul_left_comm, mul_comm]
      have h4 := congrArg (fun m ↦ (ε c a * ε c b)⁻¹ • m) h3
      rw [smul_smul, inv_mul_cancel, one_smul, smul_smul, inv_mul_cancel, one_smul] at h4
      exact h4
  · rintro ⟨hl_mul, hl_r, hr_mul⟩ a b c p q s hp hq hs
    exact semidirectMul_bihom_assoc A hl hr hαV hl_mul hl_r hr_mul hp hq hs

private lemma semidirect_mul_extract_l {μ : g →ₗ[R] g →ₗ[R] g} {l r : g →ₗ[R] V →ₗ[R] V}
    {f : g →ₗ[R] g} {fV : V →ₗ[R] V}
    (hmult : ∀ ⦃a b : Γ⦄ ⦃p q : g × V⦄,
      p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a → q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b →
      semidirectMul 𝒢 𝒱 ε μ l r (f.prodMap fV p) (f.prodMap fV q) =
        f.prodMap fV (semidirectMul 𝒢 𝒱 ε μ l r p q))
    {a b : Γ} {x : g} {u : V} (hx : x ∈ 𝒢 a) (hu : u ∈ 𝒱 b) : fV (l x u) = l (f x) (fV u) := by
  have hm2 := congrArg Prod.snd <| hmult
    (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    (ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hu⟩)
  simpa only [LinearMap.prodMap_apply, map_zero, semidirectMul_zero_fst] using hm2.symm

private lemma semidirect_mul_extract_r {μ : g →ₗ[R] g →ₗ[R] g} {l r : g →ₗ[R] V →ₗ[R] V}
    {f : g →ₗ[R] g} {fV : V →ₗ[R] V}
    (hf : ColorAlgebra.IsEvenLinear 𝒢 𝒢 f) (hfV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 fV)
    (hmult : ∀ ⦃a b : Γ⦄ ⦃p q : g × V⦄,
      p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a → q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b →
      semidirectMul 𝒢 𝒱 ε μ l r (f.prodMap fV p) (f.prodMap fV q) =
        f.prodMap fV (semidirectMul 𝒢 𝒱 ε μ l r p q))
    {a b : Γ} {x : g} {u : V} (hx : x ∈ 𝒢 a) (hu : u ∈ 𝒱 b) : fV (r x u) = r (f x) (fV u) := by
  have hm2 := congrArg Prod.snd <| hmult
    (ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hu⟩)
    (ColorAlgebra.mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
  simp only [LinearMap.prodMap_apply, map_zero] at hm2
  rw [semidirectMul_zero_zero_right 𝒢 𝒱 ε μ l r (hfV.map_mem hu) (hf.map_mem hx),
    semidirectMul_zero_zero_right 𝒢 𝒱 ε μ l r hu hx] at hm2
  have h3 : ε b a • r (f x) (fV u) = ε b a • fV (r x u) := by
    simpa [linearMap_map_units_smul] using hm2
  simpa only [ε.smul_swap_smul] using (congrArg (fun m ↦ ε a b • m) h3).symm

/-- Full characterization of a bimodule of a multiplicative BiHom-associative color algebra `A`:
given even actions `l, r` and even commuting twisting maps `αV, βV`, the semidirect product on
`g × V` is BiHom-associative and multiplicative on `ColorAlgebra.prodGrading 𝒢 𝒱` iff
`(l, r, αV, βV)` satisfies all bimodule axioms. -/
theorem BiHomAssocColorAlg.semidirect_iff_bimodule (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hA : A.IsMultiplicative) (l r : g →ₗ[R] V →ₗ[R] V) (αV βV : V →ₗ[R] V)
    (hl : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 l) (hr : ColorAlgebra.IsEvenBilinear 𝒢 𝒱 𝒱 r)
    (hαV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 αV) (hβV : ColorAlgebra.IsEvenLinear 𝒱 𝒱 βV)
    (hcommV : ∀ v : V, αV (βV v) = βV (αV v)) :
    (∃ S : BiHomAssocColorAlg R Γ (g × V) (ColorAlgebra.prodGrading 𝒢 𝒱) ε,
        S.mul = semidirectMul 𝒢 𝒱 ε A.mul l r ∧ S.alpha = A.alpha.prodMap αV ∧
          S.beta = A.beta.prodMap βV ∧ S.IsMultiplicative) ↔
      ∃ B : BiHomAssocBimodule A V 𝒱,
        B.l = l ∧ B.r = r ∧ B.alphaV = αV ∧ B.betaV = βV := by
  constructor
  · rintro ⟨S, hSmul, hSα, hSβ, hSmult⟩
    obtain ⟨hl_mul, hl_r, hr_mul⟩ := (A.semidirect_bihom_assoc_iff l r αV βV hl hr hαV).mp
      fun _ _ _ _ _ _ hp hq hs ↦ by simpa only [hSmul, hSα, hSβ] using S.bihom_assoc hp hq hs
    have hα_mult : ∀ ⦃a b : Γ⦄ ⦃p q : g × V⦄,
        p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a → q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b →
        semidirectMul 𝒢 𝒱 ε A.mul l r (A.alpha.prodMap αV p) (A.alpha.prodMap αV q) =
          A.alpha.prodMap αV (semidirectMul 𝒢 𝒱 ε A.mul l r p q) := fun _ _ _ _ hp hq ↦ by
      simpa only [hSmul, hSα] using hSmult.mul_alpha hp hq
    have hβ_mult : ∀ ⦃a b : Γ⦄ ⦃p q : g × V⦄,
        p ∈ ColorAlgebra.prodGrading 𝒢 𝒱 a → q ∈ ColorAlgebra.prodGrading 𝒢 𝒱 b →
        semidirectMul 𝒢 𝒱 ε A.mul l r (A.beta.prodMap βV p) (A.beta.prodMap βV q) =
          A.beta.prodMap βV (semidirectMul 𝒢 𝒱 ε A.mul l r p q) := fun _ _ _ _ hp hq ↦ by
      simpa only [hSmul, hSβ] using hSmult.mul_beta hp hq
    refine ⟨⟨⟨l, αV, βV, hl, hαV, hβV, hcommV,
        fun _ _ _ _ hx hu ↦ semidirect_mul_extract_l hα_mult hx hu,
        fun _ _ _ _ hx hu ↦ semidirect_mul_extract_l hβ_mult hx hu⟩,
      r, hr,
      fun _ _ _ _ hx hu ↦ semidirect_mul_extract_r A.alpha_even hαV hα_mult hx hu,
      fun _ _ _ _ hx hu ↦ semidirect_mul_extract_r A.beta_even hβV hβ_mult hx hu,
      hl_mul, hl_r, hr_mul⟩, rfl, rfl, rfl, rfl⟩
  · rintro ⟨B, rfl, rfl, rfl, rfl⟩
    exact ⟨A.semidirect B, rfl, rfl, rfl, A.semidirect_isMultiplicative B hA⟩

end SemidirectBundle

end Semidirect

/-! ### 3. Counterexample to the literal degree-swapped semidirect product formula -/

section Counterexample

private def stdVec (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : Fin n → R :=
  LinearMap.single R (fun _ : Fin n ↦ R) i 1

private def finSpanGrading (R : Type*) [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (a : Γ) : Submodule R (Fin n → R) :=
  Submodule.span R (stdVec R '' {i | d i = a})

private lemma stdVec_mem_finSpanGrading {R : Type*} [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (i : Fin n) : stdVec R i ∈ finSpanGrading R d (d i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma smul_units_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (u : Rˣ) (m : M) : r • u • m = u • r • m := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

@[instance_reducible]
private noncomputable def decompositionFinSpanGrading (R : Type*) [CommRing R] {Γ : Type*}
    [DecidableEq Γ] {n : ℕ} (d : Fin n → Γ) : DirectSum.Decomposition (finSpanGrading R d) := by
  have h := (_root_.Pi.basisFun R (Fin n)).isInternal_span_image_fiber d
  have hfam : (fun a : Γ ↦ Submodule.span R (_root_.Pi.basisFun R (Fin n) '' {i | d i = a})) =
      finSpanGrading R d := by funext a; congr 1; ext v; simp [_root_.Pi.basisFun_apply, stdVec]
  rw [hfam] at h; exact h.chooseDecomposition

private lemma isEvenBilinear_finSpanGrading {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hcoord : ∀ (i j k : Fin n), d k ≠ d i + d j → B (stdVec R i) (stdVec R j) k = 0) :
    ColorAlgebra.IsEvenBilinear (finSpanGrading R d) (finSpanGrading R d)
      (finSpanGrading R d) B := by
  intro a b x y hx hy
  refine Submodule.span_induction (p := fun u _ ↦ B u y ∈ finSpanGrading R d (a + b))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ B (stdVec R i) v ∈ finSpanGrading R d (d i + b))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hy
  rintro _ ⟨j, rfl, rfl⟩
  have hbasis : B (stdVec R i) (stdVec R j) =
      ∑ k : Fin n, B (stdVec R i) (stdVec R j) k • stdVec R k := by
    funext t; simp [stdVec, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hdk : d k = d i + d j
  · rw [← hdk]; exact Submodule.smul_mem _ _ (stdVec_mem_finSpanGrading d k)
  · rw [hcoord i j k hdk, zero_smul]; exact Submodule.zero_mem _

private lemma isBiHomCommutative_finSpanGrading {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) (ε : ColorAlgebra.CommutationFactor Γ R)
    (A : BiHomAssocColorAlg R Γ (Fin n → R) (finSpanGrading R d) ε)
    (hgen : ∀ i j : Fin n, A.mul (A.beta (stdVec R i)) (A.alpha (stdVec R j)) =
      ε (d i) (d j) • A.mul (A.beta (stdVec R j)) (A.alpha (stdVec R i))) :
    A.IsBiHomCommutative := by
  intro a b x y hx hy
  refine Submodule.span_induction (p := fun x' _ ↦
      A.mul (A.beta x') (A.alpha y) = ε a b • A.mul (A.beta y) (A.alpha x'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y' _ ↦
      A.mul (A.beta (stdVec R i)) (A.alpha y') =
      ε (d i) b • A.mul (A.beta y') (A.alpha (stdVec R i)))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm]) hy
  rintro _ ⟨j, rfl, rfl⟩; exact hgen i j

private def qExtDeg : Fin 4 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)

private def qExtMul {R : Type*} [CommRing R] (w : R) :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with
      | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0 | 2 => x 0 * y 2 + x 2 * y 0
      | 3 => x 0 * y 3 + x 1 * y 2 + w * (x 2 * y 1) + x 3 * y 0)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private def qExtAlg {R : Type*} [CommRing R] (u : Rˣ) :
    BiHomAssocColorAlg R (ℤ × ℤ) (Fin 4 → R) (finSpanGrading R qExtDeg)
      (ColorAlgebra.CommutationFactor.skewExpIntProd u) where
  mul := qExtMul (u⁻¹ : Rˣ).val
  alpha := LinearMap.id
  beta := LinearMap.id
  mul_even := by
    refine isEvenBilinear_finSpanGrading qExtDeg fun i j k hdeg ↦ ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [stdVec, qExtDeg, qExtMul]
  alpha_even := ColorAlgebra.isEvenLinear_id _
  beta_even := ColorAlgebra.isEvenLinear_id _
  alpha_beta_comm _ := rfl
  bihom_assoc _ _ _ x y z _ _ _ := by funext i; fin_cases i <;> simp [qExtMul] <;> ring

/-- Over any field `K` of characteristic zero (such as `ℚ` or `ℂ`, using `u = 2 : Kˣ`), the
literal degree-swapped semidirect product formula `μ(x, y) + l(x) v + ε(y, u) • r(y) u` fails
BiHom-associativity on the unital, associative, multiplicative, `ε`-commutative `(ℤ × ℤ)`-graded
quantum exterior plane and its regular bimodule. -/
theorem counterexample_literal_semidirect_not_assoc {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : ColorAlgebra.CommutationFactor (ℤ × ℤ) K)
      (A : BiHomAssocColorAlg K (ℤ × ℤ) (Fin 4 → K) 𝒢 ε) (hMult : A.IsMultiplicative),
      let _ := h𝒢; let B := BiHomAssocBimodule.regular A hMult
      ¬ ε.IsSymmetric ∧ A.IsAssocColor ∧ A.IsBiHomCommutative ∧
        ∃ (a b c : ℤ × ℤ) (p q s : (Fin 4 → K) × (Fin 4 → K)),
          p ∈ ColorAlgebra.prodGrading 𝒢 𝒢 a ∧ q ∈ ColorAlgebra.prodGrading 𝒢 𝒢 b ∧
          s ∈ ColorAlgebra.prodGrading 𝒢 𝒢 c ∧
          literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (A.alpha.prodMap B.alphaV p)
              (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r q s) ≠
            literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r
              (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r p q) (A.beta.prodMap B.betaV s) := by
  let u : Kˣ := Units.mk0 (2 : K) (by norm_num)
  have hu : u ^ 2 ≠ 1 := fun h ↦ by
    have hval : ((u ^ 2 : Kˣ) : K) = 1 := congrArg Units.val h; norm_num [u] at hval
  let 𝒢 := finSpanGrading K qExtDeg
  let h𝒢 : DirectSum.Decomposition 𝒢 := decompositionFinSpanGrading K qExtDeg
  let ε := ColorAlgebra.CommutationFactor.skewExpIntProd u
  let A := qExtAlg u
  have hAssoc : A.IsAssocColor := ⟨rfl, rfl⟩
  have hMult : A.IsMultiplicative := hAssoc.isMultiplicative
  let B := BiHomAssocBimodule.regular A hMult
  have hC : A.IsBiHomCommutative := by
    refine isBiHomCommutative_finSpanGrading qExtDeg _ A fun i j ↦ ?_
    change qExtMul (u⁻¹ : Kˣ).val (stdVec K i) (stdVec K j) =
      ColorAlgebra.CommutationFactor.skewExpIntProd u (qExtDeg i) (qExtDeg j) •
        qExtMul (u⁻¹ : Kˣ).val (stdVec K j) (stdVec K i)
    rw [Units.smul_def, ColorAlgebra.CommutationFactor.skewExpIntProd_apply]
    funext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [stdVec, qExtDeg, qExtMul]
  have he0 : stdVec K 0 ∈ 𝒢 (0, 0) := stdVec_mem_finSpanGrading qExtDeg 0
  have he1 : stdVec K 1 ∈ 𝒢 (1, 0) := stdVec_mem_finSpanGrading qExtDeg 1
  have he2 : stdVec K 2 ∈ 𝒢 (0, 1) := stdVec_mem_finSpanGrading qExtDeg 2
  refine ⟨𝒢, h𝒢, ε, A, hMult, ColorAlgebra.CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    hAssoc, hC, (1, 0), (0, 0), (0, 1), (stdVec K 1, 0), (0, stdVec K 0), (stdVec K 2, 0),
    ColorAlgebra.mem_prodGrading_iff.mpr ⟨he1, Submodule.zero_mem _⟩,
    ColorAlgebra.mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, he0⟩,
    ColorAlgebra.mem_prodGrading_iff.mpr ⟨he2, Submodule.zero_mem _⟩, fun heq ↦ ?_⟩
  have h2 := congrArg (fun p ↦ p.2 3) heq
  have hA1 : A.mul (stdVec K 1) (stdVec K 0) = stdVec K 1 := by
    funext k; fin_cases k <;> simp [A, qExtAlg, qExtMul, stdVec]
  have hA12 : (A.mul (stdVec K 1) (stdVec K 2)) 3 = 1 := by simp [A, qExtAlg, qExtMul, stdVec]
  have hA02 : A.mul (stdVec K 0) (stdVec K 2) = stdVec K 2 := by
    funext k; fin_cases k <;> simp [A, qExtAlg, qExtMul, stdVec]
  have hq : literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (0, stdVec K 0) (stdVec K 2, 0) =
      (0, stdVec K 2) := by
    rw [literalSemidirectMul_of_mem 𝒢 𝒢 ε A.mul B.l B.r he0 he2]
    ext k
    · fin_cases k <;> simp [A, qExtAlg, qExtMul]
    · simp only [B, BiHomAssocBimodule.regular_l, BiHomAssocBimodule.regular_r,
        A.rightMulAction_of_mem he2 he0, map_zero, zero_add, hA02, ε,
        ColorAlgebra.CommutationFactor.skewExpIntProd_apply]; norm_num
  have hpq : literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (stdVec K 1, 0) (0, stdVec K 0) =
      (0, stdVec K 1) := by
    rw [literalSemidirectMul_zero_fst]; ext k
    · fin_cases k <;> simp [A, qExtAlg, qExtMul]
    · simp [B, hA1]
  have hlhs : (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (A.alpha.prodMap B.alphaV (stdVec K 1, 0))
      (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (0, stdVec K 0) (stdVec K 2, 0))).2 3 = 1 := by
    rw [hq]; rw [show A.alpha.prodMap B.alphaV (stdVec K 1, 0) = (stdVec K 1, 0) from rfl]
    rw [literalSemidirectMul_zero_fst]; simp [B, hA12]
  have hrhs : (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r
      (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (stdVec K 1, 0) (0, stdVec K 0))
      (A.beta.prodMap B.betaV (stdVec K 2, 0))).2 3 = ((u⁻¹ ^ 2 : Kˣ) : K) := by
    rw [hpq]
    change (literalSemidirectMul 𝒢 𝒢 ε A.mul B.l B.r (0, stdVec K 1) (stdVec K 2, 0)).2 3 = _
    rw [literalSemidirectMul_of_mem 𝒢 𝒢 ε A.mul B.l B.r he1 he2]
    simp only [B, BiHomAssocBimodule.regular_l, BiHomAssocBimodule.regular_r,
      A.rightMulAction_of_mem he2 he1, map_zero, zero_add, smul_smul,
      Units.smul_def, Pi.smul_apply, smul_eq_mul, hA12, mul_one]
    simp [ε, ColorAlgebra.CommutationFactor.skewExpIntProd_apply, sq]
  rw [hlhs, hrhs] at h2; norm_num [u] at h2

end Counterexample

end Papers.arxiv_2411_01413
