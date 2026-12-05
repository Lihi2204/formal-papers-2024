module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomAssocSemidirect

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Kupershmidt and Rota–Baxter Operators on BiHom-Associative Color Algebras

Formalization of Kupershmidt operators, weight-zero Rota–Baxter operators, induced BiHom-associative
color algebra structures, and non-degenerate twisted witnesses over a non-symmetric commutation
factor from Section 2 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.IsBiHomAssocKupershmidt`,
  `Papers.arxiv_2411_01413.isBiHomAssocKupershmidt_iff_graph_closed`.
- `Papers.arxiv_2411_01413.IsBiHomAssocRotaBaxter`,
  `Papers.arxiv_2411_01413.isBiHomAssocRotaBaxter_iff_kupershmidt_regular`,
  `Papers.arxiv_2411_01413.rbMul`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofRotaBaxter`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofRotaBaxter_isMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomAssocColorAlg.ofRotaBaxter_isBiHomCommutative`,
  `Papers.arxiv_2411_01413.IsBiHomAssocRotaBaxter.isBiHomAssocColorHom`,
  `Papers.arxiv_2411_01413.isBiHomAssocRotaBaxter_ofAssocTwist`.
- `Papers.arxiv_2411_01413.exists_nontrivial_bihomAssoc_rotaBaxter_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 320–351):
  - `\label{cond-O-op-BiH-ass-color1}`–`\label{cond-O-op-BiH-ass-color2}`:
    `IsBiHomAssocKupershmidt`, `isBiHomAssocKupershmidt_iff_graph_closed`.
  - `\label{RB-op-BiH-ass-color}`: `IsBiHomAssocRotaBaxter`,
    `isBiHomAssocRotaBaxter_iff_kupershmidt_regular`.
  - `\label{ind-BiH-ass-color-RB}`, `\label{str-op-BiH-ass-color-ind}`: `rbMul`,
    `BiHomAssocColorAlg.ofRotaBaxter`, `ofRotaBaxter_isMultiplicative`,
    `ofRotaBaxter_isBiHomCommutative`, `isBiHomAssocColorHom`.

## Formalization notes

None in this module (see `Papers/arxiv_2411_01413/README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2411_01413

/-! ### 1. Kupershmidt and Rota–Baxter operators -/

section KupershmidtRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  {ε : ColorAlgebra.CommutationFactor Γ R}

section Kupershmidt

variable (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g)

/-- A Kupershmidt operator `T : V →ₗ[R] g` on `A` with respect to `B` is an even linear map
intertwining `(alphaV, betaV)` with `(alpha, beta)` and satisfying
`μ(T u, T v) = T(l(T u) v + ε(a, b) • r(T v) u)` for `u ∈ 𝒱 a`, `v ∈ 𝒱 b`. -/
def IsBiHomAssocKupershmidt : Prop :=
  ColorAlgebra.IsEvenLinear 𝒱 𝒢 T ∧ T.comp B.alphaV = A.alpha.comp T ∧
    T.comp B.betaV = A.beta.comp T ∧
    ∀ ⦃a b : Γ⦄ ⦃u v : V⦄, u ∈ 𝒱 a → v ∈ 𝒱 b →
      A.mul (T u) (T v) = T (B.l (T u) v + ε a b • B.r (T v) u)

/-- Definitional unfolding of `IsBiHomAssocKupershmidt`. -/
theorem isBiHomAssocKupershmidt_def :
    IsBiHomAssocKupershmidt A B T =
      (ColorAlgebra.IsEvenLinear 𝒱 𝒢 T ∧ T.comp B.alphaV = A.alpha.comp T ∧
        T.comp B.betaV = A.beta.comp T ∧
        ∀ ⦃a b : Γ⦄ ⦃u v : V⦄, u ∈ 𝒱 a → v ∈ 𝒱 b →
          A.mul (T u) (T v) = T (B.l (T u) v + ε a b • B.r (T v) u)) := rfl

/-- Characterization of `IsBiHomAssocKupershmidt` with explicit quantifiers. -/
@[simp, grind =]
theorem isBiHomAssocKupershmidt_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    {B : BiHomAssocBimodule A V 𝒱} {T : V →ₗ[R] g} :
    IsBiHomAssocKupershmidt A B T ↔
      ColorAlgebra.IsEvenLinear 𝒱 𝒢 T ∧ T.comp B.alphaV = A.alpha.comp T ∧
        T.comp B.betaV = A.beta.comp T ∧
        ∀ (a b : Γ) (u v : V), u ∈ 𝒱 a → v ∈ 𝒱 b →
          A.mul (T u) (T v) = T (B.l (T u) v + ε a b • B.r (T v) u) :=
  ⟨fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hu hv ↦ hm hu hv⟩,
    fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hu hv ↦ hm _ _ _ _ hu hv⟩⟩

variable {A B T}

/-- Evenness of a Kupershmidt operator. -/
theorem IsBiHomAssocKupershmidt.even (hT : IsBiHomAssocKupershmidt A B T) :
    ColorAlgebra.IsEvenLinear 𝒱 𝒢 T := hT.1

/-- Pointwise intertwining of `alphaV` and `alpha` by a Kupershmidt operator. -/
theorem IsBiHomAssocKupershmidt.map_alphaV (hT : IsBiHomAssocKupershmidt A B T) (u : V) :
    T (B.alphaV u) = A.alpha (T u) := LinearMap.congr_fun hT.2.1 u

/-- Pointwise intertwining of `betaV` and `beta` by a Kupershmidt operator. -/
theorem IsBiHomAssocKupershmidt.map_betaV (hT : IsBiHomAssocKupershmidt A B T) (u : V) :
    T (B.betaV u) = A.beta (T u) := LinearMap.congr_fun hT.2.2.1 u

/-- Kupershmidt identity on homogeneous elements `u ∈ 𝒱 a` and `v ∈ 𝒱 b`. -/
theorem IsBiHomAssocKupershmidt.mul_map (hT : IsBiHomAssocKupershmidt A B T)
    {a b : Γ} {u v : V} (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) :
    A.mul (T u) (T v) = T (B.l (T u) v + ε a b • B.r (T v) u) := hT.2.2.2 hu hv

/-- An even linear map intertwining `(alphaV, betaV)` with `(alpha, beta)` is a Kupershmidt
operator iff its graph `{(T u, u)}` is closed under `semidirectMul 𝒢 𝒱 ε A.mul B.l B.r` on
homogeneous elements. -/
theorem isBiHomAssocKupershmidt_iff_graph_closed [DecidableEq Γ]
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) :
    IsBiHomAssocKupershmidt A B T ↔
      ColorAlgebra.IsEvenLinear 𝒱 𝒢 T ∧ T.comp B.alphaV = A.alpha.comp T ∧
        T.comp B.betaV = A.beta.comp T ∧
        ∀ (a b : Γ) (u v : V), u ∈ 𝒱 a → v ∈ 𝒱 b →
          (semidirectMul 𝒢 𝒱 ε A.mul B.l B.r (T u, u) (T v, v)).1 =
            T (semidirectMul 𝒢 𝒱 ε A.mul B.l B.r (T u, u) (T v, v)).2 := by
  rw [isBiHomAssocKupershmidt_iff]
  refine ⟨fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun a b u v hu hv ↦ ?_⟩,
      fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun a b u v hu hv ↦ ?_⟩⟩
  · rw [semidirectMul_of_mem 𝒢 𝒱 ε A.mul B.l B.r hu (he.map_mem hv)]; exact hm a b u v hu hv
  · have h := hm a b u v hu hv
    rwa [semidirectMul_of_mem 𝒢 𝒱 ε A.mul B.l B.r hu (he.map_mem hv)] at h

end Kupershmidt

section RotaBaxter

variable (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (Rop : g →ₗ[R] g)

/-- A Rota–Baxter operator of weight zero `Rop : g →ₗ[R] g` on `A` is an even linear endomorphism
commuting with `alpha` and `beta` and satisfying `μ(Rop x, Rop y) = Rop(μ(Rop x, y) + μ(x, Rop y))`
on homogeneous elements. -/
def IsBiHomAssocRotaBaxter : Prop :=
  ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop ∧ Rop.comp A.alpha = A.alpha.comp Rop ∧
    Rop.comp A.beta = A.beta.comp Rop ∧
    ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      A.mul (Rop x) (Rop y) = Rop (A.mul (Rop x) y + A.mul x (Rop y))

/-- Definitional unfolding of `IsBiHomAssocRotaBaxter`. -/
theorem isBiHomAssocRotaBaxter_def :
    IsBiHomAssocRotaBaxter A Rop =
      (ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop ∧ Rop.comp A.alpha = A.alpha.comp Rop ∧
        Rop.comp A.beta = A.beta.comp Rop ∧
        ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
          A.mul (Rop x) (Rop y) = Rop (A.mul (Rop x) y + A.mul x (Rop y))) := rfl

/-- Characterization of `IsBiHomAssocRotaBaxter` with explicit quantifiers. -/
@[simp, grind =]
theorem isBiHomAssocRotaBaxter_iff {A : BiHomAssocColorAlg R Γ g 𝒢 ε} {Rop : g →ₗ[R] g} :
    IsBiHomAssocRotaBaxter A Rop ↔
      ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop ∧ Rop.comp A.alpha = A.alpha.comp Rop ∧
        Rop.comp A.beta = A.beta.comp Rop ∧
        ∀ (a b : Γ) (x y : g), x ∈ 𝒢 a → y ∈ 𝒢 b →
          A.mul (Rop x) (Rop y) = Rop (A.mul (Rop x) y + A.mul x (Rop y)) :=
  ⟨fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hx hy ↦ hm hx hy⟩,
    fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun _ _ _ _ hx hy ↦ hm _ _ _ _ hx hy⟩⟩

/-- A weight-zero Rota–Baxter operator on a multiplicative BiHom-associative color algebra `A` is
precisely a Kupershmidt operator with respect to `BiHomAssocBimodule.regular A hA`. -/
theorem isBiHomAssocRotaBaxter_iff_kupershmidt_regular [DecidableEq Γ]
    [DirectSum.Decomposition 𝒢] (hA : A.IsMultiplicative) :
    IsBiHomAssocRotaBaxter A Rop ↔
      IsBiHomAssocKupershmidt A (BiHomAssocBimodule.regular A hA) Rop := by
  rw [isBiHomAssocRotaBaxter_iff, isBiHomAssocKupershmidt_iff]
  refine ⟨fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun a b x y hx hy ↦ ?_⟩,
      fun ⟨he, hα, hβ, hm⟩ ↦ ⟨he, hα, hβ, fun a b x y hx hy ↦ ?_⟩⟩
  · rw [BiHomAssocBimodule.regular_l, BiHomAssocBimodule.regular_r,
      A.rightMulAction_of_mem (he.map_mem hy) hx, ε.smul_swap_smul]; exact hm a b x y hx hy
  · have h := hm a b x y hx hy
    rwa [BiHomAssocBimodule.regular_l, BiHomAssocBimodule.regular_r,
      A.rightMulAction_of_mem (he.map_mem hy) hx, ε.smul_swap_smul] at h

/-- The induced bilinear multiplication `μ_R(x, y) = μ(Rop x, y) + μ(x, Rop y)`. -/
def rbMul : g →ₗ[R] g →ₗ[R] g := A.mul.comp Rop + A.mul.compl₂ Rop

/-- Definitional unfolding of `rbMul`. -/
theorem rbMul_def : rbMul A Rop = A.mul.comp Rop + A.mul.compl₂ Rop := rfl

/-- Pointwise evaluation of `rbMul A Rop` at `(x, y)`. -/
@[simp, grind =]
theorem rbMul_apply (x y : g) : rbMul A Rop x y = A.mul (Rop x) y + A.mul x (Rop y) := rfl

variable {A Rop}

/-- Evenness of a weight-zero Rota–Baxter operator. -/
theorem IsBiHomAssocRotaBaxter.even (hR : IsBiHomAssocRotaBaxter A Rop) :
    ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop := hR.1

/-- Pointwise commutation of a Rota–Baxter operator with `alpha`. -/
theorem IsBiHomAssocRotaBaxter.map_alpha (hR : IsBiHomAssocRotaBaxter A Rop) (x : g) :
    Rop (A.alpha x) = A.alpha (Rop x) := LinearMap.congr_fun hR.2.1 x

/-- Pointwise commutation of a Rota–Baxter operator with `beta`. -/
theorem IsBiHomAssocRotaBaxter.map_beta (hR : IsBiHomAssocRotaBaxter A Rop) (x : g) :
    Rop (A.beta x) = A.beta (Rop x) := LinearMap.congr_fun hR.2.2.1 x

/-- Weight-zero Rota–Baxter identity on homogeneous elements `x ∈ 𝒢 a` and `y ∈ 𝒢 b`. -/
theorem IsBiHomAssocRotaBaxter.mul_map (hR : IsBiHomAssocRotaBaxter A Rop)
    {a b : Γ} {x y : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) :
    A.mul (Rop x) (Rop y) = Rop (A.mul (Rop x) y + A.mul x (Rop y)) := hR.2.2.2 hx hy

/-- If `Rop` is even, then `rbMul A Rop` is an even bilinear map. -/
theorem rbMul_isEvenBilinear (hEven : ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop) :
    ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 (rbMul A Rop) := fun _ _ _ _ hx hy ↦
  Submodule.add_mem _ (A.mul_even.map_mem (hEven.map_mem hx) hy)
    (A.mul_even.map_mem hx (hEven.map_mem hy))

/-- The BiHom-associative color algebra induced by a weight-zero Rota–Baxter operator `Rop` on `A`,
with multiplication `rbMul A Rop` and the same twisting maps `A.alpha` and `A.beta`. -/
def BiHomAssocColorAlg.ofRotaBaxter (hR : IsBiHomAssocRotaBaxter A Rop) :
    BiHomAssocColorAlg R Γ g 𝒢 ε where
  mul := rbMul A Rop
  alpha := A.alpha
  beta := A.beta
  mul_even := rbMul_isEvenBilinear hR.even
  alpha_even := A.alpha_even
  beta_even := A.beta_even
  alpha_beta_comm := A.alpha_beta_comm
  bihom_assoc := fun _ _ _ x y z hx hy hz ↦ by
    have hRx := hR.even.map_mem hx; have hRy := hR.even.map_mem hy; have hRz := hR.even.map_mem hz
    change A.mul (Rop (A.alpha x)) (A.mul (Rop y) z + A.mul y (Rop z)) +
        A.mul (A.alpha x) (Rop (A.mul (Rop y) z + A.mul y (Rop z))) =
      A.mul (Rop (A.mul (Rop x) y + A.mul x (Rop y))) (A.beta z) +
        A.mul (A.mul (Rop x) y + A.mul x (Rop y)) (Rop (A.beta z))
    rw [hR.map_alpha x, map_add, ← hR.mul_map hy hz, A.bihom_assoc hRx hRy hz,
      A.bihom_assoc hRx hy hRz, A.bihom_assoc hx hRy hRz, hR.mul_map hx hy, ← hR.map_beta z,
      add_assoc, ← LinearMap.add_apply, ← map_add]

/-- Multiplication of `BiHomAssocColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomAssocColorAlg.ofRotaBaxter_mul (hR : IsBiHomAssocRotaBaxter A Rop) :
    (A.ofRotaBaxter hR).mul = rbMul A Rop := rfl

/-- First twisting map of `BiHomAssocColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomAssocColorAlg.ofRotaBaxter_alpha (hR : IsBiHomAssocRotaBaxter A Rop) :
    (A.ofRotaBaxter hR).alpha = A.alpha := rfl

/-- Second twisting map of `BiHomAssocColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomAssocColorAlg.ofRotaBaxter_beta (hR : IsBiHomAssocRotaBaxter A Rop) :
    (A.ofRotaBaxter hR).beta = A.beta := rfl

/-- If `A` is multiplicative, then `A.ofRotaBaxter hR` is also multiplicative. -/
theorem BiHomAssocColorAlg.ofRotaBaxter_isMultiplicative (hA : A.IsMultiplicative)
    (hR : IsBiHomAssocRotaBaxter A Rop) : (A.ofRotaBaxter hR).IsMultiplicative := by
  refine ⟨fun _ _ x y hx hy ↦ ?_, fun _ _ x y hx hy ↦ ?_⟩
  · change A.mul (Rop (A.alpha x)) (A.alpha y) + A.mul (A.alpha x) (Rop (A.alpha y)) =
      A.alpha (A.mul (Rop x) y + A.mul x (Rop y))
    rw [hR.map_alpha x, hR.map_alpha y, hA.mul_alpha (hR.even.map_mem hx) hy,
      hA.mul_alpha hx (hR.even.map_mem hy), map_add]
  · change A.mul (Rop (A.beta x)) (A.beta y) + A.mul (A.beta x) (Rop (A.beta y)) =
      A.beta (A.mul (Rop x) y + A.mul x (Rop y))
    rw [hR.map_beta x, hR.map_beta y, hA.mul_beta (hR.even.map_mem hx) hy,
      hA.mul_beta hx (hR.even.map_mem hy), map_add]

/-- If `A` is BiHom-commutative, then `A.ofRotaBaxter hR` is also BiHom-commutative. -/
theorem BiHomAssocColorAlg.ofRotaBaxter_isBiHomCommutative (hC : A.IsBiHomCommutative)
    (hR : IsBiHomAssocRotaBaxter A Rop) : (A.ofRotaBaxter hR).IsBiHomCommutative := by
  intro a b x y hx hy
  change A.mul (Rop (A.beta x)) (A.alpha y) + A.mul (A.beta x) (Rop (A.alpha y)) =
    ε a b • (A.mul (Rop (A.beta y)) (A.alpha x) + A.mul (A.beta y) (Rop (A.alpha x)))
  rw [hR.map_beta x, hR.map_alpha y, hR.map_beta y, hR.map_alpha x,
    hC.mul_beta_alpha (hR.even.map_mem hx) hy, hC.mul_beta_alpha hx (hR.even.map_mem hy),
    smul_add, add_comm]

/-- Any weight-zero Rota–Baxter operator `Rop` on `A` is a morphism of BiHom-associative color
algebras from `A.ofRotaBaxter hR` to `A`. -/
theorem IsBiHomAssocRotaBaxter.isBiHomAssocColorHom (hR : IsBiHomAssocRotaBaxter A Rop) :
    IsBiHomAssocColorHom (A.ofRotaBaxter hR) A Rop :=
  ⟨hR.even, hR.2.1.symm, hR.2.2.1.symm, fun _ _ _ _ hx hy ↦ (hR.mul_map hx hy).symm⟩

end RotaBaxter

/-- A weight-zero Rota–Baxter operator on an untwisted associative color multiplication `μ` that
commutes with `α` and `β` remains a weight-zero Rota–Baxter operator on `ofAssocTwist`. -/
theorem isBiHomAssocRotaBaxter_ofAssocTwist (μ : g →ₗ[R] g →ₗ[R] g) (α β Rop : g →ₗ[R] g)
    (hμ : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 μ)
    (hassoc : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → μ x (μ y z) = μ (μ x y) z)
    (hα : ColorAlgebra.IsEvenLinear 𝒢 𝒢 α) (hβ : ColorAlgebra.IsEvenLinear 𝒢 𝒢 β)
    (hcomm : ∀ x : g, α (β x) = β (α x))
    (hα_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ (α x) (α y) = α (μ x y))
    (hβ_mul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → μ (β x) (β y) = β (μ x y))
    (hReven : ColorAlgebra.IsEvenLinear 𝒢 𝒢 Rop) (hRα : Rop.comp α = α.comp Rop)
    (hRβ : Rop.comp β = β.comp Rop) (hRmul : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → μ (Rop x) (Rop y) = Rop (μ (Rop x) y + μ x (Rop y))) :
    IsBiHomAssocRotaBaxter
      (BiHomAssocColorAlg.ofAssocTwist ε μ α β hμ hassoc hα hβ hcomm hα_mul hβ_mul) Rop := by
  refine ⟨hReven, hRα, hRβ, fun a b x y hx hy ↦ ?_⟩
  change μ (α (Rop x)) (β (Rop y)) = Rop (μ (α (Rop x)) (β y) + μ (α x) (β (Rop y)))
  have hα_pt : ∀ s, α (Rop s) = Rop (α s) := fun s ↦ (LinearMap.congr_fun hRα s).symm
  have hβ_pt : ∀ s, β (Rop s) = Rop (β s) := fun s ↦ (LinearMap.congr_fun hRβ s).symm
  rw [hα_pt x, hβ_pt y, hRmul (hα.map_mem hx) (hβ.map_mem hy)]

end KupershmidtRotaBaxter

/-! ### 2. Non-degenerate twisted Rota–Baxter witness -/

section Witness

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

private def witDeg : Fin 4 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (2, 0) | 2 => (0, 1) | 3 => (1, 1)

private def witMul (K : Type*) [Field K] [CharZero K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 0 * y 2 + (1 / 2 : K) * (x 2 * y 0))
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private lemma witMul_apply {K : Type*} [Field K] [CharZero K] (x y : Fin 4 → K) (i : Fin 4) :
    witMul K x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => 0 | 3 => x 0 * y 2 + (1 / 2 : K) * (x 2 * y 0) :=
  rfl

private def diagLin4 {K : Type*} [Field K] (c : Fin 4 → K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x i := c i * x i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

private lemma diagLin4_apply {K : Type*} [Field K] (c x : Fin 4 → K) (i : Fin 4) :
    diagLin4 c x i = c i * x i :=
  rfl

private lemma diagLin4_isEven {K : Type*} [Field K] (c : Fin 4 → K) :
    ColorAlgebra.IsEvenLinear (finSpanGrading K witDeg) (finSpanGrading K witDeg)
      (diagLin4 c) := by
  intro a x hx
  refine Submodule.span_induction (p := fun u _ ↦ diagLin4 c u ∈ finSpanGrading K witDeg a)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  have hdiag : diagLin4 c (stdVec K i) = c i • stdVec K i := by
    funext k; by_cases hki : k = i
    · subst hki; simp [diagLin4, stdVec]
    · simp [diagLin4, stdVec, hki]
  rw [hdiag]; exact Submodule.smul_mem _ _ (stdVec_mem_finSpanGrading witDeg i)

private lemma witMul_isEven (K : Type*) [Field K] [CharZero K] :
    ColorAlgebra.IsEvenBilinear (finSpanGrading K witDeg) (finSpanGrading K witDeg)
      (finSpanGrading K witDeg) (witMul K) := by
  refine isEvenBilinear_finSpanGrading witDeg fun i j k hdeg ↦ ?_
  fin_cases k
  · simp [witMul_apply]
  · fin_cases i <;> fin_cases j <;> simp_all [witMul_apply, stdVec, witDeg]
  · simp [witMul_apply]
  · fin_cases i <;> fin_cases j <;> simp_all [witMul_apply, stdVec, witDeg]

private lemma witMul_assoc (K : Type*) [Field K] [CharZero K] (x y z : Fin 4 → K) :
    witMul K x (witMul K y z) = witMul K (witMul K x y) z := by
  funext i; fin_cases i <;> simp [witMul_apply]

private lemma diagLin4_comp_comm {K : Type*} [Field K] (c d : Fin 4 → K) :
    (diagLin4 c).comp (diagLin4 d) = (diagLin4 d).comp (diagLin4 c) := by
  ext x i; simp [diagLin4_apply, mul_left_comm]

private lemma witMul_diagLin4_hom {K : Type*} [Field K] [CharZero K] (c : Fin 4 → K)
    (h1 : c 1 = c 0 * c 0) (h3 : c 3 = c 0 * c 2) (x y : Fin 4 → K) :
    witMul K (diagLin4 c x) (diagLin4 c y) = diagLin4 c (witMul K x y) := by
  funext i; fin_cases i <;> simp [witMul_apply, diagLin4_apply, h1, h3] <;> ring

private lemma witMul_rop_eq {K : Type*} [Field K] [CharZero K] (x y : Fin 4 → K) :
    let Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![1, 1 / 2, 0, 0]
    witMul K (Rop x) (Rop y) = Rop (witMul K (Rop x) y + witMul K x (Rop y)) := by
  intro Rop
  funext i; fin_cases i <;> simp [Rop, witMul_apply, diagLin4_apply]; ring

private lemma witMul_comm_twist {K : Type*} [Field K] [CharZero K] (i j : Fin 4) :
    let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
    let α : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![2, 4, 3, 6]
    let β : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![5, 25, 7, 35]
    witMul K (α (β (stdVec K i))) (β (α (stdVec K j))) =
      ColorAlgebra.CommutationFactor.skewExpIntProd u (witDeg i) (witDeg j) •
        witMul K (α (β (stdVec K j))) (β (α (stdVec K i))) := by
  intro u α β
  rw [Units.smul_def, ColorAlgebra.CommutationFactor.skewExpIntProd_apply]
  funext k; fin_cases k
  · simp [witMul_apply]
  · fin_cases i <;> fin_cases j <;>
      simp [u, witMul_apply, diagLin4_apply, stdVec, witDeg, α, β]
  · simp [witMul_apply]
  · fin_cases i <;> fin_cases j <;>
      simp [u, witMul_apply, diagLin4_apply, stdVec, witDeg, α, β]
    · norm_num
    · norm_num

/-- Non-degenerate witness on a `4`-dimensional `(ℤ × ℤ)`-graded algebra over a
characteristic-zero field `K` with non-symmetric commutation factor `skewExpIntProd 2`: there
exist a multiplicative, BiHom-commutative, genuinely twisted (`α ≠ β`, `¬ A.IsAssocColor`)
BiHom-associative color algebra `A` and a weight-zero Rota–Baxter operator `Rop` for which both
`A.mul (Rop x) (Rop y)` and `rbMul A Rop x y` take nonzero values. -/
theorem exists_nontrivial_bihomAssoc_rotaBaxter_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : ColorAlgebra.CommutationFactor (ℤ × ℤ) K)
      (A : BiHomAssocColorAlg K (ℤ × ℤ) (Fin 4 → K) 𝒢 ε)
      (Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K)),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ A.IsMultiplicative ∧ A.IsBiHomCommutative ∧
        A.alpha ≠ A.beta ∧ ¬ A.IsAssocColor ∧ IsBiHomAssocRotaBaxter A Rop ∧
        (∃ x y, A.mul (Rop x) (Rop y) ≠ 0) ∧ (∃ x y, rbMul A Rop x y ≠ 0) := by
  let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let ε := ColorAlgebra.CommutationFactor.skewExpIntProd u
  let 𝒢 := finSpanGrading K witDeg
  let h𝒢 : DirectSum.Decomposition 𝒢 := decompositionFinSpanGrading K witDeg
  let α : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![2, 4, 3, 6]
  let β : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![5, 25, 7, 35]
  let Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLin4 ![1, 1 / 2, 0, 0]
  have hEven : ColorAlgebra.IsEvenBilinear 𝒢 𝒢 𝒢 (witMul K) := witMul_isEven K
  have hassoc : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      witMul K x (witMul K y z) = witMul K (witMul K x y) z :=
    fun _ _ _ x y z _ _ _ ↦ witMul_assoc K x y z
  have hcomm : ∀ x, α (β x) = β (α x) := fun x ↦ LinearMap.congr_fun (diagLin4_comp_comm _ _) x
  have hα_mul : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 4 → K⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → witMul K (α x) (α y) = α (witMul K x y) :=
    fun _ _ x y _ _ ↦ witMul_diagLin4_hom ![2, 4, 3, 6] (by norm_num) (by norm_num) x y
  have hβ_mul : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 4 → K⦄,
      x ∈ 𝒢 a → y ∈ 𝒢 b → witMul K (β x) (β y) = β (witMul K x y) :=
    fun _ _ x y _ _ ↦ witMul_diagLin4_hom ![5, 25, 7, 35] (by norm_num) (by norm_num) x y
  let A := BiHomAssocColorAlg.ofAssocTwist ε (witMul K) α β hEven hassoc
    (diagLin4_isEven _) (diagLin4_isEven _) hcomm hα_mul hβ_mul
  have hεcomm : A.IsBiHomCommutative :=
    isBiHomCommutative_finSpanGrading witDeg ε A fun i j ↦ witMul_comm_twist i j
  have hRα : Rop.comp α = α.comp Rop := diagLin4_comp_comm _ _
  have hRβ : Rop.comp β = β.comp Rop := diagLin4_comp_comm _ _
  have hRmul : ∀ ⦃a b : ℤ × ℤ⦄ ⦃x y : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      witMul K (Rop x) (Rop y) = Rop (witMul K (Rop x) y + witMul K x (Rop y)) :=
    fun _ _ x y _ _ ↦ witMul_rop_eq x y
  have hu : u ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [u] using congrArg Units.val h
    norm_num at hval
  refine ⟨𝒢, h𝒢, ε, A, Rop, ColorAlgebra.CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    BiHomAssocColorAlg.ofAssocTwist_isMultiplicative ε (witMul K) α β hEven hassoc
      (diagLin4_isEven _) (diagLin4_isEven _) hcomm hα_mul hβ_mul, hεcomm,
    fun hαβ ↦ by
      have h0 := congrArg (· (stdVec K 0) 0) hαβ
      norm_num [A, α, β, diagLin4_apply, stdVec] at h0,
    fun ⟨hαid, _⟩ ↦ by
      have h0 := congrArg (· (stdVec K 0) 0) hαid
      norm_num [A, α, diagLin4_apply, stdVec] at h0,
    isBiHomAssocRotaBaxter_ofAssocTwist (witMul K) α β Rop hEven hassoc
      (diagLin4_isEven _) (diagLin4_isEven _) hcomm hα_mul hβ_mul (diagLin4_isEven _)
      hRα hRβ hRmul,
    ⟨stdVec K 0, stdVec K 0, fun h0 ↦ by
      have h1 := congrArg (· 1) h0
      norm_num [A, α, β, Rop, diagLin4_apply, witMul_apply, stdVec] at h1⟩,
    ⟨stdVec K 0, stdVec K 2, fun h0 ↦ by
      have h3 := congrArg (· 3) h0
      norm_num [A, α, β, Rop, diagLin4_apply, witMul_apply, stdVec] at h3⟩⟩

end Witness

end Papers.arxiv_2411_01413
