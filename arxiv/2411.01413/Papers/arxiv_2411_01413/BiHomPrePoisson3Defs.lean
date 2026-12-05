module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomDendriformColor
public import Papers.arxiv_2411_01413.BiHomPoisson3Defs
public import Papers.arxiv_2411_01413.BiHomPreLie3Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Noncommutative 3-BiHom-Pre-Poisson Algebras, Twisting, and Sub-Adjacent Structures

Formalization of noncommutative `3`-BiHom-pre-Poisson color algebras
`(g, {·,·,·}, ≺, ≻, ε, α, β)`, specialization predicates (`IsPrePoisson3Color`,
`IsHomPrePoisson3Color`), untwisted noncommutative `3`-pre-Poisson color algebras and Yau twisting
(`ofPrePoisson3Twist`), the sub-adjacent noncommutative `3`-BiHom-Poisson color algebra `g^C`
(`subAdjacent`), and an explicit counterexample showing that an algebra pair satisfying all
`3`-BiHom-pre-Lie and BiHom-dendriform color axioms together with the literal swapped
`ε(z, x + y)` factor in `\eqref{cond-3-BiH-pre-Poiss-color1}` (`main.tex` line 1121),
`\eqref{cond-3-BiH-pre-Poiss-color2}`, and `\eqref{cond-3-BiH-pre-Poiss-color3}` fails the
sub-adjacent `3`-BiHom-Poisson Leibniz rule `\eqref{BiHom-Leibniz-role}` over `skewExpIntProd 2`
from Section 4 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.NoncommBiHomPrePoisson3ColorAlg` (`ext`, `compat_prec_of_isSymmetric`,
  `IsPrePoisson3Color`, `IsHomPrePoisson3Color`, `subAdjacent`, `subAdjacent_isRegular`).
- `Papers.arxiv_2411_01413.NoncommPrePoisson3ColorAlg`,
  `Papers.arxiv_2411_01413.NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`
  (`_brace`, `_prec`, `_succ`, `_alpha`, `_beta`).
- `Papers.arxiv_2411_01413.cexPrePoissonStdVec`,
  `Papers.arxiv_2411_01413.cexPrePoissonDeg9`,
  `Papers.arxiv_2411_01413.cexPrePoisson9Grading`,
  `Papers.arxiv_2411_01413.counterexample_literal_prePoisson3_compat1_subAdjacent_fails`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 1115–1206):
  - Definition & `\label{cond-3-BiH-pre-Poiss-color1}`–`\label{cond-3-BiH-pre-Poiss-color3}` +
    Remark (lines 1115–1138): `NoncommBiHomPrePoisson3ColorAlg`, `IsPrePoisson3Color`,
    `IsHomPrePoisson3Color`.
  - Yau Twisting Theorem (lines 1139–1171): `NoncommPrePoisson3ColorAlg`,
    `NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist`.
  - Sub-Adjacent Proposition (lines 1172–1206): `NoncommBiHomPrePoisson3ColorAlg.subAdjacent`,
    `NoncommBiHomPrePoisson3ColorAlg.subAdjacent_isRegular`.

## Formalization notes

- **Statement discrepancy in `\eqref{cond-3-BiH-pre-Poiss-color1}` (`main.tex` line 1121)**:
  Line 1121 writes `ε(z, x + y)` on the right-hand side of `(4.14)`, whereas both the sub-adjacent
  `3`-BiHom-Poisson Proposition (`main.tex` line 1203, `\eqref{BiHom-Leibniz-role}` with
  `ε(x + y, z)`) and the Kupershmidt Theorem (`main.tex` line 1225, before line 1228 inadvertently
  flips `ε(x + y, z)` to `ε(z, x + y)`) require `ε(x + y, z)`. When `ε` is symmetric both agree
  (`compat_prec_of_isSymmetric`), while for non-symmetric `ε` (`skewExpIntProd 2`) satisfying the
  literal `ε(z, x + y)` condition along with all other `3`-BiHom-pre-Poisson axioms violates
  `bihom_leibniz` on the sub-adjacent algebra `g^C`
  (`counterexample_literal_prePoisson3_compat1_subAdjacent_fails`).
- In the Yau twisting proof (`main.tex` line 1156), `{\alpha\beta(y),\beta(t),\alpha(x)}_{α,β}` is
  a typo for `{\alpha\beta(y),\beta(t),\alpha^2(x)}_{α,β}`, and line 1151 omits
  `ε(x + y, z)` before `\alpha\beta(z)\prec\Big(\dots\Big)`.
- In the sub-adjacent proof (`main.tex` lines 1189, 1199–1202), lines 1189 and 1199/1201 omit
  `ε(x + y, z)` before `\beta(z)\prec/\succ\Big(\dots\Big)`, line 1200 writes `α⁻¹β(z)` instead of
  `α⁻¹β(t)`, and line 1202 writes `\{α(x), α⁻¹β(z), α²β⁻¹(x)\}` instead of
  `\{α(y), α⁻¹β(t), α²β⁻¹(x)\}`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

private lemma eps_swap_inv_pp {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ε : CommutationFactor Γ R) (x y : Γ) : ε x y = (ε y x)⁻¹ :=
  (ε.inv_eq_swap y x).symm

private lemma units_inv_cancel_left_pp {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * ((u⁻¹ : Rˣ) * x) = x := by
  rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma inv_mem_pp {R Γ M : Type*} [CommRing R] [DecidableEq Γ]
    [AddCommGroup M] [Module R M] {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    (f : M →ₗ[R] M) (hf : IsEvenLinear ℳ ℳ f) (hbij : Function.Bijective f)
    {a : Γ} {x : M} (hx : x ∈ ℳ a) : (LinearEquiv.ofBijective f hbij).symm x ∈ ℳ a :=
  hf.symm_of_linearEquiv (e := LinearEquiv.ofBijective f hbij) hx

/-! ### 1. Noncommutative 3-BiHom-pre-Poisson color algebras and sub-adjacent structures -/

section Definitions

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g]

/-- A noncommutative `3`-BiHom-pre-Poisson color algebra `(g, {·,·,·}, ≺, ≻, ε, α, β)` (`main.tex`
Definition lines 1115–1135, with repaired `ε(a + b, c)` in `compat_prec` so that both the
sub-adjacent `3`-BiHom-Poisson algebra and the Kupershmidt functor hold for general non-symmetric
commutation factors `ε`). -/
structure NoncommBiHomPrePoisson3ColorAlg (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
    (ε : CommutationFactor Γ R) where
  /-- Underlying `3`-BiHom-pre-Lie color algebra `(g, {·,·,·}, ε, α, β)`. -/
  toPreLie3 : BiHomPreLie3ColorAlg 𝒢 ε
  /-- Underlying BiHom-dendriform color algebra `(g, ≺, ≻, ε, α, β)`. -/
  toDendriform : BiHomDendriformColorAlg 𝒢 ε
  /-- Shared first twisting automorphism `α`. -/
  alpha_eq : toDendriform.alpha = toPreLie3.alpha
  /-- Shared second twisting automorphism `β`. -/
  beta_eq : toDendriform.beta = toPreLie3.beta
  /-- First compatibility identity `\eqref{cond-3-BiH-pre-Poiss-color1}` (with `ε (a + b) c`):
  `{αβ² x, αβ² y, z ≺ α t} - {β² x, β² y, z} ≺ αβ t =
     ε(a + b, c) • β z ≺ ({αβ x, αβ y, α t} - ε(b, d) • {αβ x, β t, α² y} +
       ε(a, b + d) • {αβ y, β t, α² x})`. -/
  compat_prec : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta (toPreLie3.beta x)))
        (toPreLie3.alpha (toPreLie3.beta (toPreLie3.beta y)))
        (toDendriform.prec z (toPreLie3.alpha t)) -
      toDendriform.prec (toPreLie3.brace (toPreLie3.beta (toPreLie3.beta x))
          (toPreLie3.beta (toPreLie3.beta y)) z)
        (toPreLie3.alpha (toPreLie3.beta t)) =
      ε (a + b) c • toDendriform.prec (toPreLie3.beta z)
        (toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta x))
            (toPreLie3.alpha (toPreLie3.beta y)) (toPreLie3.alpha t) -
          ε b d • toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta x))
            (toPreLie3.beta t) (toPreLie3.alpha (toPreLie3.alpha y)) +
          ε a (b + d) • toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta y))
            (toPreLie3.beta t) (toPreLie3.alpha (toPreLie3.alpha x)))
  /-- Second compatibility identity `\eqref{cond-3-BiH-pre-Poiss-color2}`:
  `{αβ x, α²β y, α z ≻ t} - ε(a + b, c) • αβ z ≻ {α x, α² y, t} =
     ({β x, αβ y, α z} - ε(b, c) • {β x, β z, α² y} +
       ε(a, b + c) • {αβ y, β z, α x}) ≻ β t`. -/
  compat_succ : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta x))
        (toPreLie3.alpha (toPreLie3.alpha (toPreLie3.beta y)))
        (toDendriform.succ (toPreLie3.alpha z) t) -
      ε (a + b) c • toDendriform.succ (toPreLie3.alpha (toPreLie3.beta z))
        (toPreLie3.brace (toPreLie3.alpha x) (toPreLie3.alpha (toPreLie3.alpha y)) t) =
      toDendriform.succ
        (toPreLie3.brace (toPreLie3.beta x) (toPreLie3.alpha (toPreLie3.beta y))
            (toPreLie3.alpha z) -
          ε b c • toPreLie3.brace (toPreLie3.beta x) (toPreLie3.beta z)
            (toPreLie3.alpha (toPreLie3.alpha y)) +
          ε a (b + c) • toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta y))
            (toPreLie3.beta z) (toPreLie3.alpha x))
        (toPreLie3.beta t)
  /-- Third compatibility identity `\eqref{cond-3-BiH-pre-Poiss-color3}`:
  `{αβ x, β(y ≺ z), α²β t} + {αβ x, β(y ≻ z), α²β t} =
     ε(a, b) • αβ y ≻ {α x, β z, α² t} + ε(c, d) • {β x, β y, αβ t} ≺ αβ z`. -/
  compat_mid : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta x))
        (toPreLie3.beta (toDendriform.prec y z))
        (toPreLie3.alpha (toPreLie3.alpha (toPreLie3.beta t))) +
      toPreLie3.brace (toPreLie3.alpha (toPreLie3.beta x))
        (toPreLie3.beta (toDendriform.succ y z))
        (toPreLie3.alpha (toPreLie3.alpha (toPreLie3.beta t))) =
      ε a b • toDendriform.succ (toPreLie3.alpha (toPreLie3.beta y))
          (toPreLie3.brace (toPreLie3.alpha x) (toPreLie3.beta z)
            (toPreLie3.alpha (toPreLie3.alpha t))) +
        ε c d • toDendriform.prec
          (toPreLie3.brace (toPreLie3.beta x) (toPreLie3.beta y)
            (toPreLie3.alpha (toPreLie3.beta t)))
          (toPreLie3.alpha (toPreLie3.beta z))

namespace NoncommBiHomPrePoisson3ColorAlg

variable {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}

/-- Extensionality for `NoncommBiHomPrePoisson3ColorAlg`. -/
@[ext]
theorem ext {P₁ P₂ : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε}
    (hL : P₁.toPreLie3 = P₂.toPreLie3) (hD : P₁.toDendriform = P₂.toDendriform) :
    P₁ = P₂ := by
  cases P₁; cases P₂; cases hL; cases hD; rfl

/-- When `ε` is symmetric, `compat_prec` agrees with the literal `ε(z, x + y)` sign in
`\eqref{cond-3-BiH-pre-Poiss-color1}`. -/
theorem compat_prec_of_isSymmetric (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) (hsym : ε.IsSymmetric)
    {a b c d : Γ} {x y z t : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) (ht : t ∈ 𝒢 d) :
    P.toPreLie3.brace (P.toPreLie3.alpha (P.toPreLie3.beta (P.toPreLie3.beta x)))
        (P.toPreLie3.alpha (P.toPreLie3.beta (P.toPreLie3.beta y)))
        (P.toDendriform.prec z (P.toPreLie3.alpha t)) -
      P.toDendriform.prec (P.toPreLie3.brace (P.toPreLie3.beta (P.toPreLie3.beta x))
          (P.toPreLie3.beta (P.toPreLie3.beta y)) z)
        (P.toPreLie3.alpha (P.toPreLie3.beta t)) =
      ε c (a + b) • P.toDendriform.prec (P.toPreLie3.beta z)
        (P.toPreLie3.brace (P.toPreLie3.alpha (P.toPreLie3.beta x))
            (P.toPreLie3.alpha (P.toPreLie3.beta y)) (P.toPreLie3.alpha t) -
          ε b d • P.toPreLie3.brace (P.toPreLie3.alpha (P.toPreLie3.beta x))
            (P.toPreLie3.beta t) (P.toPreLie3.alpha (P.toPreLie3.alpha y)) +
          ε a (b + d) • P.toPreLie3.brace (P.toPreLie3.alpha (P.toPreLie3.beta y))
            (P.toPreLie3.beta t) (P.toPreLie3.alpha (P.toPreLie3.alpha x))) := by
  rw [hsym c (a + b)]
  exact P.compat_prec hx hy hz ht

/-- `P` recovers an untwisted noncommutative `3`-pre-Poisson color algebra when `α = β = id`
(`main.tex` Remark lines 1136–1138). -/
def IsPrePoisson3Color (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) : Prop :=
  P.toPreLie3.alpha = LinearMap.id ∧ P.toPreLie3.beta = LinearMap.id

@[simp, grind =]
theorem isPrePoisson3Color_iff (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.IsPrePoisson3Color ↔ P.toPreLie3.alpha = LinearMap.id ∧ P.toPreLie3.beta = LinearMap.id :=
  Iff.rfl

/-- `P` recovers a noncommutative `3`-Hom-pre-Poisson color algebra when `α = β`
(`main.tex` Remark lines 1136–1138). -/
def IsHomPrePoisson3Color (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) : Prop :=
  P.toPreLie3.alpha = P.toPreLie3.beta

@[simp, grind =]
theorem isHomPrePoisson3Color_iff (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.IsHomPrePoisson3Color ↔ P.toPreLie3.alpha = P.toPreLie3.beta := Iff.rfl

/-- Every noncommutative `3`-BiHom-pre-Poisson color algebra `P` induces its sub-adjacent
noncommutative `3`-BiHom-Poisson color algebra `g^C = (g, [·,·,·]^C, ≺ + ≻, ε, α, β)`
(`main.tex` Proposition lines 1172–1206). -/
noncomputable def subAdjacent (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    NoncommBiHomPoisson3ColorAlg 𝒢 ε :=
  NoncommBiHomPoisson3ColorAlg.ofAssocAndLie3
    P.toDendriform.toBiHomAssoc
    P.toPreLie3.subAdjacent
    P.alpha_eq.symm
    P.beta_eq.symm
    (fun a b c d x y z t hx hy hz ht ↦ by
      let A := P.toPreLie3
      let D := P.toDendriform
      let eα := LinearEquiv.ofBijective A.alpha A.alpha_bijective
      let eβ := LinearEquiv.ofBijective A.beta A.beta_bijective
      have hα_s : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
      have hβ_s : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
      have hα_ss : ∀ s, eα.symm (A.alpha s) = s := fun s ↦ eα.symm_apply_apply s
      have hβ_ss : ∀ s, eβ.symm (A.beta s) = s := fun s ↦ eβ.symm_apply_apply s
      have hDα : ∀ s, D.alpha s = A.alpha s := fun s ↦ LinearMap.congr_fun P.alpha_eq s
      have hDβ : ∀ s, D.beta s = A.beta s := fun s ↦ LinearMap.congr_fun P.beta_eq s
      have hxβ := inv_mem_pp A.beta A.beta_even A.beta_bijective hx
      have hyβ := inv_mem_pp A.beta A.beta_even A.beta_bijective hy
      have hyα := inv_mem_pp A.alpha A.alpha_even A.alpha_bijective hy
      have hzα := inv_mem_pp A.alpha A.alpha_even A.alpha_bijective hz
      have htα := inv_mem_pp A.alpha A.alpha_even A.alpha_bijective ht
      -- Step 1: Instantiate `compat_prec` on `(β⁻¹ x, β⁻¹ y, z, α⁻¹ t)`
      have h1 := P.compat_prec hxβ hyβ hz htα
      have h1_simp :
          A.brace (A.alpha (A.beta x)) (A.alpha (A.beta y)) (D.prec z t) =
            D.prec (A.brace (A.beta x) (A.beta y) z) (A.beta t) +
              ε (a + b) c • D.prec (A.beta z) (A.commutator (A.alpha x) (A.alpha y) t) := by
        have hβ2x : A.beta (A.beta (eβ.symm x)) = A.beta x := by rw [hβ_s]
        have hβ2y : A.beta (A.beta (eβ.symm y)) = A.beta y := by rw [hβ_s]
        have hαβt : A.alpha (A.beta (eα.symm t)) = A.beta t := by rw [A.alpha_beta_comm, hα_s]
        have hcomm_xyt : A.commutator (A.alpha x) (A.alpha y) t =
            A.brace (A.alpha x) (A.alpha y) t -
              ε b d • A.brace (A.alpha x) (A.beta (eα.symm t)) (A.alpha (A.alpha (eβ.symm y))) +
              ε a (b + d) • A.brace (A.alpha y) (A.beta (eα.symm t))
                (A.alpha (A.alpha (eβ.symm x))) := by
          have hc := A.commutator_of_mem (A.alpha_even hx) (A.alpha_even hy) ht
          have heβ_αx : eβ.symm (A.alpha x) = A.alpha (eβ.symm x) := by
            apply A.beta_bijective.1; rw [hβ_s, ← A.alpha_beta_comm, hβ_s]
          have heβ_αy : eβ.symm (A.alpha y) = A.alpha (eβ.symm y) := by
            apply A.beta_bijective.1; rw [hβ_s, ← A.alpha_beta_comm, hβ_s]
          dsimp only [eα, eβ] at hc heβ_αx heβ_αy ⊢
          rw [hc, heβ_αx, heβ_αy]
        dsimp only [A, D, eα, eβ] at h1 hβ2x hβ2y hαβt hα_s hβ_s hcomm_xyt ⊢
        rw [hβ2x, hβ2y, hα_s t, hαβt, hβ_s x, hβ_s y] at h1
        rw [hcomm_xyt, ← h1]; abel
      -- Step 2: Instantiate `compat_succ` on `(x, α⁻¹ y, α⁻¹ z, t)`
      have h2 := P.compat_succ hx hyα hzα ht
      have h2_simp :
          A.brace (A.alpha (A.beta x)) (A.alpha (A.beta y)) (D.succ z t) =
            ε (a + b) c • D.succ (A.beta z) (A.brace (A.alpha x) (A.alpha y) t) +
              D.succ (A.commutator (A.beta x) (A.beta y) z) (A.beta t) := by
        have hα2βy : A.alpha (A.alpha (A.beta (eα.symm y))) = A.alpha (A.beta y) := by
          rw [A.alpha_beta_comm (eα.symm y), hα_s]
        have hαβy : A.alpha (A.beta (eα.symm y)) = A.beta y := by rw [A.alpha_beta_comm, hα_s]
        have hαβz : A.alpha (A.beta (eα.symm z)) = A.beta z := by rw [A.alpha_beta_comm, hα_s]
        have hcomm_xyz : A.commutator (A.beta x) (A.beta y) z =
            A.brace (A.beta x) (A.beta y) z -
              ε b c • A.brace (A.beta x) (A.beta (eα.symm z)) (A.alpha y) +
              ε a (b + c) • A.brace (A.beta y) (A.beta (eα.symm z)) (A.alpha x) := by
          have hc := A.commutator_of_mem (A.beta_even hx) (A.beta_even hy) hz
          dsimp only [eα, eβ] at hc hβ_ss ⊢
          rw [hc, hβ_ss y, hβ_ss x]
        dsimp only [A, D, eα, eβ] at h2 hα2βy hαβy hαβz hα_s hcomm_xyz ⊢
        rw [hα2βy, hα_s z, hαβz, hα_s y, hαβy] at h2
        rw [hcomm_xyz, ← h2]; abel
      -- Step 3: Helper from `compat_mid` applied to `(u, α⁻¹ z, α⁻¹ t, β⁻¹ v)`
      have hmid_inst : ∀ ⦃p q : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 p → v ∈ 𝒢 q →
          A.brace (A.alpha (A.beta u))
              (A.beta (eα.symm (D.prec z t + D.succ z t))) (A.alpha (A.alpha v)) =
            ε p c • D.succ (A.beta z)
                (A.brace (A.alpha u) (A.beta (eα.symm t)) (A.alpha (A.alpha (eβ.symm v)))) +
              ε d q • D.prec (A.brace (A.beta u) (A.beta (eα.symm z)) (A.alpha v)) (A.beta t) := by
        intro p q u v hu hv
        have hvβ := inv_mem_pp A.beta A.beta_even A.beta_bijective hv
        have hm := P.compat_mid hu hzα htα hvβ
        have hprec_inv : D.prec (eα.symm z) (eα.symm t) = eα.symm (D.prec z t) := by
          apply A.alpha_bijective.1
          rw [← hDα, D.alpha_prec hzα htα, hDα, hDα, hα_s, hα_s, hα_s]
        have hsucc_inv : D.succ (eα.symm z) (eα.symm t) = eα.symm (D.succ z t) := by
          apply A.alpha_bijective.1
          rw [← hDα, D.alpha_succ hzα htα, hDα, hDα, hα_s, hα_s, hα_s]
        have hαβz : A.alpha (A.beta (eα.symm z)) = A.beta z := by rw [A.alpha_beta_comm, hα_s]
        have hαβt : A.alpha (A.beta (eα.symm t)) = A.beta t := by rw [A.alpha_beta_comm, hα_s]
        dsimp only [A, D, eα, eβ] at hm hprec_inv hsucc_inv hαβz hαβt hβ_s ⊢
        rw [hprec_inv, hsucc_inv, hβ_s v, hαβz, hαβt] at hm
        rw [map_add, map_add, map_add, LinearMap.add_apply, hm]
      -- Step 4: Expand `[αβ x, αβ y, z ≺ t + z ≻ t]^C` via `commutator_of_mem`
      have hzt_mem : D.prec z t + D.succ z t ∈ 𝒢 (c + d) :=
        Submodule.add_mem _ (D.prec_even hz ht) (D.succ_even hz ht)
      rw [BiHomPreLie3ColorAlg.subAdjacent_bracket, BiHomDendriformColorAlg.toBiHomAssoc_mul,
        BiHomDendriformColorAlg.toBiHomAssoc_alpha, BiHomDendriformColorAlg.toBiHomAssoc_beta,
        BiHomDendriformColorAlg.totalMul_apply, P.alpha_eq, P.beta_eq]
      change A.commutator (A.alpha (A.beta x)) (A.alpha (A.beta y)) (D.prec z t + D.succ z t) =
        D.prec (A.commutator (A.beta x) (A.beta y) z) (A.beta t) +
          D.succ (A.commutator (A.beta x) (A.beta y) z) (A.beta t) +
          ε (a + b) c • (D.prec (A.beta z) (A.commutator (A.alpha x) (A.alpha y) t) +
            D.succ (A.beta z) (A.commutator (A.alpha x) (A.alpha y) t))
      rw [A.commutator_of_mem (A.alpha_even (A.beta_even hx))
        (A.alpha_even (A.beta_even hy)) hzt_mem]
      have heβ_αβx : eβ.symm (A.alpha (A.beta x)) = A.alpha x := by
        rw [A.alpha_beta_comm, hβ_ss]
      have heβ_αβy : eβ.symm (A.alpha (A.beta y)) = A.alpha y := by
        rw [A.alpha_beta_comm, hβ_ss]
      dsimp only [eα, eβ] at heβ_αβx heβ_αβy hmid_inst
      rw [heβ_αβx, heβ_αβy, map_add, h1_simp, h2_simp,
        hmid_inst hx hy, hmid_inst hy hx]
      -- Expand the two remaining commutators `commutator (β x) (β y) z` inside `D.prec` and
      -- `commutator (α x) (α y) t` inside `D.succ`:
      have hcomm_xyz : A.commutator (A.beta x) (A.beta y) z =
          A.brace (A.beta x) (A.beta y) z -
            ε b c • A.brace (A.beta x) (A.beta (eα.symm z)) (A.alpha y) +
            ε a (b + c) • A.brace (A.beta y) (A.beta (eα.symm z)) (A.alpha x) := by
        have hc := A.commutator_of_mem (A.beta_even hx) (A.beta_even hy) hz
        dsimp only [eα, eβ] at hc hβ_ss ⊢
        rw [hc, hβ_ss y, hβ_ss x]
      have hcomm_xyt : A.commutator (A.alpha x) (A.alpha y) t =
          A.brace (A.alpha x) (A.alpha y) t -
            ε b d • A.brace (A.alpha x) (A.beta (eα.symm t)) (A.alpha (A.alpha (eβ.symm y))) +
            ε a (b + d) • A.brace (A.alpha y) (A.beta (eα.symm t))
              (A.alpha (A.alpha (eβ.symm x))) := by
        have hc := A.commutator_of_mem (A.alpha_even hx) (A.alpha_even hy) ht
        have heβ_αx : eβ.symm (A.alpha x) = A.alpha (eβ.symm x) := by
          apply A.beta_bijective.1; rw [hβ_s, ← A.alpha_beta_comm, hβ_s]
        have heβ_αy : eβ.symm (A.alpha y) = A.alpha (eβ.symm y) := by
          apply A.beta_bijective.1; rw [hβ_s, ← A.alpha_beta_comm, hβ_s]
        dsimp only [eα, eβ] at hc heβ_αx heβ_αy ⊢
        rw [hc, heβ_αx, heβ_αy]
      dsimp only [eα, eβ] at hcomm_xyz hcomm_xyt
      -- Rewrite ONLY the first `commutator (β x) (β y) z` (inside `D.prec`) and the second
      -- `commutator (α x) (α y) t` (inside `D.succ`)!
      conv_rhs =>
        enter [1, 1]
        rw [hcomm_xyz]
      conv_rhs =>
        enter [2, 2, 2]
        rw [hcomm_xyt]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.map_smul_of_tower, LinearMap.smul_apply,
        smul_add, smul_sub, smul_smul,
        ε.map_add_left, ε.map_add_right,
        eps_swap_inv_pp ε d a, eps_swap_inv_pp ε d b,
        Units.smul_def, Units.val_mul]
      simp only [mul_assoc, mul_left_comm, mul_comm, Units.mul_inv, one_mul]
      module)

@[simp]
theorem subAdjacent_mul (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.subAdjacent.mul = P.toDendriform.totalMul := rfl

@[simp]
theorem subAdjacent_bracket (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.subAdjacent.bracket = P.toPreLie3.commutator := rfl

@[simp]
theorem subAdjacent_alpha (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.subAdjacent.alpha = P.toDendriform.alpha := rfl

@[simp]
theorem subAdjacent_beta (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.subAdjacent.beta = P.toDendriform.beta := rfl

/-- `P.subAdjacent` is regular (multiplicative with bijective `α, β`). -/
theorem subAdjacent_isRegular (P : NoncommBiHomPrePoisson3ColorAlg 𝒢 ε) :
    P.subAdjacent.IsRegular := by
  have hL := P.toPreLie3.subAdjacent_isMultiplicative
  refine ⟨⟨P.toDendriform.toBiHomAssoc_isMultiplicative, ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · simpa only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta, subAdjacent_alpha, subAdjacent_beta,
      BiHomPreLie3ColorAlg.subAdjacent_alpha, BiHomPreLie3ColorAlg.subAdjacent_beta,
      P.alpha_eq, P.beta_eq] using hL.comm
  · intro a b c x y z hx hy hz
    simpa only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket, subAdjacent_alpha, subAdjacent_bracket,
      BiHomPreLie3ColorAlg.subAdjacent_alpha, BiHomPreLie3ColorAlg.subAdjacent_bracket,
      P.alpha_eq] using hL.alpha_bracket hx hy hz
  · intro a b c x y z hx hy hz
    simpa only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket, subAdjacent_beta, subAdjacent_bracket,
      BiHomPreLie3ColorAlg.subAdjacent_beta, BiHomPreLie3ColorAlg.subAdjacent_bracket,
      P.beta_eq] using hL.beta_bracket hx hy hz
  · simpa only [subAdjacent_alpha, P.alpha_eq] using P.toPreLie3.alpha_bijective
  · simpa only [subAdjacent_beta, P.beta_eq] using P.toPreLie3.beta_bijective

end NoncommBiHomPrePoisson3ColorAlg

/-! ### 2. Untwisted noncommutative 3-pre-Poisson color algebras and Yau twisting -/

section YauTwisting

variable {ε : CommutationFactor Γ R}

/-- An untwisted noncommutative `3`-pre-Poisson color algebra `(g, {·,·,·}, ≺, ≻, ε)` (`main.tex`
Remark lines 1136–1138 & Theorem lines 1139–1171, with `ε(a + b, c)` in `compat_prec`). -/
structure NoncommPrePoisson3ColorAlg (𝒢 : Γ → Submodule R g) [DirectSum.Decomposition 𝒢]
    (ε : CommutationFactor Γ R) where
  /-- Underlying untwisted `3`-pre-Lie color algebra `(g, {·,·,·}, ε)`. -/
  toPreLie3 : PreLie3ColorAlg 𝒢 ε
  /-- Underlying untwisted dendriform color algebra `(g, ≺, ≻, ε)`. -/
  toDendriform : DendriformColorAlg 𝒢 ε
  /-- Untwisted first compatibility identity:
  `{x, y, z ≺ t} - {x, y, z} ≺ t = ε(a + b, c) • z ≺ [x, y, t]^C`. -/
  compat_prec : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace x y (toDendriform.prec z t) -
      toDendriform.prec (toPreLie3.brace x y z) t =
      ε (a + b) c • toDendriform.prec z
        (toPreLie3.brace x y t - ε b d • toPreLie3.brace x t y +
          ε a (b + d) • toPreLie3.brace y t x)
  /-- Untwisted second compatibility identity:
  `{x, y, z ≻ t} - ε(a + b, c) • z ≻ {x, y, t} = [x, y, z]^C ≻ t`. -/
  compat_succ : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace x y (toDendriform.succ z t) -
      ε (a + b) c • toDendriform.succ z (toPreLie3.brace x y t) =
      toDendriform.succ
        (toPreLie3.brace x y z - ε b c • toPreLie3.brace x z y +
          ε a (b + c) • toPreLie3.brace y z x) t
  /-- Untwisted third compatibility identity:
  `{x, y ≺ z, t} + {x, y ≻ z, t} = ε(a, b) • y ≻ {x, z, t} + ε(c, d) • {x, y, t} ≺ z`. -/
  compat_mid : ∀ ⦃a b c d : Γ⦄ ⦃x y z t : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → t ∈ 𝒢 d →
    toPreLie3.brace x (toDendriform.prec y z) t +
      toPreLie3.brace x (toDendriform.succ y z) t =
      ε a b • toDendriform.succ y (toPreLie3.brace x z t) +
        ε c d • toDendriform.prec (toPreLie3.brace x y t) z

variable {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢]

/-- Twisting a noncommutative `3`-pre-Poisson color algebra `P` by two commuting even automorphisms
`(α, β)` produces a noncommutative `3`-BiHom-pre-Poisson color algebra
`(g, {·,·,·}_{α,β}, ≺_{α,β}, ≻_{α,β}, ε, α, β)` (`main.tex` Theorem lines 1139–1171). -/
noncomputable def NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    NoncommBiHomPrePoisson3ColorAlg 𝒢 ε := by
  have hcomm_pt : ∀ s, α (β s) = β (α s) := fun s ↦ LinearMap.congr_fun hcomm s
  refine
    { toPreLie3 := BiHomPreLie3ColorAlg.ofPreLie3Twist P.toPreLie3 α β hα hβ hcomm hα_bij hβ_bij
        hα_br hβ_br
      toDendriform := BiHomDendriformColorAlg.ofDendriformTwist P.toDendriform α β hα hβ hcomm_pt
        hα_prec hβ_prec hα_succ hβ_succ
      alpha_eq := rfl
      beta_eq := rfl
      compat_prec := fun a b c d x y z t hx hy hz ht ↦ by
        simp only [BiHomPreLie3ColorAlg.ofPreLie3Twist_brace,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_alpha,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_beta,
          BiHomDendriformColorAlg.ofDendriformTwist_prec,
          twistPreLieBrace_apply, twistMul_apply]
        have h1 : β (P.toDendriform.prec (α z) (β (α t))) =
            P.toDendriform.prec (α (β z)) (α (β (β t))) := by
          rw [hβ_prec (hα hz) (hβ (hα ht)), ← hcomm_pt z, ← hcomm_pt t, ← hcomm_pt (β t)]
        have h2 : α (P.toPreLie3.brace (α (β (β x))) (α (β (β y))) (β z)) =
            P.toPreLie3.brace (α (α (β (β x)))) (α (α (β (β y)))) (α (β z)) := by
          rw [hα_br (hα (hβ (hβ hx))) (hα (hβ (hβ hy))) (hβ hz)]
        have h3 : β (α (β t)) = α (β (β t)) := by rw [← hcomm_pt (β t)]
        have h4 : β (P.toPreLie3.brace (α (α (β x))) (α (α (β y))) (β (α t)) -
              ε b d • P.toPreLie3.brace (α (α (β x))) (α (β t)) (β (α (α y))) +
              ε a (b + d) • P.toPreLie3.brace (α (α (β y))) (α (β t)) (β (α (α x)))) =
            P.toPreLie3.brace (α (α (β (β x)))) (α (α (β (β y)))) (α (β (β t))) -
              ε b d • P.toPreLie3.brace (α (α (β (β x)))) (α (β (β t))) (α (α (β (β y)))) +
              ε a (b + d) • P.toPreLie3.brace (α (α (β (β y)))) (α (β (β t)))
                (α (α (β (β x)))) := by
          simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
            hβ_br (hα (hα (hβ hx))) (hα (hα (hβ hy))) (hβ (hα ht)),
            hβ_br (hα (hα (hβ hx))) (hα (hβ ht)) (hβ (hα (hα hy))),
            hβ_br (hα (hα (hβ hy))) (hα (hβ ht)) (hβ (hα (hα hx)))]
          simp only [← hcomm_pt]
        rw [h1, h2, h3, h4]
        exact P.compat_prec (hα (hα (hβ (hβ hx)))) (hα (hα (hβ (hβ hy))))
          (hα (hβ hz)) (hα (hβ (hβ ht)))
      compat_succ := fun a b c d x y z t hx hy hz ht ↦ by
        simp only [BiHomPreLie3ColorAlg.ofPreLie3Twist_brace,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_alpha,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_beta,
          BiHomDendriformColorAlg.ofDendriformTwist_succ,
          twistPreLieBrace_apply, twistMul_apply]
        have h1 : β (P.toDendriform.succ (α (α z)) (β t)) =
            P.toDendriform.succ (α (α (β z))) (β (β t)) := by
          rw [hβ_succ (hα (hα hz)) (hβ ht), ← hcomm_pt (α z), ← hcomm_pt z]
        have h2 : β (P.toPreLie3.brace (α (α x)) (α (α (α y))) (β t)) =
            P.toPreLie3.brace (α (α (β x))) (α (α (α (β y)))) (β (β t)) := by
          rw [hβ_br (hα (hα hx)) (hα (hα (hα hy))) (hβ ht)]
          simp only [← hcomm_pt]
        have h3 : α (P.toPreLie3.brace (α (β x)) (α (α (β y))) (β (α z)) -
              ε b c • P.toPreLie3.brace (α (β x)) (α (β z)) (β (α (α y))) +
              ε a (b + c) • P.toPreLie3.brace (α (α (β y))) (α (β z)) (β (α x))) =
            P.toPreLie3.brace (α (α (β x))) (α (α (α (β y)))) (α (α (β z))) -
              ε b c • P.toPreLie3.brace (α (α (β x))) (α (α (β z))) (α (α (α (β y)))) +
              ε a (b + c) • P.toPreLie3.brace (α (α (α (β y)))) (α (α (β z)))
                (α (α (β x))) := by
          simp only [map_add, map_sub, LinearMap.map_smul_of_tower,
            hα_br (hα (hβ hx)) (hα (hα (hβ hy))) (hβ (hα hz)),
            hα_br (hα (hβ hx)) (hα (hβ hz)) (hβ (hα (hα hy))),
            hα_br (hα (hα (hβ hy))) (hα (hβ hz)) (hβ (hα hx))]
          simp only [← hcomm_pt]
        rw [h1, h2, h3]
        exact P.compat_succ (hα (hα (hβ hx))) (hα (hα (hα (hβ hy))))
          (hα (hα (hβ hz))) (hβ (hβ ht))
      compat_mid := fun a b c d x y z t hx hy hz ht ↦ by
        simp only [BiHomPreLie3ColorAlg.ofPreLie3Twist_brace,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_alpha,
          BiHomPreLie3ColorAlg.ofPreLie3Twist_beta,
          BiHomDendriformColorAlg.ofDendriformTwist_prec,
          BiHomDendriformColorAlg.ofDendriformTwist_succ,
          twistPreLieBrace_apply, twistMul_apply]
        have h1 : α (β (P.toDendriform.prec (α y) (β z))) =
            P.toDendriform.prec (α (α (β y))) (α (β (β z))) := by
          rw [hβ_prec (hα hy) (hβ hz), hα_prec (hβ (hα hy)) (hβ (hβ hz))]
          simp only [← hcomm_pt]
        have h2 : α (β (P.toDendriform.succ (α y) (β z))) =
            P.toDendriform.succ (α (α (β y))) (α (β (β z))) := by
          rw [hβ_succ (hα hy) (hβ hz), hα_succ (hβ (hα hy)) (hβ (hβ hz))]
          simp only [← hcomm_pt]
        have h3 : β (P.toPreLie3.brace (α (α x)) (α (β z)) (β (α (α t)))) =
            P.toPreLie3.brace (α (α (β x))) (α (β (β z))) (α (α (β (β t)))) := by
          rw [hβ_br (hα (hα hx)) (hα (hβ hz)) (hβ (hα (hα ht)))]
          simp only [← hcomm_pt]
        have h4 : α (P.toPreLie3.brace (α (β x)) (α (β y)) (β (α (β t)))) =
            P.toPreLie3.brace (α (α (β x))) (α (α (β y))) (α (α (β (β t)))) := by
          rw [hα_br (hα (hβ hx)) (hα (hβ hy)) (hβ (hα (hβ ht)))]
          simp only [← hcomm_pt]
        have h5 : β (α (α (β t))) = α (α (β (β t))) := by simp only [← hcomm_pt]
        have h6 : β (α (β z)) = α (β (β z)) := by simp only [← hcomm_pt]
        rw [h1, h2, h3, h4, h5, h6]
        exact P.compat_mid (hα (hα (hβ hx))) (hα (hα (hβ hy)))
          (hα (hβ (hβ hz))) (hα (hα (hβ (hβ ht)))) }

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_brace
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    (NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist P α β hα hβ hcomm hα_bij hβ_bij
      hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ).toPreLie3.brace =
      twistPreLieBrace P.toPreLie3.brace α β := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_prec
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    (NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist P α β hα hβ hcomm hα_bij hβ_bij
      hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ).toDendriform.prec =
      twistMul P.toDendriform.prec α β := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_succ
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    (NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist P α β hα hβ hcomm hα_bij hβ_bij
      hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ).toDendriform.succ =
      twistMul P.toDendriform.succ α β := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_alpha
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    (NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist P α β hα hβ hcomm hα_bij hβ_bij
      hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ).toPreLie3.alpha = α := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist_beta
    (P : NoncommPrePoisson3ColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
    (hcomm : α.comp β = β.comp α)
    (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
    (hα_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (P.toPreLie3.brace x y z) = P.toPreLie3.brace (α x) (α y) (α z))
    (hβ_br : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (P.toPreLie3.brace x y z) = P.toPreLie3.brace (β x) (β y) (β z))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.prec x y) = P.toDendriform.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.prec x y) = P.toDendriform.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      α (P.toDendriform.succ x y) = P.toDendriform.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b →
      β (P.toDendriform.succ x y) = P.toDendriform.succ (β x) (β y)) :
    (NoncommBiHomPrePoisson3ColorAlg.ofPrePoisson3Twist P α β hα hβ hcomm hα_bij hβ_bij
      hα_br hβ_br hα_prec hβ_prec hα_succ hβ_succ).toPreLie3.beta = β := rfl

end YauTwisting

end Definitions

/-! ### 3. Counterexample to literal `ε(z, x + y)` in `\eqref{cond-3-BiH-pre-Poiss-color1}` -/

section Counterexample

/-- Standard basis vector `e_i` of `Fin 9 → K`. -/
def cexPrePoissonStdVec (K : Type*) [Field K] (i : Fin 9) : Fin 9 → K :=
  Pi.single i 1

/-- Degrees of the nine standard basis vectors of `cexPrePoisson9Grading`. -/
def cexPrePoissonDeg9 : Fin 9 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (1, 0) | 4 => (0, 1)
  | 5 => (1, 1) | 6 => (0, 1) | 7 => (0, 1) | 8 => (1, 1)

/-- `(ℤ × ℤ)`-grading on `Fin 9 → K` separating `ε(x + y, z)` from literal `ε(z, x + y)` in
`\eqref{cond-3-BiH-pre-Poiss-color1}`. -/
def cexPrePoisson9Grading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K (Fin 9 → K) :=
  Submodule.span K (cexPrePoissonStdVec K '' {i | cexPrePoissonDeg9 i = a})

private lemma stdVecPP9_mem (K : Type*) [Field K] (i : Fin 9) :
    cexPrePoissonStdVec K i ∈ cexPrePoisson9Grading K (cexPrePoissonDeg9 i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma stdVecPP9_apply {K : Type*} [Field K] (i l : Fin 9) :
    cexPrePoissonStdVec K i l = if i = l then 1 else 0 := by
  simp [cexPrePoissonStdVec, Pi.single_apply, eq_comm]

private lemma mem_grading_zero_coords {K : Type*} [Field K] {a : ℤ × ℤ} {w : Fin 9 → K}
    (hw : w ∈ cexPrePoisson9Grading K a) :
    (a ≠ (1, 0) → w 0 = 0) ∧
    (a ≠ (0, 0) → w 1 = 0 ∧ w 2 = 0) ∧
    (a ≠ (0, 1) → w 4 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∧
    (a ≠ (1, 1) → w 5 = 0) := by
  refine Submodule.span_induction
    (p := fun w' _ ↦
      (a ≠ (1, 0) → w' 0 = 0) ∧
      (a ≠ (0, 0) → w' 1 = 0 ∧ w' 2 = 0) ∧
      (a ≠ (0, 1) → w' 4 = 0 ∧ w' 6 = 0 ∧ w' 7 = 0) ∧
      (a ≠ (1, 1) → w' 5 = 0))
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by
      refine ⟨fun h ↦ by simp [hu.1 h, hv.1 h],
        fun h ↦ ⟨by simp [(hu.2.1 h).1, (hv.2.1 h).1], by simp [(hu.2.1 h).2, (hv.2.1 h).2]⟩,
        fun h ↦ ⟨by simp [(hu.2.2.1 h).1, (hv.2.2.1 h).1],
          by simp [(hu.2.2.1 h).2.1, (hv.2.2.1 h).2.1],
          by simp [(hu.2.2.1 h).2.2, (hv.2.2.1 h).2.2]⟩,
        fun h ↦ by simp [hu.2.2.2 h, hv.2.2.2 h]⟩)
    (fun r u _ hu ↦ by
      refine ⟨fun h ↦ by simp [hu.1 h],
        fun h ↦ ⟨by simp [(hu.2.1 h).1], by simp [(hu.2.1 h).2]⟩,
        fun h ↦ ⟨by simp [(hu.2.2.1 h).1], by simp [(hu.2.2.1 h).2.1],
          by simp [(hu.2.2.1 h).2.2]⟩,
        fun h ↦ by simp [hu.2.2.2 h]⟩) hw
  rintro _ ⟨i, (hi : cexPrePoissonDeg9 i = a), rfl⟩
  subst hi
  fin_cases i <;> simp [stdVecPP9_apply, cexPrePoissonDeg9]

private def vec5678 {K : Type*} [Field K] (c5 c6 c7 c8 : K) (l : Fin 9) : K :=
  if l = 5 then c5 else if l = 6 then c6 else if l = 7 then c7 else if l = 8 then c8 else 0

private lemma vec5678_add {K : Type*} [Field K] (a5 a6 a7 a8 b5 b6 b7 b8 : K) :
    vec5678 a5 a6 a7 a8 + vec5678 b5 b6 b7 b8 =
      vec5678 (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) := by
  funext l; fin_cases l <;> simp [vec5678]

private lemma vec5678_smul {K : Type*} [Field K] (r c5 c6 c7 c8 : K) :
    r • vec5678 c5 c6 c7 c8 = vec5678 (r * c5) (r * c6) (r * c7) (r * c8) := by
  funext l; fin_cases l <;> simp [vec5678]

private def litPPPrec9 (K : Type*) [Field K] : (Fin 9 → K) →ₗ[K] (Fin 9 → K) →ₗ[K] (Fin 9 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ vec5678
      (x 4 * y 0) (x 4 * y 1) (x 4 * y 2) ((1 / 3 : K) * x 4 * y 3))
    (fun x₁ x₂ y ↦ by
      rw [vec5678_add]; congr 1 <;> (simp only [Pi.add_apply]; ring))
    (fun r x y ↦ by
      rw [vec5678_smul]; congr 1 <;> (simp only [Pi.smul_apply, smul_eq_mul]; ring))
    (fun x y₁ y₂ ↦ by
      rw [vec5678_add]; congr 1 <;> (simp only [Pi.add_apply]; ring))
    (fun r x y ↦ by
      rw [vec5678_smul]; congr 1 <;> (simp only [Pi.smul_apply, smul_eq_mul]; ring))

private def cexPPDet012 {K : Type*} [Field K] (x y z : Fin 9 → K) : K :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
    x 2 * (y 0 * z 1 - y 1 * z 0)

private def litPPBrace9Coord8 {K : Type*} [Field K] (x y z : Fin 9 → K) : K :=
  (1 / 2 : K) * (x 0 * y 1 - x 1 * y 0) * z 7 -
    (1 / 2 : K) * (x 0 * y 2 - x 2 * y 0) * z 6 +
    (x 1 * y 2 - x 2 * y 1) * z 5

private def vec38 {K : Type*} [Field K] (c3 c8 : K) (l : Fin 9) : K :=
  if l = 3 then c3 else if l = 8 then c8 else 0

private lemma vec38_add {K : Type*} [Field K] (a3 a8 b3 b8 : K) :
    vec38 a3 a8 + vec38 b3 b8 = vec38 (a3 + b3) (a8 + b8) := by
  funext l; fin_cases l <;> simp [vec38]

private lemma vec38_smul {K : Type*} [Field K] (r c3 c8 : K) :
    r • vec38 c3 c8 = vec38 (r * c3) (r * c8) := by
  funext l; fin_cases l <;> simp [vec38]

private def litPPBrace9 (K : Type*) [Field K] :
    (Fin 9 → K) →ₗ[K] (Fin 9 → K) →ₗ[K] (Fin 9 → K) →ₗ[K] (Fin 9 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z ↦ vec38 (cexPPDet012 x y z) (litPPBrace9Coord8 x y z)
        map_add' := fun u v ↦ by
          have h1 : cexPPDet012 x y (u + v) = cexPPDet012 x y u + cexPPDet012 x y v := by
            simp only [cexPPDet012, Pi.add_apply]; ring
          have h2 : litPPBrace9Coord8 x y (u + v) =
              litPPBrace9Coord8 x y u + litPPBrace9Coord8 x y v := by
            simp only [litPPBrace9Coord8, Pi.add_apply]; ring
          rw [h1, h2, vec38_add]
        map_smul' := fun r u ↦ by
          have h1 : cexPPDet012 x y (r • u) = r * cexPPDet012 x y u := by
            simp only [cexPPDet012, Pi.smul_apply, smul_eq_mul]; ring
          have h2 : litPPBrace9Coord8 x y (r • u) = r * litPPBrace9Coord8 x y u := by
            simp only [litPPBrace9Coord8, Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, h2, vec38_smul]; rfl })
    (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ by
      have h1 : cexPPDet012 (x₁ + x₂) y z = cexPPDet012 x₁ y z + cexPPDet012 x₂ y z := by
        simp only [cexPPDet012, Pi.add_apply]; ring
      have h2 : litPPBrace9Coord8 (x₁ + x₂) y z =
          litPPBrace9Coord8 x₁ y z + litPPBrace9Coord8 x₂ y z := by
        simp only [litPPBrace9Coord8, Pi.add_apply]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [h1, h2, vec38_add])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      have h1 : cexPPDet012 (r • x) y z = r * cexPPDet012 x y z := by
        simp only [cexPPDet012, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : litPPBrace9Coord8 (r • x) y z = r * litPPBrace9Coord8 x y z := by
        simp only [litPPBrace9Coord8, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
      rw [h1, h2, vec38_smul])
    (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ by
      have h1 : cexPPDet012 x (y₁ + y₂) z = cexPPDet012 x y₁ z + cexPPDet012 x y₂ z := by
        simp only [cexPPDet012, Pi.add_apply]; ring
      have h2 : litPPBrace9Coord8 x (y₁ + y₂) z =
          litPPBrace9Coord8 x y₁ z + litPPBrace9Coord8 x y₂ z := by
        simp only [litPPBrace9Coord8, Pi.add_apply]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [h1, h2, vec38_add])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      have h1 : cexPPDet012 x (r • y) z = r * cexPPDet012 x y z := by
        simp only [cexPPDet012, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : litPPBrace9Coord8 x (r • y) z = r * litPPBrace9Coord8 x y z := by
        simp only [litPPBrace9Coord8, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
      rw [h1, h2, vec38_smul])

private lemma litPPPrec9_apply {K : Type*} [Field K] (x y : Fin 9 → K) (l : Fin 9) :
    litPPPrec9 K x y l = vec5678
      (x 4 * y 0) (x 4 * y 1) (x 4 * y 2) ((1 / 3 : K) * x 4 * y 3) l := rfl

private lemma litPPBrace9_apply {K : Type*} [Field K] (x y z : Fin 9 → K) (l : Fin 9) :
    litPPBrace9 K x y z l = vec38 (cexPPDet012 x y z) (litPPBrace9Coord8 x y z) l := rfl

private lemma stdVecPP9_term2_zero {K : Type*} [Field K] {i j a b l : Fin 9}
    (hdeg : cexPrePoissonDeg9 l = cexPrePoissonDeg9 a + cexPrePoissonDeg9 b)
    (hne : cexPrePoissonDeg9 l ≠ cexPrePoissonDeg9 i + cexPrePoissonDeg9 j) :
    cexPrePoissonStdVec K i a * cexPrePoissonStdVec K j b = 0 := by
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; exact absurd hdeg hne
  all_goals simp [stdVecPP9_apply, ha, hb]

private lemma stdVecPP9_term3_zero {K : Type*} [Field K] {i j k a b c l : Fin 9}
    (hdeg : cexPrePoissonDeg9 l =
      cexPrePoissonDeg9 a + cexPrePoissonDeg9 b + cexPrePoissonDeg9 c)
    (hne : cexPrePoissonDeg9 l ≠
      cexPrePoissonDeg9 i + cexPrePoissonDeg9 j + cexPrePoissonDeg9 k) :
    cexPrePoissonStdVec K i a * cexPrePoissonStdVec K j b * cexPrePoissonStdVec K k c = 0 := by
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hc : k = c
  · subst ha hb hc; exact absurd hdeg hne
  all_goals simp [stdVecPP9_apply, ha, hb, hc]

private lemma litPPPrec9_stdVec_zero_of_deg_ne {K : Type*} [Field K] (i j l : Fin 9)
    (hdl : cexPrePoissonDeg9 l ≠ cexPrePoissonDeg9 i + cexPrePoissonDeg9 j) :
    litPPPrec9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j) l = 0 := by
  rw [litPPPrec9_apply]
  fin_cases l
  · simp [vec5678]
  · simp [vec5678]
  · simp [vec5678]
  · simp [vec5678]
  · simp [vec5678]
  · change cexPrePoissonStdVec K i 4 * cexPrePoissonStdVec K j 0 = 0
    exact stdVecPP9_term2_zero (K := K) (a := 4) (b := 0) (l := 5) (by decide) hdl
  · change cexPrePoissonStdVec K i 4 * cexPrePoissonStdVec K j 1 = 0
    exact stdVecPP9_term2_zero (K := K) (a := 4) (b := 1) (l := 6) (by decide) hdl
  · change cexPrePoissonStdVec K i 4 * cexPrePoissonStdVec K j 2 = 0
    exact stdVecPP9_term2_zero (K := K) (a := 4) (b := 2) (l := 7) (by decide) hdl
  · change (1 / 3 : K) * cexPrePoissonStdVec K i 4 * cexPrePoissonStdVec K j 3 = 0
    rw [mul_assoc, stdVecPP9_term2_zero (K := K) (a := 4) (b := 3) (l := 8) (by decide) hdl,
      mul_zero]

private lemma litPPBrace9_stdVec_zero_of_deg_ne {K : Type*} [Field K] (i j k l : Fin 9)
    (hdl : cexPrePoissonDeg9 l ≠ cexPrePoissonDeg9 i + cexPrePoissonDeg9 j + cexPrePoissonDeg9 k) :
    litPPBrace9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j)
      (cexPrePoissonStdVec K k) l = 0 := by
  rw [litPPBrace9_apply]
  fin_cases l
  · simp [vec38]
  · simp [vec38]
  · simp [vec38]
  · change cexPPDet012 (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j)
      (cexPrePoissonStdVec K k) = 0
    dsimp only [cexPPDet012]
    have hexpand : ∀ x y z : Fin 9 → K,
        x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
          x 2 * (y 0 * z 1 - y 1 * z 0) =
        x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
          x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := fun _ _ _ ↦ by ring
    rw [hexpand]
    rw [stdVecPP9_term3_zero (K := K) (a := 0) (b := 1) (c := 2) (l := 3) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 0) (b := 2) (c := 1) (l := 3) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 1) (b := 0) (c := 2) (l := 3) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 1) (b := 2) (c := 0) (l := 3) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 2) (b := 0) (c := 1) (l := 3) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 2) (b := 1) (c := 0) (l := 3) (by decide) hdl]
    norm_num
  · simp [vec38]
  · simp [vec38]
  · simp [vec38]
  · simp [vec38]
  · change litPPBrace9Coord8 (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j)
      (cexPrePoissonStdVec K k) = 0
    dsimp only [litPPBrace9Coord8]
    have hexpand : ∀ x y z : Fin 9 → K,
        (1 / 2 : K) * (x 0 * y 1 - x 1 * y 0) * z 7 -
          (1 / 2 : K) * (x 0 * y 2 - x 2 * y 0) * z 6 +
          (x 1 * y 2 - x 2 * y 1) * z 5 =
        (1 / 2 : K) * (x 0 * y 1 * z 7) - (1 / 2 : K) * (x 1 * y 0 * z 7) -
          (1 / 2 : K) * (x 0 * y 2 * z 6) + (1 / 2 : K) * (x 2 * y 0 * z 6) +
          x 1 * y 2 * z 5 - x 2 * y 1 * z 5 :=
      fun _ _ _ ↦ by ring
    rw [hexpand]
    rw [stdVecPP9_term3_zero (K := K) (a := 0) (b := 1) (c := 7) (l := 8) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 1) (b := 0) (c := 7) (l := 8) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 0) (b := 2) (c := 6) (l := 8) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 2) (b := 0) (c := 6) (l := 8) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 1) (b := 2) (c := 5) (l := 8) (by decide) hdl,
      stdVecPP9_term3_zero (K := K) (a := 2) (b := 1) (c := 5) (l := 8) (by decide) hdl]
    norm_num

private lemma litPPPrec9_isEven (K : Type*) [Field K] :
    IsEvenBilinear (cexPrePoisson9Grading K) (cexPrePoisson9Grading K) (cexPrePoisson9Grading K)
      (litPPPrec9 K) := by
  intro a b x y hx hy
  refine Submodule.span_induction
    (p := fun x' _ ↦ litPPPrec9 K x' y ∈ cexPrePoisson9Grading K (a + b))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦
      litPPPrec9 K (cexPrePoissonStdVec K i) y' ∈
        cexPrePoisson9Grading K (cexPrePoissonDeg9 i + b))
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hy
  rintro _ ⟨j, rfl, rfl⟩
  have hbasis : litPPPrec9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j) =
      ∑ l : Fin 9,
        litPPPrec9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j) l •
          cexPrePoissonStdVec K l := by
    funext t; simp [cexPrePoissonStdVec, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl : cexPrePoissonDeg9 l = cexPrePoissonDeg9 i + cexPrePoissonDeg9 j
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVecPP9_mem K l)
  · rw [litPPPrec9_stdVec_zero_of_deg_ne i j l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma litPPBrace9_isEven (K : Type*) [Field K] :
    IsEvenTrilinear (cexPrePoisson9Grading K) (cexPrePoisson9Grading K) (cexPrePoisson9Grading K)
      (cexPrePoisson9Grading K) (litPPBrace9 K) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction
    (p := fun x' _ ↦ litPPBrace9 K x' y z ∈ cexPrePoisson9Grading K (a + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ litPPBrace9 K (cexPrePoissonStdVec K i) y' z ∈
      cexPrePoisson9Grading K (cexPrePoissonDeg9 i + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦ litPPBrace9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j) z' ∈
      cexPrePoisson9Grading K (cexPrePoissonDeg9 i + cexPrePoissonDeg9 j + c))
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : litPPBrace9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j)
      (cexPrePoissonStdVec K k) =
      ∑ l : Fin 9, litPPBrace9 K (cexPrePoissonStdVec K i) (cexPrePoissonStdVec K j)
        (cexPrePoissonStdVec K k) l • cexPrePoissonStdVec K l := by
    funext t; simp [cexPrePoissonStdVec, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl :
      cexPrePoissonDeg9 l = cexPrePoissonDeg9 i + cexPrePoissonDeg9 j + cexPrePoissonDeg9 k
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVecPP9_mem K l)
  · rw [litPPBrace9_stdVec_zero_of_deg_ne i j k l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma litPP9_brace_skew_12 {K : Type*} [Field K] [CharZero K] (u : Kˣ) (hu : (u : K) = 2)
    {a b : ℤ × ℤ} {x y z : Fin 9 → K}
    (hx : x ∈ cexPrePoisson9Grading K a) (hy : y ∈ cexPrePoisson9Grading K b) :
    litPPBrace9 K x y z = -(CommutationFactor.skewExpIntProd u a b • litPPBrace9 K y x z) := by
  have hx0 := mem_grading_zero_coords hx
  have hy0 := mem_grading_zero_coords hy
  funext l
  simp only [Pi.neg_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
    CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val, hu]
  by_cases ha : a = (1, 0) ∨ a = (0, 0)
  · by_cases hb : b = (1, 0) ∨ b = (0, 0)
    · fin_cases l <;>
        first
        | (simp [litPPBrace9_apply, vec38]; done)
        | (simp only [litPPBrace9_apply, vec38])
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp only [cexPPDet012,
            hx0.1, (hx0.2.1 _).1, (hx0.2.1 _).2,
            hy0.1, (hy0.2.1 _).1, (hy0.2.1 _).2,
            ne_eq, Prod.mk.injEq, not_false_eq_true, one_ne_zero, zero_ne_one,
            false_and] <;>
          norm_num <;> ring
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp only [litPPBrace9Coord8,
            hx0.1, (hx0.2.1 _).1, (hx0.2.1 _).2,
            hy0.1, (hy0.2.1 _).1, (hy0.2.1 _).2,
            ne_eq, Prod.mk.injEq, not_false_eq_true, one_ne_zero, zero_ne_one,
            false_and] <;>
          norm_num <;> ring
    · have hb_zero : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 :=
        ⟨hy0.1 (fun h ↦ hb (Or.inl h)),
         (hy0.2.1 (fun h ↦ hb (Or.inr h))).1,
         (hy0.2.1 (fun h ↦ hb (Or.inr h))).2⟩
      simp [litPPBrace9_apply, vec38, cexPPDet012, litPPBrace9Coord8,
        hb_zero.1, hb_zero.2.1, hb_zero.2.2]
  · have ha_zero : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 :=
      ⟨hx0.1 (fun h ↦ ha (Or.inl h)),
       (hx0.2.1 (fun h ↦ ha (Or.inr h))).1,
       (hx0.2.1 (fun h ↦ ha (Or.inr h))).2⟩
    simp [litPPBrace9_apply, vec38, cexPPDet012, litPPBrace9Coord8,
      ha_zero.1, ha_zero.2.1, ha_zero.2.2]

private lemma litPP9_compat_prec {K : Type*} [Field K] [CharZero K] (u : Kˣ) (hu : (u : K) = 2)
    {a b c d : ℤ × ℤ} {x y z t : Fin 9 → K}
    (hx : x ∈ cexPrePoisson9Grading K a) (hy : y ∈ cexPrePoisson9Grading K b)
    (hz : z ∈ cexPrePoisson9Grading K c) (ht : t ∈ cexPrePoisson9Grading K d) :
    litPPBrace9 K x y (litPPPrec9 K z t) - litPPPrec9 K (litPPBrace9 K x y z) t =
      CommutationFactor.skewExpIntProd u c (a + b) •
        litPPPrec9 K z (litPPBrace9 K x y t -
          CommutationFactor.skewExpIntProd u b d • litPPBrace9 K x t y +
          CommutationFactor.skewExpIntProd u a (b + d) • litPPBrace9 K y t x) := by
  have hx0 := mem_grading_zero_coords hx
  have hy0 := mem_grading_zero_coords hy
  have hz0 := mem_grading_zero_coords hz
  have ht0 := mem_grading_zero_coords ht
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
    CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val, hu]
  fin_cases l <;>
    first
    | (simp [litPPBrace9_apply, vec38, litPPPrec9_apply, vec5678, cexPPDet012]; done)
    | dsimp only
  simp only [litPPBrace9_apply, vec38, litPPPrec9_apply, vec5678, cexPPDet012, litPPBrace9Coord8,
    Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = (1, 0) ∨ a = (0, 0)
  · by_cases hb : b = (1, 0) ∨ b = (0, 0)
    · by_cases hc : c = (0, 1)
      · subst hc
        by_cases hd : d = (1, 0) ∨ d = (0, 0)
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            rcases hd with rfl | rfl <;>
            simp only [hx0.1, (hx0.2.1 _).1, (hx0.2.1 _).2,
              hy0.1, (hy0.2.1 _).1, (hy0.2.1 _).2,
              ht0.1, (ht0.2.1 _).1, (ht0.2.1 _).2,
              ne_eq, Prod.mk.injEq, not_false_eq_true, one_ne_zero, zero_ne_one,
              false_and] <;>
            norm_num <;> field_simp <;> ring
        · have ht012 : t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 :=
            ⟨ht0.1 (fun h ↦ hd (Or.inl h)),
             (ht0.2.1 (fun h ↦ hd (Or.inr h))).1,
             (ht0.2.1 (fun h ↦ hd (Or.inr h))).2⟩
          simp [ht012.1, ht012.2.1, ht012.2.2]
      · have hz4 : z 4 = 0 := (hz0.2.2.1 hc).1
        simp [hz4]
    · have hy012 : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 :=
        ⟨hy0.1 (fun h ↦ hb (Or.inl h)),
         (hy0.2.1 (fun h ↦ hb (Or.inr h))).1,
         (hy0.2.1 (fun h ↦ hb (Or.inr h))).2⟩
      simp [hy012.1, hy012.2.1, hy012.2.2]
  · have hx012 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 :=
      ⟨hx0.1 (fun h ↦ ha (Or.inl h)),
       (hx0.2.1 (fun h ↦ ha (Or.inr h))).1,
       (hx0.2.1 (fun h ↦ ha (Or.inr h))).2⟩
    simp [hx012.1, hx012.2.1, hx012.2.2]

private lemma litPP9_compat_mid_lhs {K : Type*} [Field K] (x y z t : Fin 9 → K) :
    litPPBrace9 K x (litPPPrec9 K y z) t = 0 := by
  funext l
  fin_cases l <;>
    simp [litPPBrace9_apply, litPPPrec9_apply, vec38, vec5678, cexPPDet012, litPPBrace9Coord8]

private lemma litPP9_compat_mid_rhs {K : Type*} [Field K] (x y z t : Fin 9 → K) :
    litPPPrec9 K (litPPBrace9 K x y t) z = 0 := by
  funext l
  fin_cases l <;>
    simp [litPPBrace9_apply, litPPPrec9_apply, vec38, vec5678]

private lemma litPP9_prec_prec_zero {K : Type*} [Field K] (x y z : Fin 9 → K) :
    litPPPrec9 K (litPPPrec9 K x y) z = 0 := by
  funext l
  fin_cases l <;> simp [litPPPrec9_apply, vec5678]

private lemma litPP9_prec_prec_zero_right {K : Type*} [Field K] (x y z : Fin 9 → K) :
    litPPPrec9 K x (litPPPrec9 K y z) = 0 := by
  funext l
  fin_cases l <;> simp [litPPPrec9_apply, vec5678]

private lemma litPP9_brace_zero_coords {K : Type*} [Field K] (p q r : Fin 9 → K) :
    litPPBrace9 K p q r 0 = 0 ∧ litPPBrace9 K p q r 1 = 0 ∧ litPPBrace9 K p q r 2 = 0 ∧
      litPPBrace9 K p q r 5 = 0 ∧ litPPBrace9 K p q r 6 = 0 ∧ litPPBrace9 K p q r 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [litPPBrace9_apply, vec38]

private lemma litPP9_brace_zero_left {K : Type*} [Field K] {u : Fin 9 → K}
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0) (x y : Fin 9 → K) :
    litPPBrace9 K u x y = 0 := by
  funext l
  fin_cases l <;>
    simp [litPPBrace9_apply, vec38, cexPPDet012, litPPBrace9Coord8, h0, h1, h2]

private lemma litPP9_brace_zero_mid {K : Type*} [Field K] {u : Fin 9 → K}
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0) (x y : Fin 9 → K) :
    litPPBrace9 K x u y = 0 := by
  funext l
  fin_cases l <;>
    simp [litPPBrace9_apply, vec38, cexPPDet012, litPPBrace9Coord8, h0, h1, h2]

private lemma litPP9_brace_zero_right {K : Type*} [Field K] {u : Fin 9 → K}
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0)
    (h5 : u 5 = 0) (h6 : u 6 = 0) (h7 : u 7 = 0) (x y : Fin 9 → K) :
    litPPBrace9 K x y u = 0 := by
  funext l
  fin_cases l <;>
    simp [litPPBrace9_apply, vec38, cexPPDet012, litPPBrace9Coord8, h0, h1, h2, h5, h6, h7]

/-- Counterexample showing that over any field `K` of characteristic zero (`[Field K]`,
`[CharZero K]`), an algebra pair `(A, D)` satisfying all `3`-BiHom-pre-Lie and BiHom-dendriform
color axioms (`IsPreLie3Color` and `IsDendriformColor`, with `α = β = id`) together with the
literal swapped commutation factor `ε(z, x + y)` in `\eqref{cond-3-BiH-pre-Poiss-color1}`
(`main.tex` line 1121), `\eqref{cond-3-BiH-pre-Poiss-color2}`, and
`\eqref{cond-3-BiH-pre-Poiss-color3}` over `skewExpIntProd 2` fails the sub-adjacent
`3`-BiHom-Poisson Leibniz rule `\eqref{BiHom-Leibniz-role}` (`9`-dimensional `(ℤ × ℤ)`-graded
`K`-algebra). -/
theorem counterexample_literal_prePoisson3_compat1_subAdjacent_fails
    {K : Type*} [Field K] [CharZero K] :
    ∃ (h𝒢 : DirectSum.Decomposition (cexPrePoisson9Grading K))
      (ε : CommutationFactor (ℤ × ℤ) K)
      (A : let _ := h𝒢; BiHomPreLie3ColorAlg (cexPrePoisson9Grading K) ε)
      (D : let _ := h𝒢; BiHomDendriformColorAlg (cexPrePoisson9Grading K) ε),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ A.IsPreLie3Color ∧ D.IsDendriformColor ∧
      D.alpha = A.alpha ∧ D.beta = A.beta ∧
      (∀ ⦃a b c d : ℤ × ℤ⦄ ⦃x y z t : Fin 9 → K⦄,
        x ∈ cexPrePoisson9Grading K a → y ∈ cexPrePoisson9Grading K b →
        z ∈ cexPrePoisson9Grading K c → t ∈ cexPrePoisson9Grading K d →
        A.brace (A.alpha (A.beta (A.beta x))) (A.alpha (A.beta (A.beta y)))
            (D.prec z (A.alpha t)) -
          D.prec (A.brace (A.beta (A.beta x)) (A.beta (A.beta y)) z) (A.alpha (A.beta t)) =
          ε c (a + b) • D.prec (A.beta z)
            (A.brace (A.alpha (A.beta x)) (A.alpha (A.beta y)) (A.alpha t) -
              ε b d • A.brace (A.alpha (A.beta x)) (A.beta t) (A.alpha (A.alpha y)) +
              ε a (b + d) • A.brace (A.alpha (A.beta y)) (A.beta t)
                (A.alpha (A.alpha x)))) ∧
      (∀ ⦃a b c d : ℤ × ℤ⦄ ⦃x y z t : Fin 9 → K⦄,
        x ∈ cexPrePoisson9Grading K a → y ∈ cexPrePoisson9Grading K b →
        z ∈ cexPrePoisson9Grading K c → t ∈ cexPrePoisson9Grading K d →
        A.brace (A.alpha (A.beta x)) (A.alpha (A.alpha (A.beta y))) (D.succ (A.alpha z) t) -
          ε (a + b) c • D.succ (A.alpha (A.beta z))
            (A.brace (A.alpha x) (A.alpha (A.alpha y)) t) =
          D.succ
            (A.brace (A.beta x) (A.alpha (A.beta y)) (A.alpha z) -
              ε b c • A.brace (A.beta x) (A.beta z) (A.alpha (A.alpha y)) +
              ε a (b + c) • A.brace (A.alpha (A.beta y)) (A.beta z) (A.alpha x))
            (A.beta t)) ∧
      (∀ ⦃a b c d : ℤ × ℤ⦄ ⦃x y z t : Fin 9 → K⦄,
        x ∈ cexPrePoisson9Grading K a → y ∈ cexPrePoisson9Grading K b →
        z ∈ cexPrePoisson9Grading K c → t ∈ cexPrePoisson9Grading K d →
        A.brace (A.alpha (A.beta x)) (A.beta (D.prec y z)) (A.alpha (A.alpha (A.beta t))) +
          A.brace (A.alpha (A.beta x)) (A.beta (D.succ y z)) (A.alpha (A.alpha (A.beta t))) =
          ε a b • D.succ (A.alpha (A.beta y))
              (A.brace (A.alpha x) (A.beta z) (A.alpha (A.alpha t))) +
            ε c d • D.prec (A.brace (A.beta x) (A.beta y) (A.alpha (A.beta t)))
              (A.alpha (A.beta z))) ∧
      (∃ (a b c d : ℤ × ℤ) (x y z t : Fin 9 → K),
        x ∈ cexPrePoisson9Grading K a ∧ y ∈ cexPrePoisson9Grading K b ∧
        z ∈ cexPrePoisson9Grading K c ∧ t ∈ cexPrePoisson9Grading K d ∧
        A.subAdjacent.bracket (A.alpha (A.beta x)) (A.alpha (A.beta y))
            (D.toBiHomAssoc.mul z t) ≠
          D.toBiHomAssoc.mul (A.subAdjacent.bracket (A.beta x) (A.beta y) z) (A.beta t) +
            ε (a + b) c • D.toBiHomAssoc.mul (A.beta z)
              (A.subAdjacent.bracket (A.alpha x) (A.alpha y) t)) := by
  let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
  have hu_val : (u : K) = 2 := rfl
  let ε := CommutationFactor.skewExpIntProd u
  have hInt : DirectSum.IsInternal (cexPrePoisson9Grading K) := by
    have h := (_root_.Pi.basisFun K (Fin 9)).isInternal_span_image_fiber cexPrePoissonDeg9
    have hfam : (fun a : ℤ × ℤ ↦
        Submodule.span K (_root_.Pi.basisFun K (Fin 9) '' {i | cexPrePoissonDeg9 i = a})) =
        cexPrePoisson9Grading K := by
      funext a; simp only [cexPrePoisson9Grading]; congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, _root_.Pi.basisFun_apply]
      rfl
    rwa [hfam] at h
  let h𝒢 : DirectSum.Decomposition (cexPrePoisson9Grading K) := hInt.chooseDecomposition
  let _ : DirectSum.Decomposition (cexPrePoisson9Grading K) := h𝒢
  have hbr_zero_1 : ∀ p q r x y : Fin 9 → K,
      litPPBrace9 K (litPPBrace9 K p q r) x y = 0 := by
    intro p q r x y
    have h := litPP9_brace_zero_coords p q r
    exact litPP9_brace_zero_left h.1 h.2.1 h.2.2.1 x y
  have hbr_zero_2 : ∀ x p q r y : Fin 9 → K,
      litPPBrace9 K x (litPPBrace9 K p q r) y = 0 := by
    intro x p q r y
    have h := litPP9_brace_zero_coords p q r
    exact litPP9_brace_zero_mid h.1 h.2.1 h.2.2.1 x y
  have hbr_zero_3 : ∀ x y p q r : Fin 9 → K,
      litPPBrace9 K x y (litPPBrace9 K p q r) = 0 := by
    intro x y p q r
    have h := litPP9_brace_zero_coords p q r
    exact litPP9_brace_zero_right h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 x y
  have hid_symm : ∀ s : Fin 9 → K,
      (LinearEquiv.ofBijective (LinearMap.id : (Fin 9 → K) →ₗ[K] (Fin 9 → K))
        Function.bijective_id).symm s = s := fun s ↦
    (LinearEquiv.ofBijective (LinearMap.id : (Fin 9 → K) →ₗ[K] (Fin 9 → K))
      Function.bijective_id).apply_symm_apply s
  have hcomm_out : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 9 → K⦄,
      x ∈ cexPrePoisson9Grading K a → y ∈ cexPrePoisson9Grading K b →
      z ∈ cexPrePoisson9Grading K c →
      let w := preLie3Commutator (cexPrePoisson9Grading K) ε (litPPBrace9 K)
        LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id x y z
      w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
    intro a b c x y z hx hy hz
    dsimp only
    rw [preLie3Commutator_of_mem (cexPrePoisson9Grading K) ε (litPPBrace9 K)
      LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id hx hy hz]
    simp only [LinearMap.id_apply, hid_symm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Units.smul_def, smul_eq_mul, litPPBrace9_apply, vec38, Fin.reduceEq, ↓reduceIte,
      mul_zero, sub_zero, add_zero, and_self]
  let A : BiHomPreLie3ColorAlg (cexPrePoisson9Grading K) ε :=
    { brace := litPPBrace9 K
      alpha := LinearMap.id
      beta := LinearMap.id
      brace_even := litPPBrace9_isEven K
      alpha_even := isEvenLinear_id _
      beta_even := isEvenLinear_id _
      comm := rfl
      alpha_bijective := Function.bijective_id
      beta_bijective := Function.bijective_id
      alpha_brace := fun _ _ _ _ _ _ _ _ _ ↦ rfl
      beta_brace := fun _ _ _ _ _ _ _ _ _ ↦ rfl
      brace_skew_12 := fun _ _ _ _ _ _ hx hy _ ↦ litPP9_brace_skew_12 u hu_val hx hy
      preLie_id1 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ _ hx₄ hx₅ ↦ by
        simp only [LinearMap.id_apply, hbr_zero_3, smul_zero, add_zero]
        have h1 := hcomm_out hx₄ hx₅ hx₁
        have h2 := hcomm_out hx₄ hx₅ hx₂
        simp only [litPP9_brace_zero_left h1.1 h1.2.1 h1.2.2.1,
          litPP9_brace_zero_mid h2.1 h2.2.1 h2.2.2.1, smul_zero, add_zero]
      preLie_id2 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ _ _ hx₄ hx₅ ↦ by
        simp only [LinearMap.id_apply, hbr_zero_3, smul_zero, add_zero]
        have h1 := hcomm_out hx₄ hx₅ hx₁
        exact litPP9_brace_zero_left h1.1 h1.2.1 h1.2.2.1 x₂ x₃ }
  let D : BiHomDendriformColorAlg (cexPrePoisson9Grading K) ε :=
    { prec := litPPPrec9 K
      succ := 0
      alpha := LinearMap.id
      beta := LinearMap.id
      prec_even := litPPPrec9_isEven K
      succ_even := isEvenBilinear_zero _ _ _
      alpha_even := isEvenLinear_id _
      beta_even := isEvenLinear_id _
      alpha_beta_comm := fun _ ↦ rfl
      alpha_prec := fun _ _ _ _ _ _ ↦ rfl
      beta_prec := fun _ _ _ _ _ _ ↦ rfl
      alpha_succ := fun _ _ _ _ _ _ ↦ rfl
      beta_succ := fun _ _ _ _ _ _ ↦ rfl
      dend_prec_prec := fun _ _ _ x y z _ _ _ ↦ by
        simp only [LinearMap.id_apply, LinearMap.zero_apply, add_zero,
          litPP9_prec_prec_zero, litPP9_prec_prec_zero_right]
      dend_succ_prec := fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [LinearMap.zero_apply, map_zero]
      dend_succ_succ := fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [LinearMap.zero_apply, map_zero, add_zero] }
  have hu : u ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [u] using congrArg Units.val h
    norm_num at hval
  refine ⟨h𝒢, ε, A, D, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro a b c d x y z t hx hy hz ht
    simp only [A, D, LinearMap.id_apply]
    exact litPP9_compat_prec u hu_val hx hy hz ht
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    simp only [D, LinearMap.zero_apply, map_zero, sub_self, smul_zero]
  · intro _ _ _ _ x y z t _ _ _ _
    simp only [A, D, LinearMap.id_apply, LinearMap.zero_apply, map_zero, add_zero,
      litPP9_compat_mid_lhs, litPP9_compat_mid_rhs, smul_zero]
  · refine ⟨(1, 0), (0, 0), (0, 1), (0, 0),
      cexPrePoissonStdVec K 0, cexPrePoissonStdVec K 1, cexPrePoissonStdVec K 4,
      cexPrePoissonStdVec K 2,
      stdVecPP9_mem K 0, stdVecPP9_mem K 1, stdVecPP9_mem K 4, stdVecPP9_mem K 2, fun h ↦ ?_⟩
    have h42 : D.toBiHomAssoc.mul (cexPrePoissonStdVec K 4) (cexPrePoissonStdVec K 2) ∈
        cexPrePoisson9Grading K ((0, 1) + (0, 0)) :=
      D.toBiHomAssoc.mul_even (stdVecPP9_mem K 4) (stdVecPP9_mem K 2)
    have hAα : A.alpha = LinearMap.id := rfl
    have hAβ : A.beta = LinearMap.id := rfl
    have h8 := congrArg (· 8) h
    rw [A.subAdjacent_bracket, hAα, hAβ] at h8
    simp only [LinearMap.id_apply] at h8
    rw [A.commutator_of_mem (stdVecPP9_mem K 0) (stdVecPP9_mem K 1) h42,
      A.commutator_of_mem (stdVecPP9_mem K 0) (stdVecPP9_mem K 1) (stdVecPP9_mem K 4),
      A.commutator_of_mem (stdVecPP9_mem K 0) (stdVecPP9_mem K 1) (stdVecPP9_mem K 2)] at h8
    simp only [A, D, LinearMap.id_apply, hid_symm, BiHomDendriformColorAlg.toBiHomAssoc_mul,
      BiHomDendriformColorAlg.totalMul_apply, LinearMap.zero_apply, add_zero, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, ε,
      CommutationFactor.skewExpIntProd_apply, cexPrePoissonDeg9, litPPPrec9_apply,
      litPPBrace9_apply, vec38, vec5678, Fin.reduceEq, ↓reduceIte, cexPPDet012,
      litPPBrace9Coord8, stdVecPP9_apply] at h8
    norm_num [u] at h8

end Counterexample

end Papers.arxiv_2411_01413
