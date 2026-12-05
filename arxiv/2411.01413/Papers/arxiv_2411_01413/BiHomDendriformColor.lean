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
public import Papers.arxiv_2411_01413.BiHomAssocOperators

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# BiHom-Dendriform Color Algebras, Kupershmidt Operators, and Rota–Baxter Operators

Formalization of BiHom-dendriform color algebras, specialization predicates (`IsDendriformColor`,
`IsHomDendriformColor`), untwisted dendriform color algebras and Yau twisting
(`ofDendriformTwist`), the total BiHom-associative color algebra (`toBiHomAssoc`), the
Kupershmidt-induced BiHom-dendriform color algebra (`ofKupershmidt`), the repaired
Rota–Baxter-induced BiHom-dendriform color algebra (`ofRotaBaxter` with `x ≺_R y = μ(x, R y)` and
`x ≻_R y = μ(R x, y)`), and an explicit counterexample showing that the literal swapped formulas
`x ≺_R y = μ(R x, y)` and `x ≻_R y = μ(x, R y)` in Corollary `\label{ind-RB-BiH-dend-color}`
(`main.tex` line 1113) fail the dendriform axioms even for untwisted associative algebras from
Section 4 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.BiHomDendriformColorAlg` (`ext`, `totalMul`, `totalMul_apply`,
  `IsDendriformColor`, `IsHomDendriformColor`, `toBiHomAssoc`, `toBiHomAssoc_isMultiplicative`).
- `Papers.arxiv_2411_01413.DendriformColorAlg`,
  `Papers.arxiv_2411_01413.BiHomDendriformColorAlg.ofDendriformTwist`.
- `Papers.arxiv_2411_01413.kupershmidtPrec`,
  `Papers.arxiv_2411_01413.kupershmidtSucc`,
  `Papers.arxiv_2411_01413.BiHomDendriformColorAlg.ofKupershmidt`,
  `Papers.arxiv_2411_01413.BiHomDendriformColorAlg.ofKupershmidt_hom`.
- `Papers.arxiv_2411_01413.rbPrec`, `Papers.arxiv_2411_01413.rbSucc`,
  `Papers.arxiv_2411_01413.BiHomDendriformColorAlg.ofRotaBaxter`,
  `Papers.arxiv_2411_01413.BiHomDendriformColorAlg.ofRotaBaxter_eq_ofKupershmidt_regular`,
  `Papers.arxiv_2411_01413.counterexample_literal_rb_dendriform_swapped`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 1027–1114):
  - `\label{Def-BiHom-color-dend}`,
    `\label{cond-BiHom-color-dend1}`–`\label{cond-BiHom-color-dend3}`, Remark (lines 1047–1053):
    `BiHomDendriformColorAlg`.
  - `\label{twist-BiH-dend-pro}`, `\label{twist-struc-BiH-dend}`:
    `BiHomDendriformColorAlg.ofDendriformTwist`.
  - `\label{BiH-ass-from-BiH-den}`: `BiHomDendriformColorAlg.toBiHomAssoc`.
  - `\label{BiH-dedr-color-ind-Kup}`: `BiHomDendriformColorAlg.ofKupershmidt`.
  - `\label{ind-RB-BiH-dend-color}`: `BiHomDendriformColorAlg.ofRotaBaxter` and
    `counterexample_literal_rb_dendriform_swapped`.

## Formalization notes

- **Statement discrepancy in Corollary `\label{ind-RB-BiH-dend-color}` (`main.tex` line 1113)**:
  Specializing Theorem `\label{BiH-dedr-color-ind-Kup}` (`u ≺_V v = ε(u, v) r(T v) u`,
  `u ≻_V v = l(T u) v`) to the regular bimodule (`l(x) y = μ(x, y)`, `r(x) y = ε(x, y) μ(y, x)`)
  yields `x ≺_R y = μ(x, R y)` and `x ≻_R y = μ(R x, y)`, whereas line 1113 writes them swapped as
  `x ≺_R y = μ(R x, y)` and `x ≻_R y = μ(x, R y)`. The literal swapped formulas fail
  `\eqref{cond-BiHom-color-dend1}`–`\eqref{cond-BiHom-color-dend3}` already for `2 × 2` upper
  triangular matrices with `α = β = id` (`counterexample_literal_rb_dendriform_swapped`). Also,
  the proof of Proposition `\label{twist-BiH-dend-pro}` writes `α(x) ≻_{α,β} (α(y) ≺_{α,β} β(z))`
  on line 1074 instead of `α(x) ≻_{α,β} (y ≺_{α,β} z)`, and the proof of Lemma
  `\label{BiH-ass-from-BiH-den}` writes `(x ≻ z) ≺ β(z)` on line 1087 instead of `(x ≻ y) ≺ β(z)`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. BiHom-dendriform color algebras, Yau twisting, and total BiHom-associative algebras -/

section Definitions

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup g] [Module R g]

/-- A (multiplicative) BiHom-dendriform color algebra `(g, ≺, ≻, ε, α, β)` (`main.tex`
Definition `\label{Def-BiHom-color-dend}`, lines 1028–1046). -/
structure BiHomDendriformColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- Left dendriform operation `≺`. -/
  prec : g →ₗ[R] g →ₗ[R] g
  /-- Right dendriform operation `≻`. -/
  succ : g →ₗ[R] g →ₗ[R] g
  /-- First even twisting endomorphism `α`. -/
  alpha : g →ₗ[R] g
  /-- Second even twisting endomorphism `β`. -/
  beta : g →ₗ[R] g
  /-- Degree-zero homogeneity of `prec`. -/
  prec_even : IsEvenBilinear 𝒢 𝒢 𝒢 prec
  /-- Degree-zero homogeneity of `succ`. -/
  succ_even : IsEvenBilinear 𝒢 𝒢 𝒢 succ
  /-- Degree-zero homogeneity of `alpha`. -/
  alpha_even : IsEvenLinear 𝒢 𝒢 alpha
  /-- Degree-zero homogeneity of `beta`. -/
  beta_even : IsEvenLinear 𝒢 𝒢 beta
  /-- Commutativity of `alpha` and `beta`. -/
  alpha_beta_comm : ∀ x : g, alpha (beta x) = beta (alpha x)
  /-- Multiplicativity of `alpha` with respect to `prec`. -/
  alpha_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → alpha (prec x y) = prec (alpha x) (alpha y)
  /-- Multiplicativity of `beta` with respect to `prec`. -/
  beta_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → beta (prec x y) = prec (beta x) (beta y)
  /-- Multiplicativity of `alpha` with respect to `succ`. -/
  alpha_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → alpha (succ x y) = succ (alpha x) (alpha y)
  /-- Multiplicativity of `beta` with respect to `succ`. -/
  beta_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → beta (succ x y) = succ (beta x) (beta y)
  /-- First BiHom-dendriform identity `\eqref{cond-BiHom-color-dend1}`:
  `(x ≺ y) ≺ β(z) = α(x) ≺ (y ≺ z + y ≻ z)`. -/
  dend_prec_prec : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    prec (prec x y) (beta z) = prec (alpha x) (prec y z + succ y z)
  /-- Second BiHom-dendriform identity `\eqref{cond-BiHom-color-dend2}`:
  `(x ≻ y) ≺ β(z) = α(x) ≻ (y ≺ z)`. -/
  dend_succ_prec : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    prec (succ x y) (beta z) = succ (alpha x) (prec y z)
  /-- Third BiHom-dendriform identity `\eqref{cond-BiHom-color-dend3}`:
  `α(x) ≻ (y ≻ z) = (x ≺ y + x ≻ y) ≻ β(z)`. -/
  dend_succ_succ : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    succ (alpha x) (succ y z) = succ (prec x y + succ x y) (beta z)

namespace BiHomDendriformColorAlg

variable {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}

/-- Extensionality for `BiHomDendriformColorAlg`. -/
@[ext]
theorem ext {D₁ D₂ : BiHomDendriformColorAlg 𝒢 ε}
    (hprec : D₁.prec = D₂.prec) (hsucc : D₁.succ = D₂.succ)
    (hα : D₁.alpha = D₂.alpha) (hβ : D₁.beta = D₂.beta) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hprec; cases hsucc; cases hα; cases hβ; rfl

/-- Total binary operation `x · y = x ≺ y + x ≻ y` (`\eqref{associative-dendriform}`). -/
def totalMul (D : BiHomDendriformColorAlg 𝒢 ε) : g →ₗ[R] g →ₗ[R] g :=
  D.prec + D.succ

/-- Evaluation of `totalMul`. -/
@[simp, grind =]
theorem totalMul_apply (D : BiHomDendriformColorAlg 𝒢 ε) (x y : g) :
    D.totalMul x y = D.prec x y + D.succ x y := rfl

/-- `D` recovers a dendriform color algebra when `α = β = id` (`main.tex` line 1050). -/
def IsDendriformColor (D : BiHomDendriformColorAlg 𝒢 ε) : Prop :=
  D.alpha = LinearMap.id ∧ D.beta = LinearMap.id

@[simp, grind =]
theorem isDendriformColor_iff (D : BiHomDendriformColorAlg 𝒢 ε) :
    D.IsDendriformColor ↔ D.alpha = LinearMap.id ∧ D.beta = LinearMap.id := Iff.rfl

/-- `D` recovers a Hom-dendriform color algebra when `α = β` (`main.tex` line 1051). -/
def IsHomDendriformColor (D : BiHomDendriformColorAlg 𝒢 ε) : Prop :=
  D.alpha = D.beta

@[simp, grind =]
theorem isHomDendriformColor_iff (D : BiHomDendriformColorAlg 𝒢 ε) :
    D.IsHomDendriformColor ↔ D.alpha = D.beta := Iff.rfl

/-- Every BiHom-dendriform color algebra `(g, ≺, ≻, ε, α, β)` induces a BiHom-associative color
algebra `(g, ≺ + ≻, ε, α, β)` (Lemma `\label{BiH-ass-from-BiH-den}`, lines 1080–1090). -/
def toBiHomAssoc (D : BiHomDendriformColorAlg 𝒢 ε) : BiHomAssocColorAlg R Γ g 𝒢 ε where
  mul := D.totalMul
  alpha := D.alpha
  beta := D.beta
  mul_even := D.prec_even.add D.succ_even
  alpha_even := D.alpha_even
  beta_even := D.beta_even
  alpha_beta_comm := D.alpha_beta_comm
  bihom_assoc _ _ _ x y z hx hy hz := by
    simp only [totalMul_apply, map_add, LinearMap.add_apply]
    have h1 := D.dend_prec_prec hx hy hz
    have h2 := D.dend_succ_prec hx hy hz
    have h3 := D.dend_succ_succ hx hy hz
    simp only [map_add, LinearMap.add_apply] at h1 h3
    calc D.prec (D.alpha x) (D.prec y z) + D.succ (D.alpha x) (D.prec y z) +
          (D.prec (D.alpha x) (D.succ y z) + D.succ (D.alpha x) (D.succ y z))
        = (D.prec (D.alpha x) (D.prec y z) + D.prec (D.alpha x) (D.succ y z)) +
            D.succ (D.alpha x) (D.prec y z) + D.succ (D.alpha x) (D.succ y z) := by abel
      _ = D.prec (D.prec x y) (D.beta z) + D.prec (D.succ x y) (D.beta z) +
            (D.succ (D.prec x y) (D.beta z) + D.succ (D.succ x y) (D.beta z)) := by
          rw [← h1, ← h2, h3]
      _ = D.prec (D.prec x y) (D.beta z) + D.succ (D.prec x y) (D.beta z) +
            (D.prec (D.succ x y) (D.beta z) + D.succ (D.succ x y) (D.beta z)) := by abel

@[simp]
theorem toBiHomAssoc_mul (D : BiHomDendriformColorAlg 𝒢 ε) : D.toBiHomAssoc.mul = D.totalMul := rfl

@[simp]
theorem toBiHomAssoc_alpha (D : BiHomDendriformColorAlg 𝒢 ε) : D.toBiHomAssoc.alpha = D.alpha := rfl

@[simp]
theorem toBiHomAssoc_beta (D : BiHomDendriformColorAlg 𝒢 ε) : D.toBiHomAssoc.beta = D.beta := rfl

/-- `D.toBiHomAssoc` is multiplicative. -/
theorem toBiHomAssoc_isMultiplicative (D : BiHomDendriformColorAlg 𝒢 ε) :
    D.toBiHomAssoc.IsMultiplicative := by
  refine ⟨fun _ _ x y hx hy ↦ ?_, fun _ _ x y hx hy ↦ ?_⟩
  · simp [totalMul_apply, map_add, D.alpha_prec hx hy, D.alpha_succ hx hy]
  · simp [totalMul_apply, map_add, D.beta_prec hx hy, D.beta_succ hx hy]

end BiHomDendriformColorAlg

/-- An untwisted dendriform color algebra `(g, ≺, ≻, ε)`. -/
structure DendriformColorAlg (𝒢 : Γ → Submodule R g) (ε : CommutationFactor Γ R) where
  /-- Left dendriform operation `≺`. -/
  prec : g →ₗ[R] g →ₗ[R] g
  /-- Right dendriform operation `≻`. -/
  succ : g →ₗ[R] g →ₗ[R] g
  /-- Degree-zero homogeneity of `prec`. -/
  prec_even : IsEvenBilinear 𝒢 𝒢 𝒢 prec
  /-- Degree-zero homogeneity of `succ`. -/
  succ_even : IsEvenBilinear 𝒢 𝒢 𝒢 succ
  /-- `(x ≺ y) ≺ z = x ≺ (y ≺ z + y ≻ z)`. -/
  dend_prec_prec : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → prec (prec x y) z = prec x (prec y z + succ y z)
  /-- `(x ≻ y) ≺ z = x ≻ (y ≺ z)`. -/
  dend_succ_prec : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → prec (succ x y) z = succ x (prec y z)
  /-- `x ≻ (y ≻ z) = (x ≺ y + x ≻ y) ≻ z`. -/
  dend_succ_succ : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → succ x (succ y z) = succ (prec x y + succ x y) z

/-- Twisting a dendriform color algebra `D` by two commuting even morphisms `(α, β)` produces a
BiHom-dendriform color algebra with `x ≺_{α,β} y = α(x) ≺ β(y)` and `x ≻_{α,β} y = α(x) ≻ β(y)`
(Proposition `\label{twist-BiH-dend-pro}`, lines 1054–1079). -/
def BiHomDendriformColorAlg.ofDendriformTwist {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (D : DendriformColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.prec x y) = D.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.prec x y) = D.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.succ x y) = D.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.succ x y) = D.succ (β x) (β y)) :
    BiHomDendriformColorAlg 𝒢 ε where
  prec := twistMul D.prec α β
  succ := twistMul D.succ α β
  alpha := α
  beta := β
  prec_even := twistMul_isEvenBilinear D.prec_even hα hβ
  succ_even := twistMul_isEvenBilinear D.succ_even hα hβ
  alpha_even := hα
  beta_even := hβ
  alpha_beta_comm := hcomm
  alpha_prec _ _ x y hx hy := by
    simp only [twistMul_apply]; rw [hα_prec (hα hx) (hβ hy), hcomm y]
  beta_prec _ _ x y hx hy := by
    simp only [twistMul_apply]; rw [hβ_prec (hα hx) (hβ hy), ← hcomm x]
  alpha_succ _ _ x y hx hy := by
    simp only [twistMul_apply]; rw [hα_succ (hα hx) (hβ hy), hcomm y]
  beta_succ _ _ x y hx hy := by
    simp only [twistMul_apply]; rw [hβ_succ (hα hx) (hβ hy), ← hcomm x]
  dend_prec_prec _ _ _ x y z hx hy hz := by
    simp only [twistMul_apply, map_add]
    rw [hα_prec (hα hx) (hβ hy), hβ_prec (hα hy) (hβ hz), hβ_succ (hα hy) (hβ hz), ← hcomm y,
      D.dend_prec_prec (hα (hα hx)) (hα (hβ hy)) (hβ (hβ hz)), map_add]
  dend_succ_prec _ _ _ x y z hx hy hz := by
    simp only [twistMul_apply]
    rw [hα_succ (hα hx) (hβ hy), hβ_prec (hα hy) (hβ hz), ← hcomm y,
      D.dend_succ_prec (hα (hα hx)) (hα (hβ hy)) (hβ (hβ hz))]
  dend_succ_succ _ _ _ x y z hx hy hz := by
    simp only [twistMul_apply, map_add, LinearMap.add_apply]
    rw [hβ_succ (hα hy) (hβ hz), hα_prec (hα hx) (hβ hy), hα_succ (hα hx) (hβ hy), ← hcomm y,
      D.dend_succ_succ (hα (hα hx)) (hα (hβ hy)) (hβ (hβ hz)), map_add, LinearMap.add_apply]

@[simp]
theorem BiHomDendriformColorAlg.ofDendriformTwist_prec {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (D : DendriformColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.prec x y) = D.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.prec x y) = D.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.succ x y) = D.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.succ x y) = D.succ (β x) (β y)) :
    (BiHomDendriformColorAlg.ofDendriformTwist D α β hα hβ hcomm hα_prec hβ_prec
      hα_succ hβ_succ).prec = twistMul D.prec α β := rfl

@[simp]
theorem BiHomDendriformColorAlg.ofDendriformTwist_succ {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (D : DendriformColorAlg 𝒢 ε) (α β : g →ₗ[R] g)
    (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β) (hcomm : ∀ x, α (β x) = β (α x))
    (hα_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.prec x y) = D.prec (α x) (α y))
    (hβ_prec : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.prec x y) = D.prec (β x) (β y))
    (hα_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → α (D.succ x y) = D.succ (α x) (α y))
    (hβ_succ : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → β (D.succ x y) = D.succ (β x) (β y)) :
    (BiHomDendriformColorAlg.ofDendriformTwist D α β hα hβ hcomm hα_prec hβ_prec
      hα_succ hβ_succ).succ = twistMul D.succ α β := rfl

end Definitions

/-! ### 2. Kupershmidt and Rota–Baxter induced BiHom-dendriform color algebras -/

section KupershmidtAndRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R}

/-- Right dendriform operation `u ≻_V v = l(T u) v` induced by `T : V →ₗ[R] g`. -/
def kupershmidtSucc {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) : V →ₗ[R] V →ₗ[R] V :=
  B.l.comp T

/-- Evaluation of `kupershmidtSucc` at `(u, v)`. -/
@[simp, grind =]
theorem kupershmidtSucc_apply {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) (u v : V) :
    kupershmidtSucc B T u v = B.l (T u) v := rfl

section Kupershmidt

variable [DecidableEq Γ] [DirectSum.Decomposition 𝒱]

/-- Left dendriform operation `u ≺_V v = ε(a, b) • r(T v) u` induced by `T : V →ₗ[R] g`. -/
noncomputable def kupershmidtPrec {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) : V →ₗ[R] V →ₗ[R] V :=
  gradedTwist₂ 𝒱 𝒱 (fun a b ↦ (ε a b : R)) (B.r.comp T).flip

/-- Evaluation of `kupershmidtPrec` on homogeneous elements `u ∈ 𝒱 a`, `v ∈ 𝒱 b`. -/
theorem kupershmidtPrec_of_mem {A : BiHomAssocColorAlg R Γ g 𝒢 ε}
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) {a b : Γ} {u v : V}
    (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) :
    kupershmidtPrec B T u v = ε a b • B.r (T v) u := by
  simp only [kupershmidtPrec, gradedTwist₂_of_mem 𝒱 𝒱 _ _ hu hv, LinearMap.flip_apply,
    LinearMap.comp_apply, Units.smul_def]

/-- A Kupershmidt operator `T : V →ₗ[R] g` on a BiHom-associative color algebra `A` with respect to
a bimodule `B` induces a BiHom-dendriform color algebra structure on `V` via
`u ≺_V v = ε(a, b) • r(T v) u` and `u ≻_V v = l(T u) v`
(Theorem `\label{BiH-dedr-color-ind-Kup}`, lines 1091–1110). -/
noncomputable def BiHomDendriformColorAlg.ofKupershmidt (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) (hT : IsBiHomAssocKupershmidt A B T) :
    BiHomDendriformColorAlg 𝒱 ε where
  prec := kupershmidtPrec B T
  succ := kupershmidtSucc B T
  alpha := B.alphaV
  beta := B.betaV
  prec_even := by
    have hflip : IsEvenBilinear 𝒱 𝒱 𝒱 (B.r.comp T).flip := fun a b u v hu hv ↦ by
      simpa only [LinearMap.flip_apply, LinearMap.comp_apply, add_comm b a] using
        B.r_even (hT.even hv) hu
    exact hflip.gradedTwist₂ _
  succ_even := fun _ _ _ _ hu hv ↦ B.l_even (hT.even hu) hv
  alpha_even := B.alphaV_even
  beta_even := B.betaV_even
  alpha_beta_comm := B.alphaV_betaV_comm
  alpha_prec _ _ u v hu hv := by
    rw [kupershmidtPrec_of_mem B T hu hv,
      kupershmidtPrec_of_mem B T (B.alphaV_even hu) (B.alphaV_even hv),
      LinearMap.map_smul_of_tower, B.alphaV_r (hT.even hv) hu, hT.map_alphaV v]
  beta_prec _ _ u v hu hv := by
    rw [kupershmidtPrec_of_mem B T hu hv,
      kupershmidtPrec_of_mem B T (B.betaV_even hu) (B.betaV_even hv),
      LinearMap.map_smul_of_tower, B.betaV_r (hT.even hv) hu, hT.map_betaV v]
  alpha_succ _ _ u v hu hv := by
    simp only [kupershmidtSucc_apply]; rw [B.alphaV_l (hT.even hu) hv, hT.map_alphaV u]
  beta_succ _ _ u v hu hv := by
    simp only [kupershmidtSucc_apply]; rw [B.betaV_l (hT.even hu) hv, hT.map_betaV u]
  dend_prec_prec a b c u v w hu hv hw := by
    have hprec_uv : kupershmidtPrec B T u v ∈ 𝒱 (a + b) := by
      rw [kupershmidtPrec_of_mem B T hu hv, Units.smul_def]
      exact Submodule.smul_mem _ _ (by rw [add_comm a b]; exact B.r_even (hT.even hv) hu)
    have hsum_vw : kupershmidtPrec B T v w + kupershmidtSucc B T v w ∈ 𝒱 (b + c) := by
      refine Submodule.add_mem _ ?_ (B.l_even (hT.even hv) hw)
      rw [kupershmidtPrec_of_mem B T hv hw, Units.smul_def]
      exact Submodule.smul_mem _ _ (by rw [add_comm b c]; exact B.r_even (hT.even hw) hv)
    rw [kupershmidtPrec_of_mem B T hprec_uv (B.betaV_even hw),
      kupershmidtPrec_of_mem B T hu hv, kupershmidtPrec_of_mem B T (B.alphaV_even hu) hsum_vw,
      kupershmidtPrec_of_mem B T hv hw, kupershmidtSucc_apply]
    rw [LinearMap.map_smul_of_tower, hT.map_betaV w, add_comm (ε b c • B.r (T w) v) (B.l (T v) w),
      ← hT.mul_map hv hw, B.r_mul (hT.even hv) (hT.even hw) hu, smul_smul, smul_smul,
      ε.map_add_left, ε.map_add_right]
    congr 1; simp only [mul_assoc, mul_comm]
  dend_succ_prec a b c u v w hu hv hw := by
    have hsucc_uv : kupershmidtSucc B T u v ∈ 𝒱 (a + b) := B.l_even (hT.even hu) hv
    have hprec_vw : kupershmidtPrec B T v w ∈ 𝒱 (b + c) := by
      rw [kupershmidtPrec_of_mem B T hv hw, Units.smul_def]
      exact Submodule.smul_mem _ _ (by rw [add_comm b c]; exact B.r_even (hT.even hw) hv)
    rw [kupershmidtPrec_of_mem B T hsucc_uv (B.betaV_even hw), kupershmidtSucc_apply,
      kupershmidtSucc_apply, kupershmidtPrec_of_mem B T hv hw, hT.map_betaV w, hT.map_alphaV u,
      LinearMap.map_smul_of_tower, B.l_r_comm (hT.even hu) (hT.even hw) hv, smul_smul,
      ε.map_add_left, mul_comm (ε a c) (ε b c)]
  dend_succ_succ a b c u v w hu hv hw := by
    rw [kupershmidtSucc_apply, kupershmidtSucc_apply, kupershmidtSucc_apply,
      kupershmidtPrec_of_mem B T hu hv, hT.map_alphaV u, B.l_mul (hT.even hu) (hT.even hv) hw,
      hT.mul_map hu hv, kupershmidtSucc_apply, add_comm (B.l (T u) v)]

/-- `T` is a morphism of BiHom-associative color algebras from
`(ofKupershmidt A B T hT).toBiHomAssoc` to `A`. -/
theorem BiHomDendriformColorAlg.ofKupershmidt_hom (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (B : BiHomAssocBimodule A V 𝒱) (T : V →ₗ[R] g) (hT : IsBiHomAssocKupershmidt A B T) :
    IsBiHomAssocColorHom (BiHomDendriformColorAlg.ofKupershmidt A B T hT).toBiHomAssoc A T :=
  ⟨hT.even, hT.2.1.symm, hT.2.2.1.symm, fun _ _ u v hu hv ↦ by
    change T (kupershmidtPrec B T u v + kupershmidtSucc B T u v) = A.mul (T u) (T v)
    rw [kupershmidtPrec_of_mem B T hu hv, kupershmidtSucc_apply, add_comm, ← hT.mul_map hu hv]⟩

end Kupershmidt

/-! ### 3. Repaired Rota–Baxter corollary and counterexample to the literal swapped formula -/

section RotaBaxter

/-- Repaired left dendriform operation `x ≺_R y = μ(x, R y)` induced by a weight-zero Rota–Baxter
operator `Rop`. -/
def rbPrec (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (Rop : g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g :=
  A.mul.compl₂ Rop

/-- Repaired right dendriform operation `x ≻_R y = μ(R x, y)` induced by a weight-zero Rota–Baxter
operator `Rop`. -/
def rbSucc (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (Rop : g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g :=
  A.mul.comp Rop

@[simp, grind =]
theorem rbPrec_apply (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (Rop : g →ₗ[R] g) (x y : g) :
    rbPrec A Rop x y = A.mul x (Rop y) := rfl

@[simp, grind =]
theorem rbSucc_apply (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (Rop : g →ₗ[R] g) (x y : g) :
    rbSucc A Rop x y = A.mul (Rop x) y := rfl

/-- Repaired Corollary `\label{ind-RB-BiH-dend-color}` (`main.tex` lines 1111–1114): a weight-zero
Rota–Baxter operator `Rop` on a multiplicative BiHom-associative color algebra `A` induces a
BiHom-dendriform color algebra with `x ≺_R y = μ(x, R y)` and `x ≻_R y = μ(R x, y)`. -/
def BiHomDendriformColorAlg.ofRotaBaxter (A : BiHomAssocColorAlg R Γ g 𝒢 ε)
    (hmult : A.IsMultiplicative) (Rop : g →ₗ[R] g) (hR : IsBiHomAssocRotaBaxter A Rop) :
    BiHomDendriformColorAlg 𝒢 ε where
  prec := rbPrec A Rop
  succ := rbSucc A Rop
  alpha := A.alpha
  beta := A.beta
  prec_even := fun _ _ _ _ hx hy ↦ A.mul_even hx (hR.even hy)
  succ_even := fun _ _ _ _ hx hy ↦ A.mul_even (hR.even hx) hy
  alpha_even := A.alpha_even
  beta_even := A.beta_even
  alpha_beta_comm := A.alpha_beta_comm
  alpha_prec _ _ x y hx hy := by
    simp only [rbPrec_apply]; rw [← hmult.mul_alpha hx (hR.even hy), hR.map_alpha y]
  beta_prec _ _ x y hx hy := by
    simp only [rbPrec_apply]; rw [← hmult.mul_beta hx (hR.even hy), hR.map_beta y]
  alpha_succ _ _ x y hx hy := by
    simp only [rbSucc_apply]; rw [← hmult.mul_alpha (hR.even hx) hy, hR.map_alpha x]
  beta_succ _ _ x y hx hy := by
    simp only [rbSucc_apply]; rw [← hmult.mul_beta (hR.even hx) hy, hR.map_beta x]
  dend_prec_prec _ _ _ x y z hx hy hz := by
    simp only [rbPrec_apply, rbSucc_apply]
    rw [hR.map_beta z, ← A.bihom_assoc hx (hR.even hy) (hR.even hz), hR.mul_map hy hz, add_comm]
  dend_succ_prec _ _ _ x y z hx hy hz := by
    simp only [rbPrec_apply, rbSucc_apply]
    rw [hR.map_beta z, ← A.bihom_assoc (hR.even hx) hy (hR.even hz), ← hR.map_alpha x]
  dend_succ_succ _ _ _ x y z hx hy hz := by
    simp only [rbPrec_apply, rbSucc_apply]
    rw [hR.map_alpha x, A.bihom_assoc (hR.even hx) (hR.even hy) hz, hR.mul_map hx hy,
      add_comm (A.mul x (Rop y))]

/-- `ofRotaBaxter` agrees with `ofKupershmidt` specialized to `BiHomAssocBimodule.regular`. -/
theorem BiHomDendriformColorAlg.ofRotaBaxter_eq_ofKupershmidt_regular [DecidableEq Γ]
    [DirectSum.Decomposition 𝒢] (A : BiHomAssocColorAlg R Γ g 𝒢 ε) (hmult : A.IsMultiplicative)
    (Rop : g →ₗ[R] g) (hR : IsBiHomAssocRotaBaxter A Rop) :
    BiHomDendriformColorAlg.ofRotaBaxter A hmult Rop hR =
      BiHomDendriformColorAlg.ofKupershmidt A (BiHomAssocBimodule.regular A hmult) Rop
        ((isBiHomAssocRotaBaxter_iff_kupershmidt_regular A Rop hmult).mp hR) := by
  apply BiHomDendriformColorAlg.ext
  · rw [homogeneous_bilinearMap_ext 𝒢 𝒢]; intro a b x y hx hy
    change rbPrec A Rop x y = kupershmidtPrec (BiHomAssocBimodule.regular A hmult) Rop x y
    rw [rbPrec_apply, kupershmidtPrec_of_mem _ _ hx hy, BiHomAssocBimodule.regular_r,
      A.rightMulAction_of_mem (hR.even hy) hx, ε.smul_swap_smul]
  · rfl
  · rfl
  · rfl

end RotaBaxter

end KupershmidtAndRotaBaxter

/-! ### 4. Counterexample to the literal swapped Rota–Baxter dendriform formula (line 1113) -/

section Counterexample

private def mat2Mul {K : Type*} [CommRing K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y k ↦ match k with
      | 0 => x 0 * y 0 + x 1 * y 2
      | 1 => x 0 * y 1 + x 1 * y 3
      | 2 => x 2 * y 0 + x 3 * y 2
      | 3 => x 2 * y 1 + x 3 * y 3)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by funext k; fin_cases k <;> simp <;> ring)

private def mat2RB {K : Type*} [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x k := match k with | 0 => 0 | 1 => x 2 | 2 => 0 | 3 => 0
  map_add' _ _ := by funext k; fin_cases k <;> simp
  map_smul' _ _ := by funext k; fin_cases k <;> simp

/-- Trivial `Unit`-grading on `M₂(K) ≃ (Fin 4 → K)` used for the Rota–Baxter counterexample. -/
def mat2Grading (K : Type*) [CommRing K] : Unit → Submodule K (Fin 4 → K) := fun _ ↦ ⊤

/-- Counterexample to the literal swapped Rota–Baxter dendriform formula in Corollary
`\label{ind-RB-BiH-dend-color}` (`main.tex` line 1113): on `M₂(K)` (with trivial `Unit`-grading,
trivial commutation factor, and `α = β = id`), `R(E₂₁) = E₁₂` is a weight-zero Rota–Baxter operator,
yet the literal operations `x ≺_lit y = μ(R x, y)` and `x ≻_lit y = μ(x, R y)` violate the first
dendriform identity `\eqref{cond-BiHom-color-dend1}` at `x = y = z = E₂₁`. -/
theorem counterexample_literal_rb_dendriform_swapped {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : Unit → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (A : BiHomAssocColorAlg K Unit (Fin 4 → K) 𝒢 (CommutationFactor.trivial Unit K))
      (Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K)),
      let _ := h𝒢
      DirectSum.IsInternal 𝒢 ∧ A.IsAssocColor ∧ A.IsMultiplicative ∧
      IsBiHomAssocRotaBaxter A Rop ∧
      let precLit : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := A.mul.comp Rop
      let succLit : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := A.mul.compl₂ Rop
      ∃ x y z : Fin 4 → K, x ∈ 𝒢 () ∧ y ∈ 𝒢 () ∧ z ∈ 𝒢 () ∧
        precLit (precLit x y) (A.beta z) ≠
          precLit (A.alpha x) (precLit y z + succLit y z) := by
  let h𝒢 : DirectSum.Decomposition (mat2Grading K) :=
    DirectSum.Decomposition.ofLinearMap (mat2Grading K)
      ((DirectSum.lof K Unit (fun i ↦ ↥(mat2Grading K i)) ()).comp
        (LinearMap.id.codRestrict (mat2Grading K ()) fun _ ↦ trivial))
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
        rfl)
      (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun x ↦ by
        cases i
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rfl)
  have hInt : DirectSum.IsInternal (mat2Grading K) := by
    let _ := h𝒢
    exact DirectSum.Decomposition.isInternal (mat2Grading K)
  let A : BiHomAssocColorAlg K Unit (Fin 4 → K) (mat2Grading K)
      (CommutationFactor.trivial Unit K) :=
    { mul := mat2Mul
      alpha := LinearMap.id
      beta := LinearMap.id
      mul_even := fun _ _ _ _ _ _ ↦ trivial
      alpha_even := fun _ _ _ ↦ trivial
      beta_even := fun _ _ _ ↦ trivial
      alpha_beta_comm := fun _ ↦ rfl
      bihom_assoc := fun _ _ _ _ _ _ _ _ _ ↦ by funext k; fin_cases k <;> simp [mat2Mul] <;> ring }
  have hRB : IsBiHomAssocRotaBaxter A mat2RB :=
    ⟨fun _ _ _ ↦ trivial, rfl, rfl, fun _ _ _ _ _ _ ↦ by
      funext k; fin_cases k <;> simp [A, mat2Mul, mat2RB]⟩
  let e₂₁ : Fin 4 → K := ![0, 0, 1, 0]
  have he0 : e₂₁ 0 = 0 := rfl
  have he1 : e₂₁ 1 = 0 := rfl
  have he2 : e₂₁ 2 = 1 := rfl
  have he3 : e₂₁ 3 = 0 := rfl
  refine ⟨mat2Grading K, h𝒢, A, mat2RB, hInt, ⟨rfl, rfl⟩,
    ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩, hRB,
    e₂₁, e₂₁, e₂₁, trivial, trivial, trivial, fun h ↦ ?_⟩
  have h1 := congrArg (· 1) h
  simp only [A, mat2Mul, mat2RB, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearMap.id_apply, Pi.add_apply, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    he0, he1, he2, he3, mul_zero, add_zero, zero_add, mul_one] at h1
  exact one_ne_zero h1.symm

end Counterexample

end Papers.arxiv_2411_01413
