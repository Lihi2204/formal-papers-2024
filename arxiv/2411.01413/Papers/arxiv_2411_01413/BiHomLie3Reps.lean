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

/-!
# Representations, Semidirect Products, and Adjoint Representations of 3-BiHom-Lie Color Algebras

Formalization of representations `(V, ρ, α_V, β_V)` of `3`-BiHom-Lie color algebras, morphism
pullbacks, semidirect products `g ⋉_ρ V`, and `α^r β^s`-adjoint representations `ad_{r, s}` from
Section 2 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.BiHomLie3Rep`,
  `Papers.arxiv_2411_01413.BiHomLie3Rep.rho_comp_of_isSymmetric`,
  `Papers.arxiv_2411_01413.BiHomLie3Rep.rho_bracket_of_isSymmetric`,
  `Papers.arxiv_2411_01413.BiHomLie3Rep.comapHom`.
- `Papers.arxiv_2411_01413.semidirectBracketFun`,
  `Papers.arxiv_2411_01413.semidirectBracketFun_of_mem`,
  `Papers.arxiv_2411_01413.semidirectBracket`,
  `Papers.arxiv_2411_01413.semidirectBracket_of_mem`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.semidirect`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.semidirect_isMultiplicative`.
- `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.adRep`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.adTwist`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.adTwist_apply`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.adTwist_zero_zero`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 453–644):
  - `\label{cond-rep-3-BiHom-Lie1}`–`\label{cond-rep-3-BiHom-Lie4}`: `BiHomLie3Rep`,
    `rho_comp_of_isSymmetric`, `rho_bracket_of_isSymmetric`, `comapHom`.
  - `\label{struc-3-BiHom-semidirect}`, `\label{crochet-direct-sum}`: `semidirectBracket`,
    `semidirect`, `semidirect_isMultiplicative`.
  - Definition / Remark / Proposition at lines 597–644: `adRep`, `adTwist`, `adTwist_zero_zero`.

## Formalization notes

- `\eqref{cond-rep-3-BiHom-Lie3}` and `\eqref{cond-rep-3-BiHom-Lie4}` write `ε(x + y, u + v)` and
  `ε(x, u + v)` instead of `ε(u + v, x + y)` and `ε(u + v, x)`, and omit evenness of `α_V, β_V`
  (both literal sign axioms fail on `ad` for non-symmetric `ε`; see
  `BiHomLie3Counterexamples.lean`).
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

private lemma eps_swap_inv {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ε : CommutationFactor Γ R) (x y : Γ) : ε x y = (ε y x)⁻¹ :=
  (ε.inv_eq_swap y x).symm

private lemma units_inv_cancel_left {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * ((u⁻¹ : Rˣ) * x) = x := by
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-! ### 1. Representations and semidirect products -/

section Representations

variable {R Γ g g' V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup g'] [Module R g'] [AddCommGroup V] [Module R V]

/-- A representation `(V, ρ, α_V, β_V)` of a $3$-BiHom-Lie color algebra `A` on a `Γ`-graded
module `𝒱` (with `ε (a + b) (c + d)` and `ε (a + b) c` in `rho_comp` and `rho_bracket`). -/
structure BiHomLie3Rep {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (𝒱 : Γ → Submodule R V) where
  /-- The representation map `g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)`. -/
  rho : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)
  /-- The first even twisting endomorphism on `V`. -/
  alphaV : V →ₗ[R] V
  /-- The second even twisting endomorphism on `V`. -/
  betaV : V →ₗ[R] V
  /-- Commutation of `alphaV` and `betaV`. -/
  comm : alphaV.comp betaV = betaV.comp alphaV
  /-- Evenness of `alphaV`. -/
  alphaV_even : IsEvenLinear 𝒱 𝒱 alphaV
  /-- Evenness of `betaV`. -/
  betaV_even : IsEvenLinear 𝒱 𝒱 betaV
  /-- Evenness of `rho`. -/
  rho_even : IsEvenBilinearEnd 𝒢 𝒱 rho
  /-- `ε`-skew-symmetry of `rho` in its two algebra arguments. -/
  rho_skew : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → rho u v = -(ε a b • rho v u)
  /-- Multiplicativity of `rho` with respect to `alpha` and `alphaV`. -/
  rho_alpha : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b →
    (rho (A.alpha u) (A.alpha v)).comp alphaV = alphaV.comp (rho u v)
  /-- Multiplicativity of `rho` with respect to `beta` and `betaV`. -/
  rho_beta : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b →
    (rho (A.beta u) (A.beta v)).comp betaV = betaV.comp (rho u v)
  /-- The first representation composition identity (repaired for arbitrary `ε`). -/
  rho_comp : ∀ ⦃a b c d : Γ⦄ ⦃u v x y : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → x ∈ 𝒢 c → y ∈ 𝒢 d →
    (rho (A.alpha (A.beta u)) (A.alpha (A.beta v))).comp (rho x y) =
      ε (a + b) (c + d) • (rho (A.beta x) (A.beta y)).comp (rho (A.alpha u) (A.alpha v)) +
        (rho (A.bracket (A.beta u) (A.beta v) x) (A.beta y)).comp betaV +
        ε (a + b) c • (rho (A.beta x) (A.bracket (A.beta u) (A.beta v) y)).comp betaV
  /-- The second representation composition identity (repaired for arbitrary `ε`). -/
  rho_bracket : ∀ ⦃a b c d : Γ⦄ ⦃u v x y : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → x ∈ 𝒢 c → y ∈ 𝒢 d →
    (rho (A.bracket (A.beta u) (A.beta v) x) (A.beta y)).comp betaV =
      ε a (b + c) • (rho (A.alpha (A.beta v)) (A.beta x)).comp (rho (A.alpha u) y) +
        ε (a + b) c • (rho (A.beta x) (A.alpha (A.beta u))).comp (rho (A.alpha v) y) +
        (rho (A.alpha (A.beta u)) (A.alpha (A.beta v))).comp (rho x y)

/-- Extensionality for representations of $3$-BiHom-Lie color algebras. -/
@[ext]
theorem BiHomLie3Rep.ext {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε}
    {M₁ M₂ : BiHomLie3Rep A 𝒱}
    (hρ : M₁.rho = M₂.rho) (hα : M₁.alphaV = M₂.alphaV) (hβ : M₁.betaV = M₂.betaV) :
    M₁ = M₂ := by
  cases M₁; cases M₂; cases hρ; cases hα; cases hβ; rfl

/-- When `ε` is symmetric, `BiHomLie3Rep.rho_comp` agrees with the source paper's signs. -/
theorem BiHomLie3Rep.rho_comp_of_isSymmetric {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hsym : ε.IsSymmetric) {a b c d : Γ} {u v x y : g}
    (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (hx : x ∈ 𝒢 c) (hy : y ∈ 𝒢 d) :
    (M.rho (A.alpha (A.beta u)) (A.alpha (A.beta v))).comp (M.rho x y) =
      ε (c + d) (a + b) • (M.rho (A.beta x) (A.beta y)).comp (M.rho (A.alpha u) (A.alpha v)) +
        (M.rho (A.bracket (A.beta u) (A.beta v) x) (A.beta y)).comp M.betaV +
        ε c (a + b) • (M.rho (A.beta x) (A.bracket (A.beta u) (A.beta v) y)).comp M.betaV := by
  rw [hsym (c + d) (a + b), hsym c (a + b)]; exact M.rho_comp hu hv hx hy

/-- When `ε` is symmetric, `BiHomLie3Rep.rho_bracket` agrees with the source paper's signs. -/
theorem BiHomLie3Rep.rho_bracket_of_isSymmetric {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hsym : ε.IsSymmetric) {a b c d : Γ} {u v x y : g}
    (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (hx : x ∈ 𝒢 c) (hy : y ∈ 𝒢 d) :
    (M.rho (A.bracket (A.beta u) (A.beta v) x) (A.beta y)).comp M.betaV =
      ε a (b + c) • (M.rho (A.alpha (A.beta v)) (A.beta x)).comp (M.rho (A.alpha u) y) +
        ε c (a + b) • (M.rho (A.beta x) (A.alpha (A.beta u))).comp (M.rho (A.alpha v) y) +
        (M.rho (A.alpha (A.beta u)) (A.alpha (A.beta v))).comp (M.rho x y) := by
  rw [hsym c (a + b)]; exact M.rho_bracket hu hv hx hy

/-- Pulling back a representation `M` of `B` along a morphism `f : A → B`. -/
def BiHomLie3Rep.comapHom {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε}
    {B : BiHomLie3ColorAlg 𝒢' ε} (M : BiHomLie3Rep B 𝒱) (f : g →ₗ[R] g')
    (hf : IsBiHomLie3ColorHom A B f) : BiHomLie3Rep A 𝒱 where
  rho := (M.rho.comp f).compl₂ f; alphaV := M.alphaV; betaV := M.betaV; comm := M.comm
  alphaV_even := M.alphaV_even; betaV_even := M.betaV_even
  rho_even _ _ _ _ _ _ hx hy hv := M.rho_even (hf.even hx) (hf.even hy) hv
  rho_skew _ _ _ _ hu hv := M.rho_skew (hf.even hu) (hf.even hv)
  rho_alpha _ _ u v hu hv := by
    have hα : ∀ w, f (A.alpha w) = B.alpha (f w) := fun w ↦ LinearMap.congr_fun hf.map_alpha w
    change (M.rho (f (A.alpha u)) (f (A.alpha v))).comp M.alphaV = M.alphaV.comp (M.rho (f u) (f v))
    rw [hα u, hα v]; exact M.rho_alpha (hf.even hu) (hf.even hv)
  rho_beta _ _ u v hu hv := by
    have hβ : ∀ w, f (A.beta w) = B.beta (f w) := fun w ↦ LinearMap.congr_fun hf.map_beta w
    change (M.rho (f (A.beta u)) (f (A.beta v))).comp M.betaV = M.betaV.comp (M.rho (f u) (f v))
    rw [hβ u, hβ v]; exact M.rho_beta (hf.even hu) (hf.even hv)
  rho_comp _ _ _ _ u v x y hu hv hx hy := by
    have hα : ∀ w, f (A.alpha w) = B.alpha (f w) := fun w ↦ LinearMap.congr_fun hf.map_alpha w
    have hβ : ∀ w, f (A.beta w) = B.beta (f w) := fun w ↦ LinearMap.congr_fun hf.map_beta w
    change (M.rho (f (A.alpha (A.beta u))) (f (A.alpha (A.beta v)))).comp (M.rho (f x) (f y)) = _
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      hf.map_bracket (A.beta_even hu) (A.beta_even hv) hx,
      hf.map_bracket (A.beta_even hu) (A.beta_even hv) hy, hα, hβ]
    exact M.rho_comp (hf.even hu) (hf.even hv) (hf.even hx) (hf.even hy)
  rho_bracket _ _ _ _ u v x y hu hv hx hy := by
    have hα : ∀ w, f (A.alpha w) = B.alpha (f w) := fun w ↦ LinearMap.congr_fun hf.map_alpha w
    have hβ : ∀ w, f (A.beta w) = B.beta (f w) := fun w ↦ LinearMap.congr_fun hf.map_beta w
    change (M.rho (f (A.bracket (A.beta u) (A.beta v) x)) (f (A.beta y))).comp M.betaV = _
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      hf.map_bracket (A.beta_even hu) (A.beta_even hv) hx, hα, hβ]
    exact M.rho_bracket (hf.even hu) (hf.even hv) (hf.even hx) (hf.even hy)

/-- Representation map of `BiHomLie3Rep.comapHom`. -/
@[simp]
theorem BiHomLie3Rep.comapHom_rho {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε}
    {B : BiHomLie3ColorAlg 𝒢' ε} (M : BiHomLie3Rep B 𝒱) (f : g →ₗ[R] g')
    (hf : IsBiHomLie3ColorHom A B f) :
    (M.comapHom f hf).rho = (M.rho.comp f).compl₂ f := rfl

/-- First twisting map of `BiHomLie3Rep.comapHom`. -/
@[simp]
theorem BiHomLie3Rep.comapHom_alphaV {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε}
    {B : BiHomLie3ColorAlg 𝒢' ε} (M : BiHomLie3Rep B 𝒱) (f : g →ₗ[R] g')
    (hf : IsBiHomLie3ColorHom A B f) : (M.comapHom f hf).alphaV = M.alphaV := rfl

/-- Second twisting map of `BiHomLie3Rep.comapHom`. -/
@[simp]
theorem BiHomLie3Rep.comapHom_betaV {𝒢 : Γ → Submodule R g} {𝒢' : Γ → Submodule R g'}
    {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R} {A : BiHomLie3ColorAlg 𝒢 ε}
    {B : BiHomLie3ColorAlg 𝒢' ε} (M : BiHomLie3Rep B 𝒱) (f : g →ₗ[R] g')
    (hf : IsBiHomLie3ColorHom A B f) : (M.comapHom f hf).betaV = M.betaV := rfl

section SemidirectBracketFun

variable [DecidableEq Γ] (𝒢 : Γ → Submodule R g) (𝒱 : Γ → Submodule R V)
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱] (ε : CommutationFactor Γ R)

/-- Raw semidirect product ternary bracket on `g × V` constructed from a ternary bracket
`bracket`, twisting maps `α, β : g →ₗ[R] g` (with `hα : Function.Bijective α`), action
`ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)`, and twisting maps `αV, βV : V →ₗ[R] V` (with
`hβV : Function.Bijective βV`). -/
noncomputable def semidirectBracketFun (bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g)
    (α β : g →ₗ[R] g) (ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)) (αV βV : V →ₗ[R] V)
    (hα : Function.Bijective α) (hβV : Function.Bijective βV) :
    (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  let αInvβ := (LinearEquiv.ofBijective α hα).symm.toLinearMap.comp β
  let αVβVInv := αV.comp (LinearEquiv.ofBijective βV hβV).symm.toLinearMap
  let T₀ : (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) := LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (LinearMap.inl R g V).comp ((bracket p₁.1 p₂.1).comp (LinearMap.fst R g V)) +
      (LinearMap.inr R g V).comp ((ρ p₁.1 p₂.1).comp (LinearMap.snd R g V)))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
  let T₂ : (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) := LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (LinearMap.inr R g V).comp
      (((ρ p₁.1).flip (αVβVInv p₂.2)).comp (αInvβ.comp (LinearMap.fst R g V))))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
  let T₃ : (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) := LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (LinearMap.inr R g V).comp
      (((ρ p₂.1).flip (αVβVInv p₁.2)).comp (αInvβ.comp (LinearMap.fst R g V))))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
  let T₂t := gradedTwist₃ (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱)
    (fun _ b c ↦ (ε b c : R)) T₂
  let T₃t := gradedTwist₃ (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱)
    (fun a b c ↦ (ε a (b + c) : R)) T₃
  LinearMap.mk₂ R (fun p₁ p₂ ↦ T₀ p₁ p₂ - T₂t p₁ p₂ + T₃t p₁ p₂)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add, smul_sub])
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_add, smul_sub])

/-- Evaluation formula for `semidirectBracketFun` on homogeneous elements of `prodGrading 𝒢 𝒱`. -/
theorem semidirectBracketFun_of_mem (bracket : g →ₗ[R] g →ₗ[R] g →ₗ[R] g)
    (α β : g →ₗ[R] g) (ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)) (αV βV : V →ₗ[R] V)
    (hα : Function.Bijective α) (hβV : Function.Bijective βV)
    {a b c : Γ} {x y z : g} {u v w : V} (hx : x ∈ 𝒢 a) (hu : u ∈ 𝒱 a) (hy : y ∈ 𝒢 b)
    (hv : v ∈ 𝒱 b) (hz : z ∈ 𝒢 c) (hw : w ∈ 𝒱 c) :
    semidirectBracketFun 𝒢 𝒱 ε bracket α β ρ αV βV hα hβV (x, u) (y, v) (z, w) =
      (bracket x y z,
        ρ x y w - ε b c • ρ x ((LinearEquiv.ofBijective α hα).symm (β z))
            (αV ((LinearEquiv.ofBijective βV hβV).symm v)) +
          ε a (b + c) • ρ y ((LinearEquiv.ofBijective α hα).symm (β z))
            (αV ((LinearEquiv.ofBijective βV hβV).symm u))) := by
  have hp1 := mem_prodGrading_iff.mpr ⟨hx, hu⟩; have hp2 := mem_prodGrading_iff.mpr ⟨hy, hv⟩
  have hp3 := mem_prodGrading_iff.mpr ⟨hz, hw⟩
  simp only [semidirectBracketFun, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.sub_apply,
    gradedTwist₃_of_mem (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱) _ _ hp1 hp2 hp3]
  ext <;> simp [Units.smul_def]

end SemidirectBracketFun

section SemidirectHelpers

variable [DecidableEq Γ] {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱] {ε : CommutationFactor Γ R}

/-- The semidirect product ternary bracket on `g × V` when `A.alpha` and `M.betaV` are
bijective. -/
noncomputable def semidirectBracket {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hα : Function.Bijective A.alpha) (hβV : Function.Bijective M.betaV) :
    (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  semidirectBracketFun 𝒢 𝒱 ε A.bracket A.alpha A.beta M.rho M.alphaV M.betaV hα hβV

/-- Evaluation formula for `semidirectBracket` on homogeneous elements of `prodGrading 𝒢 𝒱`. -/
theorem semidirectBracket_of_mem {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hα : Function.Bijective A.alpha) (hβV : Function.Bijective M.betaV)
    {a b c : Γ} {x y z : g} {u v w : V} (hx : x ∈ 𝒢 a) (hu : u ∈ 𝒱 a) (hy : y ∈ 𝒢 b)
    (hv : v ∈ 𝒱 b) (hz : z ∈ 𝒢 c) (hw : w ∈ 𝒱 c) :
    semidirectBracket M hα hβV (x, u) (y, v) (z, w) = (A.bracket x y z,
      M.rho x y w - ε b c • M.rho x ((LinearEquiv.ofBijective A.alpha hα).symm (A.beta z))
          (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm v)) +
        ε a (b + c) • M.rho y ((LinearEquiv.ofBijective A.alpha hα).symm (A.beta z))
          (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm u))) :=
  semidirectBracketFun_of_mem 𝒢 𝒱 ε A.bracket A.alpha A.beta M.rho M.alphaV M.betaV hα hβV
    hx hu hy hv hz hw

omit [AddCommGroup Γ] [AddCommGroup V] [Module R V] [DirectSum.Decomposition 𝒱] in
private lemma alpha_symm_mem (f : g →ₗ[R] g) (hf_even : IsEvenLinear 𝒢 𝒢 f)
    (hf : Function.Bijective f) {a : Γ} {x : g} (hx : x ∈ 𝒢 a) :
    (LinearEquiv.ofBijective f hf).symm x ∈ 𝒢 a :=
  hf_even.symm_of_linearEquiv (e := LinearEquiv.ofBijective f hf) hx

omit [DecidableEq Γ] [AddCommGroup V] [Module R V] [DirectSum.Decomposition 𝒢]
  [DirectSum.Decomposition 𝒱] in
private lemma alpha_symm_beta_alpha (A : BiHomLie3ColorAlg 𝒢 ε) (hmult : A.IsMultiplicative)
    (hα : Function.Bijective A.alpha) (s : g) :
    (LinearEquiv.ofBijective A.alpha hα).symm (A.beta (A.alpha s)) = A.beta s := by
  have hc : A.beta (A.alpha s) = A.alpha (A.beta s) := (LinearMap.congr_fun hmult.comm s).symm
  rw [hc]; exact (LinearEquiv.ofBijective A.alpha hα).symm_apply_apply (A.beta s)

omit [AddCommGroup V] [Module R V] [DirectSum.Decomposition 𝒱] in
private lemma semidirect_alpha_symm_bracket (A : BiHomLie3ColorAlg 𝒢 ε)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    {a b c : Γ} {u₁ u₂ z₁ : g} (hu₁ : u₁ ∈ 𝒢 a) (hu₂ : u₂ ∈ 𝒢 b) (hz₁ : z₁ ∈ 𝒢 c) :
    let eα := LinearEquiv.ofBijective A.alpha hα
    A.bracket (A.beta (eα.symm (A.beta u₁))) (A.beta (eα.symm (A.beta u₂))) (A.beta z₁) =
      eα.symm (A.beta (A.bracket (A.beta u₁) (A.beta u₂) (A.alpha z₁))) := by
  intro eα
  have hc : ∀ s, A.alpha (A.beta s) = A.beta (A.alpha s) := fun s ↦ LinearMap.congr_fun hmult.comm s
  have ha1 : ∀ s, A.alpha (A.beta (eα.symm (A.beta s))) = A.beta (A.beta s) := fun s ↦ by
    rw [hc]; exact congrArg A.beta (eα.apply_symm_apply (A.beta s))
  apply hα.1
  have hL := hmult.alpha_bracket (A.beta_even (alpha_symm_mem A.alpha A.alpha_even hα
    (A.beta_even hu₁))) (A.beta_even (alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hu₂)))
    (A.beta_even hz₁)
  have hR : A.alpha (eα.symm (A.beta (A.bracket (A.beta u₁) (A.beta u₂) (A.alpha z₁)))) =
      A.bracket (A.beta (A.beta u₁)) (A.beta (A.beta u₂)) (A.beta (A.alpha z₁)) := by
    rw [show A.alpha (eα.symm _) = _ from eα.apply_symm_apply _,
      hmult.beta_bracket (A.beta_even hu₁) (A.beta_even hu₂) (A.alpha_even hz₁)]
  dsimp only [eα] at ha1 hR ⊢; rw [hL, hR, ha1, ha1, hc z₁]

omit [DirectSum.Decomposition 𝒱] in
private lemma semidirect_rho_scaled {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha) {a b c d : Γ}
    {u₁ u₂ u₃ u₄ : g} {w : V} (hu₁ : u₁ ∈ 𝒢 a) (hu₂ : u₂ ∈ 𝒢 b) (hu₃ : u₃ ∈ 𝒢 c)
    (hu₄ : u₄ ∈ 𝒢 d) : let eα := LinearEquiv.ofBijective A.alpha hα
    (M.rho (A.beta (A.beta u₁)) (A.beta (A.beta u₂)) (M.rho (A.beta u₃) (A.beta u₄) (M.alphaV w)) =
      ε (a + b) (c + d) • M.rho (A.beta (A.beta u₃)) (A.beta (A.beta u₄))
          (M.rho (A.beta u₁) (A.beta u₂) (M.alphaV w)) +
        M.rho (eα.symm (A.beta (A.bracket (A.beta u₁) (A.beta u₂) (A.alpha u₃))))
          (A.beta (A.beta u₄)) (M.alphaV (M.betaV w)) +
        ε (a + b) c • M.rho (A.beta (A.beta u₃)) (eα.symm (A.beta (A.bracket (A.beta u₁)
          (A.beta u₂) (A.alpha u₄)))) (M.alphaV (M.betaV w))) ∧
    (M.rho (eα.symm (A.beta (A.bracket (A.beta u₁) (A.beta u₂) (A.alpha u₃))))
        (A.beta (A.beta u₄)) (M.alphaV (M.betaV w)) =
      ε a (b + c) • M.rho (A.beta (A.beta u₂)) (A.beta (A.beta u₃))
          (M.rho (A.beta u₁) (A.beta u₄) (M.alphaV w)) +
        ε (a + b) c • M.rho (A.beta (A.beta u₃)) (A.beta (A.beta u₁))
          (M.rho (A.beta u₂) (A.beta u₄) (M.alphaV w)) +
        M.rho (A.beta (A.beta u₁)) (A.beta (A.beta u₂))
          (M.rho (A.beta u₃) (A.beta u₄) (M.alphaV w))) := by
  intro eα
  have hc : ∀ s, A.alpha (A.beta s) = A.beta (A.alpha s) := fun s ↦ LinearMap.congr_fun hmult.comm s
  have hcV : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
    fun s ↦ LinearMap.congr_fun M.comm s
  have hα_id : ∀ s, A.alpha (eα.symm (A.beta s)) = A.beta s :=
    fun s ↦ eα.apply_symm_apply (A.beta s)
  have hαβ_id : ∀ s, A.alpha (A.beta (eα.symm (A.beta s))) = A.beta (A.beta s) := fun s ↦ by
    rw [hc]; exact congrArg A.beta (hα_id s)
  dsimp only [eα] at hαβ_id hα_id ⊢; constructor
  · have h := LinearMap.congr_fun (M.rho_comp
      (alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hu₁))
      (alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hu₂))
      (A.beta_even hu₃) (A.beta_even hu₄)) (M.alphaV w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
    rwa [hαβ_id, hαβ_id, hα_id, hα_id, ← hcV w,
      semidirect_alpha_symm_bracket A hmult hα hu₁ hu₂ hu₃,
      semidirect_alpha_symm_bracket A hmult hα hu₁ hu₂ hu₄] at h
  · have h := LinearMap.congr_fun (M.rho_bracket
      (alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hu₁))
      (alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hu₂))
      (A.beta_even hu₃) (A.beta_even hu₄)) (M.alphaV w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
    rwa [hαβ_id, hαβ_id, hα_id, hα_id, ← hcV w,
      semidirect_alpha_symm_bracket A hmult hα hu₁ hu₂ hu₃] at h

omit [DecidableEq Γ] [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱] in
private lemma BiHomLie3Rep.rho_swap {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    {a b : Γ} {u v : g} (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (w : V) :
    M.rho u v w = -(ε a b • M.rho v u w) := by
  simpa only [LinearMap.neg_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (M.rho_skew hu hv) w

private lemma semidirect_outer (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) {p q r s t : Γ} {y₁ y₂ y₃ y₄ y₅ : g}
    {v₁ v₂ v₃ v₄ v₅ : V} (hy₁ : y₁ ∈ 𝒢 p) (hv₁ : v₁ ∈ 𝒱 p) (hy₂ : y₂ ∈ 𝒢 q) (hv₂ : v₂ ∈ 𝒱 q)
    (hy₃ : y₃ ∈ 𝒢 r) (hv₃ : v₃ ∈ 𝒱 r) (hy₄ : y₄ ∈ 𝒢 s) (hv₄ : v₄ ∈ 𝒱 s)
    (hy₅ : y₅ ∈ 𝒢 t) (hv₅ : v₅ ∈ 𝒱 t) :
    semidirectBracket M hα hβV (A.beta (A.beta y₁), M.betaV (M.betaV v₁))
      (A.beta (A.beta y₂), M.betaV (M.betaV v₂)) (semidirectBracket M hα hβV (A.beta y₃, M.betaV v₃)
        (A.beta y₄, M.betaV v₄) (A.alpha y₅, M.alphaV v₅)) =
      (A.bracket (A.beta (A.beta y₁)) (A.beta (A.beta y₂))
          (A.bracket (A.beta y₃) (A.beta y₄) (A.alpha y₅)),
        M.rho (A.beta (A.beta y₁)) (A.beta (A.beta y₂))
            (M.rho (A.beta y₃) (A.beta y₄) (M.alphaV v₅)) -
          ε s t • M.rho (A.beta (A.beta y₁)) (A.beta (A.beta y₂))
            (M.rho (A.beta y₃) (A.beta y₅) (M.alphaV v₄)) +
          ε r (s + t) • M.rho (A.beta (A.beta y₁)) (A.beta (A.beta y₂))
            (M.rho (A.beta y₄) (A.beta y₅) (M.alphaV v₃)) -
          ε q (r + s + t) • M.rho (A.beta (A.beta y₁)) ((LinearEquiv.ofBijective A.alpha hα).symm
            (A.beta (A.bracket (A.beta y₃) (A.beta y₄) (A.alpha y₅)))) (M.alphaV (M.betaV v₂)) +
          ε p (q + (r + s + t)) • M.rho (A.beta (A.beta y₂))
            ((LinearEquiv.ofBijective A.alpha hα).symm
              (A.beta (A.bracket (A.beta y₃) (A.beta y₄) (A.alpha y₅))))
            (M.alphaV (M.betaV v₁))) := by
  have hβV_inv : ∀ z, (LinearEquiv.ofBijective M.betaV hβV).symm (M.betaV z) = z :=
    fun z ↦ (LinearEquiv.ofBijective M.betaV hβV).symm_apply_apply z
  rw [semidirectBracket_of_mem M hα hβV (A.beta_even hy₃) (M.betaV_even hv₃) (A.beta_even hy₄)
      (M.betaV_even hv₄) (A.alpha_even hy₅) (M.alphaV_even hv₅),
    alpha_symm_beta_alpha A hmult hα, hβV_inv, hβV_inv]
  have him : M.rho (A.beta y₃) (A.beta y₄) (M.alphaV v₅) -
      ε s t • M.rho (A.beta y₃) (A.beta y₅) (M.alphaV v₄) +
      ε r (s + t) • M.rho (A.beta y₄) (A.beta y₅) (M.alphaV v₃) ∈ 𝒱 (r + s + t) := by
    have h1 := M.rho_even (A.beta_even hy₃) (A.beta_even hy₄) (M.alphaV_even hv₅)
    have h2 := M.rho_even (A.beta_even hy₃) (A.beta_even hy₅) (M.alphaV_even hv₄)
    have h3 := M.rho_even (A.beta_even hy₄) (A.beta_even hy₅) (M.alphaV_even hv₃)
    rw [add_right_comm] at h2; rw [show s + t + r = r + s + t by abel] at h3
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)
  rw [semidirectBracket_of_mem M hα hβV (A.beta_even (A.beta_even hy₁))
      (M.betaV_even (M.betaV_even hv₁)) (A.beta_even (A.beta_even hy₂))
      (M.betaV_even (M.betaV_even hv₂))
      (A.bracket_even (A.beta_even hy₃) (A.beta_even hy₄) (A.alpha_even hy₅)) him, hβV_inv, hβV_inv]
  simp only [map_add, map_sub, LinearMap.map_smul_of_tower]

private lemma semidirect_snd_jacobi (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) {a b c d e : Γ} {u₁ u₂ u₃ u₄ u₅ : g}
    {x₁ x₂ x₃ x₄ x₅ : V} (hu₁ : u₁ ∈ 𝒢 a) (hx₁ : x₁ ∈ 𝒱 a) (hu₂ : u₂ ∈ 𝒢 b) (hx₂ : x₂ ∈ 𝒱 b)
    (hu₃ : u₃ ∈ 𝒢 c) (hx₃ : x₃ ∈ 𝒱 c) (hu₄ : u₄ ∈ 𝒢 d) (hx₄ : x₄ ∈ 𝒱 d)
    (hu₅ : u₅ ∈ 𝒢 e) (hx₅ : x₅ ∈ 𝒱 e) :
    (semidirectBracket M hα hβV (A.beta (A.beta u₁), M.betaV (M.betaV x₁))
        (A.beta (A.beta u₂), M.betaV (M.betaV x₂))
        (semidirectBracket M hα hβV (A.beta u₃, M.betaV x₃) (A.beta u₄, M.betaV x₄)
          (A.alpha u₅, M.alphaV x₅))).2 =
      (ε (a + b + c) (d + e) • semidirectBracket M hα hβV
          (A.beta (A.beta u₄), M.betaV (M.betaV x₄)) (A.beta (A.beta u₅), M.betaV (M.betaV x₅))
          (semidirectBracket M hα hβV (A.beta u₁, M.betaV x₁) (A.beta u₂, M.betaV x₂)
            (A.alpha u₃, M.alphaV x₃)) -
        (ε (a + b) (c + e) * ε d e) • semidirectBracket M hα hβV
          (A.beta (A.beta u₃), M.betaV (M.betaV x₃)) (A.beta (A.beta u₅), M.betaV (M.betaV x₅))
          (semidirectBracket M hα hβV (A.beta u₁, M.betaV x₁) (A.beta u₂, M.betaV x₂)
            (A.alpha u₄, M.alphaV x₄)) +
        ε (a + b) (c + d) • semidirectBracket M hα hβV
          (A.beta (A.beta u₃), M.betaV (M.betaV x₃)) (A.beta (A.beta u₄), M.betaV (M.betaV x₄))
          (semidirectBracket M hα hβV (A.beta u₁, M.betaV x₁) (A.beta u₂, M.betaV x₂)
            (A.alpha u₅, M.alphaV x₅))).2 := by
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
    semidirect_outer A M hmult hα hβV hu₁ hx₁ hu₂ hx₂ hu₃ hx₃ hu₄ hx₄ hu₅ hx₅,
    semidirect_outer A M hmult hα hβV hu₄ hx₄ hu₅ hx₅ hu₁ hx₁ hu₂ hx₂ hu₃ hx₃,
    semidirect_outer A M hmult hα hβV hu₃ hx₃ hu₅ hx₅ hu₁ hx₁ hu₂ hx₂ hu₄ hx₄,
    semidirect_outer A M hmult hα hβV hu₃ hx₃ hu₄ hx₄ hu₁ hx₁ hu₂ hx₂ hu₅ hx₅]
  have hB123 := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even
    (A.bracket_even (A.beta_even hu₁) (A.beta_even hu₂) (A.alpha_even hu₃)))
  have hB124 := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even
    (A.bracket_even (A.beta_even hu₁) (A.beta_even hu₂) (A.alpha_even hu₄)))
  have hB345 := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even
    (A.bracket_even (A.beta_even hu₃) (A.beta_even hu₄) (A.alpha_even hu₅)))
  rw [M.rho_swap (A.beta_even (A.beta_even hu₁)) hB345 (M.alphaV (M.betaV x₂)),
    M.rho_swap (A.beta_even (A.beta_even hu₂)) hB345 (M.alphaV (M.betaV x₁)),
    M.rho_swap (A.beta_even (A.beta_even hu₄)) hB123 (M.alphaV (M.betaV x₅)),
    M.rho_swap (A.beta_even (A.beta_even hu₅)) hB123 (M.alphaV (M.betaV x₄)),
    M.rho_swap (A.beta_even (A.beta_even hu₅)) hB124 (M.alphaV (M.betaV x₃)),
    M.rho_swap (A.beta_even hu₁) (A.beta_even hu₃) (M.alphaV x₂),
    M.rho_swap (A.beta_even hu₂) (A.beta_even hu₃) (M.alphaV x₁),
    M.rho_swap (A.beta_even hu₁) (A.beta_even hu₄) (M.alphaV x₂),
    M.rho_swap (A.beta_even hu₂) (A.beta_even hu₄) (M.alphaV x₁),
    M.rho_swap (A.beta_even hu₁) (A.beta_even hu₅) (M.alphaV x₂),
    M.rho_swap (A.beta_even hu₂) (A.beta_even hu₅) (M.alphaV x₁),
    M.rho_swap (A.beta_even (A.beta_even hu₃)) (A.beta_even (A.beta_even hu₅))
      (-(ε a d • M.rho (A.beta u₄) (A.beta u₁) (M.alphaV x₂))),
    M.rho_swap (A.beta_even (A.beta_even hu₃)) (A.beta_even (A.beta_even hu₅))
      (-(ε b d • M.rho (A.beta u₄) (A.beta u₂) (M.alphaV x₁))),
    (semidirect_rho_scaled M hmult hα hu₁ hu₂ hu₃ hu₄ (w := x₅)).1,
    (semidirect_rho_scaled M hmult hα hu₁ hu₂ hu₃ hu₅ (w := x₄)).1,
    (semidirect_rho_scaled M hmult hα hu₁ hu₂ hu₄ hu₅ (w := x₃)).1,
    (semidirect_rho_scaled M hmult hα hu₃ hu₄ hu₅ hu₁ (w := x₂)).2,
    (semidirect_rho_scaled M hmult hα hu₃ hu₄ hu₅ hu₂ (w := x₁)).2]
  simp only [map_neg, LinearMap.map_smul_of_tower, smul_add, smul_sub, smul_neg, smul_smul,
    neg_neg, sub_neg_eq_add, ε.map_add_left, ε.map_add_right,
    eps_swap_inv ε e a, eps_swap_inv ε e b, eps_swap_inv ε e c, eps_swap_inv ε e d,
    eps_swap_inv ε d a, eps_swap_inv ε d b, eps_swap_inv ε d c,
    eps_swap_inv ε c a, eps_swap_inv ε c b,
    Units.smul_def, Units.val_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm, Units.mul_inv, units_inv_cancel_left, one_mul]
  module

end SemidirectHelpers

/-- Semidirect product `g ⋉_ρ V` of a multiplicative $3$-BiHom-Lie color algebra `A` and a
representation `M`, assuming `A.alpha` and `M.betaV` are bijective. -/
noncomputable def BiHomLie3ColorAlg.semidirect [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V} [DirectSum.Decomposition 𝒢]
    [DirectSum.Decomposition 𝒱] {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) : BiHomLie3ColorAlg (prodGrading 𝒢 𝒱) ε where
  bracket := semidirectBracket M hα hβV
  alpha := A.alpha.prodMap M.alphaV; beta := A.beta.prodMap M.betaV
  bracket_even a b c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃
    obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
    have hα_s := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hz)
    have hβV_s : ∀ ⦃d : Γ⦄ ⦃s : V⦄, s ∈ 𝒱 d →
        (LinearEquiv.ofBijective M.betaV hβV).symm s ∈ 𝒱 d :=
      fun _ _ hs ↦ alpha_symm_mem M.betaV M.betaV_even hβV hs
    rw [semidirectBracket_of_mem M hα hβV hx hu hy hv hz hw, mem_prodGrading_iff]
    refine ⟨A.bracket_even hx hy hz, Submodule.add_mem _ (Submodule.sub_mem _
      (M.rho_even hx hy hw) (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)⟩
    · have h := M.rho_even hx hα_s (M.alphaV_even (hβV_s hv)); rwa [add_right_comm] at h
    · have h := M.rho_even hy hα_s (M.alphaV_even (hβV_s hu))
      rwa [show b + c + a = a + b + c by abel] at h
  alpha_even := A.alpha_even.prodMap M.alphaV_even; beta_even := A.beta_even.prodMap M.betaV_even
  skew_12 a b c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃
    obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
    have hβV_inv : ∀ s, (LinearEquiv.ofBijective M.betaV hβV).symm (M.betaV s) = s :=
      fun s ↦ (LinearEquiv.ofBijective M.betaV hβV).symm_apply_apply s
    simp only [LinearMap.prodMap_apply]
    rw [semidirectBracket_of_mem M hα hβV (A.beta_even hx) (M.betaV_even hu) (A.beta_even hy)
        (M.betaV_even hv) (A.alpha_even hz) (M.alphaV_even hw),
      semidirectBracket_of_mem M hα hβV (A.beta_even hy) (M.betaV_even hv) (A.beta_even hx)
        (M.betaV_even hu) (A.alpha_even hz) (M.alphaV_even hw)]
    ext
    · exact A.skew_12 hx hy hz
    · simp only [Prod.snd_neg, Prod.smul_snd, alpha_symm_beta_alpha A hmult hα, hβV_inv,
        M.rho_swap (A.beta_even hx) (A.beta_even hy) (M.alphaV w), smul_add, smul_sub, smul_smul,
        ← ε.map_add_right]
      have h2 : ε a b * ε b (a + c) = ε b c := by
        rw [ε.map_add_right, ← mul_assoc, ε.mul_swap, one_mul]
      rw [h2]; abel
  skew_23 a b c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃
    obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
    have hβV_inv : ∀ s, (LinearEquiv.ofBijective M.betaV hβV).symm (M.betaV s) = s :=
      fun s ↦ (LinearEquiv.ofBijective M.betaV hβV).symm_apply_apply s
    simp only [LinearMap.prodMap_apply]
    rw [semidirectBracket_of_mem M hα hβV (A.beta_even hx) (M.betaV_even hu) (A.beta_even hy)
        (M.betaV_even hv) (A.alpha_even hz) (M.alphaV_even hw),
      semidirectBracket_of_mem M hα hβV (A.beta_even hx) (M.betaV_even hu) (A.beta_even hz)
        (M.betaV_even hw) (A.alpha_even hy) (M.alphaV_even hv)]
    ext
    · exact A.skew_23 hx hy hz
    · simp only [Prod.snd_neg, Prod.smul_snd, alpha_symm_beta_alpha A hmult hα, hβV_inv,
        M.rho_swap (A.beta_even hz) (A.beta_even hy) (M.alphaV u), smul_add, smul_sub, smul_neg,
        smul_smul, ε.map_add_right, ε.mul_swap b c, one_smul]
      have hbc : ε b c * (ε a c * ε a b * ε c b) = ε a b * ε a c := by
        calc ε b c * (ε a c * ε a b * ε c b)
            = (ε a b * ε a c) * (ε b c * ε c b) := by simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = ε a b * ε a c := by rw [ε.mul_swap, mul_one]
      rw [hbc]; abel
  bihom_jacobi a b c d e p₁ p₂ p₃ p₄ p₅ hp₁ hp₂ hp₃ hp₄ hp₅ := by
    obtain ⟨u₁, x₁⟩ := p₁; obtain ⟨u₂, x₂⟩ := p₂; obtain ⟨u₃, x₃⟩ := p₃
    obtain ⟨u₄, x₄⟩ := p₄; obtain ⟨u₅, x₅⟩ := p₅
    obtain ⟨hu₁, hx₁⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hu₂, hx₂⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hu₃, hx₃⟩ := mem_prodGrading_iff.mp hp₃; obtain ⟨hu₄, hx₄⟩ := mem_prodGrading_iff.mp hp₄
    obtain ⟨hu₅, hx₅⟩ := mem_prodGrading_iff.mp hp₅
    simp only [LinearMap.prodMap_apply]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
        semidirect_outer A M hmult hα hβV hu₁ hx₁ hu₂ hx₂ hu₃ hx₃ hu₄ hx₄ hu₅ hx₅,
        semidirect_outer A M hmult hα hβV hu₄ hx₄ hu₅ hx₅ hu₁ hx₁ hu₂ hx₂ hu₃ hx₃,
        semidirect_outer A M hmult hα hβV hu₃ hx₃ hu₅ hx₅ hu₁ hx₁ hu₂ hx₂ hu₄ hx₄,
        semidirect_outer A M hmult hα hβV hu₃ hx₃ hu₄ hx₄ hu₁ hx₁ hu₂ hx₂ hu₅ hx₅]
      exact A.bihom_jacobi hu₁ hu₂ hu₃ hu₄ hu₅
    · exact semidirect_snd_jacobi A M hmult hα hβV hu₁ hx₁ hu₂ hx₂ hu₃ hx₃ hu₄ hx₄ hu₅ hx₅

/-- Bracket of `BiHomLie3ColorAlg.semidirect`. -/
@[simp]
theorem BiHomLie3ColorAlg.semidirect_bracket [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) :
    (A.semidirect M hmult hα hβV).bracket = semidirectBracket M hα hβV := rfl

/-- First twisting map of `BiHomLie3ColorAlg.semidirect`. -/
@[simp]
theorem BiHomLie3ColorAlg.semidirect_alpha [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) :
    (A.semidirect M hmult hα hβV).alpha = A.alpha.prodMap M.alphaV := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.semidirect`. -/
@[simp]
theorem BiHomLie3ColorAlg.semidirect_beta [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) :
    (A.semidirect M hmult hα hβV).beta = A.beta.prodMap M.betaV := rfl

/-- The semidirect product `BiHomLie3ColorAlg.semidirect` is multiplicative. -/
theorem BiHomLie3ColorAlg.semidirect_isMultiplicative [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hβV : Function.Bijective M.betaV) : (A.semidirect M hmult hα hβV).IsMultiplicative where
  comm := by
    apply LinearMap.ext; rintro ⟨x, u⟩
    ext <;> [exact LinearMap.congr_fun hmult.comm x; exact LinearMap.congr_fun M.comm u]
  alpha_bracket a b c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃
    obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
    let eα := LinearEquiv.ofBijective A.alpha hα; let eβV := LinearEquiv.ofBijective M.betaV hβV
    have hαV_βVinv : ∀ s, M.alphaV (eβV.symm s) = eβV.symm (M.alphaV s) := fun s ↦ by
      apply hβV.1
      have h1 : M.betaV (eβV.symm (M.alphaV s)) = M.alphaV s := eβV.apply_symm_apply _
      have h2 : M.betaV (eβV.symm s) = s := eβV.apply_symm_apply s
      have hcV : M.alphaV (M.betaV (eβV.symm s)) = M.betaV (M.alphaV (eβV.symm s)) :=
        LinearMap.congr_fun M.comm _
      rw [← hcV, h2, h1]
    change (A.alpha.prodMap M.alphaV) (semidirectBracket M hα hβV (x, u) (y, v) (z, w)) =
      semidirectBracket M hα hβV (A.alpha x, M.alphaV u) (A.alpha y, M.alphaV v)
        (A.alpha z, M.alphaV w)
    rw [semidirectBracket_of_mem M hα hβV hx hu hy hv hz hw,
      semidirectBracket_of_mem M hα hβV (A.alpha_even hx) (M.alphaV_even hu)
        (A.alpha_even hy) (M.alphaV_even hv) (A.alpha_even hz) (M.alphaV_even hw)]
    ext
    · exact hmult.alpha_bracket hx hy hz
    · simp only [LinearMap.prodMap_apply, map_add, map_sub, LinearMap.map_smul_of_tower]
      have hαz := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hz)
      have h1 := LinearMap.congr_fun (M.rho_alpha hx hy) w
      have h2 := LinearMap.congr_fun (M.rho_alpha hx hαz) (M.alphaV (eβV.symm v))
      have h3 := LinearMap.congr_fun (M.rho_alpha hy hαz) (M.alphaV (eβV.symm u))
      simp only [LinearMap.comp_apply] at h1 h2 h3
      have ha : A.alpha (eα.symm (A.beta z)) = A.beta z := eα.apply_symm_apply _
      dsimp only [eα, eβV] at ha hαV_βVinv h2 h3 ⊢
      rw [← h1, ← h2, ← h3, ha, alpha_symm_beta_alpha A hmult hα, hαV_βVinv v, hαV_βVinv u]
  beta_bracket a b c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃
    obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁; obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
    obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
    let eα := LinearEquiv.ofBijective A.alpha hα; let eβV := LinearEquiv.ofBijective M.betaV hβV
    have hcommV : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
      fun s ↦ LinearMap.congr_fun M.comm s
    have hβ_symm : ∀ s, A.beta (eα.symm s) = eα.symm (A.beta s) := fun s ↦ by
      apply hα.1
      have h1 : A.alpha (eα.symm (A.beta s)) = A.beta s := eα.apply_symm_apply _
      have h2 : A.alpha (eα.symm s) = s := eα.apply_symm_apply s
      have hc : A.alpha (A.beta (eα.symm s)) = A.beta (A.alpha (eα.symm s)) :=
        LinearMap.congr_fun hmult.comm _
      rw [hc, h2, h1]
    change (A.beta.prodMap M.betaV) (semidirectBracket M hα hβV (x, u) (y, v) (z, w)) =
      semidirectBracket M hα hβV (A.beta x, M.betaV u) (A.beta y, M.betaV v)
        (A.beta z, M.betaV w)
    rw [semidirectBracket_of_mem M hα hβV hx hu hy hv hz hw,
      semidirectBracket_of_mem M hα hβV (A.beta_even hx) (M.betaV_even hu)
        (A.beta_even hy) (M.betaV_even hv) (A.beta_even hz) (M.betaV_even hw)]
    ext
    · exact hmult.beta_bracket hx hy hz
    · simp only [LinearMap.prodMap_apply, map_add, map_sub, LinearMap.map_smul_of_tower]
      have hαz := alpha_symm_mem A.alpha A.alpha_even hα (A.beta_even hz)
      have h1 := LinearMap.congr_fun (M.rho_beta hx hy) w
      have h2 := LinearMap.congr_fun (M.rho_beta hx hαz) (M.alphaV (eβV.symm v))
      have h3 := LinearMap.congr_fun (M.rho_beta hy hαz) (M.alphaV (eβV.symm u))
      simp only [LinearMap.comp_apply] at h1 h2 h3
      have hbV : ∀ s, M.betaV (eβV.symm s) = s := fun s ↦ eβV.apply_symm_apply s
      have hbV_inv : ∀ s, eβV.symm (M.betaV s) = s := fun s ↦ eβV.symm_apply_apply s
      dsimp only [eα, eβV] at hβ_symm hbV hbV_inv h2 h3 ⊢
      rw [← h1, ← h2, ← h3, hβ_symm, hbV_inv, hbV_inv, ← hcommV, ← hcommV, hbV, hbV]

end Representations

/-! ### 2. Adjoint and `α^r β^s`-adjoint representations -/

section AdjointRepresentation

variable {R Γ g : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g] {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}

omit [DecidableEq Γ] in
private lemma reg_comm_pt (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) (s : g) :
    A.alpha (A.beta s) = A.beta (A.alpha s) := LinearMap.congr_fun hreg.comm s

omit [DecidableEq Γ] in
private lemma reg_β_α_βsymm (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) (s : g) :
    A.beta (A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm s)) = A.alpha s := by
  rw [← reg_comm_pt A hreg]
  exact congrArg A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).apply_symm_apply s)

omit [DecidableEq Γ] in
private lemma reg_α_βsymm_comm (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) (z : g) :
    A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm z) =
      (LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm (A.alpha z) := by
  apply hreg.beta_bijective.1
  have h1 : A.beta ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm (A.alpha z)) =
      A.alpha z := (LinearEquiv.ofBijective A.beta hreg.beta_bijective).apply_symm_apply _
  have h2 : A.beta ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm z) = z :=
    (LinearEquiv.ofBijective A.beta hreg.beta_bijective).apply_symm_apply z
  change A.beta (A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm z)) = _
  rw [← reg_comm_pt A hreg, h2, h1]

omit [DecidableEq Γ] in
private lemma reg_α_βsymm_β (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) (s : g) :
    A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm (A.beta s)) = A.alpha s := by
  rw [reg_α_βsymm_comm A hreg (A.beta s), reg_comm_pt A hreg s]
  exact (LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm_apply_apply (A.alpha s)

variable [DirectSum.Decomposition 𝒢]

/-- On a regular $3$-BiHom-Lie color algebra, `bracket x y z = -(ε a b • bracket y x z)`. -/
theorem BiHomLie3ColorAlg.regular_skew_12 (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    A.bracket x y z = -(ε a b • A.bracket y x z) := by
  let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
  have h := A.skew_12 (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hx)
    (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy)
    (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective hz)
  have h1 : A.beta (eβ.symm x) = x := eβ.apply_symm_apply x
  have h2 : A.beta (eβ.symm y) = y := eβ.apply_symm_apply y
  have h3 : A.alpha (eα.symm z) = z := eα.apply_symm_apply z
  dsimp only [eα, eβ] at h1 h2 h3; rwa [h1, h2, h3] at h

/-- On a regular $3$-BiHom-Lie color algebra,
`bracket x y z = -(ε b c • bracket x (α⁻¹ (β z)) (α (β⁻¹ y)))`. -/
theorem BiHomLie3ColorAlg.regular_skew_23 (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
    let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
    A.bracket x y z = -(ε b c • A.bracket x (eα.symm (A.beta z)) (A.alpha (eβ.symm y))) := by
  intro eα eβ
  have hβ_eαs : ∀ s, A.beta (eα.symm s) = eα.symm (A.beta s) := fun s ↦ by
    apply hreg.alpha_bijective.1
    have h1 : A.alpha (eα.symm (A.beta s)) = A.beta s := eα.apply_symm_apply _
    have h2 : A.alpha (eα.symm s) = s := eα.apply_symm_apply s
    rw [reg_comm_pt A hreg, h2, h1]
  have h := A.skew_23 (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hx)
    (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy)
    (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective hz)
  have h1 : A.beta (eβ.symm x) = x := eβ.apply_symm_apply x
  have h2 : A.beta (eβ.symm y) = y := eβ.apply_symm_apply y
  have h3 : A.alpha (eα.symm z) = z := eα.apply_symm_apply z
  dsimp only [eα, eβ] at h1 h2 h3 hβ_eαs ⊢; rwa [h1, h2, h3, hβ_eαs] at h

private lemma regular_move_3_to_1 (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
    let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
    A.bracket x y z = ε (a + b) c • A.bracket (eα.symm (A.beta z)) x (A.alpha (eβ.symm y)) := by
  intro eα eβ
  have h2 := A.regular_skew_23 hreg hx hy hz
  have h1 := A.regular_skew_12 hreg hx
    (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective (A.beta_even hz))
    (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy))
  dsimp only [eα, eβ] at h2 h1 ⊢
  rw [h2, h1, smul_neg, neg_neg, smul_smul, ← ε.map_add_left, add_comm b a]

private lemma reg_ad_reduce (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    {a b p : Γ} {u v w : g} (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (hw : w ∈ 𝒢 p) :
    A.bracket (A.alpha u) (A.alpha v)
        (A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm w)) =
      A.alpha ((LinearEquiv.ofBijective A.beta hreg.beta_bijective).symm
        (A.bracket (A.beta u) (A.beta v) w)) := by
  let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
  have hrb : eβ.symm (A.bracket (A.beta u) (A.beta v) w) =
      A.bracket (eβ.symm (A.beta u)) (eβ.symm (A.beta v)) (eβ.symm w) := by
    apply hreg.beta_bijective.1
    have hb : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
    have hR := hreg.beta_bracket (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective
      (A.beta_even hu)) (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective (A.beta_even hv))
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hw)
    dsimp only [eβ] at hb ⊢; rw [hb, hR, hb, hb, hb]
  dsimp only [eβ] at hrb
  rw [hrb, hreg.alpha_bracket
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective (A.beta_even hu))
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective (A.beta_even hv))
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hw),
    reg_α_βsymm_β A hreg u, reg_α_βsymm_β A hreg v, reg_α_βsymm_comm A hreg w]

/-- The adjoint representation `(g, ad, α, β)` of a regular multiplicative $3$-BiHom-Lie color
algebra, where `ad x y z = [x, y, z]`. -/
noncomputable def BiHomLie3ColorAlg.adRep (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) :
    BiHomLie3Rep A 𝒢 where
  rho := A.bracket; alphaV := A.alpha; betaV := A.beta; comm := hreg.comm
  alphaV_even := A.alpha_even; betaV_even := A.beta_even; rho_even := A.bracket_even
  rho_skew _ _ u v hu hv := by
    rw [homogeneous_linearMap_ext 𝒢]; intro c z hz
    simpa only [LinearMap.neg_apply, LinearMap.smul_apply] using A.regular_skew_12 hreg hu hv hz
  rho_alpha _ _ u v hu hv := by
    rw [homogeneous_linearMap_ext 𝒢]; intro c z hz; exact (hreg.alpha_bracket hu hv hz).symm
  rho_beta _ _ u v hu hv := by
    rw [homogeneous_linearMap_ext 𝒢]; intro c z hz; exact (hreg.beta_bracket hu hv hz).symm
  rho_comp a b c d u v x y hu hv hx hy := by
    let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
    let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
    have hβ_id : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
    have hα_id : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hβ₂ : ∀ s, A.beta (A.beta (A.alpha (eβ.symm s))) = A.alpha (A.beta s) := fun s ↦ by
      dsimp only [eβ]; rw [reg_β_α_βsymm A hreg, ← reg_comm_pt A hreg]
    have hα_βs2 : ∀ s, A.alpha (eβ.symm (A.beta (A.beta (eα.symm s)))) = A.beta s := fun s ↦ by
      dsimp only [eα, eβ] at hα_id ⊢; rw [reg_α_βsymm_β A hreg, reg_comm_pt A hreg, hα_id]
    have hαβ_id : ∀ s, eα.symm (A.beta (A.alpha (eβ.symm s))) = s := fun s ↦ by
      dsimp only [eα, eβ]; rw [reg_β_α_βsymm A hreg]; exact eα.symm_apply_apply s
    rw [homogeneous_linearMap_ext 𝒢]; intro e t ht
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    have hjac := A.bihom_jacobi
      (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hu))
      (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hv))
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hx)
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy)
      (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective ht)
    dsimp only [eα, eβ] at hβ_id hα_id hβ₂ hα_βs2 hαβ_id
    rw [hβ₂, hβ₂, reg_β_α_βsymm A hreg, reg_β_α_βsymm A hreg, hβ_id x, hβ_id y, hα_id t] at hjac
    have hT1 : A.bracket (A.beta y) (A.beta (A.beta (eα.symm t)))
        (A.bracket (A.alpha u) (A.alpha v) (A.alpha (eβ.symm x))) =
        ε (d + e) (a + b + c) • A.bracket (A.bracket (A.beta u) (A.beta v) x)
          (A.beta y) (A.beta t) := by
      have hm := regular_move_3_to_1 A hreg (A.beta_even hy)
        (A.beta_even (A.beta_even (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective ht)))
        (A.bracket_even (A.alpha_even hu) (A.alpha_even hv)
          (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hx)))
      dsimp only at hm; rw [hm, reg_ad_reduce A hreg hu hv hx, hαβ_id, hα_βs2 t]
    have hT2 : A.bracket (A.beta x) (A.beta (A.beta (eα.symm t)))
        (A.bracket (A.alpha u) (A.alpha v) (A.alpha (eβ.symm y))) =
        -(ε e (a + b + d) • A.bracket (A.beta x) (A.bracket (A.beta u) (A.beta v) y)
          (A.beta t)) := by
      have hs := A.regular_skew_23 hreg (A.beta_even hx)
        (A.beta_even (A.beta_even (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective ht)))
        (A.bracket_even (A.alpha_even hu) (A.alpha_even hv)
          (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy)))
      dsimp only at hs; rw [hs, reg_ad_reduce A hreg hu hv hy, hαβ_id, hα_βs2 t]
    dsimp only [eα, eβ] at hT1 hT2
    rw [hjac, hT1, hT2]
    simp only [smul_neg, sub_neg_eq_add, smul_smul, ε.map_add_left, ε.map_add_right,
      eps_swap_inv ε d a, eps_swap_inv ε d b, eps_swap_inv ε d c,
      eps_swap_inv ε e a, eps_swap_inv ε e b, eps_swap_inv ε e c, eps_swap_inv ε e d,
      Units.smul_def, Units.val_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm, Units.mul_inv, units_inv_cancel_left, one_mul]
    module
  rho_bracket a b c d u v x y hu hv hx hy := by
    let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
    let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
    have hβ_id : ∀ s, A.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
    have hα_id : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hα_l : ∀ s, eα.symm (A.alpha s) = s := fun s ↦ eα.symm_apply_apply s
    have hβ₂ : ∀ s, A.beta (A.beta (A.alpha (eβ.symm s))) = A.alpha (A.beta s) := fun s ↦ by
      dsimp only [eβ]; rw [reg_β_α_βsymm A hreg, ← reg_comm_pt A hreg]
    rw [homogeneous_linearMap_ext 𝒢]; intro e t ht
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    have hmove : A.bracket (A.bracket (A.beta u) (A.beta v) x) (A.beta y) (A.beta t) =
        ε (a + b + c) (d + e) • A.bracket (A.beta y) (A.beta (A.beta (eα.symm t)))
            (A.bracket (A.alpha u) (A.alpha v) (A.alpha (eβ.symm x))) := by
      have hbr := A.bracket_even (A.beta_even hu) (A.beta_even hv) hx
      have hs1 := A.regular_skew_12 hreg hbr (A.beta_even hy) (A.beta_even ht)
      have hs2 := A.regular_skew_23 hreg (A.beta_even hy) hbr (A.beta_even ht)
      dsimp only at hs2; dsimp only [eα, eβ] at hα_id ⊢
      rw [hs1, hs2, smul_neg, neg_neg, smul_smul, ← ε.map_add_right]
      have ha1 : eα.symm (A.beta (A.beta t)) = A.beta (A.beta (eα.symm t)) := by
        apply hreg.alpha_bijective.1; dsimp only [eα]
        rw [hα_id, reg_comm_pt A hreg, reg_comm_pt A hreg, hα_id]
      dsimp only [eα] at ha1; rw [ha1, (reg_ad_reduce A hreg hu hv hx).symm]
    have hjac := A.bihom_jacobi (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hy)
      (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective ht)
      (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hu))
      (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hv))
      (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hx)
    dsimp only [eα, eβ] at hβ_id hα_id hα_l hβ₂ hmove
    rw [hβ₂, hβ₂, reg_β_α_βsymm A hreg, reg_β_α_βsymm A hreg, hβ_id y, hβ_id x] at hjac
    have him : ∀ ⦃p : Γ⦄ ⦃w : g⦄, w ∈ 𝒢 p → A.bracket y (A.beta (eα.symm t)) (A.alpha (eβ.symm w)) =
        ε (d + e) p • A.bracket w y t := fun p w hw ↦ by
      have hm := regular_move_3_to_1 A hreg hy
        (A.beta_even (alpha_symm_mem A.alpha A.alpha_even hreg.alpha_bijective ht))
        (A.alpha_even (alpha_symm_mem A.beta A.beta_even hreg.beta_bijective hw))
      dsimp only at hm; dsimp only [eα, eβ]
      rw [hm, reg_β_α_βsymm A hreg, hα_l w, reg_α_βsymm_β A hreg, hα_id]
    have hI1 : A.bracket y (A.beta (eα.symm t)) (A.alpha (A.alpha (eβ.symm u))) =
        ε (d + e) a • A.bracket (A.alpha u) y t := by
      have h := him (A.alpha_even hu); dsimp only [eβ] at h ⊢
      rwa [← reg_α_βsymm_comm A hreg u] at h
    have hI2 : A.bracket y (A.beta (eα.symm t)) (A.alpha (A.alpha (eβ.symm v))) =
        ε (d + e) b • A.bracket (A.alpha v) y t := by
      have h := him (A.alpha_even hv); dsimp only [eβ] at h ⊢
      rwa [← reg_α_βsymm_comm A hreg v] at h
    dsimp only [eα, eβ] at hI1 hI2 him; rw [hmove, hjac, hI1, hI2, him hx]
    have hmem : ε (d + e) b • A.bracket (A.alpha v) y t ∈ 𝒢 (b + d + e) := by
      rw [Units.smul_def]; exact Submodule.smul_mem _ _ (A.bracket_even (A.alpha_even hv) hy ht)
    rw [A.regular_skew_12 hreg (A.alpha_even (A.beta_even hu)) (A.beta_even hx) hmem]
    simp only [LinearMap.map_smul_of_tower, smul_add, smul_neg, smul_smul, sub_neg_eq_add,
      ε.map_add_left, ε.map_add_right,
      eps_swap_inv ε d a, eps_swap_inv ε d b, eps_swap_inv ε d c,
      eps_swap_inv ε e a, eps_swap_inv ε e b, eps_swap_inv ε e c,
      Units.smul_def, Units.val_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm, Units.mul_inv, units_inv_cancel_left, one_mul]
    module

/-- Representation map of `BiHomLie3ColorAlg.adRep`. -/
@[simp]
theorem BiHomLie3ColorAlg.adRep_rho (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) :
    (A.adRep hreg).rho = A.bracket := rfl

/-- First twisting map of `BiHomLie3ColorAlg.adRep`. -/
@[simp]
theorem BiHomLie3ColorAlg.adRep_alphaV (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) :
    (A.adRep hreg).alphaV = A.alpha := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.adRep`. -/
@[simp]
theorem BiHomLie3ColorAlg.adRep_betaV (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) :
    (A.adRep hreg).betaV = A.beta := rfl

private theorem zpow_isBiHomLie3ColorHom (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (r s : ℤ) : let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
    let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
    IsBiHomLie3ColorHom A A ((eα ^ r * eβ ^ s).toLinearMap) := by
  intro eα eβ
  have hcomm_eq : Commute eα eβ := by ext x; exact LinearMap.congr_fun hreg.comm x
  have hmap : ∀ (e : g ≃ₗ[R] g), IsEvenLinear 𝒢 𝒢 e.toLinearMap →
      (∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
        e (A.bracket x y z) = A.bracket (e x) (e y) (e z)) →
      ∀ n : ℤ, IsEvenLinear 𝒢 𝒢 (e ^ n).toLinearMap ∧
        (∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
          (e ^ n) (A.bracket x y z) = A.bracket ((e ^ n) x) ((e ^ n) y) ((e ^ n) z)) := by
    intro e he hbr n; refine ⟨he.zpow_of_linearEquiv n, ?_⟩
    have hpow : ∀ (k : ℕ) (f : g ≃ₗ[R] g), IsEvenLinear 𝒢 𝒢 f.toLinearMap →
        (∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
          f (A.bracket x y z) = A.bracket (f x) (f y) (f z)) →
        ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
          (f ^ k) (A.bracket x y z) = A.bracket ((f ^ k) x) ((f ^ k) y) ((f ^ k) z) := by
      intro k f hf hfb; induction k with
      | zero => intro _ _ _ _ _ _ _ _ _; rfl
      | succ m ih =>
        intro a b c x y z hx hy hz; rw [pow_succ, LinearEquiv.mul_eq_trans]
        change (f ^ m) (f (A.bracket x y z)) = _
        rw [hfb hx hy hz]; exact ih (hf hx) (hf hy) (hf hz)
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k e he hbr
    | negSucc k =>
      have hi_e : IsEvenLinear 𝒢 𝒢 e⁻¹.toLinearMap := he.symm_of_linearEquiv
      have hi_b : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
          e⁻¹ (A.bracket x y z) = A.bracket (e⁻¹ x) (e⁻¹ y) (e⁻¹ z) := by
        intro _ _ _ x y z hx hy hz; apply e.injective
        have hR : e (A.bracket (e⁻¹ x) (e⁻¹ y) (e⁻¹ z)) =
            A.bracket (e (e⁻¹ x)) (e (e⁻¹ y)) (e (e⁻¹ z)) := hbr (hi_e hx) (hi_e hy) (hi_e hz)
        have he_id : ∀ w, e (e⁻¹ w) = w := fun w ↦ e.apply_symm_apply w
        rw [he_id, hR, he_id, he_id, he_id]
      rw [zpow_negSucc, ← inv_pow]; exact hpow (k + 1) e⁻¹ hi_e hi_b
  have hr := hmap eα A.alpha_even hreg.alpha_bracket r
  have hs := hmap eβ A.beta_even hreg.beta_bracket s
  have hcα : Commute (eα ^ r * eβ ^ s) eα :=
    (Commute.zpow_left (rfl : Commute eα eα) r).mul_left (hcomm_eq.symm.zpow_left s)
  have hcβ : Commute (eα ^ r * eβ ^ s) eβ :=
    (hcomm_eq.zpow_left r).mul_left (Commute.zpow_left (rfl : Commute eβ eβ) s)
  refine ⟨hr.1.comp hs.1, LinearMap.ext fun x ↦ LinearEquiv.congr_fun hcα x,
    LinearMap.ext fun x ↦ LinearEquiv.congr_fun hcβ x, fun _ _ _ _ _ _ hx hy hz ↦ ?_⟩
  change (eα ^ r) ((eβ ^ s) (A.bracket _ _ _)) = _
  exact ((hr.2 (hs.1 hx) (hs.1 hy) (hs.1 hz)).symm.trans
    (congrArg (eα ^ r) (hs.2 hx hy hz).symm)).symm

/-- The `α^r β^s`-adjoint representation `ad_{r, s}` of a regular multiplicative $3$-BiHom-Lie
color algebra `A`, given by `ad_{r, s}(x, y)(z) = [α^r β^s(x), α^r β^s(y), z]`. -/
noncomputable def BiHomLie3ColorAlg.adTwist (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (r s : ℤ) : BiHomLie3Rep A 𝒢 :=
  (A.adRep hreg).comapHom (((LinearEquiv.ofBijective A.alpha hreg.alpha_bijective) ^ r *
    (LinearEquiv.ofBijective A.beta hreg.beta_bijective) ^ s).toLinearMap)
    (by exact zpow_isBiHomLie3ColorHom A hreg r s)

/-- Evaluation of `BiHomLie3ColorAlg.adTwist` at `x, y, z`. -/
@[simp, grind =]
theorem BiHomLie3ColorAlg.adTwist_apply (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (r s : ℤ) (x y z : g) : (A.adTwist hreg r s).rho x y z = A.bracket
      (((LinearEquiv.ofBijective A.alpha hreg.alpha_bijective) ^ r *
        (LinearEquiv.ofBijective A.beta hreg.beta_bijective) ^ s) x)
      (((LinearEquiv.ofBijective A.alpha hreg.alpha_bijective) ^ r *
        (LinearEquiv.ofBijective A.beta hreg.beta_bijective) ^ s) y) z := rfl

/-- First twisting map of `BiHomLie3ColorAlg.adTwist`. -/
@[simp]
theorem BiHomLie3ColorAlg.adTwist_alphaV (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (r s : ℤ) : (A.adTwist hreg r s).alphaV = A.alpha := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.adTwist`. -/
@[simp]
theorem BiHomLie3ColorAlg.adTwist_betaV (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (r s : ℤ) : (A.adTwist hreg r s).betaV = A.beta := rfl

/-- For `(r, s) = (0, 0)`, `adTwist` recovers `adRep`. -/
theorem BiHomLie3ColorAlg.adTwist_zero_zero (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
    (x y z : g) : (A.adTwist hreg 0 0).rho x y z = (A.adRep hreg).rho x y z := by
  rw [BiHomLie3ColorAlg.adTwist_apply]; simp [BiHomLie3ColorAlg.adRep]

end AdjointRepresentation

end Papers.arxiv_2411_01413
