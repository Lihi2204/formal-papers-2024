module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomAssocOperators
public import Papers.arxiv_2411_01413.BiHomLie3Operators
public import Papers.arxiv_2411_01413.BiHomPoisson3Defs

import PaperLib.Algebra.DirectSum.GradedExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representations and Semidirect Products of 3-BiHom-Poisson Color Algebras

Formalization of representations `(V, ρ, l, r, α_V, β_V)` of noncommutative `3`-BiHom-Poisson color
algebras, the bijective-`α, β_V` reformulation of the mixed representation identity, the regular
representation `(g, ad, L, R, α, β)`, the semidirect product `g ⊕ V` and its bidirectional
representation characterization theorem, and a counterexample showing why surjectivity of `α_V` is
needed on the semidirect converse from Section 3 of Othmen Ncib and Sergei Silvestrov
(`arXiv:2411.01413v1`). See `Papers.arxiv_2411_01413.BiHomPoisson3Operators` for the
regular-representation counterexample and Kupershmidt / Rota–Baxter operators.

## Main declarations

- `Papers.arxiv_2411_01413.NoncommBiHomPoisson3Rep` (`ext`, `toBimodule`, `toLie3Rep`,
  `rho_mul_equiv`, `rho_mul_of_equiv`, `regularRep`).
- `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg.semidirect`,
  `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg.semidirect_isMultiplicative`,
  `Papers.arxiv_2411_01413.NoncommBiHomPoisson3ColorAlg.semidirect_iff_rep`,
  `Papers.arxiv_2411_01413.counterexample_poisson3_semidirect_not_rep_without_alphaV_surj`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 3, lines 744–811):
  - `\label{repr-BiHom-colr-Poisson1}`–`\label{repr-BiHom-colr-Poisson3}` (lines 744–763):
    `NoncommBiHomPoisson3Rep` and `regularRep`.
  - `\label{equiv-repr-BiHom-colr-Poisson3}` (Remark, lines 764–770):
    `NoncommBiHomPoisson3Rep.rho_mul_equiv`, `NoncommBiHomPoisson3Rep.rho_mul_of_equiv`.
  - Semidirect Product Theorem (lines 772–811): `NoncommBiHomPoisson3ColorAlg.semidirect`,
    `NoncommBiHomPoisson3ColorAlg.semidirect_iff_rep`.

## Formalization notes

- **Statement discrepancy in `\eqref{repr-BiHom-colr-Poisson3}` (`main.tex` line 759) and
  `\eqref{equiv-repr-BiHom-colr-Poisson3}` (`main.tex` line 767)**: Line 759 writes the first
  right-hand term as `ε(x + y, z) r(αβ(z)) ρ(x, β²(y)) α_V β_V` (dropping `β` on `x` and adding an
  extra `β` on `y`), arising from line 788 where `crochet-direct-sum` was evaluated on `(β(x), 0)`
  as `ρ(x, α⁻¹β(z))` instead of `ρ(β(x), α⁻¹β(z))`. Both the regular representation
  `(g, ad, L, R, α, β)` invoked on line 822 and the semidirect-product characterization theorem
  (lines 772–811) require `ε(x + y, z) r(αβ(z)) ρ(β(x), β(y)) α_V β_V` (and
  `ε(x + y, z) r(β(z)) ρ(β(x), α⁻¹β(y)) α_V` in `\eqref{equiv-repr-BiHom-colr-Poisson3}`). When
  `β ≠ id`, the literal formula fails on the regular representation
  (`counterexample_literal_poisson3_rep_axiom3_regular_fails`). In addition, Definition (line 750)
  omits `β_V` from `(V, l, r, α_V)`, and proof lines 806, 808, and 841 write
  `ε(t, x + y)` / `ε(z, x + y)` in intermediate steps for non-symmetric `ε`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

private lemma eps_swap_inv_pois {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ε : CommutationFactor Γ R) (x y : Γ) : ε x y = (ε y x)⁻¹ :=
  (ε.inv_eq_swap y x).symm

private lemma units_inv_cancel_left_pois {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * ((u⁻¹ : Rˣ) * x) = x := by
  rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma alpha_symm_mem_pois {R Γ M : Type*} [CommRing R] [DecidableEq Γ]
    [AddCommGroup M] [Module R M] {ℳ : Γ → Submodule R M} [DirectSum.Decomposition ℳ]
    (f : M →ₗ[R] M) (hf : IsEvenLinear ℳ ℳ f) (hbij : Function.Bijective f)
    {a : Γ} {x : M} (hx : x ∈ ℳ a) : (LinearEquiv.ofBijective f hbij).symm x ∈ ℳ a :=
  hf.symm_of_linearEquiv (e := LinearEquiv.ofBijective f hbij) hx

/-! ### 1. Representations, equivalent mixed axiom, and regular representation -/

section Representations

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- A representation `(V, ρ, l, r, α_V, β_V)` of a noncommutative `3`-BiHom-Poisson color algebra
`P` on a `Γ`-graded module `𝒱`, combining a `BiHomAssocBimodule` and a `BiHomLie3Rep` sharing
`(α_V, β_V)` and satisfying the three Poisson representation compatibility identities (`main.tex`
lines 744–763, with the mathematically required `ρ(β(x), β(y))` in `rho_mul`). -/
structure NoncommBiHomPoisson3Rep {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (𝒱 : Γ → Submodule R V) where
  /-- Underlying bimodule `(V, l, r, α_V, β_V)` over `P.toBiHomAssoc`. -/
  toBimodule : BiHomAssocBimodule P.toBiHomAssoc V 𝒱
  /-- Underlying `3`-BiHom-Lie representation `(V, ρ, α_V, β_V)` of `P.toBiHomLie3`. -/
  toLie3Rep : BiHomLie3Rep P.toBiHomLie3 𝒱
  /-- Shared first twisting endomorphism `α_V`. -/
  alphaV_eq : toLie3Rep.alphaV = toBimodule.alphaV
  /-- Shared second twisting endomorphism `β_V`. -/
  betaV_eq : toLie3Rep.betaV = toBimodule.betaV
  /-- First compatibility identity `\eqref{repr-BiHom-colr-Poisson1}`:
  `ρ(αβ x, αβ y) ∘ l(z) = l({β x, β y, z}) ∘ β_V + ε(a + b, c) • l(β z) ∘ ρ(α x, α y)`. -/
  rho_l : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    (toLie3Rep.rho (P.alpha (P.beta x)) (P.alpha (P.beta y))).comp (toBimodule.l z) =
      (toBimodule.l (P.bracket (P.beta x) (P.beta y) z)).comp toBimodule.betaV +
        ε (a + b) c • (toBimodule.l (P.beta z)).comp (toLie3Rep.rho (P.alpha x) (P.alpha y))
  /-- Second compatibility identity `\eqref{repr-BiHom-colr-Poisson2}`:
  `ρ(αβ x, αβ y) ∘ r(z) = ε(a + b, c) • r(β z) ∘ ρ(β x, β y) + r({α x, α y, z}) ∘ β_V`. -/
  rho_r : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    (toLie3Rep.rho (P.alpha (P.beta x)) (P.alpha (P.beta y))).comp (toBimodule.r z) =
      ε (a + b) c • (toBimodule.r (P.beta z)).comp (toLie3Rep.rho (P.beta x) (P.beta y)) +
        (toBimodule.r (P.bracket (P.alpha x) (P.alpha y) z)).comp toBimodule.betaV
  /-- Third compatibility identity `\eqref{repr-BiHom-colr-Poisson3}` (repaired `ρ(β x, β y)`):
  `ρ(αβ x, μ(β y, β z)) ∘ α_V² ∘ β_V =
     ε(a + b, c) • r(αβ z) ∘ ρ(β x, β y) ∘ α_V ∘ β_V +
     ε(a, b) • l(αβ y) ∘ ρ(α x, β z) ∘ α_V²`. -/
  rho_mul : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    (toLie3Rep.rho (P.alpha (P.beta x)) (P.mul (P.beta y) (P.beta z))).comp
        ((toBimodule.alphaV.comp toBimodule.alphaV).comp toBimodule.betaV) =
      ε (a + b) c • (toBimodule.r (P.alpha (P.beta z))).comp
          ((toLie3Rep.rho (P.beta x) (P.beta y)).comp
            (toBimodule.alphaV.comp toBimodule.betaV)) +
        ε a b • (toBimodule.l (P.alpha (P.beta y))).comp
          ((toLie3Rep.rho (P.alpha x) (P.beta z)).comp
            (toBimodule.alphaV.comp toBimodule.alphaV))

namespace NoncommBiHomPoisson3Rep

variable {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V} {ε : CommutationFactor Γ R}

/-- Extensionality for `NoncommBiHomPoisson3Rep`. -/
@[ext]
theorem ext {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} {M₁ M₂ : NoncommBiHomPoisson3Rep P 𝒱}
    (hB : M₁.toBimodule = M₂.toBimodule) (hL : M₁.toLie3Rep = M₂.toLie3Rep) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hB; cases hL; rfl

/-- Equivalent form `\eqref{equiv-repr-BiHom-colr-Poisson3}` (`main.tex` Remark lines 764–770,
repaired) when `P.alpha` and `M.toBimodule.betaV` are bijective:
`ρ(αβ x, μ(α⁻¹β y, α⁻¹β z)) ∘ α_V² =
   ε(a + b, c) • r(β z) ∘ ρ(β x, α⁻¹β y) ∘ α_V +
   ε(a, b) • l(β y) ∘ ρ(α x, α⁻¹β z) ∘ α_V² ∘ β_V⁻¹`. -/
theorem rho_mul_equiv [DecidableEq Γ] [DirectSum.Decomposition 𝒢]
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hα : Function.Bijective P.alpha) (hβV : Function.Bijective M.toBimodule.betaV)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    let eα := LinearEquiv.ofBijective P.alpha hα
    let eβV := LinearEquiv.ofBijective M.toBimodule.betaV hβV
    (M.toLie3Rep.rho (P.alpha (P.beta x)) (P.mul (eα.symm (P.beta y)) (eα.symm (P.beta z)))).comp
        (M.toBimodule.alphaV.comp M.toBimodule.alphaV) =
      ε (a + b) c • (M.toBimodule.r (P.beta z)).comp
          ((M.toLie3Rep.rho (P.beta x) (eα.symm (P.beta y))).comp M.toBimodule.alphaV) +
        ε a b • (M.toBimodule.l (P.beta y)).comp
          ((M.toLie3Rep.rho (P.alpha x) (eα.symm (P.beta z))).comp
            ((M.toBimodule.alphaV.comp M.toBimodule.alphaV).comp eβV.symm.toLinearMap)) := by
  intro eα eβV
  have hα_eαs : ∀ s, P.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hβV_s : ∀ v, M.toBimodule.betaV (eβV.symm v) = v := fun v ↦ eβV.apply_symm_apply v
  have hβ_eαs : ∀ s, P.beta (eα.symm s) = eα.symm (P.beta s) := fun s ↦ by
    apply hα.1
    rw [P.alpha_beta_comm, hα_eαs, hα_eαs]
  have hm := M.rho_mul hx
    (alpha_symm_mem_pois P.alpha P.alpha_even hα hy)
    (alpha_symm_mem_pois P.alpha P.alpha_even hα hz)
  ext v
  have hv := LinearMap.congr_fun hm (eβV.symm v)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap] at hv ⊢
  rw [hβ_eαs y, hβ_eαs z, hα_eαs (P.beta y), hα_eαs (P.beta z), hβV_s v] at hv
  exact hv

/-- Converse of Remark `rho_mul_equiv`: when `P.alpha` and `β_V` are bijective, the equivalent
identity `\eqref{equiv-repr-BiHom-colr-Poisson3}` implies `rho_mul`. -/
theorem rho_mul_of_equiv {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε}
    (B : BiHomAssocBimodule P.toBiHomAssoc V 𝒱) (L : BiHomLie3Rep P.toBiHomLie3 𝒱)
    (hα : Function.Bijective P.alpha) (hβV : Function.Bijective B.betaV)
    (heq : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      let eα := LinearEquiv.ofBijective P.alpha hα
      let eβV := LinearEquiv.ofBijective B.betaV hβV
      (L.rho (P.alpha (P.beta x)) (P.mul (eα.symm (P.beta y)) (eα.symm (P.beta z)))).comp
          (B.alphaV.comp B.alphaV) =
        ε (a + b) c • (B.r (P.beta z)).comp
            ((L.rho (P.beta x) (eα.symm (P.beta y))).comp B.alphaV) +
          ε a b • (B.l (P.beta y)).comp
            ((L.rho (P.alpha x) (eα.symm (P.beta z))).comp
              ((B.alphaV.comp B.alphaV).comp eβV.symm.toLinearMap)))
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    (L.rho (P.alpha (P.beta x)) (P.mul (P.beta y) (P.beta z))).comp
        ((B.alphaV.comp B.alphaV).comp B.betaV) =
      ε (a + b) c • (B.r (P.alpha (P.beta z))).comp
          ((L.rho (P.beta x) (P.beta y)).comp (B.alphaV.comp B.betaV)) +
        ε a b • (B.l (P.alpha (P.beta y))).comp
          ((L.rho (P.alpha x) (P.beta z)).comp (B.alphaV.comp B.alphaV)) := by
  let eα := LinearEquiv.ofBijective P.alpha hα
  let eβV := LinearEquiv.ofBijective B.betaV hβV
  have hβ_α : ∀ s, eα.symm (P.beta (P.alpha s)) = P.beta s := fun s ↦ by
    rw [← P.alpha_beta_comm]; exact eα.symm_apply_apply (P.beta s)
  have hβV_ss : ∀ v, eβV.symm (B.betaV v) = v := fun v ↦ eβV.symm_apply_apply v
  have h := heq hx (P.alpha_even hy) (P.alpha_even hz)
  ext v
  have hv := LinearMap.congr_fun h (B.betaV v)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap] at hv ⊢
  dsimp only [eα, eβV] at hβ_α hβV_ss
  rw [hβ_α y, hβ_α z, ← P.alpha_beta_comm y, ← P.alpha_beta_comm z, hβV_ss] at hv
  exact hv

end NoncommBiHomPoisson3Rep

/-- The regular representation `(g, ad, L, R, α, β)` of a regular noncommutative
`3`-BiHom-Poisson color algebra `P` (`main.tex` line 822). -/
noncomputable def NoncommBiHomPoisson3ColorAlg.regularRep [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular) :
    NoncommBiHomPoisson3Rep P 𝒢 where
  toBimodule := BiHomAssocBimodule.regular P.toBiHomAssoc hreg.1.1
  toLie3Rep := P.toBiHomLie3.adRep ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩
  alphaV_eq := rfl
  betaV_eq := rfl
  rho_l a b c x y z hx hy hz := by
    rw [homogeneous_linearMap_ext 𝒢]; intro d t ht
    simp only [BiHomLie3ColorAlg.adRep_rho, BiHomAssocBimodule.regular_l,
      BiHomAssocBimodule.regular_betaV, NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    exact P.bihom_leibniz hx hy hz ht
  rho_r a b c x y z hx hy hz := by
    rw [homogeneous_linearMap_ext 𝒢]; intro d t ht
    simp only [BiHomLie3ColorAlg.adRep_rho, BiHomAssocBimodule.regular_r,
      BiHomAssocBimodule.regular_betaV, NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    have hbr_t : P.bracket (P.beta x) (P.beta y) t ∈ 𝒢 (a + b + d) :=
      P.bracket_even (P.beta_even hx) (P.beta_even hy) ht
    have hbr_z : P.bracket (P.alpha x) (P.alpha y) z ∈ 𝒢 (a + b + c) :=
      P.bracket_even (P.alpha_even hx) (P.alpha_even hy) hz
    rw [P.toBiHomAssoc.rightMulAction_of_mem hz ht,
      P.toBiHomAssoc.rightMulAction_of_mem (P.beta_even hz) hbr_t,
      P.toBiHomAssoc.rightMulAction_of_mem hbr_z (P.beta_even ht),
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul,
      LinearMap.map_smul_of_tower, P.bihom_leibniz hx hy ht hz]
    simp only [smul_add, smul_smul, ε.map_add_left, ε.map_add_right,
      eps_swap_inv_pois ε c a, eps_swap_inv_pois ε c b,
      Units.smul_def, Units.val_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm, units_inv_cancel_left_pois]
  rho_mul a b c x y z hx hy hz := by
    let hLreg : P.toBiHomLie3.IsRegular := ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩
    let eα := LinearEquiv.ofBijective P.alpha hreg.2.1
    let eβ := LinearEquiv.ofBijective P.beta hreg.2.2
    have hα_s : ∀ s, P.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hβ_s : ∀ s, P.beta (eβ.symm s) = s := fun s ↦ eβ.apply_symm_apply s
    rw [homogeneous_linearMap_ext 𝒢]; intro d t ht
    simp only [BiHomLie3ColorAlg.adRep_rho, BiHomAssocBimodule.regular_l,
      BiHomAssocBimodule.regular_r, BiHomAssocBimodule.regular_alphaV,
      BiHomAssocBimodule.regular_betaV, NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    have hmul_yz : P.mul (P.beta y) (P.beta z) ∈ 𝒢 (b + c) :=
      P.mul_even (P.beta_even hy) (P.beta_even hz)
    have hs1 := P.toBiHomLie3.regular_skew_23 hLreg
      (P.alpha_even (P.beta_even hx)) hmul_yz
      (P.alpha_even (P.alpha_even (P.beta_even ht)))
    dsimp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta] at hs1
    have heα_t : eα.symm (P.beta (P.alpha (P.alpha (P.beta t)))) =
        P.alpha (P.beta (P.beta t)) := by
      apply hreg.2.1.1
      rw [hα_s, ← P.alpha_beta_comm (P.alpha (P.beta t)), ← P.alpha_beta_comm (P.beta t)]
    have hmul_α : P.alpha (P.mul y z) = P.mul (P.alpha y) (P.alpha z) :=
      (hreg.1.1.mul_alpha hy hz).symm
    have hmul_β : P.beta (P.mul y z) = P.mul (P.beta y) (P.beta z) :=
      (hreg.1.1.mul_beta hy hz).symm
    have heβ_mul : P.alpha (eβ.symm (P.mul (P.beta y) (P.beta z))) =
        P.mul (P.alpha y) (P.alpha z) := by
      have hsymm : eβ.symm (P.mul (P.beta y) (P.beta z)) = P.mul y z := by
        apply hreg.2.2.1; rw [hβ_s, hmul_β]
      rw [hsymm, hmul_α]
    dsimp only [eα, eβ] at heα_t heβ_mul
    rw [heα_t, heβ_mul] at hs1
    have hleib := P.bihom_leibniz hx (P.beta_even ht) (P.alpha_even hy) (P.alpha_even hz)
    rw [P.alpha_beta_comm t] at hleib
    rw [hs1, hleib]
    have hk1 := P.toBiHomLie3.regular_skew_23 hLreg (P.beta_even hx)
      (P.beta_even (P.beta_even ht)) (P.alpha_even hy)
    dsimp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta] at hk1
    have hk1_a : (LinearEquiv.ofBijective P.alpha hreg.2.1).symm (P.beta (P.alpha y)) =
        P.beta y := by
      rw [← P.alpha_beta_comm]; exact (LinearEquiv.ofBijective P.alpha hreg.2.1).symm_apply_apply _
    have hk1_b : P.alpha ((LinearEquiv.ofBijective P.beta hreg.2.2).symm (P.beta (P.beta t))) =
        P.alpha (P.beta t) :=
      congrArg P.alpha ((LinearEquiv.ofBijective P.beta hreg.2.2).symm_apply_apply (P.beta t))
    rw [hk1_a, hk1_b] at hk1
    have hk2 := P.toBiHomLie3.regular_skew_23 hLreg (P.alpha_even hx)
      (P.alpha_even (P.beta_even ht)) (P.alpha_even hz)
    dsimp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta] at hk2
    have hk2_a : (LinearEquiv.ofBijective P.alpha hreg.2.1).symm (P.beta (P.alpha z)) =
        P.beta z := by
      rw [← P.alpha_beta_comm]; exact (LinearEquiv.ofBijective P.alpha hreg.2.1).symm_apply_apply _
    have hk2_b : P.alpha ((LinearEquiv.ofBijective P.beta hreg.2.2).symm (P.alpha (P.beta t))) =
        P.alpha (P.alpha t) := by
      rw [P.alpha_beta_comm t]
      exact congrArg P.alpha
        ((LinearEquiv.ofBijective P.beta hreg.2.2).symm_apply_apply (P.alpha t))
    rw [hk2_a, hk2_b] at hk2
    have hbr1 : P.bracket (P.beta x) (P.beta y) (P.alpha (P.beta t)) ∈ 𝒢 (a + b + d) :=
      P.bracket_even (P.beta_even hx) (P.beta_even hy) (P.alpha_even (P.beta_even ht))
    rw [P.toBiHomAssoc.rightMulAction_of_mem (P.alpha_even (P.beta_even hz)) hbr1,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul, ← P.alpha_beta_comm t,
      hk1, hk2, P.alpha_beta_comm z, P.alpha_beta_comm y]
    simp only [map_neg, LinearMap.neg_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      smul_add, smul_neg, neg_add, neg_neg, smul_smul, ε.map_add_left, ε.map_add_right,
      eps_swap_inv_pois ε c a, eps_swap_inv_pois ε c b,
      eps_swap_inv_pois ε d b, eps_swap_inv_pois ε d c,
      Units.smul_def, Units.val_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm, Units.mul_inv,
      units_inv_cancel_left_pois, one_mul]

end Representations

/-! ### 2. Semidirect product and bidirectional representation characterization (lines 772–811) -/

section Semidirect

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
  {ε : CommutationFactor Γ R}

/-- Semidirect product noncommutative `3`-BiHom-Poisson color algebra `g ⊕ V` associated to a
multiplicative noncommutative `3`-BiHom-Poisson color algebra `P` (with bijective `P.alpha`) and a
representation `M` (with bijective `β_V`) (`main.tex` Theorem lines 772–811). -/
noncomputable def NoncommBiHomPoisson3ColorAlg.semidirect
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hmult : P.IsMultiplicative) (hα : Function.Bijective P.alpha)
    (hβV : Function.Bijective M.toLie3Rep.betaV) :
    NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε :=
  NoncommBiHomPoisson3ColorAlg.ofAssocAndLie3
    (P.toBiHomAssoc.semidirect M.toBimodule)
    (P.toBiHomLie3.semidirect M.toLie3Rep hmult.2 hα hβV)
    (LinearMap.ext fun p ↦ Prod.ext rfl (LinearMap.congr_fun M.alphaV_eq p.2))
    (LinearMap.ext fun p ↦ Prod.ext rfl (LinearMap.congr_fun M.betaV_eq p.2))
    (fun a b c d p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄ ↦ by
      obtain ⟨x, u⟩ := p₁; obtain ⟨y, v⟩ := p₂; obtain ⟨z, w⟩ := p₃; obtain ⟨t, θ⟩ := p₄
      obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁
      obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
      obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
      obtain ⟨ht, hθ⟩ := mem_prodGrading_iff.mp hp₄
      have hBβV : Function.Bijective M.toBimodule.betaV := M.betaV_eq ▸ hβV
      have heq_α : M.toLie3Rep.alphaV = M.toBimodule.alphaV := M.alphaV_eq
      have heq_β : M.toLie3Rep.betaV = M.toBimodule.betaV := M.betaV_eq
      let eα := LinearEquiv.ofBijective P.alpha hα
      let eβV := LinearEquiv.ofBijective M.toLie3Rep.betaV hβV
      let eβVB := LinearEquiv.ofBijective M.toBimodule.betaV hBβV
      have hα_s : ∀ s, P.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
      have hmul_p : semidirectMul 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r (z, w) (t, θ) =
          (P.mul z t, M.toBimodule.l z θ + ε c d • M.toBimodule.r t w) :=
        semidirectMul_of_mem 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r hw ht
      have hmul_snd_mem : M.toBimodule.l z θ + ε c d • M.toBimodule.r t w ∈ 𝒱 (c + d) := by
        refine Submodule.add_mem _ (M.toBimodule.l_even hz hθ) ?_
        rw [Units.smul_def]
        exact Submodule.smul_mem _ _ (by rw [add_comm c d]; exact M.toBimodule.r_even ht hw)
      change semidirectBracket M.toLie3Rep hα hβV
          ((P.alpha.prodMap M.toBimodule.alphaV) ((P.beta.prodMap M.toBimodule.betaV) (x, u)))
          ((P.alpha.prodMap M.toBimodule.alphaV) ((P.beta.prodMap M.toBimodule.betaV) (y, v)))
          (semidirectMul 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r (z, w) (t, θ)) =
        semidirectMul 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r
            (semidirectBracket M.toLie3Rep hα hβV
              ((P.beta.prodMap M.toBimodule.betaV) (x, u))
              ((P.beta.prodMap M.toBimodule.betaV) (y, v)) (z, w))
            ((P.beta.prodMap M.toBimodule.betaV) (t, θ)) +
          ε (a + b) c • semidirectMul 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r
            ((P.beta.prodMap M.toBimodule.betaV) (z, w))
            (semidirectBracket M.toLie3Rep hα hβV
              ((P.alpha.prodMap M.toBimodule.alphaV) (x, u))
              ((P.alpha.prodMap M.toBimodule.alphaV) (y, v)) (t, θ))
      simp only [LinearMap.prodMap_apply]
      rw [hmul_p,
        semidirectBracket_of_mem M.toLie3Rep hα hβV
          (P.alpha_even (P.beta_even hx))
          (M.toBimodule.alphaV_even (M.toBimodule.betaV_even hu))
          (P.alpha_even (P.beta_even hy))
          (M.toBimodule.alphaV_even (M.toBimodule.betaV_even hv))
          (P.mul_even hz ht) hmul_snd_mem,
        semidirectBracket_of_mem M.toLie3Rep hα hβV
          (P.alpha_even hx) (M.toBimodule.alphaV_even hu)
          (P.alpha_even hy) (M.toBimodule.alphaV_even hv) ht hθ]
      have hbr_snd1_mem : (semidirectBracket M.toLie3Rep hα hβV
          (P.beta x, M.toBimodule.betaV u) (P.beta y, M.toBimodule.betaV v) (z, w)).2 ∈
            𝒱 (a + b + c) := by
        have hm := (P.toBiHomLie3.semidirect M.toLie3Rep hmult.2 hα hβV).bracket_even
          (mem_prodGrading_iff.mpr ⟨P.beta_even hx, M.toBimodule.betaV_even hu⟩)
          (mem_prodGrading_iff.mpr ⟨P.beta_even hy, M.toBimodule.betaV_even hv⟩)
          (mem_prodGrading_iff.mpr ⟨hz, hw⟩)
        exact (mem_prodGrading_iff.mp hm).2
      rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r
          hbr_snd1_mem (P.beta_even ht),
        semidirectMul_of_mem 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r
          (M.toBimodule.betaV_even hw)
          (show P.toBiHomLie3.bracket (P.alpha x) (P.alpha y) t ∈ 𝒢 (a + b + d) from
            P.bracket_even (P.alpha_even hx) (P.alpha_even hy) ht),
        semidirectBracket_of_mem M.toLie3Rep hα hβV
          (P.beta_even hx) (M.toBimodule.betaV_even hu)
          (P.beta_even hy) (M.toBimodule.betaV_even hv) hz hw]
      ext
      · exact P.bihom_leibniz hx hy hz ht
      · simp only [Prod.snd_add, Prod.smul_snd, NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
          NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
          NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta]
        have heα_mul : eα.symm (P.beta (P.mul z t)) =
            P.mul (eα.symm (P.beta z)) (eα.symm (P.beta t)) := by
          apply hα.1
          have hz_s := alpha_symm_mem_pois P.alpha P.alpha_even hα (P.beta_even hz)
          have ht_s := alpha_symm_mem_pois P.alpha P.alpha_even hα (P.beta_even ht)
          have hma : P.mul (P.alpha (eα.symm (P.beta z))) (P.alpha (eα.symm (P.beta t))) =
              P.alpha (P.mul (eα.symm (P.beta z)) (eα.symm (P.beta t))) :=
            hmult.1.mul_alpha hz_s ht_s
          have hmb : P.mul (P.beta z) (P.beta t) = P.beta (P.mul z t) := hmult.1.mul_beta hz ht
          rw [hα_s, ← hma, hα_s, hα_s, hmb]
        have heβV_id : ∀ s, eβV.symm (M.toBimodule.betaV s) = s := fun s ↦ by
          rw [← heq_β]; exact eβV.symm_apply_apply s
        have heβV_α : ∀ s, M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.alphaV s)) =
            M.toBimodule.alphaV (M.toBimodule.alphaV (eβVB.symm s)) := fun s ↦ by
          have hsymm_eq : ∀ q, eβV.symm q = eβVB.symm q := fun q ↦ by
            apply hBβV.1
            have h1 : M.toLie3Rep.betaV (eβV.symm q) = q := eβV.apply_symm_apply q
            have h2 : M.toBimodule.betaV (eβVB.symm q) = q := eβVB.apply_symm_apply q
            have h1' : M.toBimodule.betaV (eβV.symm q) = q := by rw [← heq_β]; exact h1
            rw [h1', h2]
          have hcomm_symm : eβVB.symm (M.toBimodule.alphaV s) =
              M.toBimodule.alphaV (eβVB.symm s) := by
            apply hBβV.1
            have h2 : ∀ r, M.toBimodule.betaV (eβVB.symm r) = r := eβVB.apply_symm_apply
            rw [h2, ← M.toBimodule.alphaV_betaV_comm, h2]
          rw [heq_α, hsymm_eq, hcomm_symm]
        have hl_eq := LinearMap.congr_fun (M.rho_l hx hy hz) θ
        have hr_eq := LinearMap.congr_fun (M.rho_r hx hy ht) w
        have hmv := LinearMap.congr_fun (M.rho_mul_equiv hα hBβV hx hz ht) v
        have hmu := LinearMap.congr_fun (M.rho_mul_equiv hα hBβV hy hz ht) u
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearEquiv.coe_toLinearMap] at hl_eq hr_eq hmv hmu
        dsimp only [eα, eβV, eβVB] at heα_mul heβV_id heβV_α hmv hmu
        change (M.toLie3Rep.rho (P.alpha (P.beta x)) (P.alpha (P.beta y)))
              (M.toBimodule.l z θ + ε.toFun c d • M.toBimodule.r t w) -
            ε.toFun b (c + d) •
              (M.toLie3Rep.rho (P.alpha (P.beta x)) (eα.symm (P.beta (P.mul z t))))
                (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.alphaV (M.toBimodule.betaV v)))) +
            ε.toFun a (b + (c + d)) •
              (M.toLie3Rep.rho (P.alpha (P.beta y)) (eα.symm (P.beta (P.mul z t))))
                (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.alphaV (M.toBimodule.betaV u)))) =
          M.toBimodule.l (P.bracket (P.beta x) (P.beta y) z) (M.toBimodule.betaV θ) +
            ε.toFun (a + b + c) d •
              (M.toBimodule.r (P.beta t))
                ((M.toLie3Rep.rho (P.beta x) (P.beta y)) w -
                  ε.toFun b c • (M.toLie3Rep.rho (P.beta x) (eα.symm (P.beta z)))
                    (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.betaV v))) +
                  ε.toFun a (b + c) • (M.toLie3Rep.rho (P.beta y) (eα.symm (P.beta z)))
                    (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.betaV u)))) +
          ε.toFun (a + b) c •
            (M.toBimodule.l (P.beta z)
                ((M.toLie3Rep.rho (P.alpha x) (P.alpha y)) θ -
                  ε.toFun b d • (M.toLie3Rep.rho (P.alpha x) (eα.symm (P.beta t)))
                    (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.alphaV v))) +
                  ε.toFun a (b + d) • (M.toLie3Rep.rho (P.alpha y) (eα.symm (P.beta t)))
                    (M.toLie3Rep.alphaV (eβV.symm (M.toBimodule.alphaV u)))) +
              ε.toFun c (a + b + d) • (M.toBimodule.r (P.bracket (P.alpha x) (P.alpha y) t))
                (M.toBimodule.betaV w))
        have heβVB_comm : ∀ s, eβVB.symm (M.toBimodule.betaV s) = s := eβVB.symm_apply_apply
        rw [heβV_α (M.toBimodule.betaV v), heβV_α (M.toBimodule.betaV u),
          heβV_α v, heβV_α u, heβVB_comm v, heβVB_comm u,
          heβV_id v, heβV_id u, heq_α, heα_mul]
        simp only [map_add, map_sub, LinearMap.map_smul_of_tower]
        rw [hl_eq, hr_eq, hmv, hmu]
        simp only [smul_add, smul_sub, smul_smul, ε.map_add_left, ε.map_add_right,
          eps_swap_inv_pois ε c a, eps_swap_inv_pois ε c b, Units.smul_def, Units.val_mul]
        simp only [mul_assoc, mul_left_comm, mul_comm, units_inv_cancel_left_pois]
        module)

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.semidirect_mul
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hmult : P.IsMultiplicative) (hα : Function.Bijective P.alpha)
    (hβV : Function.Bijective M.toLie3Rep.betaV) :
    (P.semidirect M hmult hα hβV).mul =
      semidirectMul 𝒢 𝒱 ε P.mul M.toBimodule.l M.toBimodule.r := rfl

@[simp]
theorem NoncommBiHomPoisson3ColorAlg.semidirect_bracket
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hmult : P.IsMultiplicative) (hα : Function.Bijective P.alpha)
    (hβV : Function.Bijective M.toLie3Rep.betaV) :
    (P.semidirect M hmult hα hβV).bracket = semidirectBracket M.toLie3Rep hα hβV := rfl

/-- `P.semidirect M hmult hα hβV` is multiplicative. -/
theorem NoncommBiHomPoisson3ColorAlg.semidirect_isMultiplicative
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hmult : P.IsMultiplicative) (hα : Function.Bijective P.alpha)
    (hβV : Function.Bijective M.toLie3Rep.betaV) :
    (P.semidirect M hmult hα hβV).IsMultiplicative := by
  have h1 := P.toBiHomAssoc.semidirect_isMultiplicative M.toBimodule hmult.1
  have h2 := P.toBiHomLie3.semidirect_isMultiplicative M.toLie3Rep hmult.2 hα hβV
  refine ⟨h1, ?_⟩
  have heq : (P.semidirect M hmult hα hβV).toBiHomLie3 =
      P.toBiHomLie3.semidirect M.toLie3Rep hmult.2 hα hβV :=
    BiHomLie3ColorAlg.ext rfl
      (LinearMap.ext fun p ↦ Prod.ext rfl (LinearMap.congr_fun M.alphaV_eq p.2).symm)
      (LinearMap.ext fun p ↦ Prod.ext rfl (LinearMap.congr_fun M.betaV_eq p.2).symm)
  rwa [heq]

private lemma semidirect_iff_rep_rho_alpha
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (hα : Function.Bijective P.alpha)
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} {αV βV : V →ₗ[R] V}
    (hαV_even : IsEvenLinear 𝒱 𝒱 αV) (hβV : Function.Bijective βV)
    {S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε}
    (hSbr : S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV)
    (hSα : S.alpha = P.alpha.prodMap αV) (hSmult : S.IsMultiplicative)
    {a b : Γ} {u v : g} (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) :
    (ρ (P.alpha u) (P.alpha v)).comp αV = αV.comp (ρ u v) := by
  have hSα_pt : ∀ x q, S.alpha (x, q) = (P.alpha x, αV q) := fun x q ↦ by rw [hSα]; rfl
  rw [homogeneous_linearMap_ext 𝒱]; intro c w hw
  have hα_br := congrArg Prod.snd <| hSmult.2.alpha_bracket
    (mem_prodGrading_iff.mpr ⟨hu, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hv, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hw⟩)
  change (S.alpha (S.bracket (u, 0) (v, 0) (0, w))).2 =
    (S.bracket (S.alpha (u, 0)) (S.alpha (v, 0)) (S.alpha (0, w))).2 at hα_br
  simp only [hSα_pt, map_zero, hSbr] at hα_br
  rw [semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
        hu (Submodule.zero_mem _) hv (Submodule.zero_mem _) (Submodule.zero_mem _) hw,
      semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
        (P.alpha_even hu) (Submodule.zero_mem _) (P.alpha_even hv) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hαV_even hw)] at hα_br
  simp only [map_zero, smul_zero, sub_zero, add_zero, LinearMap.comp_apply] at hα_br ⊢
  exact hα_br.symm

private lemma semidirect_iff_rep_rho_beta
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (hα : Function.Bijective P.alpha)
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} {αV βV : V →ₗ[R] V}
    (hβV_even : IsEvenLinear 𝒱 𝒱 βV) (hβV : Function.Bijective βV)
    {S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε}
    (hSbr : S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV)
    (hSβ : S.beta = P.beta.prodMap βV) (hSmult : S.IsMultiplicative)
    {a b : Γ} {u v : g} (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) :
    (ρ (P.beta u) (P.beta v)).comp βV = βV.comp (ρ u v) := by
  have hSβ_pt : ∀ x q, S.beta (x, q) = (P.beta x, βV q) := fun x q ↦ by rw [hSβ]; rfl
  rw [homogeneous_linearMap_ext 𝒱]; intro c w hw
  have hβ_br := congrArg Prod.snd <| hSmult.2.beta_bracket
    (mem_prodGrading_iff.mpr ⟨hu, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hv, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hw⟩)
  change (S.beta (S.bracket (u, 0) (v, 0) (0, w))).2 =
    (S.bracket (S.beta (u, 0)) (S.beta (v, 0)) (S.beta (0, w))).2 at hβ_br
  simp only [hSβ_pt, map_zero, hSbr] at hβ_br
  rw [semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
        hu (Submodule.zero_mem _) hv (Submodule.zero_mem _) (Submodule.zero_mem _) hw,
      semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
        (P.beta_even hu) (Submodule.zero_mem _) (P.beta_even hv) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hβV_even hw)] at hβ_br
  simp only [map_zero, smul_zero, sub_zero, add_zero, LinearMap.comp_apply] at hβ_br ⊢
  exact hβ_br.symm

private lemma semidirect_iff_rep_rho_comp
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (hmult : P.IsMultiplicative)
    (hα : Function.Bijective P.alpha)
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} {αV βV : V →ₗ[R] V}
    (hρ_even : IsEvenBilinearEnd 𝒢 𝒱 ρ)
    (hρ_skew : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → ρ x y = -(ε a b • ρ y x))
    (hαV_even : IsEvenLinear 𝒱 𝒱 αV) (hβV_even : IsEvenLinear 𝒱 𝒱 βV)
    (hcommV_pt : ∀ s : V, αV (βV s) = βV (αV s))
    (hαV_surj : Function.Surjective αV) (hβV : Function.Bijective βV)
    {S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε}
    (hSbr : S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV)
    (hSα : S.alpha = P.alpha.prodMap αV) (hSβ : S.beta = P.beta.prodMap βV)
    (h_rho_beta_pt : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → ∀ s,
      ρ (P.beta u) (P.beta v) (βV s) = βV (ρ u v s))
    {a b c d : Γ} {u v x y : g}
    (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (hx : x ∈ 𝒢 c) (hy : y ∈ 𝒢 d) :
    (ρ (P.alpha (P.beta u)) (P.alpha (P.beta v))).comp (ρ x y) =
      ε (a + b) (c + d) • (ρ (P.beta x) (P.beta y)).comp (ρ (P.alpha u) (P.alpha v)) +
        (ρ (P.bracket (P.beta u) (P.beta v) x) (P.beta y)).comp βV +
        ε (a + b) c • (ρ (P.beta x) (P.bracket (P.beta u) (P.beta v) y)).comp βV := by
  let eα := LinearEquiv.ofBijective P.alpha hα
  let eβV := LinearEquiv.ofBijective βV hβV
  have heα_αβ : ∀ s : g, eα.symm (P.beta (P.alpha s)) = P.beta s := fun s ↦ by
    rw [← P.alpha_beta_comm]; exact eα.symm_apply_apply (P.beta s)
  have heβV_id : ∀ s : V, eβV.symm (βV s) = s := fun s ↦ eβV.symm_apply_apply s
  have hSα_pt : ∀ p q, S.alpha (p, q) = (P.alpha p, αV q) := fun p q ↦ by rw [hSα]; rfl
  have hSβ_pt : ∀ p q, S.beta (p, q) = (P.beta p, βV q) := fun p q ↦ by rw [hSβ]; rfl
  have hSbr_of_mem : ∀ ⦃a' b' c' : Γ⦄ ⦃x' y' z' : g⦄ ⦃u' v' w' : V⦄,
      x' ∈ 𝒢 a' → u' ∈ 𝒱 a' → y' ∈ 𝒢 b' → v' ∈ 𝒱 b' → z' ∈ 𝒢 c' → w' ∈ 𝒱 c' →
      S.bracket (x', u') (y', v') (z', w') = (P.bracket x' y' z',
        ρ x' y' w' - ε b' c' • ρ x' (eα.symm (P.beta z')) (αV (eβV.symm v')) +
          ε a' (b' + c') • ρ y' (eα.symm (P.beta z')) (αV (eβV.symm u'))) := by
    intro a' b' c' x' y' z' u' v' w' hx' hu' hy' hv' hz' hw'
    rw [hSbr]
    exact semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
      hx' hu' hy' hv' hz' hw'
  have h_rho_skew_pt : ∀ ⦃a' b' : Γ⦄ ⦃u' v' : g⦄, u' ∈ 𝒢 a' → v' ∈ 𝒢 b' → ∀ s,
      ρ u' v' s = -(ε a' b' • ρ v' u' s) := fun _ _ _ _ hu' hv' s ↦ by
    simpa only [LinearMap.neg_apply, LinearMap.smul_apply] using
      LinearMap.congr_fun (hρ_skew hu' hv') s
  rw [homogeneous_linearMap_ext 𝒱]; intro e z hz
  obtain ⟨w, hw, rfl⟩ := hαV_even.surjective_on_piece hαV_surj e z hz
  apply hβV.1
  have hJ := congrArg Prod.snd <| S.bihom_jacobi
    (mem_prodGrading_iff.mpr ⟨P.alpha_even hu, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨P.alpha_even hv, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hβV_even hw⟩)
  have hi1 : S.bracket (S.beta (x, 0)) (S.beta (y, 0)) (S.alpha (0, βV w)) =
      (0, βV (ρ x y (αV w))) := by
    simp only [hSβ_pt, hSα_pt, map_zero]
    rw [hSbr_of_mem (P.beta_even hx) (Submodule.zero_mem _) (P.beta_even hy)
        (Submodule.zero_mem _) (Submodule.zero_mem _) (hαV_even (hβV_even hw))]
    simp only [map_zero, smul_zero, sub_zero, add_zero, hcommV_pt, h_rho_beta_pt hx hy]
  have hi_g : ∀ ⦃p : Γ⦄ ⦃q : g⦄, q ∈ 𝒢 p →
      S.bracket (S.beta (P.alpha u, 0)) (S.beta (P.alpha v, 0)) (S.alpha (q, 0)) =
        (P.alpha (P.bracket (P.beta u) (P.beta v) q), 0) := by
    intro p q hq
    simp only [hSβ_pt, hSα_pt, map_zero]
    rw [hSbr_of_mem (P.beta_even (P.alpha_even hu)) (Submodule.zero_mem _)
        (P.beta_even (P.alpha_even hv)) (Submodule.zero_mem _)
        (P.alpha_even hq) (Submodule.zero_mem _)]
    simp only [map_zero, smul_zero, sub_zero, add_zero, ← P.alpha_beta_comm]
    exact Prod.ext (hmult.2.alpha_bracket (P.beta_even hu) (P.beta_even hv) hq).symm rfl
  have hi_end : S.bracket (S.beta (P.alpha u, 0)) (S.beta (P.alpha v, 0))
      (S.alpha (0, βV w)) = (0, βV (ρ (P.alpha u) (P.alpha v) (αV w))) := by
    simp only [hSβ_pt, hSα_pt, map_zero]
    rw [hSbr_of_mem (P.beta_even (P.alpha_even hu)) (Submodule.zero_mem _)
        (P.beta_even (P.alpha_even hv)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hαV_even (hβV_even hw))]
    simp only [map_zero, smul_zero, sub_zero, add_zero, hcommV_pt,
      h_rho_beta_pt (P.alpha_even hu) (P.alpha_even hv)]
  rw [hi1, hi_g hx, hi_g hy, hi_end] at hJ
  simp only [hSβ_pt, map_zero] at hJ
  have hbr_x : P.bracket (P.beta u) (P.beta v) x ∈ 𝒢 (a + b + c) :=
    P.bracket_even (P.beta_even hu) (P.beta_even hv) hx
  have hbr_y : P.bracket (P.beta u) (P.beta v) y ∈ 𝒢 (a + b + d) :=
    P.bracket_even (P.beta_even hu) (P.beta_even hv) hy
  rw [hSbr_of_mem (P.beta_even (P.beta_even (P.alpha_even hu))) (Submodule.zero_mem _)
        (P.beta_even (P.beta_even (P.alpha_even hv))) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hβV_even (hρ_even hx hy (hαV_even hw))),
      hSbr_of_mem (P.beta_even (P.beta_even hy)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hβV_even (hβV_even (hβV_even hw)))
        (P.alpha_even hbr_x) (Submodule.zero_mem _),
      hSbr_of_mem (P.beta_even (P.beta_even hx)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hβV_even (hβV_even (hβV_even hw)))
        (P.alpha_even hbr_y) (Submodule.zero_mem _),
      hSbr_of_mem (P.beta_even (P.beta_even hx)) (Submodule.zero_mem _)
        (P.beta_even (P.beta_even hy)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) (hβV_even (hρ_even (P.alpha_even hu)
          (P.alpha_even hv) (hαV_even hw)))] at hJ
  dsimp only [eα, eβV] at heα_αβ heβV_id hJ
  simp only [heα_αβ, heβV_id, hcommV_pt] at hJ
  rw [← P.alpha_beta_comm u, ← P.alpha_beta_comm v,
    h_rho_beta_pt (P.alpha_even (P.beta_even hu)) (P.alpha_even (P.beta_even hv)),
    h_rho_beta_pt (P.beta_even hx) (P.beta_even hy),
    h_rho_skew_pt (P.beta_even (P.beta_even hy)) (P.beta_even hbr_x),
    h_rho_beta_pt hbr_x (P.beta_even hy),
    h_rho_beta_pt (P.beta_even hx) hbr_y] at hJ
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, map_zero,
    zero_sub, smul_add, smul_neg, smul_zero, add_zero, sub_zero,
    sub_neg_eq_add, smul_smul] at hJ
  have hc1 : ε (a + b + c) (d + e) * (ε e (a + b + c) * ε d (a + b + c)) = 1 := by
    apply Additive.ofMul.injective
    rw [ε.map_add_right, eps_swap_inv_pois ε e, eps_swap_inv_pois ε d]
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  have hc2 : (ε (a + b) (c + e) * ε d e) * ε e (a + b + d) = ε (a + b) c := by
    apply Additive.ofMul.injective
    rw [ε.map_add_right (a + b) c e, ε.map_add_right e (a + b) d,
      eps_swap_inv_pois ε e (a + b), eps_swap_inv_pois ε e d]
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [hc1, one_smul, hc2] at hJ
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, LinearMap.map_smul_of_tower, Units.smul_def, zero_add] at hJ ⊢
  rw [hJ]
  module

private lemma semidirect_iff_rep_rho_bracket
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (hmult : P.IsMultiplicative)
    (hα : Function.Bijective P.alpha)
    {ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V)} {αV βV : V →ₗ[R] V}
    (hρ_even : IsEvenBilinearEnd 𝒢 𝒱 ρ)
    (hρ_skew : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → ρ x y = -(ε a b • ρ y x))
    (hαV_even : IsEvenLinear 𝒱 𝒱 αV) (hβV_even : IsEvenLinear 𝒱 𝒱 βV)
    (hcommV_pt : ∀ s : V, αV (βV s) = βV (αV s))
    (hαV_surj : Function.Surjective αV) (hβV : Function.Bijective βV)
    {S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε}
    (hSbr : S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV)
    (hSα : S.alpha = P.alpha.prodMap αV) (hSβ : S.beta = P.beta.prodMap βV)
    (h_rho_beta_pt : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → ∀ s,
      ρ (P.beta u) (P.beta v) (βV s) = βV (ρ u v s))
    {a b c d : Γ} {u v x y : g}
    (hu : u ∈ 𝒢 a) (hv : v ∈ 𝒢 b) (hx : x ∈ 𝒢 c) (hy : y ∈ 𝒢 d) :
    (ρ (P.bracket (P.beta u) (P.beta v) x) (P.beta y)).comp βV =
      ε a (b + c) • (ρ (P.alpha (P.beta v)) (P.beta x)).comp (ρ (P.alpha u) y) +
        ε (a + b) c • (ρ (P.beta x) (P.alpha (P.beta u))).comp (ρ (P.alpha v) y) +
        (ρ (P.alpha (P.beta u)) (P.alpha (P.beta v))).comp (ρ x y) := by
  let eα := LinearEquiv.ofBijective P.alpha hα
  let eβV := LinearEquiv.ofBijective βV hβV
  have heα_αβ : ∀ s : g, eα.symm (P.beta (P.alpha s)) = P.beta s := fun s ↦ by
    rw [← P.alpha_beta_comm]; exact eα.symm_apply_apply (P.beta s)
  have heβV_id : ∀ s : V, eβV.symm (βV s) = s := fun s ↦ eβV.symm_apply_apply s
  have hSα_pt : ∀ p q, S.alpha (p, q) = (P.alpha p, αV q) := fun p q ↦ by rw [hSα]; rfl
  have hSβ_pt : ∀ p q, S.beta (p, q) = (P.beta p, βV q) := fun p q ↦ by rw [hSβ]; rfl
  have hSbr_of_mem : ∀ ⦃a' b' c' : Γ⦄ ⦃x' y' z' : g⦄ ⦃u' v' w' : V⦄,
      x' ∈ 𝒢 a' → u' ∈ 𝒱 a' → y' ∈ 𝒢 b' → v' ∈ 𝒱 b' → z' ∈ 𝒢 c' → w' ∈ 𝒱 c' →
      S.bracket (x', u') (y', v') (z', w') = (P.bracket x' y' z',
        ρ x' y' w' - ε b' c' • ρ x' (eα.symm (P.beta z')) (αV (eβV.symm v')) +
          ε a' (b' + c') • ρ y' (eα.symm (P.beta z')) (αV (eβV.symm u'))) := by
    intro a' b' c' x' y' z' u' v' w' hx' hu' hy' hv' hz' hw'
    rw [hSbr]
    exact semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
      hx' hu' hy' hv' hz' hw'
  have h_rho_skew_pt : ∀ ⦃a' b' : Γ⦄ ⦃u' v' : g⦄, u' ∈ 𝒢 a' → v' ∈ 𝒢 b' → ∀ s,
      ρ u' v' s = -(ε a' b' • ρ v' u' s) := fun _ _ _ _ hu' hv' s ↦ by
    simpa only [LinearMap.neg_apply, LinearMap.smul_apply] using
      LinearMap.congr_fun (hρ_skew hu' hv') s
  rw [homogeneous_linearMap_ext 𝒱]; intro e z hz
  obtain ⟨w, hw, rfl⟩ := hαV_even.surjective_on_piece hαV_surj e z hz
  apply hβV.1
  have hJ := congrArg Prod.snd <| S.bihom_jacobi
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hβV_even hw⟩)
    (mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨P.alpha_even hu, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨P.alpha_even hv, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
  have hi_l : S.bracket (S.beta (P.alpha u, 0)) (S.beta (P.alpha v, 0)) (S.alpha (x, 0)) =
      (P.alpha (P.bracket (P.beta u) (P.beta v) x), 0) := by
    simp only [hSβ_pt, hSα_pt, map_zero]
    rw [hSbr_of_mem (P.beta_even (P.alpha_even hu)) (Submodule.zero_mem _)
        (P.beta_even (P.alpha_even hv)) (Submodule.zero_mem _)
        (P.alpha_even hx) (Submodule.zero_mem _)]
    simp only [map_zero, smul_zero, sub_zero, add_zero, ← P.alpha_beta_comm]
    exact Prod.ext (hmult.2.alpha_bracket (P.beta_even hu) (P.beta_even hv) hx).symm rfl
  have hi_r : ∀ ⦃p : Γ⦄ ⦃q : g⦄, q ∈ 𝒢 p →
      S.bracket (S.beta (0, βV w)) (S.beta (y, 0)) (S.alpha (q, 0)) =
        (0, -(ε e (d + p) • ε d p • βV (ρ q y (αV w)))) := by
    intro p q hq
    simp only [hSβ_pt, hSα_pt, map_zero]
    rw [hSbr_of_mem (Submodule.zero_mem _) (hβV_even (hβV_even hw))
        (P.beta_even hy) (Submodule.zero_mem _) (P.alpha_even hq) (Submodule.zero_mem _)]
    dsimp only [eα, eβV] at heα_αβ heβV_id
    simp only [map_zero, LinearMap.zero_apply, smul_zero, neg_zero, zero_sub, zero_add]
    rw [heα_αβ, heβV_id, hcommV_pt, h_rho_skew_pt (P.beta_even hy) (P.beta_even hq),
      h_rho_beta_pt hq hy]
    simp only [smul_neg]
  rw [hi_l, hi_r (P.alpha_even hu), hi_r (P.alpha_even hv), hi_r hx] at hJ
  simp only [hSβ_pt, map_zero] at hJ
  have hbr_x : P.bracket (P.beta u) (P.beta v) x ∈ 𝒢 (a + b + c) :=
    P.bracket_even (P.beta_even hu) (P.beta_even hv) hx
  have hw_ua : -(ε e (d + a) • ε d a • βV (ρ (P.alpha u) y (αV w))) ∈ 𝒱 (a + d + e) := by
    rw [Units.smul_def, Units.smul_def]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hβV_even (hρ_even (P.alpha_even hu) hy (hαV_even hw)))))
  have hw_va : -(ε e (d + b) • ε d b • βV (ρ (P.alpha v) y (αV w))) ∈ 𝒱 (b + d + e) := by
    rw [Units.smul_def, Units.smul_def]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hβV_even (hρ_even (P.alpha_even hv) hy (hαV_even hw)))))
  have hw_xy : -(ε e (d + c) • ε d c • βV (ρ x y (αV w))) ∈ 𝒱 (c + d + e) := by
    rw [Units.smul_def, Units.smul_def]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hβV_even (hρ_even hx hy (hαV_even hw)))))
  rw [hSbr_of_mem (Submodule.zero_mem _) (hβV_even (hβV_even (hβV_even hw)))
        (P.beta_even (P.beta_even hy)) (Submodule.zero_mem _)
        (P.alpha_even hbr_x) (Submodule.zero_mem _),
      hSbr_of_mem (P.beta_even (P.beta_even (P.alpha_even hv))) (Submodule.zero_mem _)
        (P.beta_even (P.beta_even hx)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) hw_ua,
      hSbr_of_mem (P.beta_even (P.beta_even (P.alpha_even hu))) (Submodule.zero_mem _)
        (P.beta_even (P.beta_even hx)) (Submodule.zero_mem _)
        (Submodule.zero_mem _) hw_va,
      hSbr_of_mem (P.beta_even (P.beta_even (P.alpha_even hu))) (Submodule.zero_mem _)
        (P.beta_even (P.beta_even (P.alpha_even hv))) (Submodule.zero_mem _)
        (Submodule.zero_mem _) hw_xy] at hJ
  dsimp only [eα, eβV] at heα_αβ heβV_id hJ
  simp only [heα_αβ, heβV_id, hcommV_pt] at hJ
  rw [← P.alpha_beta_comm u, ← P.alpha_beta_comm v] at hJ
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, map_zero, map_neg,
    LinearMap.map_smul_of_tower] at hJ
  rw [h_rho_skew_pt (P.beta_even (P.beta_even hy)) (P.beta_even hbr_x),
    h_rho_beta_pt hbr_x (P.beta_even hy),
    h_rho_beta_pt (P.alpha_even (P.beta_even hv)) (P.beta_even hx),
    h_rho_beta_pt (P.alpha_even (P.beta_even hu)) (P.beta_even hx),
    h_rho_skew_pt (P.alpha_even (P.beta_even hu)) (P.beta_even hx),
    h_rho_beta_pt (P.alpha_even (P.beta_even hu)) (P.alpha_even (P.beta_even hv))] at hJ
  have hJ' := congrArg (fun m ↦ (ε (d + a + b + c) e * ε (a + b + c) d) • m) hJ
  simp only [map_neg, LinearMap.map_smul_of_tower, smul_add, smul_sub, smul_neg,
    smul_zero, add_zero, sub_zero, zero_add, neg_neg, smul_smul] at hJ'
  have hb0 :
      (ε (d + a + b + c) e * ε (a + b + c) d) *
        (ε e (d + (a + b + c)) * ε d (a + b + c)) = 1 := by
    apply Additive.ofMul.injective
    rw [show d + (a + b + c) = d + a + b + c by abel,
      eps_swap_inv_pois ε e, eps_swap_inv_pois ε d]
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  have hb1 :
      (ε (d + a + b + c) e * ε (a + b + c) d) *
        (ε (e + d + a) (b + c) * (ε e (d + a) * ε d a)) = ε a (b + c) := by
    apply Additive.ofMul.injective
    simp only [ε.map_add_left, ε.map_add_right]
    rw [eps_swap_inv_pois ε e d, eps_swap_inv_pois ε e a, eps_swap_inv_pois ε d a,
      eps_swap_inv_pois ε e b, eps_swap_inv_pois ε e c,
      eps_swap_inv_pois ε d b, eps_swap_inv_pois ε d c]
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hb2 :
      (ε (d + a + b + c) e * ε (a + b + c) d) *
        (ε (e + d) (a + c) * ε b c * (ε e (d + b) * (ε d b * ε a c))) =
      ε (a + b) c := by
    apply Additive.ofMul.injective
    simp only [ε.map_add_left, ε.map_add_right]
    rw [eps_swap_inv_pois ε e a, eps_swap_inv_pois ε e c, eps_swap_inv_pois ε d a,
      eps_swap_inv_pois ε d c, eps_swap_inv_pois ε e d, eps_swap_inv_pois ε e b,
      eps_swap_inv_pois ε d b]
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hb3 :
      (ε (d + a + b + c) e * ε (a + b + c) d) *
        (ε (e + d) (a + b) * (ε e (d + c) * ε d c)) = 1 := by
    apply Additive.ofMul.injective
    simp only [ε.map_add_left, ε.map_add_right]
    rw [eps_swap_inv_pois ε e a, eps_swap_inv_pois ε e b, eps_swap_inv_pois ε d a,
      eps_swap_inv_pois ε d b, eps_swap_inv_pois ε e d, eps_swap_inv_pois ε e c,
      eps_swap_inv_pois ε d c]
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  rw [hb0, one_smul, hb1, hb2, hb3, one_smul] at hJ'
  have hJ'' := congrArg Neg.neg hJ'
  simp only [neg_add, neg_sub, neg_neg] at hJ''
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, LinearMap.map_smul_of_tower, Units.smul_def] at hJ'' ⊢
  rw [hJ'']
  module

private lemma semidirect_iff_rep_rho_l
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (B : BiHomAssocBimodule P.toBiHomAssoc V 𝒱)
    (L : BiHomLie3Rep P.toBiHomLie3 𝒱)
    (hα : Function.Bijective P.alpha) (hβV : Function.Bijective L.betaV)
    (hleib : ∀ ⦃a b c d : Γ⦄ ⦃p₁ p₂ p₃ p₄ : g × V⦄,
      p₁ ∈ prodGrading 𝒢 𝒱 a → p₂ ∈ prodGrading 𝒢 𝒱 b →
      p₃ ∈ prodGrading 𝒢 𝒱 c → p₄ ∈ prodGrading 𝒢 𝒱 d →
      semidirectBracket L hα hβV
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₁))
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₂))
          (semidirectMul 𝒢 𝒱 ε P.mul B.l B.r p₃ p₄) =
        semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            (semidirectBracket L hα hβV
              ((P.beta.prodMap B.betaV) p₁) ((P.beta.prodMap B.betaV) p₂) p₃)
            ((P.beta.prodMap B.betaV) p₄) +
          ε (a + b) c • semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            ((P.beta.prodMap B.betaV) p₃)
            (semidirectBracket L hα hβV
              ((P.alpha.prodMap B.alphaV) p₁) ((P.alpha.prodMap B.alphaV) p₂) p₄))
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    (L.rho (P.alpha (P.beta x)) (P.alpha (P.beta y))).comp (B.l z) =
      (B.l (P.bracket (P.beta x) (P.beta y) z)).comp B.betaV +
        ε (a + b) c • (B.l (P.beta z)).comp (L.rho (P.alpha x) (P.alpha y)) := by
  rw [homogeneous_linearMap_ext 𝒱]; intro d θ hθ
  have h2 := congrArg Prod.snd <| hleib
    (mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hz, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hθ⟩)
  simp only [LinearMap.prodMap_apply, map_zero] at h2
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r (Submodule.zero_mem (𝒱 c))
      (Submodule.zero_mem (𝒢 d)),
    map_zero, map_zero, smul_zero, add_zero] at h2
  rw [semidirectBracket_of_mem L hα hβV
      (P.alpha_even (P.beta_even hx)) (Submodule.zero_mem _)
      (P.alpha_even (P.beta_even hy)) (Submodule.zero_mem _)
      (Submodule.zero_mem _) (B.l_even hz hθ),
    semidirectBracket_of_mem L hα hβV
      (P.beta_even hx) (Submodule.zero_mem _)
      (P.beta_even hy) (Submodule.zero_mem _) hz (Submodule.zero_mem _),
    semidirectBracket_of_mem L hα hβV
      (P.alpha_even hx) (Submodule.zero_mem _)
      (P.alpha_even hy) (Submodule.zero_mem _) (Submodule.zero_mem _) hθ] at h2
  simp only [map_zero, smul_zero, sub_zero, add_zero,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket] at h2
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r
      (Submodule.zero_mem (𝒱 (a + b + c))) (Submodule.zero_mem (𝒢 d)),
    semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r
      (Submodule.zero_mem (𝒱 c)) (Submodule.zero_mem (𝒢 (a + b + d)))] at h2
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Prod.snd_add, Prod.smul_snd, map_zero, smul_zero, add_zero] using h2

private lemma semidirect_iff_rep_rho_r
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (B : BiHomAssocBimodule P.toBiHomAssoc V 𝒱)
    (L : BiHomLie3Rep P.toBiHomLie3 𝒱)
    (hα : Function.Bijective P.alpha) (hβV : Function.Bijective L.betaV)
    (hleib : ∀ ⦃a b c d : Γ⦄ ⦃p₁ p₂ p₃ p₄ : g × V⦄,
      p₁ ∈ prodGrading 𝒢 𝒱 a → p₂ ∈ prodGrading 𝒢 𝒱 b →
      p₃ ∈ prodGrading 𝒢 𝒱 c → p₄ ∈ prodGrading 𝒢 𝒱 d →
      semidirectBracket L hα hβV
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₁))
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₂))
          (semidirectMul 𝒢 𝒱 ε P.mul B.l B.r p₃ p₄) =
        semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            (semidirectBracket L hα hβV
              ((P.beta.prodMap B.betaV) p₁) ((P.beta.prodMap B.betaV) p₂) p₃)
            ((P.beta.prodMap B.betaV) p₄) +
          ε (a + b) c • semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            ((P.beta.prodMap B.betaV) p₃)
            (semidirectBracket L hα hβV
              ((P.alpha.prodMap B.alphaV) p₁) ((P.alpha.prodMap B.alphaV) p₂) p₄))
    {a b c : Γ} {x y t : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (ht : t ∈ 𝒢 c) :
    (L.rho (P.alpha (P.beta x)) (P.alpha (P.beta y))).comp (B.r t) =
      ε (a + b) c • (B.r (P.beta t)).comp (L.rho (P.beta x) (P.beta y)) +
        (B.r (P.bracket (P.alpha x) (P.alpha y) t)).comp B.betaV := by
  rw [homogeneous_linearMap_ext 𝒱]; intro wdeg w hw
  have h2 := congrArg Prod.snd <| hleib
    (mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨hy, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hw⟩)
    (mem_prodGrading_iff.mpr ⟨ht, Submodule.zero_mem _⟩)
  simp only [LinearMap.prodMap_apply, map_zero] at h2
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r hw ht] at h2
  simp only [map_zero, LinearMap.zero_apply, zero_add] at h2
  have hrw_mem : ε wdeg c • B.r t w ∈ 𝒱 (wdeg + c) := by
    rw [Units.smul_def]
    exact Submodule.smul_mem _ _ (by rw [add_comm wdeg c]; exact B.r_even ht hw)
  rw [semidirectBracket_of_mem L hα hβV
      (P.alpha_even (P.beta_even hx)) (Submodule.zero_mem _)
      (P.alpha_even (P.beta_even hy)) (Submodule.zero_mem _)
      (Submodule.zero_mem _) hrw_mem,
    semidirectBracket_of_mem L hα hβV
      (P.beta_even hx) (Submodule.zero_mem _)
      (P.beta_even hy) (Submodule.zero_mem _) (Submodule.zero_mem _) hw,
    semidirectBracket_of_mem L hα hβV
      (P.alpha_even hx) (Submodule.zero_mem _)
      (P.alpha_even hy) (Submodule.zero_mem _) ht (Submodule.zero_mem _)] at h2
  simp only [map_zero, smul_zero, sub_zero, add_zero,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket] at h2
  have hrho_w_mem : L.rho (P.beta x) (P.beta y) w ∈ 𝒱 (a + b + wdeg) :=
    L.rho_even (P.beta_even hx) (P.beta_even hy) hw
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r hrho_w_mem (P.beta_even ht),
    semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r (B.betaV_even hw)
      (P.bracket_even (P.alpha_even hx) (P.alpha_even hy) ht)] at h2
  simp only [Prod.snd_add, Prod.smul_snd, map_zero, zero_add,
    LinearMap.map_smul_of_tower] at h2
  have hcancel := congrArg (fun m ↦ ε c wdeg • m) h2
  simp only [smul_add, smul_smul] at hcancel
  have hr0 : ε c wdeg * ε wdeg c = 1 := ε.mul_swap c wdeg
  have hr1 : ε c wdeg * ε (a + b + wdeg) c = ε (a + b) c := by
    apply Additive.ofMul.injective
    rw [ε.map_add_left (a + b) wdeg c, eps_swap_inv_pois ε c wdeg]
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hr2 : ε c wdeg * (ε (a + b) wdeg * ε wdeg (a + b + c)) = 1 := by
    apply Additive.ofMul.injective
    rw [ε.map_add_right wdeg (a + b) c, eps_swap_inv_pois ε c wdeg,
      eps_swap_inv_pois ε (a + b) wdeg]
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  rw [hr0, one_smul, hr1, hr2, one_smul] at hcancel
  exact hcancel

private lemma semidirect_iff_rep_rho_mul
    {P : NoncommBiHomPoisson3ColorAlg 𝒢 ε} (hmult : P.IsMultiplicative)
    (B : BiHomAssocBimodule P.toBiHomAssoc V 𝒱) (L : BiHomLie3Rep P.toBiHomLie3 𝒱)
    (hα : Function.Bijective P.alpha) (hβV : Function.Bijective L.betaV)
    (hBβV_bij : Function.Bijective B.betaV)
    (hαV_eq : L.alphaV = B.alphaV) (hβV_eq : L.betaV = B.betaV)
    (hleib : ∀ ⦃a b c d : Γ⦄ ⦃p₁ p₂ p₃ p₄ : g × V⦄,
      p₁ ∈ prodGrading 𝒢 𝒱 a → p₂ ∈ prodGrading 𝒢 𝒱 b →
      p₃ ∈ prodGrading 𝒢 𝒱 c → p₄ ∈ prodGrading 𝒢 𝒱 d →
      semidirectBracket L hα hβV
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₁))
          ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₂))
          (semidirectMul 𝒢 𝒱 ε P.mul B.l B.r p₃ p₄) =
        semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            (semidirectBracket L hα hβV
              ((P.beta.prodMap B.betaV) p₁) ((P.beta.prodMap B.betaV) p₂) p₃)
            ((P.beta.prodMap B.betaV) p₄) +
          ε (a + b) c • semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
            ((P.beta.prodMap B.betaV) p₃)
            (semidirectBracket L hα hβV
              ((P.alpha.prodMap B.alphaV) p₁) ((P.alpha.prodMap B.alphaV) p₂) p₄))
    {a₀ b₀ c₀ : Γ} {x₀ y₀ z₀ : g}
    (hx₀ : x₀ ∈ 𝒢 a₀) (hy₀ : y₀ ∈ 𝒢 b₀) (hz₀ : z₀ ∈ 𝒢 c₀) :
    (L.rho (P.alpha (P.beta x₀)) (P.mul (P.beta y₀) (P.beta z₀))).comp
        ((B.alphaV.comp B.alphaV).comp B.betaV) =
      ε (a₀ + b₀) c₀ • (B.r (P.alpha (P.beta z₀))).comp
          ((L.rho (P.beta x₀) (P.beta y₀)).comp (B.alphaV.comp B.betaV)) +
        ε a₀ b₀ • (B.l (P.alpha (P.beta y₀))).comp
          ((L.rho (P.alpha x₀) (P.beta z₀)).comp (B.alphaV.comp B.alphaV)) := by
  refine NoncommBiHomPoisson3Rep.rho_mul_of_equiv B L hα hBβV_bij ?_ hx₀ hy₀ hz₀
  intro a b c x z t hx hz ht
  let eα := LinearEquiv.ofBijective P.alpha hα
  let eβVL := LinearEquiv.ofBijective L.betaV hβV
  let eβVB := LinearEquiv.ofBijective B.betaV hBβV_bij
  rw [homogeneous_linearMap_ext 𝒱]; intro vdeg v hv
  have h2 := congrArg Prod.snd <| hleib
    (mem_prodGrading_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨Submodule.zero_mem _, hv⟩)
    (mem_prodGrading_iff.mpr ⟨hz, Submodule.zero_mem _⟩)
    (mem_prodGrading_iff.mpr ⟨ht, Submodule.zero_mem _⟩)
  simp only [LinearMap.prodMap_apply, map_zero] at h2
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r (Submodule.zero_mem (𝒱 b)) ht,
    map_zero, map_zero, smul_zero, add_zero] at h2
  rw [semidirectBracket_of_mem L hα hβV
      (P.alpha_even (P.beta_even hx)) (Submodule.zero_mem _)
      (Submodule.zero_mem _) (B.alphaV_even (B.betaV_even hv))
      (P.mul_even hz ht) (Submodule.zero_mem _),
    semidirectBracket_of_mem L hα hβV
      (P.beta_even hx) (Submodule.zero_mem _)
      (Submodule.zero_mem _) (B.betaV_even hv) hz (Submodule.zero_mem _),
    semidirectBracket_of_mem L hα hβV
      (P.alpha_even hx) (Submodule.zero_mem _)
      (Submodule.zero_mem _) (B.alphaV_even hv) ht (Submodule.zero_mem _)] at h2
  simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_sub, add_zero] at h2
  dsimp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta] at h2
  have hz_s := alpha_symm_mem_pois P.alpha P.alpha_even hα (P.beta_even hz)
  have ht_s := alpha_symm_mem_pois P.alpha P.alpha_even hα (P.beta_even ht)
  have heα_mul : eα.symm (P.beta (P.mul z t)) =
      P.mul (eα.symm (P.beta z)) (eα.symm (P.beta t)) := by
    apply hα.1
    have hα_eαs : ∀ s, P.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hma := hmult.1.mul_alpha hz_s ht_s
    have hmb := hmult.1.mul_beta hz ht
    dsimp only [NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_alpha,
      NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_beta] at hma hmb
    rw [hα_eαs, ← hma, hα_eαs, hα_eαs, hmb]
  have heβVL_id : ∀ s, eβVL.symm (B.betaV s) = s := fun s ↦ by
    rw [← hβV_eq]; exact eβVL.symm_apply_apply s
  have heβVL_α : L.alphaV (eβVL.symm (B.alphaV v)) =
      B.alphaV (B.alphaV (eβVB.symm v)) := by
    have hsymm_eq : ∀ q, eβVL.symm q = eβVB.symm q := fun q ↦ by
      apply hBβV_bij.1
      have h1 : B.betaV (eβVL.symm q) = q := by
        rw [← hβV_eq]; exact eβVL.apply_symm_apply q
      have h2q : B.betaV (eβVB.symm q) = q := eβVB.apply_symm_apply q
      rw [h1, h2q]
    have hcomm_symm : eβVB.symm (B.alphaV v) = B.alphaV (eβVB.symm v) := by
      apply hBβV_bij.1
      have h2r : ∀ r, B.betaV (eβVB.symm r) = r := eβVB.apply_symm_apply
      rw [h2r, ← B.alphaV_betaV_comm, h2r]
    rw [hαV_eq, hsymm_eq, hcomm_symm]
  have hmem_neg1 : -(ε vdeg b • L.rho (P.beta x) (eα.symm (P.beta z))
      (L.alphaV (eβVL.symm (B.betaV v)))) ∈ 𝒱 (a + vdeg + b) := by
    rw [heβVL_id, hαV_eq, Units.smul_def]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _
      (by rw [show a + vdeg + b = a + b + vdeg by abel]
          exact L.rho_even (P.beta_even hx) hz_s (B.alphaV_even hv)))
  rw [semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r hmem_neg1 (P.beta_even ht),
    semidirectMul_of_mem 𝒢 𝒱 ε P.mul B.l B.r (Submodule.zero_mem (𝒱 b))
      (Submodule.zero_mem (𝒢 (a + vdeg + c)))] at h2
  dsimp only [eα, eβVL, eβVB] at heα_mul heβVL_id heβVL_α
  change -(ε.toFun vdeg (b + c) •
      (L.rho (P.alpha (P.beta x)))
        ((LinearEquiv.ofBijective P.alpha hα).symm (P.beta (P.mul z t)))
        (L.alphaV ((LinearEquiv.ofBijective L.betaV hβV).symm
          (B.alphaV (B.betaV v))))) = _ at h2
  rw [B.alphaV_betaV_comm v, heβVL_id (B.alphaV v), heβVL_id v, heβVL_α, hαV_eq,
    heα_mul] at h2
  simp only [Prod.snd_add, Prod.smul_snd, map_zero, map_neg, LinearMap.map_smul_of_tower,
    smul_neg, zero_add] at h2
  have hcancel := congrArg (fun m ↦ ε (b + c) vdeg • m) h2
  simp only [smul_add, smul_neg, smul_zero, add_zero, smul_smul] at hcancel
  have hm0 : ε (b + c) vdeg * ε vdeg (b + c) = 1 := ε.mul_swap (b + c) vdeg
  have hm1 : ε (b + c) vdeg * (ε (a + vdeg + b) c * ε vdeg b) = ε (a + b) c := by
    apply Additive.ofMul.injective
    simp only [ε.map_add_left]
    rw [eps_swap_inv_pois ε b vdeg, eps_swap_inv_pois ε c vdeg]
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hm2 : ε (b + c) vdeg * (ε (a + vdeg) b * ε vdeg c) = ε a b := by
    apply Additive.ofMul.injective
    simp only [ε.map_add_left]
    rw [eps_swap_inv_pois ε b vdeg, eps_swap_inv_pois ε c vdeg]
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [hm0, one_smul, hm1, hm2] at hcancel
  have hcancel2 := congrArg Neg.neg hcancel
  simp only [neg_add, neg_neg, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap] at hcancel2 ⊢
  exact hcancel2

/-- Bidirectional characterization Theorem (`main.tex` lines 772–811): for a multiplicative
noncommutative `3`-BiHom-Poisson color algebra `P` with bijective `P.alpha`, raw graded maps
`(ρ, l, r, α_V, β_V)` with `α_V` surjective and `β_V` bijective assemble into a
`NoncommBiHomPoisson3Rep P 𝒱` if and only if `(semidirectMul, semidirectBracketFun, α ⊕ α_V,
β ⊕ β_V)` makes `g × V` into a multiplicative noncommutative `3`-BiHom-Poisson color algebra. -/
theorem NoncommBiHomPoisson3ColorAlg.semidirect_iff_rep
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hmult : P.IsMultiplicative)
    (hα : Function.Bijective P.alpha)
    (ρ : g →ₗ[R] g →ₗ[R] (V →ₗ[R] V))
    (l r : g →ₗ[R] V →ₗ[R] V) (αV βV : V →ₗ[R] V)
    (hρ_even : IsEvenBilinearEnd 𝒢 𝒱 ρ)
    (hρ_skew : ∀ ⦃a b : Γ⦄ ⦃x y : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → ρ x y = -(ε a b • ρ y x))
    (hl_even : IsEvenBilinear 𝒢 𝒱 𝒱 l) (hr_even : IsEvenBilinear 𝒢 𝒱 𝒱 r)
    (hαV_even : IsEvenLinear 𝒱 𝒱 αV) (hβV_even : IsEvenLinear 𝒱 𝒱 βV)
    (hcommV : αV.comp βV = βV.comp αV)
    (hαV_surj : Function.Surjective αV) (hβV : Function.Bijective βV) :
    (∃ M : NoncommBiHomPoisson3Rep P 𝒱,
        M.toLie3Rep.rho = ρ ∧ M.toBimodule.l = l ∧ M.toBimodule.r = r ∧
        M.toBimodule.alphaV = αV ∧ M.toBimodule.betaV = βV) ↔
      ∃ S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε,
        S.mul = semidirectMul 𝒢 𝒱 ε P.mul l r ∧
        S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV ∧
        S.alpha = P.alpha.prodMap αV ∧
        S.beta = P.beta.prodMap βV ∧
        S.IsMultiplicative := by
  constructor
  · rintro ⟨M, hρ, hl, hr, hαV, hβV_eq⟩
    have hαV_L : M.toLie3Rep.alphaV = αV := M.alphaV_eq.trans hαV
    have hβV_L : M.toLie3Rep.betaV = βV := M.betaV_eq.trans hβV_eq
    have hβVL : Function.Bijective M.toLie3Rep.betaV := hβV_L ▸ hβV
    refine ⟨P.semidirect M hmult hα hβVL, ?_, ?_, ?_, ?_,
      P.semidirect_isMultiplicative M hmult hα hβVL⟩
    · simp only [NoncommBiHomPoisson3ColorAlg.semidirect_mul, hl, hr]
    · rw [homogeneous_trilinearMap_ext (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱) (prodGrading 𝒢 𝒱)]
      intro a b c p₁ p₂ p₃ hp₁ hp₂ hp₃
      rcases p₁ with ⟨x, u⟩; rcases p₂ with ⟨y, v⟩; rcases p₃ with ⟨z, w⟩
      obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁
      obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
      obtain ⟨hz, hw⟩ := mem_prodGrading_iff.mp hp₃
      rw [NoncommBiHomPoisson3ColorAlg.semidirect_bracket,
        semidirectBracket_of_mem M.toLie3Rep hα hβVL hx hu hy hv hz hw,
        semidirectBracketFun_of_mem 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV
          hx hu hy hv hz hw]
      have h_eβV : (LinearEquiv.ofBijective M.toLie3Rep.betaV hβVL).symm =
          (LinearEquiv.ofBijective βV hβV).symm := by
        ext s; apply hβV.1
        calc βV ((LinearEquiv.ofBijective M.toLie3Rep.betaV hβVL).symm s)
            = M.toLie3Rep.betaV
                ((LinearEquiv.ofBijective M.toLie3Rep.betaV hβVL).symm s) := by
              rw [← hβV_L]
          _ = s := (LinearEquiv.ofBijective M.toLie3Rep.betaV hβVL).apply_symm_apply s
          _ = βV ((LinearEquiv.ofBijective βV hβV).symm s) :=
              ((LinearEquiv.ofBijective βV hβV).apply_symm_apply s).symm
      simp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
        NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
        NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta, hρ, hαV_L, h_eβV]
    · change P.alpha.prodMap M.toBimodule.alphaV = P.alpha.prodMap αV; rw [hαV]
    · change P.beta.prodMap M.toBimodule.betaV = P.beta.prodMap βV; rw [hβV_eq]
  · rintro ⟨S, hSmul, hSbr, hSα, hSβ, hSmult⟩
    have hcommV_pt : ∀ s : V, αV (βV s) = βV (αV s) := fun s ↦ LinearMap.congr_fun hcommV s
    obtain ⟨B, hBl, hBr, hBαV, hBβV⟩ :=
      (P.toBiHomAssoc.semidirect_iff_bimodule hmult.1 l r αV βV hl_even hr_even hαV_even hβV_even
        hcommV_pt).mp ⟨S.toBiHomAssoc, hSmul, hSα, hSβ, hSmult.1⟩
    have hBβV_bij : Function.Bijective B.betaV := hBβV ▸ hβV
    have h_rho_alpha : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b →
        (ρ (P.alpha u) (P.alpha v)).comp αV = αV.comp (ρ u v) :=
      fun _ _ _ _ hu hv ↦
        semidirect_iff_rep_rho_alpha hα hαV_even hβV hSbr hSα hSmult hu hv
    have h_rho_beta : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b →
        (ρ (P.beta u) (P.beta v)).comp βV = βV.comp (ρ u v) :=
      fun _ _ _ _ hu hv ↦
        semidirect_iff_rep_rho_beta hα hβV_even hβV hSbr hSβ hSmult hu hv
    have h_rho_beta_pt : ∀ ⦃a b : Γ⦄ ⦃u v : g⦄, u ∈ 𝒢 a → v ∈ 𝒢 b → ∀ s,
        ρ (P.beta u) (P.beta v) (βV s) = βV (ρ u v s) := fun _ _ _ _ hu hv s ↦
      LinearMap.congr_fun (h_rho_beta hu hv) s
    let L : BiHomLie3Rep P.toBiHomLie3 𝒱 :=
      { rho := ρ
        alphaV := αV
        betaV := βV
        comm := hcommV
        alphaV_even := hαV_even
        betaV_even := hβV_even
        rho_even := hρ_even
        rho_skew := hρ_skew
        rho_alpha := h_rho_alpha
        rho_beta := h_rho_beta
        rho_comp := fun _ _ _ _ _ _ _ _ hu hv hx hy ↦
          semidirect_iff_rep_rho_comp hmult hα hρ_even hρ_skew hαV_even hβV_even hcommV_pt
            hαV_surj hβV hSbr hSα hSβ h_rho_beta_pt hu hv hx hy
        rho_bracket := fun _ _ _ _ _ _ _ _ hu hv hx hy ↦
          semidirect_iff_rep_rho_bracket hmult hα hρ_even hρ_skew hαV_even hβV_even hcommV_pt
            hαV_surj hβV hSbr hSα hSβ h_rho_beta_pt hu hv hx hy }
    have hαV_eq : L.alphaV = B.alphaV := hBαV.symm
    have hβV_eq : L.betaV = B.betaV := hBβV.symm
    have hleib : ∀ ⦃a b c d : Γ⦄ ⦃p₁ p₂ p₃ p₄ : g × V⦄,
        p₁ ∈ prodGrading 𝒢 𝒱 a → p₂ ∈ prodGrading 𝒢 𝒱 b →
        p₃ ∈ prodGrading 𝒢 𝒱 c → p₄ ∈ prodGrading 𝒢 𝒱 d →
        semidirectBracket L hα hβV
            ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₁))
            ((P.alpha.prodMap B.alphaV) ((P.beta.prodMap B.betaV) p₂))
            (semidirectMul 𝒢 𝒱 ε P.mul B.l B.r p₃ p₄) =
          semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
              (semidirectBracket L hα hβV
                ((P.beta.prodMap B.betaV) p₁) ((P.beta.prodMap B.betaV) p₂) p₃)
              ((P.beta.prodMap B.betaV) p₄) +
            ε (a + b) c • semidirectMul 𝒢 𝒱 ε P.mul B.l B.r
              ((P.beta.prodMap B.betaV) p₃)
              (semidirectBracket L hα hβV
                ((P.alpha.prodMap B.alphaV) p₁) ((P.alpha.prodMap B.alphaV) p₂) p₄) := by
      intro a b c d p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄
      have hS := S.bihom_leibniz hp₁ hp₂ hp₃ hp₄
      have hLbr : semidirectBracket L hα hβV =
          semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV := rfl
      rw [hLbr, hBl, hBr, hBαV, hBβV]
      simpa only [hSmul, hSbr, hSα, hSβ] using hS
    refine ⟨{
      toBimodule := B
      toLie3Rep := L
      alphaV_eq := hαV_eq
      betaV_eq := hβV_eq
      rho_l := fun _ _ _ _ _ _ hx hy hz ↦
        semidirect_iff_rep_rho_l B L hα hβV hleib hx hy hz
      rho_r := fun _ _ _ _ _ _ hx hy ht ↦
        semidirect_iff_rep_rho_r B L hα hβV hleib hx hy ht
      rho_mul := fun _ _ _ _ _ _ hx₀ hy₀ hz₀ ↦
        semidirect_iff_rep_rho_mul hmult B L hα hβV hBβV_bij hαV_eq hβV_eq hleib hx₀ hy₀ hz₀ },
      rfl, hBl, hBr, hBαV, hBβV⟩

private def unitTrivGrading (K : Type*) [Field K] (n : ℕ) : Unit → Submodule K (Fin n → K) :=
  fun _ ↦ ⊤

@[instance_reducible]
private noncomputable def unitTrivDecomp (K : Type*) [Field K] (n : ℕ) :
    DirectSum.Decomposition (unitTrivGrading K n) :=
  let incl : (Fin n → K) →ₗ[K] unitTrivGrading K n () :=
    { toFun := fun m ↦ ⟨m, trivial⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  DirectSum.Decomposition.ofLinearMap (unitTrivGrading K n)
    ((DirectSum.lof K Unit (fun i ↦ unitTrivGrading K n i) ()).comp incl)
    (LinearMap.ext fun m ↦ by simp [incl])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun x ↦ by
      rcases i with ⟨⟩; simp [incl])

private def cexSemidirectP (K : Type*) [Field K] :
    NoncommBiHomPoisson3ColorAlg (unitTrivGrading K 4) (CommutationFactor.trivial Unit K) where
  mul := 0
  bracket := 0
  alpha := LinearMap.id
  beta := LinearMap.id
  mul_even := fun _ _ _ _ _ _ ↦ trivial
  bracket_even := fun _ _ _ _ _ _ _ _ _ ↦ trivial
  alpha_even := isEvenLinear_id (unitTrivGrading K 4)
  beta_even := isEvenLinear_id (unitTrivGrading K 4)
  alpha_beta_comm := fun _ ↦ rfl
  bihom_assoc := fun _ _ _ _ _ _ _ _ _ ↦ by simp
  skew_12 := fun _ _ _ _ _ _ _ _ _ ↦ by simp
  skew_23 := fun _ _ _ _ _ _ _ _ _ ↦ by simp
  bihom_jacobi := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp
  bihom_leibniz := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp

private def cexSemidirectForm {K : Type*} [Field K] (x y : Fin 4 → K) : K :=
  (x 0 * y 1 - x 1 * y 0) + (x 1 * y 2 - x 2 * y 1) +
    (x 0 * y 3 - x 3 * y 0) + (x 2 * y 3 - x 3 * y 2)

private def cexSemidirectRho (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] ((Fin 1 → K) →ₗ[K] (Fin 1 → K)) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun w ↦ ![cexSemidirectForm x y * w 0]
        map_add' := fun u v ↦ by
          funext i; fin_cases i; simp [cexSemidirectForm]; ring
        map_smul' := fun r u ↦ by
          funext i; fin_cases i; simp [cexSemidirectForm]; ring })
    (fun x₁ x₂ y ↦ LinearMap.ext fun w ↦ by
      funext i; fin_cases i; simp [cexSemidirectForm]; ring)
    (fun r x y ↦ LinearMap.ext fun w ↦ by
      funext i; fin_cases i; simp [cexSemidirectForm]; ring)
    (fun x y₁ y₂ ↦ LinearMap.ext fun w ↦ by
      funext i; fin_cases i; simp [cexSemidirectForm]; ring)
    (fun r x y ↦ LinearMap.ext fun w ↦ by
      funext i; fin_cases i; simp [cexSemidirectForm]; ring)

private noncomputable def cexSemidirectBr (K : Type*) [Field K] :
    ((Fin 4 → K) × (Fin 1 → K)) →ₗ[K] ((Fin 4 → K) × (Fin 1 → K)) →ₗ[K]
      ((Fin 4 → K) × (Fin 1 → K)) →ₗ[K] ((Fin 4 → K) × (Fin 1 → K)) :=
  let _ := unitTrivDecomp K 4
  let _ := unitTrivDecomp K 1
  semidirectBracketFun (unitTrivGrading K 4) (unitTrivGrading K 1)
    (CommutationFactor.trivial Unit K)
    (cexSemidirectP K).bracket (cexSemidirectP K).alpha (cexSemidirectP K).beta
    (cexSemidirectRho K) 0 LinearMap.id Function.bijective_id Function.bijective_id

private lemma cexSemidirectMul_eq (K : Type*) [Field K] :
    let _ := unitTrivDecomp K 4
    let _ := unitTrivDecomp K 1
    semidirectMul (unitTrivGrading K 4) (unitTrivGrading K 1) (CommutationFactor.trivial Unit K)
      (cexSemidirectP K).mul (0 : (Fin 4 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K)) 0 = 0 := by
  let _ := unitTrivDecomp K 4
  let _ := unitTrivDecomp K 1
  rw [homogeneous_bilinearMap_ext
    (prodGrading (unitTrivGrading K 4) (unitTrivGrading K 1))
    (prodGrading (unitTrivGrading K 4) (unitTrivGrading K 1))]
  intro a b p₁ p₂ hp₁ hp₂
  rcases p₁ with ⟨x, u⟩; rcases p₂ with ⟨y, v⟩
  obtain ⟨hx, hu⟩ := mem_prodGrading_iff.mp hp₁
  obtain ⟨hy, hv⟩ := mem_prodGrading_iff.mp hp₂
  rw [semidirectMul_of_mem (unitTrivGrading K 4) (unitTrivGrading K 1)
    (CommutationFactor.trivial Unit K) (cexSemidirectP K).mul 0 0 (a := a) (b := b) hu hy]
  simp [cexSemidirectP]

private lemma cexSemidirectBr_eq {K : Type*} [Field K] (p₁ p₂ p₃ : (Fin 4 → K) × (Fin 1 → K)) :
    cexSemidirectBr K p₁ p₂ p₃ = (0, cexSemidirectRho K p₁.1 p₂.1 p₃.2) := by
  let _ := unitTrivDecomp K 4
  let _ := unitTrivDecomp K 1
  rcases p₁ with ⟨x, u⟩; rcases p₂ with ⟨y, v⟩; rcases p₃ with ⟨z, w⟩
  have h := semidirectBracketFun_of_mem (unitTrivGrading K 4) (unitTrivGrading K 1)
    (CommutationFactor.trivial Unit K) (cexSemidirectP K).bracket (cexSemidirectP K).alpha
    (cexSemidirectP K).beta (cexSemidirectRho K) 0 LinearMap.id
    Function.bijective_id Function.bijective_id
    (a := ()) (b := ()) (c := ()) (x := x) (u := u) (y := y) (v := v)
    (z := z) (w := w) trivial trivial trivial trivial trivial trivial
  change semidirectBracketFun (unitTrivGrading K 4) (unitTrivGrading K 1)
    (CommutationFactor.trivial Unit K) (cexSemidirectP K).bracket (cexSemidirectP K).alpha
    (cexSemidirectP K).beta (cexSemidirectRho K) 0 LinearMap.id
    Function.bijective_id Function.bijective_id (x, u) (y, v) (z, w) =
    (0, cexSemidirectRho K x y w)
  rw [h]
  simp [cexSemidirectP]

private noncomputable def cexSemidirectS (K : Type*) [Field K] :
    NoncommBiHomPoisson3ColorAlg (prodGrading (unitTrivGrading K 4) (unitTrivGrading K 1))
      (CommutationFactor.trivial Unit K) :=
  let _ := unitTrivDecomp K 4
  let _ := unitTrivDecomp K 1
  { mul := semidirectMul (unitTrivGrading K 4) (unitTrivGrading K 1)
      (CommutationFactor.trivial Unit K) (cexSemidirectP K).mul 0 0
    bracket := cexSemidirectBr K
    alpha := (cexSemidirectP K).alpha.prodMap 0
    beta := (cexSemidirectP K).beta.prodMap LinearMap.id
    mul_even := semidirectMul_isEvenBilinear (CommutationFactor.trivial Unit K)
      (cexSemidirectP K).mul_even (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    bracket_even := fun _ _ _ p₁ p₂ p₃ _ _ _ ↦ by
      rw [cexSemidirectBr_eq]; exact mem_prodGrading_iff.mpr ⟨trivial, trivial⟩
    alpha_even := (cexSemidirectP K).alpha_even.prodMap (isEvenLinear_zero _ _)
    beta_even := (cexSemidirectP K).beta_even.prodMap (isEvenLinear_id _)
    alpha_beta_comm := fun ⟨x, u⟩ ↦ by simp [cexSemidirectP]
    bihom_assoc := fun _ _ _ _ _ _ _ _ _ ↦ by simp [cexSemidirectMul_eq]
    skew_12 := fun _ _ _ p₁ p₂ p₃ _ _ _ ↦ by
      rw [cexSemidirectBr_eq, cexSemidirectBr_eq]; simp [cexSemidirectP]
    skew_23 := fun _ _ _ p₁ p₂ p₃ _ _ _ ↦ by
      rw [cexSemidirectBr_eq, cexSemidirectBr_eq]; simp [cexSemidirectP]
    bihom_jacobi := fun _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ _ _ _ _ _ ↦ by
      ext <;> simp [cexSemidirectBr_eq, cexSemidirectP, LinearMap.prodMap_apply]
    bihom_leibniz := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
      rw [cexSemidirectMul_eq]
      simp [cexSemidirectBr_eq] }

private lemma cexSemidirectS_isMult (K : Type*) [Field K] :
    (cexSemidirectS K).IsMultiplicative := by
  refine ⟨⟨fun _ _ _ _ _ _ ↦ by ext <;> simp [cexSemidirectS, cexSemidirectMul_eq],
    fun _ _ _ _ _ _ ↦ by ext <;> simp [cexSemidirectS, cexSemidirectMul_eq]⟩,
    ⟨rfl,
    fun _ _ _ p₁ p₂ p₃ _ _ _ ↦ by
      change (cexSemidirectS K).alpha (cexSemidirectBr K p₁ p₂ p₃) =
        cexSemidirectBr K ((cexSemidirectS K).alpha p₁) ((cexSemidirectS K).alpha p₂)
          ((cexSemidirectS K).alpha p₃)
      rw [cexSemidirectBr_eq, cexSemidirectBr_eq]
      simp [cexSemidirectS, cexSemidirectP],
    fun _ _ _ p₁ p₂ p₃ _ _ _ ↦ by
      change (cexSemidirectS K).beta (cexSemidirectBr K p₁ p₂ p₃) =
        cexSemidirectBr K ((cexSemidirectS K).beta p₁) ((cexSemidirectS K).beta p₂)
          ((cexSemidirectS K).beta p₃)
      rw [cexSemidirectBr_eq, cexSemidirectBr_eq]
      simp [cexSemidirectS, cexSemidirectP]⟩⟩

/-- Counterexample over any characteristic-zero field `K` showing that surjectivity of `α_V` is
necessary in the converse direction of `NoncommBiHomPoisson3ColorAlg.semidirect_iff_rep`: with
`α_V = 0`, `S.alpha` annihilates the `V`-slot in the third argument of `semidirectBracketFun`, so
all semidirect-product axioms hold on `g × V` even though `(ρ, 0, 0, 0, id)` fails `rho_bracket` of
`BiHomLie3Rep`. -/
theorem counterexample_poisson3_semidirect_not_rep_without_alphaV_surj
    {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : Unit → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (𝒱 : Unit → Submodule K (Fin 1 → K)) (h𝒱 : DirectSum.Decomposition 𝒱)
      (ε : CommutationFactor Unit K)
      (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε)
      (hα : Function.Bijective P.alpha)
      (ρ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] ((Fin 1 → K) →ₗ[K] (Fin 1 → K)))
      (l r : (Fin 4 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K))
      (αV βV : (Fin 1 → K) →ₗ[K] (Fin 1 → K))
      (hβV : Function.Bijective βV),
      let _ := h𝒢
      let _ := h𝒱
      P.IsMultiplicative ∧
      IsEvenBilinearEnd 𝒢 𝒱 ρ ∧
      (∀ ⦃a b : Unit⦄ ⦃x y : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → ρ x y = -(ε a b • ρ y x)) ∧
      IsEvenBilinear 𝒢 𝒱 𝒱 l ∧ IsEvenBilinear 𝒢 𝒱 𝒱 r ∧
      IsEvenLinear 𝒱 𝒱 αV ∧ IsEvenLinear 𝒱 𝒱 βV ∧
      αV.comp βV = βV.comp αV ∧
      (∃ S : NoncommBiHomPoisson3ColorAlg (prodGrading 𝒢 𝒱) ε,
        S.mul = semidirectMul 𝒢 𝒱 ε P.mul l r ∧
        S.bracket = semidirectBracketFun 𝒢 𝒱 ε P.bracket P.alpha P.beta ρ αV βV hα hβV ∧
        S.alpha = P.alpha.prodMap αV ∧
        S.beta = P.beta.prodMap βV ∧
        S.IsMultiplicative) ∧
      ¬ ∃ M : NoncommBiHomPoisson3Rep P 𝒱,
          M.toLie3Rep.rho = ρ ∧ M.toBimodule.l = l ∧ M.toBimodule.r = r ∧
          M.toBimodule.alphaV = αV ∧ M.toBimodule.betaV = βV := by
  let _ := unitTrivDecomp K 4
  let _ := unitTrivDecomp K 1
  have hPmult : (cexSemidirectP K).IsMultiplicative :=
    ⟨⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩,
     ⟨rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩⟩
  refine ⟨unitTrivGrading K 4, unitTrivDecomp K 4, unitTrivGrading K 1, unitTrivDecomp K 1,
    CommutationFactor.trivial Unit K, cexSemidirectP K, Function.bijective_id, cexSemidirectRho K,
    0, 0, 0, LinearMap.id, Function.bijective_id, hPmult,
    fun _ _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ x y _ _ ↦ LinearMap.ext fun w ↦ by
      funext i; fin_cases i
      simp [cexSemidirectRho, cexSemidirectForm, CommutationFactor.trivial_apply]; ring,
    fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial,
    isEvenLinear_zero _ _, isEvenLinear_id _, rfl,
    ⟨cexSemidirectS K, rfl, rfl, rfl, rfl, cexSemidirectS_isMult K⟩, ?_⟩
  rintro ⟨M, hρ, _, _, _, hβV_eq⟩
  have hβVM : M.toLie3Rep.betaV = LinearMap.id := M.betaV_eq.trans hβV_eq
  have hrb := LinearMap.congr_fun
    (M.toLie3Rep.rho_bracket (a := ()) (b := ()) (c := ()) (d := ())
      (u := Pi.single 0 1) (v := Pi.single 1 1) (x := Pi.single 2 1) (y := Pi.single 3 1)
      trivial trivial trivial trivial) ![(1 : K)]
  have h0 := congrArg (· 0) hrb
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_alpha,
    NoncommBiHomPoisson3ColorAlg.toBiHomLie3_beta, hρ, hβVM, LinearMap.id_apply] at h0
  norm_num [cexSemidirectP, cexSemidirectRho, cexSemidirectForm,
    CommutationFactor.trivial_apply, Units.smul_def, Pi.single_apply] at h0

end Semidirect

end Papers.arxiv_2411_01413
