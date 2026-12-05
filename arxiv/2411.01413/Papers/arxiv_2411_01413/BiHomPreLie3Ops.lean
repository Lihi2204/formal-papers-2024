module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomLie3Operators
public import Papers.arxiv_2411_01413.BiHomPreLie3Defs

import PaperLib.Algebra.DirectSum.GradedExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Kupershmidt and Rota–Baxter Induced 3-BiHom-Pre-Lie Color Algebras

Formalization of the Kupershmidt-induced `3`-BiHom-pre-Lie color algebra (`ofKupershmidt`,
Theorem `\label{3-BiH-pre-Lie-idu-Kup}`), its sub-adjacent agreement with
`BiHomLie3ColorAlg.ofKupershmidt`, the weight-zero Rota–Baxter-induced `3`-BiHom-pre-Lie color
algebra (`ofRotaBaxter`, Corollary `\label{ind-RB-3-BiH-pre-Lie-color}`), and non-degenerate
characteristic-zero `K`-witnesses over both non-symmetric (`skewExpIntProd 2`) and symmetric
(`koszulZMod2 K`) commutation factors from Section 4 of Othmen Ncib and Sergei Silvestrov
(`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.kupershmidtPreLieBrace`,
  `Papers.arxiv_2411_01413.BiHomPreLie3ColorAlg.ofKupershmidt` (`_brace`, `_alpha`, `_beta`,
  `_subAdjacent_eq`, `_hom`).
- `Papers.arxiv_2411_01413.rotaBaxterPreLieBrace`,
  `Papers.arxiv_2411_01413.BiHomPreLie3ColorAlg.ofRotaBaxter` (`_brace`, `_alpha`, `_beta`,
  `_eq_ofKupershmidt_ad`, `_subAdjacent_eq`, `_hom`).
- `Papers.arxiv_2411_01413.exists_nontrivial_bihomPreLie3_rotaBaxter_witness`.
- `Papers.arxiv_2411_01413.exists_nontrivial_preLie3_twist_witness`.
- `Papers.arxiv_2411_01413.exists_nontrivial_bihomPreLie3_symmetric_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 991–1025):
  - Theorem `\label{3-BiH-pre-Lie-idu-Kup}` (lines 991–1021): `kupershmidtPreLieBrace`,
    `BiHomPreLie3ColorAlg.ofKupershmidt`.
  - Corollary `\label{ind-RB-3-BiH-pre-Lie-color}` (lines 1022–1025): `rotaBaxterPreLieBrace`,
    `BiHomPreLie3ColorAlg.ofRotaBaxter`.

## Formalization notes

- In Theorem `\label{3-BiH-pre-Lie-idu-Kup}` (`main.tex` lines 991–994), bijectivity of `α_V` and
  `β_V` is implicitly required by the commutator formula `\eqref{eq:3cc}` and the Kupershmidt
  condition (see proof line 1010, which also has typos `T(α_V⁻¹β_V(u))` for `T(α_V⁻¹β_V(w))` and
  `α(w)` on line 1004 for `α_V(w)`).
- In Corollary `\label{ind-RB-3-BiH-pre-Lie-color}` (`main.tex` lines 1022–1025), regularity of the
  ambient `3`-BiHom-Lie color algebra `A` (multiplicativity and bijectivity of `α, β`) is required
  both to form the adjoint representation `(g, ad, α, β)` and to define `[\cdot,\cdot,\cdot]^C`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. Kupershmidt-induced 3-BiHom-pre-Lie color algebra -/

section KupershmidtAndRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒱] {ε : CommutationFactor Γ R}

/-- Trilinear pre-Lie brace `{u, v, w}_V = ρ(T u, T v) w` induced by a linear map `T : V →ₗ[R] g`
and a representation `M`. -/
def kupershmidtPreLieBrace {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱) (T : V →ₗ[R] g) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  (M.rho.comp T).compl₂ T

omit [DecidableEq Γ] [DirectSum.Decomposition 𝒱] in
@[simp, grind =]
theorem kupershmidtPreLieBrace_apply {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (T : V →ₗ[R] g) (u v w : V) :
    kupershmidtPreLieBrace M T u v w = M.rho (T u) (T v) w := rfl

/-- A Kupershmidt operator `T : V →ₗ[R] g` on a `3`-BiHom-Lie color algebra `A` with respect to a
representation `M` (with bijective `M.alphaV`, `M.betaV`) induces a `3`-BiHom-pre-Lie color algebra
structure on `V` via `{u, v, w}_V = ρ(T u, T v) w` (Theorem `\label{3-BiH-pre-Lie-idu-Kup}`,
`main.tex` lines 991–1021). -/
noncomputable def BiHomPreLie3ColorAlg.ofKupershmidt (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    BiHomPreLie3ColorAlg 𝒱 ε := by
  have hαT : ∀ s, A.alpha (T s) = T (M.alphaV s) := fun s ↦ LinearMap.congr_fun hT.comm_alpha s
  have hβT : ∀ s, A.beta (T s) = T (M.betaV s) := fun s ↦ LinearMap.congr_fun hT.comm_beta s
  have hT_comm : ∀ ⦃a b c : Γ⦄ ⦃u v w : V⦄, u ∈ 𝒱 a → v ∈ 𝒱 b → w ∈ 𝒱 c →
      T (preLie3Commutator 𝒱 ε (kupershmidtPreLieBrace M T) M.alphaV M.betaV hαV hβV u v w) =
        A.bracket (T u) (T v) (T w) := by
    intro a b c u v w hu hv hw
    rw [preLie3Commutator_of_mem 𝒱 ε (kupershmidtPreLieBrace M T) M.alphaV M.betaV hαV hβV hu hv hw]
    simp only [kupershmidtPreLieBrace_apply]
    let eα := LinearEquiv.ofBijective M.alphaV hαV
    have hα_s : ∀ s, M.alphaV (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
    have hcomm_pt : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
      fun s ↦ LinearMap.congr_fun M.comm s
    have hcomm_αβ : ∀ s, M.betaV (eα.symm s) = eα.symm (M.betaV s) := fun s ↦ by
      apply hαV.1
      rw [hcomm_pt, hα_s, hα_s]
    dsimp only [eα] at hcomm_αβ
    rw [hcomm_αβ w]
    exact (hT.kupershmidt hu hv hw).symm
  refine
    { brace := kupershmidtPreLieBrace M T
      alpha := M.alphaV
      beta := M.betaV
      brace_even := fun _ _ _ _ _ _ hu hv hw ↦ M.rho_even (hT.even hu) (hT.even hv) hw
      alpha_even := M.alphaV_even
      beta_even := M.betaV_even
      comm := M.comm
      alpha_bijective := hαV
      beta_bijective := hβV
      alpha_brace := fun _ _ _ u v w hu hv _ ↦ by
        simp only [kupershmidtPreLieBrace_apply]
        have h := LinearMap.congr_fun (M.rho_alpha (hT.even hu) (hT.even hv)) w
        simp only [LinearMap.comp_apply, hαT] at h
        exact h.symm
      beta_brace := fun _ _ _ u v w hu hv _ ↦ by
        simp only [kupershmidtPreLieBrace_apply]
        have h := LinearMap.congr_fun (M.rho_beta (hT.even hu) (hT.even hv)) w
        simp only [LinearMap.comp_apply, hβT] at h
        exact h.symm
      brace_skew_12 := fun _ _ _ u v w hu hv _ ↦ by
        simp only [kupershmidtPreLieBrace_apply]
        have h := LinearMap.congr_fun
          (M.rho_skew (hT.even (M.betaV_even hu)) (hT.even (M.betaV_even hv))) (M.alphaV w)
        simpa only [LinearMap.neg_apply, LinearMap.smul_apply] using h
      preLie_id1 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        simp only [kupershmidtPreLieBrace_apply]
        have hcomp := LinearMap.congr_fun
          (M.rho_comp (hT.even hx₄) (hT.even hx₅) (hT.even hx₁) (hT.even hx₂)) x₃
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at hcomp
        rw [hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₁,
          hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₂,
          ← hαT, ← hαT, ← hαT, ← hαT, ← hβT, ← hβT, ← hβT, ← hβT, hcomp]
        abel
      preLie_id2 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        simp only [kupershmidtPreLieBrace_apply]
        have hbr := LinearMap.congr_fun
          (M.rho_bracket (hT.even hx₄) (hT.even hx₅) (hT.even hx₁) (hT.even hx₂)) x₃
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at hbr
        rw [hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₁,
          ← hαT, ← hαT, ← hαT, ← hαT, ← hβT, ← hβT, ← hβT, ← hβT, hbr] }

@[simp]
theorem BiHomPreLie3ColorAlg.ofKupershmidt_brace (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).brace =
      kupershmidtPreLieBrace M T := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofKupershmidt_alpha (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).alpha = M.alphaV := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofKupershmidt_beta (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).beta = M.betaV := rfl

/-- The sub-adjacent `3`-BiHom-Lie color algebra of `BiHomPreLie3ColorAlg.ofKupershmidt` coincides
with `BiHomLie3ColorAlg.ofKupershmidt` (with no extra regularity on `A`). -/
theorem BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T)
    {a b c : Γ} {u v w : V} (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) (hw : w ∈ 𝒱 c) :
    (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).subAdjacent.bracket u v w =
      kupershmidtBracket M hαV hβV T u v w := by
  change preLie3Commutator 𝒱 ε (kupershmidtPreLieBrace M T) M.alphaV M.betaV hαV hβV u v w = _
  rw [preLie3Commutator_of_mem 𝒱 ε (kupershmidtPreLieBrace M T) M.alphaV M.betaV hαV hβV hu hv hw,
    kupershmidtBracket_of_mem M hαV hβV T hu hv hw]
  simp only [kupershmidtPreLieBrace_apply]
  let eα := LinearEquiv.ofBijective M.alphaV hαV
  have hα_s : ∀ s, M.alphaV (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hcomm_pt : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
    fun s ↦ LinearMap.congr_fun M.comm s
  have hcomm_αβ : M.betaV (eα.symm w) = eα.symm (M.betaV w) := by
    apply hαV.1
    rw [hcomm_pt, hα_s, hα_s]
  dsimp only [eα] at hcomm_αβ
  rw [hcomm_αβ]

/-- Algebraic equality identifying the sub-adjacent `3`-BiHom-Lie color algebra of
`BiHomPreLie3ColorAlg.ofKupershmidt` with `BiHomLie3ColorAlg.ofKupershmidt` (with no extra
regularity on `A`). -/
theorem BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq_alg (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).subAdjacent =
      A.ofKupershmidt M hαV hβV T hT := by
  refine BiHomLie3ColorAlg.ext ?_ rfl rfl
  rw [homogeneous_trilinearMap_ext 𝒱 𝒱 𝒱]
  intro _ _ _ _ _ _ hu hv hw
  exact BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq A M hαV hβV T hT hu hv hw

/-- `T` is a morphism of `3`-BiHom-Lie color algebras from
`(BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).subAdjacent` to `A`. -/
theorem BiHomPreLie3ColorAlg.ofKupershmidt_hom (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    IsBiHomLie3ColorHom (BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT).subAdjacent A T where
  even := hT.even
  map_alpha := hT.comm_alpha.symm
  map_beta := hT.comm_beta.symm
  map_bracket a b c u v w hu hv hw := by
    rw [BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq A M hαV hβV T hT hu hv hw,
      kupershmidtBracket_of_mem M hαV hβV T hu hv hw]
    exact (hT.kupershmidt hu hv hw).symm

/-! ### 2. Rota–Baxter 3-BiHom-pre-Lie color algebra -/

section RotaBaxter

variable [DirectSum.Decomposition 𝒢]

/-- Trilinear pre-Lie brace `{x, y, z}_R = [R x, R y, z]` induced by a weight-zero Rota–Baxter
operator `Rop` on a `3`-BiHom-Lie color algebra `A`. -/
def rotaBaxterPreLieBrace (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) :
    g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  (A.bracket.comp Rop).compl₂ Rop

omit [DecidableEq Γ] [DirectSum.Decomposition 𝒢] in
@[simp, grind =]
theorem rotaBaxterPreLieBrace_apply (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) (x y z : g) :
    rotaBaxterPreLieBrace A Rop x y z = A.bracket (Rop x) (Rop y) z := rfl

/-- Corollary `\label{ind-RB-3-BiH-pre-Lie-color}` (`main.tex` lines 1022–1025): a weight-zero
Rota–Baxter operator `Rop` on a regular `3`-BiHom-Lie color algebra `A` induces a
`3`-BiHom-pre-Lie color algebra structure on `g` via `{x, y, z}_R = [R x, R y, z]`. -/
noncomputable def BiHomPreLie3ColorAlg.ofRotaBaxter (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    BiHomPreLie3ColorAlg 𝒢 ε :=
  BiHomPreLie3ColorAlg.ofKupershmidt A (A.adRep hreg) hreg.alpha_bijective hreg.beta_bijective Rop
    ((isBiHomLie3RotaBaxter_iff_kupershmidt_ad A hreg Rop).mp hR)

@[simp]
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_brace (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    (BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).brace = rotaBaxterPreLieBrace A Rop := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_alpha (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    (BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).alpha = A.alpha := rfl

@[simp]
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_beta (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    (BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).beta = A.beta := rfl

/-- `ofRotaBaxter` agrees definitionally with `ofKupershmidt` specialized to `A.adRep hreg`. -/
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_eq_ofKupershmidt_ad (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR =
      BiHomPreLie3ColorAlg.ofKupershmidt A (A.adRep hreg) hreg.alpha_bijective hreg.beta_bijective
        Rop ((isBiHomLie3RotaBaxter_iff_kupershmidt_ad A hreg Rop).mp hR) := rfl

/-- The sub-adjacent `3`-BiHom-Lie color algebra of `BiHomPreLie3ColorAlg.ofRotaBaxter` agrees with
`BiHomLie3ColorAlg.ofRotaBaxter` on homogeneous elements. -/
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_subAdjacent_eq (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    (BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).subAdjacent.bracket x y z =
      rotaBaxterBracket A Rop x y z := by
  let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
  have hα_pt : ∀ s, A.alpha (Rop s) = Rop (A.alpha s) := fun s ↦ LinearMap.congr_fun hR.comm_alpha s
  have hβ_pt : ∀ s, A.beta (Rop s) = Rop (A.beta s) := fun s ↦ LinearMap.congr_fun hR.comm_beta s
  have hα_s : ∀ s, A.alpha (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hRα : Rop (eα.symm (A.beta z)) = eα.symm (A.beta (Rop z)) := by
    apply hreg.alpha_bijective.1
    rw [hα_pt, hα_s, hα_s, hβ_pt]
  rw [BiHomPreLie3ColorAlg.ofRotaBaxter_eq_ofKupershmidt_ad A hreg Rop hR,
    BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq A (A.adRep hreg)
      hreg.alpha_bijective hreg.beta_bijective Rop
      ((isBiHomLie3RotaBaxter_iff_kupershmidt_ad A hreg Rop).mp hR) hx hy hz,
    kupershmidtBracket_of_mem (A.adRep hreg) hreg.alpha_bijective hreg.beta_bijective Rop hx hy hz]
  simp only [BiHomLie3ColorAlg.adRep_rho, BiHomLie3ColorAlg.adRep_alphaV,
    BiHomLie3ColorAlg.adRep_betaV, rotaBaxterBracket_apply]
  have h2 := A.regular_skew_23 hreg (hR.even hx) hy (hR.even hz)
  have h3 : A.bracket x (Rop y) (Rop z) =
      ε a (b + c) • A.bracket (Rop y) (eα.symm (A.beta (Rop z))) (A.alpha (eβ.symm x)) := by
    have hs1 := A.regular_skew_12 hreg hx (hR.even hy) (hR.even hz)
    have hs2 := A.regular_skew_23 hreg (hR.even hy) hx (hR.even hz)
    dsimp only at hs2; rw [hs1, hs2, smul_neg, neg_neg, smul_smul, ← ε.map_add_right]
  dsimp only [eα, eβ] at hRα h2 h3 ⊢
  rw [hRα, h2, h3, sub_eq_add_neg]

/-- `Rop` is a morphism of `3`-BiHom-Lie color algebras from
`(BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).subAdjacent` to `A`. -/
theorem BiHomPreLie3ColorAlg.ofRotaBaxter_hom (A : BiHomLie3ColorAlg 𝒢 ε)
    (hreg : A.IsRegular) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    IsBiHomLie3ColorHom (BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hR).subAdjacent A Rop :=
  BiHomPreLie3ColorAlg.ofKupershmidt_hom A (A.adRep hreg) hreg.alpha_bijective hreg.beta_bijective
    Rop ((isBiHomLie3RotaBaxter_iff_kupershmidt_ad A hreg Rop).mp hR)

end RotaBaxter

end KupershmidtAndRotaBaxter

/-! ### 3. Non-degenerate twisted and symmetric `3`-BiHom-pre-Lie color witnesses -/

section Witness

private def stdVecPL4 (K : Type*) [Field K] (i : Fin 4) : Fin 4 → K :=
  LinearMap.single K (fun _ : Fin 4 ↦ K) i 1

private def finSpanGradingPL4 (K : Type*) [Field K] {Γ : Type*}
    (d : Fin 4 → Γ) (a : Γ) : Submodule K (Fin 4 → K) :=
  Submodule.span K (stdVecPL4 K '' {i | d i = a})

private lemma stdVecPL4_mem (K : Type*) [Field K] {Γ : Type*} (d : Fin 4 → Γ) (i : Fin 4) :
    stdVecPL4 K i ∈ finSpanGradingPL4 K d (d i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma smul_units_commPL4 {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (r : K) (u : Kˣ) (m : M) : r • u • m = u • r • m := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

@[instance_reducible]
private noncomputable def decompositionFinSpanGradingPL4 (K : Type*) [Field K] {Γ : Type*}
    [DecidableEq Γ] (d : Fin 4 → Γ) : DirectSum.Decomposition (finSpanGradingPL4 K d) := by
  have h := (_root_.Pi.basisFun K (Fin 4)).isInternal_span_image_fiber d
  have hfam : (fun a : Γ ↦
      Submodule.span K (_root_.Pi.basisFun K (Fin 4) '' {i | d i = a})) =
      finSpanGradingPL4 K d := by
    funext a; congr 1; ext v; simp [_root_.Pi.basisFun_apply, stdVecPL4]
  rw [hfam] at h; exact h.chooseDecomposition

private lemma isEvenTrilinear_finSpanGradingPL4 (K : Type*) [Field K] {Γ : Type*}
    [AddCommGroup Γ] (d : Fin 4 → Γ)
    {B : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (hcoord : ∀ (i j k l : Fin 4), d l ≠ d i + d j + d k →
      B (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) l = 0) :
    IsEvenTrilinear (finSpanGradingPL4 K d) (finSpanGradingPL4 K d)
      (finSpanGradingPL4 K d) (finSpanGradingPL4 K d) B := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction
    (p := fun u _ ↦ B u y z ∈ finSpanGradingPL4 K d (a + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ B (stdVecPL4 K i) v z ∈ finSpanGradingPL4 K d (d i + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun w _ ↦ B (stdVecPL4 K i) (stdVecPL4 K j) w ∈ finSpanGradingPL4 K d (d i + d j + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : B (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      ∑ l : Fin 4, B (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) l • stdVecPL4 K l := by
    funext t; simp [stdVecPL4, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl : d l = d i + d j + d k
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVecPL4_mem K d l)
  · rw [hcoord i j k l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma trilinear_skew12_finSpanGradingPL4 (K : Type*) [Field K] {Γ : Type*}
    [AddCommGroup Γ] (d : Fin 4 → Γ) (ε : CommutationFactor Γ K)
    {B : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (hgen : ∀ i j k : Fin 4, B (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(ε (d i) (d j) • B (stdVecPL4 K j) (stdVecPL4 K i) (stdVecPL4 K k))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ finSpanGradingPL4 K d a →
      y ∈ finSpanGradingPL4 K d b → z ∈ finSpanGradingPL4 K d c →
      B x y z = -(ε a b • B y x z) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε a b • B y x' z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commPL4]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVecPL4 K i) y' z = -(ε (d i) b • B y' (stdVecPL4 K i) z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commPL4]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVecPL4 K i) (stdVecPL4 K j) z' =
        -(ε (d i) (d j) • B (stdVecPL4 K j) (stdVecPL4 K i) z'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul]; rw [h1, smul_neg, smul_units_commPL4]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private lemma trilinear_skew23_finSpanGradingPL4 (K : Type*) [Field K] {Γ : Type*}
    [AddCommGroup Γ] (d : Fin 4 → Γ) (ε : CommutationFactor Γ K)
    {B : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (hgen : ∀ i j k : Fin 4, B (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(ε (d j) (d k) • B (stdVecPL4 K i) (stdVecPL4 K k) (stdVecPL4 K j))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ finSpanGradingPL4 K d a →
      y ∈ finSpanGradingPL4 K d b → z ∈ finSpanGradingPL4 K d c →
      B x y z = -(ε b c • B x z y) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε b c • B x' z y))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commPL4]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVecPL4 K i) y' z = -(ε b c • B (stdVecPL4 K i) z y'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commPL4]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVecPL4 K i) (stdVecPL4 K j) z' =
        -(ε (d j) c • B (stdVecPL4 K i) z' (stdVecPL4 K j)))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_commPL4]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private def coord3Form {K : Type*} [Field K] (c₀ c₁ c₂ : K) (x y z : Fin 4 → K) : K :=
  c₀ * (x 0 * y 1 - y 0 * x 1) * z 2 +
    c₁ * (z 0 * x 1 - x 0 * z 1) * y 2 +
    c₂ * (y 0 * z 1 - z 0 * y 1) * x 2

private lemma coord3Form_stdVec (K : Type*) [Field K] (c₀ c₁ c₂ : K) (i j k : Fin 4) :
    coord3Form c₀ c₁ c₂ (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      match i, j, k with
      | 0, 1, 2 => c₀
      | 1, 0, 2 => -c₀
      | 1, 2, 0 => c₁
      | 0, 2, 1 => -c₁
      | 2, 0, 1 => c₂
      | 2, 1, 0 => -c₂
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [coord3Form, stdVecPL4]

private def coord3Bracket (K : Type*) [Field K] (c₀ c₁ c₂ : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z l ↦ match l with
          | 0 => 0
          | 1 => 0
          | 2 => 0
          | 3 => coord3Form c₀ c₁ c₂ x y z
        map_add' := fun _ _ ↦ by funext l; fin_cases l <;> simp [coord3Form]; ring
        map_smul' := fun _ _ ↦ by funext l; fin_cases l <;> simp [coord3Form]; ring })
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [coord3Form]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [coord3Form]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [coord3Form]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [coord3Form]; ring)

private lemma coord3Bracket_lt3_eq_zero {K : Type*} [Field K] (c₀ c₁ c₂ : K)
    (x y z : Fin 4 → K) :
    coord3Bracket K c₀ c₁ c₂ x y z 0 = 0 ∧
      coord3Bracket K c₀ c₁ c₂ x y z 1 = 0 ∧
      coord3Bracket K c₀ c₁ c₂ x y z 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private lemma coord3Bracket_nested_eq_zero {K : Type*} [Field K] (c₀ c₁ c₂ : K)
    {x y z : Fin 4 → K} (h : (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
      (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) ∨ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0)) :
    coord3Bracket K c₀ c₁ c₂ x y z = 0 := by
  funext l
  fin_cases l
  · rfl
  · rfl
  · rfl
  · rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [coord3Bracket, coord3Form, h0, h1, h2]

private def diagLinPL4 {K : Type*} [Field K] (c : Fin 4 → K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x i := c i * x i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

private lemma diagLinPL4_isEven (K : Type*) [Field K] {Γ : Type*} (d : Fin 4 → Γ) (c : Fin 4 → K) :
    IsEvenLinear (finSpanGradingPL4 K d) (finSpanGradingPL4 K d) (diagLinPL4 c) := by
  intro a x hx
  refine Submodule.span_induction
    (p := fun u _ ↦ diagLinPL4 c u ∈ finSpanGradingPL4 K d a)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  have hdiag : diagLinPL4 c (stdVecPL4 K i) = c i • stdVecPL4 K i := by
    funext k; by_cases hki : k = i
    · subst hki; simp [diagLinPL4, stdVecPL4]
    · simp [diagLinPL4, stdVecPL4, hki]
  rw [hdiag]; exact Submodule.smul_mem _ _ (stdVecPL4_mem K d i)

private lemma diagLinPL4_bijective {K : Type*} [Field K] {c d : Fin 4 → K}
    (hcd : ∀ i, c i * d i = 1) : Function.Bijective (diagLinPL4 c) :=
  ⟨fun x y h ↦ by
      funext i; have hi := congrArg (· i) h; dsimp [diagLinPL4] at hi
      calc x i = (c i * d i) * x i := by rw [hcd i, one_mul]
        _ = d i * (c i * x i) := by ring
        _ = d i * (c i * y i) := by rw [hi]
        _ = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul],
    fun y ↦ ⟨diagLinPL4 d y, by
      funext i; dsimp [diagLinPL4]
      calc c i * (d i * y i) = (c i * d i) * y i := by ring
        _ = y i := by rw [hcd i, one_mul]⟩⟩

private lemma diagLinPL4_coord3Bracket {K : Type*} [Field K] (c₀ c₁ c₂ s₀ s₁ s₂ : K)
    (x y z : Fin 4 → K) :
    diagLinPL4 ![s₀, s₁, s₂, s₀ * s₁ * s₂] (coord3Bracket K c₀ c₁ c₂ x y z) =
      coord3Bracket K c₀ c₁ c₂
        (diagLinPL4 ![s₀, s₁, s₂, s₀ * s₁ * s₂] x)
        (diagLinPL4 ![s₀, s₁, s₂, s₀ * s₁ * s₂] y)
        (diagLinPL4 ![s₀, s₁, s₂, s₀ * s₁ * s₂] z) := by
  funext l; fin_cases l <;> simp [diagLinPL4, coord3Bracket, coord3Form]; ring

private lemma coord3Bracket_rop_left {K : Type*} [Field K] (c₀ c₁ c₂ : K) (x y z : Fin 4 → K) :
    coord3Bracket K c₀ c₁ c₂ (diagLinPL4 ![1, 1, 1, 1 / 3] x) y z =
      coord3Bracket K c₀ c₁ c₂ x y z := by
  funext l; fin_cases l <;> simp [diagLinPL4, coord3Bracket, coord3Form]

private lemma coord3Bracket_rop_mid {K : Type*} [Field K] (c₀ c₁ c₂ : K) (x y z : Fin 4 → K) :
    coord3Bracket K c₀ c₁ c₂ x (diagLinPL4 ![1, 1, 1, 1 / 3] y) z =
      coord3Bracket K c₀ c₁ c₂ x y z := by
  funext l; fin_cases l <;> simp [diagLinPL4, coord3Bracket, coord3Form]

private lemma coord3Bracket_rop_right {K : Type*} [Field K] (c₀ c₁ c₂ : K) (x y z : Fin 4 → K) :
    coord3Bracket K c₀ c₁ c₂ x y (diagLinPL4 ![1, 1, 1, 1 / 3] z) =
      coord3Bracket K c₀ c₁ c₂ x y z := by
  funext l; fin_cases l <;> simp [diagLinPL4, coord3Bracket, coord3Form]

private lemma diagLinPL4_third_three_smul {K : Type*} [Field K] [CharZero K] (v : Fin 4 → K)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv2 : v 2 = 0) :
    diagLinPL4 ![1, 1, 1, 1 / 3] (v + v + v) = v := by
  funext l; fin_cases l <;> simp [diagLinPL4, hv0, hv1, hv2]; ring

private lemma diagLinPL4_comp_comm {K : Type*} [Field K] (c d : Fin 4 → K) :
    (diagLinPL4 c).comp (diagLinPL4 d) = (diagLinPL4 d).comp (diagLinPL4 c) := by
  refine LinearMap.ext fun x ↦ funext fun l ↦ ?_
  simp [diagLinPL4]; ring

private lemma coord3Bracket_rop_identity {K : Type*} [Field K] [CharZero K]
    (c₀ c₁ c₂ : K) (x y z : Fin 4 → K) :
    coord3Bracket K c₀ c₁ c₂ (diagLinPL4 ![1, 1, 1, 1 / 3] x)
        (diagLinPL4 ![1, 1, 1, 1 / 3] y) (diagLinPL4 ![1, 1, 1, 1 / 3] z) =
      diagLinPL4 ![1, 1, 1, 1 / 3]
        (coord3Bracket K c₀ c₁ c₂ (diagLinPL4 ![1, 1, 1, 1 / 3] x)
            (diagLinPL4 ![1, 1, 1, 1 / 3] y) z +
          coord3Bracket K c₀ c₁ c₂ (diagLinPL4 ![1, 1, 1, 1 / 3] x) y
            (diagLinPL4 ![1, 1, 1, 1 / 3] z) +
          coord3Bracket K c₀ c₁ c₂ x (diagLinPL4 ![1, 1, 1, 1 / 3] y)
            (diagLinPL4 ![1, 1, 1, 1 / 3] z)) := by
  simp only [coord3Bracket_rop_left, coord3Bracket_rop_mid, coord3Bracket_rop_right]
  exact (diagLinPL4_third_three_smul (coord3Bracket K c₀ c₁ c₂ x y z) rfl rfl rfl).symm

/-- Non-degenerate witness for `BiHomPreLie3ColorAlg.ofRotaBaxter`: over any characteristic-zero
field `K`, on a `4`-dimensional `(ℤ × ℤ)`-graded `K`-algebra with non-symmetric commutation factor
`skewExpIntProd 2`, there exist a regular `3`-BiHom-Lie color algebra `A`, a nonzero weight-zero
Rota–Baxter operator `Rop`, and the induced genuinely twisted (`α ≠ β`, `¬ B.IsPreLie3Color`)
`3`-BiHom-pre-Lie color algebra `B` with both `B.brace ≠ 0` and `B.commutator ≠ 0`. -/
theorem exists_nontrivial_bihomPreLie3_rotaBaxter_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K)
      (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular)
      (Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) (hRB : IsBiHomLie3RotaBaxter A Rop),
      let _ := h𝒢
      let B := BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hRB
      ¬ ε.IsSymmetric ∧ Rop ≠ 0 ∧ B.alpha ≠ B.beta ∧ ¬ B.IsPreLie3Color ∧
        (∃ x y z, B.brace x y z ≠ 0) ∧ (∃ x y z, B.commutator x y z ≠ 0) := by
  obtain ⟨𝒢, h𝒢, ε, A, Rop, hnsym, hreg, hαβ, hnotLie, hRB, ⟨x, y, z, hbr⟩, ⟨u, v, w, hrb⟩⟩ :=
    exists_nontrivial_bihomLie3_rotaBaxter_witness (K := K)
  let _ : DirectSum.Decomposition 𝒢 := h𝒢
  let B := BiHomPreLie3ColorAlg.ofRotaBaxter A hreg Rop hRB
  have hRop_ne : Rop ≠ 0 := fun h0 ↦ hbr (by simp [h0])
  have hbrace_ne : ∃ x y z, B.brace x y z ≠ 0 := by
    refine ⟨x, y, Rop z, ?_⟩
    simpa only [B, BiHomPreLie3ColorAlg.ofRotaBaxter_brace, rotaBaxterPreLieBrace_apply] using hbr
  have hcomm_ne : ∃ x y z, B.commutator x y z ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have heq : B.subAdjacent.bracket = rotaBaxterBracket A Rop := by
      rw [homogeneous_trilinearMap_ext 𝒢 𝒢 𝒢]
      intro a b c x' y' z' hx' hy' hz'
      exact BiHomPreLie3ColorAlg.ofRotaBaxter_subAdjacent_eq A hreg Rop hRB hx' hy' hz'
    have h0 : rotaBaxterBracket A Rop u v w = 0 := by
      rw [← heq]; exact hzero u v w
    exact hrb h0
  exact ⟨𝒢, h𝒢, ε, A, hreg, Rop, hRB, hnsym, hRop_ne, hαβ, hnotLie, hbrace_ne, hcomm_ne⟩

private def witPLDeg : Fin 4 → ℤ × ℤ := ![(1, 0), (1, 0), (0, 1), (2, 1)]

private def witPLEps (K : Type*) [Field K] [CharZero K] : CommutationFactor (ℤ × ℤ) K :=
  CommutationFactor.skewExpIntProd (Units.mk0 (2 : K) two_ne_zero)

private def witPLGrading (K : Type*) [Field K] : ℤ × ℤ → Submodule K (Fin 4 → K) :=
  finSpanGradingPL4 K witPLDeg

@[instance_reducible]
private noncomputable def witPLDecomp (K : Type*) [Field K] :
    DirectSum.Decomposition (witPLGrading K) :=
  decompositionFinSpanGradingPL4 K witPLDeg

private lemma witPL_even (K : Type*) [Field K] :
    IsEvenTrilinear (witPLGrading K) (witPLGrading K) (witPLGrading K) (witPLGrading K)
      (coord3Bracket K 4 2 1) := by
  refine isEvenTrilinear_finSpanGradingPL4 K witPLDeg fun i j k l hdeg ↦ ?_
  fin_cases l
  · rfl
  · rfl
  · rfl
  · change coord3Form 4 2 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) = 0
    rw [coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hdeg | rfl

private lemma witPL_eps_table (K : Type*) [Field K] [CharZero K] (i j : Fin 4) :
    ((witPLEps K (witPLDeg i) (witPLDeg j) : Kˣ) : K) =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) then 2
      else if (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 / 2
      else if i = 2 ∧ j = 3 then 1 / 4
      else if i = 3 ∧ j = 2 then 4
      else 1 := by
  simp only [witPLEps, CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  fin_cases i <;> fin_cases j <;> norm_num [witPLDeg]

private lemma witPL_eps_0_12 (K : Type*) [Field K] [CharZero K] :
    ((witPLEps K (witPLDeg 0) (witPLDeg 1 + witPLDeg 2) : Kˣ) : K) = 2 := by
  simp only [witPLEps, CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  norm_num [witPLDeg]

private lemma witPL_skew12 (K : Type*) [Field K] [CharZero K] :
    ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLGrading K a → y ∈ witPLGrading K b → z ∈ witPLGrading K c →
      coord3Bracket K 4 2 1 x y z = -(witPLEps K a b • coord3Bracket K 4 2 1 y x z) := by
  refine trilinear_skew12_finSpanGradingPL4 K witPLDeg (witPLEps K) fun i j k ↦ ?_
  rw [Units.smul_def]
  funext l; fin_cases l
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · change coord3Form 4 2 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(((witPLEps K (witPLDeg i) (witPLDeg j) : Kˣ) : K) *
        coord3Form 4 2 1 (stdVecPL4 K j) (stdVecPL4 K i) (stdVecPL4 K k))
    rw [witPL_eps_table K i j, coord3Form_stdVec K, coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma witPL_skew23 (K : Type*) [Field K] [CharZero K] :
    ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLGrading K a → y ∈ witPLGrading K b → z ∈ witPLGrading K c →
      coord3Bracket K 4 2 1 x y z = -(witPLEps K b c • coord3Bracket K 4 2 1 x z y) := by
  refine trilinear_skew23_finSpanGradingPL4 K witPLDeg (witPLEps K) fun i j k ↦ ?_
  rw [Units.smul_def]
  funext l; fin_cases l
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · change coord3Form 4 2 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(((witPLEps K (witPLDeg j) (witPLDeg k) : Kˣ) : K) *
        coord3Form 4 2 1 (stdVecPL4 K i) (stdVecPL4 K k) (stdVecPL4 K j))
    rw [witPL_eps_table K j k, coord3Form_stdVec K, coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma witPL_fundamental (K : Type*) [Field K] [CharZero K] :
    ∀ ⦃a b c d e : ℤ × ℤ⦄ ⦃x y z u v : Fin 4 → K⦄,
      x ∈ witPLGrading K a → y ∈ witPLGrading K b → z ∈ witPLGrading K c →
      u ∈ witPLGrading K d → v ∈ witPLGrading K e →
      coord3Bracket K 4 2 1 x y (coord3Bracket K 4 2 1 z u v) =
        coord3Bracket K 4 2 1 (coord3Bracket K 4 2 1 x y z) u v +
          witPLEps K (a + b) c • coord3Bracket K 4 2 1 z (coord3Bracket K 4 2 1 x y u) v +
          witPLEps K (a + b) (c + d) • coord3Bracket K 4 2 1 z u (coord3Bracket K 4 2 1 x y v) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [
      coord3Bracket_nested_eq_zero (4 : K) 2 1
        (Or.inr (Or.inr (coord3Bracket_lt3_eq_zero 4 2 1 _ _ _))),
      coord3Bracket_nested_eq_zero (4 : K) 2 1
        (Or.inl (coord3Bracket_lt3_eq_zero 4 2 1 _ _ _)),
      coord3Bracket_nested_eq_zero (4 : K) 2 1
        (Or.inr (Or.inl (coord3Bracket_lt3_eq_zero 4 2 1 _ _ _))),
      smul_zero, add_zero]

private def witPLLie (K : Type*) [Field K] [CharZero K] :
    Lie3ColorAlg (witPLGrading K) (witPLEps K) where
  bracket := coord3Bracket K 4 2 1
  bracket_even := witPL_even K
  skew_12 := witPL_skew12 K
  skew_23 := witPL_skew23 K
  fundamental := witPL_fundamental K

private lemma witPL_isRB (K : Type*) [Field K] [CharZero K] :
    IsBiHomLie3RotaBaxter (BiHomLie3ColorAlg.ofLie3Color (witPLLie K))
      (diagLinPL4 ![1, 1, 1, (1 / 3 : K)]) where
  even := diagLinPL4_isEven K witPLDeg _
  comm_alpha := rfl
  comm_beta := rfl
  rotaBaxter _ _ _ x y z _ _ _ := coord3Bracket_rop_identity 4 2 1 x y z

private noncomputable def witPLPreLie (K : Type*) [Field K] [CharZero K] :
    let _ := witPLDecomp K
    PreLie3ColorAlg (witPLGrading K) (witPLEps K) :=
  let _ := witPLDecomp K
  let B₀ := BiHomPreLie3ColorAlg.ofRotaBaxter (BiHomLie3ColorAlg.ofLie3Color (witPLLie K))
    (BiHomLie3ColorAlg.ofLie3Color_isRegular (witPLLie K))
    (diagLinPL4 ![1, 1, 1, (1 / 3 : K)]) (witPL_isRB K)
  { brace := B₀.brace
    brace_even := B₀.brace_even
    brace_skew_12 := B₀.brace_skew_12
    preLie_id1 := B₀.preLie_id1
    preLie_id2 := B₀.preLie_id2 }

private lemma witPLPreLie_brace_apply (K : Type*) [Field K] [CharZero K] (x y z : Fin 4 → K) :
    (let _ := witPLDecomp K; (witPLPreLie K).brace x y z) = coord3Bracket K 4 2 1 x y z := by
  let _ := witPLDecomp K
  change coord3Bracket K 4 2 1 (diagLinPL4 ![1, 1, 1, 1 / 3] x)
    (diagLinPL4 ![1, 1, 1, 1 / 3] y) z = coord3Bracket K 4 2 1 x y z
  rw [coord3Bracket_rop_left, coord3Bracket_rop_mid]

/-- Non-degenerate joint witness for `PreLie3ColorAlg` and `BiHomPreLie3ColorAlg.ofPreLie3Twist`:
over any characteristic-zero field `K`, on a `4`-dimensional `(ℤ × ℤ)`-graded `K`-algebra with
non-symmetric commutation factor `skewExpIntProd 2`, there exist an untwisted `3`-pre-Lie color
algebra `P` (with nonzero `P.brace` and `untwistedPreLie3Comm`) and commuting even automorphisms
`α ≠ β` satisfying all Yau twisting hypotheses of `BiHomPreLie3ColorAlg.ofPreLie3Twist`, yielding
a genuinely twisted `3`-BiHom-pre-Lie color algebra `B` with `¬ B.IsPreLie3Color`, `B.brace ≠ 0`,
and `B.commutator ≠ 0`. -/
theorem exists_nontrivial_preLie3_twist_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K)
      (P : let _ := h𝒢; PreLie3ColorAlg 𝒢 ε)
      (α β : (Fin 4 → K) →ₗ[K] (Fin 4 → K))
      (hα : IsEvenLinear 𝒢 𝒢 α) (hβ : IsEvenLinear 𝒢 𝒢 β)
      (hcomm : α.comp β = β.comp α)
      (hα_bij : Function.Bijective α) (hβ_bij : Function.Bijective β)
      (hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
        α (P.brace x y z) = P.brace (α x) (α y) (α z))
      (hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
        β (P.brace x y z) = P.brace (β x) (β y) (β z)),
      let _ := h𝒢
      let B := BiHomPreLie3ColorAlg.ofPreLie3Twist P α β hα hβ hcomm hα_bij hβ_bij hα_br hβ_br
      ¬ ε.IsSymmetric ∧ α ≠ β ∧
        (∃ x y z, P.brace x y z ≠ 0) ∧
        (∃ x y z, untwistedPreLie3Comm 𝒢 ε P.brace x y z ≠ 0) ∧
        ¬ B.IsPreLie3Color ∧
        (∃ x y z, B.brace x y z ≠ 0) ∧
        (∃ x y z, B.commutator x y z ≠ 0) := by
  let _ := witPLDecomp K
  let α : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinPL4 ![2, 2, 3, 12]
  let β : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinPL4 ![5, 5, 7, 175]
  have hα : IsEvenLinear (witPLGrading K) (witPLGrading K) α := diagLinPL4_isEven K witPLDeg _
  have hβ : IsEvenLinear (witPLGrading K) (witPLGrading K) β := diagLinPL4_isEven K witPLDeg _
  have hcomm : α.comp β = β.comp α := diagLinPL4_comp_comm _ _
  have hα_bij : Function.Bijective α :=
    diagLinPL4_bijective (d := ![1 / 2, 1 / 2, 1 / 3, 1 / 12]) (fun i ↦ by fin_cases i <;> norm_num)
  have hβ_bij : Function.Bijective β :=
    diagLinPL4_bijective (d := ![1 / 5, 1 / 5, 1 / 7, 1 / 175])
      (fun i ↦ by fin_cases i <;> norm_num)
  have hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLGrading K a → y ∈ witPLGrading K b → z ∈ witPLGrading K c →
      α ((witPLPreLie K).brace x y z) = (witPLPreLie K).brace (α x) (α y) (α z) :=
    fun _ _ _ x y z _ _ _ ↦ by
      rw [witPLPreLie_brace_apply, witPLPreLie_brace_apply]
      have h12 : (12 : K) = 2 * 2 * 3 := by norm_num
      simpa only [α, h12] using diagLinPL4_coord3Bracket 4 2 1 2 2 3 x y z
  have hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLGrading K a → y ∈ witPLGrading K b → z ∈ witPLGrading K c →
      β ((witPLPreLie K).brace x y z) = (witPLPreLie K).brace (β x) (β y) (β z) :=
    fun _ _ _ x y z _ _ _ ↦ by
      rw [witPLPreLie_brace_apply, witPLPreLie_brace_apply]
      have h175 : (175 : K) = 5 * 5 * 7 := by norm_num
      simpa only [β, h175] using diagLinPL4_coord3Bracket 4 2 1 5 5 7 x y z
  let B := BiHomPreLie3ColorAlg.ofPreLie3Twist (witPLPreLie K) α β hα hβ hcomm
    hα_bij hβ_bij hα_br hβ_br
  have hu : (Units.mk0 (2 : K) two_ne_zero) ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa using congrArg Units.val h
    norm_num at hval
  refine ⟨witPLGrading K, witPLDecomp K, witPLEps K, witPLPreLie K, α, β, hα, hβ, hcomm,
    hα_bij, hβ_bij, hα_br, hβ_br, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hαβ
    have h0 := congrArg (· (stdVecPL4 K 0) 0) hαβ
    norm_num [α, β, diagLinPL4, stdVecPL4] at h0
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    rw [witPLPreLie_brace_apply] at h0
    have h3 := congrArg (· 3) h0
    norm_num [coord3Bracket, coord3Form, stdVecPL4] at h3
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    rw [untwistedPreLie3Comm_of_mem (witPLGrading K) (witPLEps K) (witPLPreLie K).brace
      (stdVecPL4_mem K witPLDeg 0) (stdVecPL4_mem K witPLDeg 1)
      (stdVecPL4_mem K witPLDeg 2), witPLPreLie_brace_apply, witPLPreLie_brace_apply,
      witPLPreLie_brace_apply] at h0
    have h3 := congrArg (· 3) h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      witPL_eps_table K 1 2, witPL_eps_0_12 K] at h3
    norm_num [coord3Bracket, coord3Form, stdVecPL4] at h3
  · rintro ⟨hαid, _⟩
    have h0 := congrArg (· (stdVecPL4 K 0) 0) hαid
    norm_num [B, α, diagLinPL4, stdVecPL4] at h0
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    rw [BiHomPreLie3ColorAlg.ofPreLie3Twist_brace, twistPreLieBrace_apply,
      witPLPreLie_brace_apply] at h0
    have h3 := congrArg (· 3) h0
    norm_num [α, β, diagLinPL4, coord3Bracket, coord3Form, stdVecPL4] at h3
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    rw [BiHomPreLie3ColorAlg.ofPreLie3Twist_commutator (witPLPreLie K) α β hα hβ hcomm
        hα_bij hβ_bij hα_br hβ_br (stdVecPL4_mem K witPLDeg 0)
        (stdVecPL4_mem K witPLDeg 1) (stdVecPL4_mem K witPLDeg 2),
      untwistedPreLie3Comm_of_mem (witPLGrading K) (witPLEps K) (witPLPreLie K).brace
        (hα (stdVecPL4_mem K witPLDeg 0)) (hα (stdVecPL4_mem K witPLDeg 1))
        (hβ (stdVecPL4_mem K witPLDeg 2)),
      witPLPreLie_brace_apply, witPLPreLie_brace_apply, witPLPreLie_brace_apply] at h0
    have h3 := congrArg (· 3) h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      witPL_eps_table K 1 2, witPL_eps_0_12 K] at h3
    norm_num [α, β, diagLinPL4, coord3Bracket, coord3Form, stdVecPL4] at h3

private def witPLSymmDeg : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

private def witPLSymmGrading (K : Type*) [Field K] : ZMod 2 → Submodule K (Fin 4 → K) :=
  finSpanGradingPL4 K witPLSymmDeg

@[instance_reducible]
private noncomputable def witPLSymmDecomp (K : Type*) [Field K] :
    DirectSum.Decomposition (witPLSymmGrading K) :=
  decompositionFinSpanGradingPL4 K witPLSymmDeg

private lemma witPLSymm_even (K : Type*) [Field K] :
    IsEvenTrilinear (witPLSymmGrading K) (witPLSymmGrading K) (witPLSymmGrading K)
      (witPLSymmGrading K) (coord3Bracket K 1 1 1) := by
  refine isEvenTrilinear_finSpanGradingPL4 K witPLSymmDeg fun i j k l hdeg ↦ ?_
  fin_cases l
  · rfl
  · rfl
  · rfl
  · change coord3Form 1 1 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) = 0
    rw [coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hdeg | rfl

private lemma witPLSymm_eps_table (K : Type*) [Field K] (i j : Fin 4) :
    ((CommutationFactor.koszulZMod2 K (witPLSymmDeg i) (witPLSymmDeg j) : Kˣ) : K) =
      if (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -1 else 1 := by
  rw [CommutationFactor.koszulZMod2_apply, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [show (witPLSymmDeg _ * witPLSymmDeg _).val = 1 from rfl]; norm_num)
    | (rw [show (witPLSymmDeg _ * witPLSymmDeg _).val = 0 from rfl]; norm_num)

private lemma witPLSymm_skew12 (K : Type*) [Field K] :
    ∀ ⦃a b c : ZMod 2⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLSymmGrading K a → y ∈ witPLSymmGrading K b → z ∈ witPLSymmGrading K c →
      coord3Bracket K 1 1 1 x y z =
        -(CommutationFactor.koszulZMod2 K a b • coord3Bracket K 1 1 1 y x z) := by
  refine trilinear_skew12_finSpanGradingPL4 K witPLSymmDeg (CommutationFactor.koszulZMod2 K)
    fun i j k ↦ ?_
  rw [Units.smul_def]
  funext l; fin_cases l
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · change coord3Form 1 1 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(((CommutationFactor.koszulZMod2 K (witPLSymmDeg i) (witPLSymmDeg j) : Kˣ) : K) *
        coord3Form 1 1 1 (stdVecPL4 K j) (stdVecPL4 K i) (stdVecPL4 K k))
    rw [witPLSymm_eps_table K i j, coord3Form_stdVec K, coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma witPLSymm_skew23 (K : Type*) [Field K] :
    ∀ ⦃a b c : ZMod 2⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLSymmGrading K a → y ∈ witPLSymmGrading K b → z ∈ witPLSymmGrading K c →
      coord3Bracket K 1 1 1 x y z =
        -(CommutationFactor.koszulZMod2 K b c • coord3Bracket K 1 1 1 x z y) := by
  refine trilinear_skew23_finSpanGradingPL4 K witPLSymmDeg (CommutationFactor.koszulZMod2 K)
    fun i j k ↦ ?_
  rw [Units.smul_def]
  funext l; fin_cases l
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · simp [coord3Bracket]
  · change coord3Form 1 1 1 (stdVecPL4 K i) (stdVecPL4 K j) (stdVecPL4 K k) =
      -(((CommutationFactor.koszulZMod2 K (witPLSymmDeg j) (witPLSymmDeg k) : Kˣ) : K) *
        coord3Form 1 1 1 (stdVecPL4 K i) (stdVecPL4 K k) (stdVecPL4 K j))
    rw [witPLSymm_eps_table K j k, coord3Form_stdVec K, coord3Form_stdVec K]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma witPLSymm_fundamental (K : Type*) [Field K] :
    ∀ ⦃a b c d e : ZMod 2⦄ ⦃x y z u v : Fin 4 → K⦄,
      x ∈ witPLSymmGrading K a → y ∈ witPLSymmGrading K b → z ∈ witPLSymmGrading K c →
      u ∈ witPLSymmGrading K d → v ∈ witPLSymmGrading K e →
      coord3Bracket K 1 1 1 x y (coord3Bracket K 1 1 1 z u v) =
        coord3Bracket K 1 1 1 (coord3Bracket K 1 1 1 x y z) u v +
          CommutationFactor.koszulZMod2 K (a + b) c •
            coord3Bracket K 1 1 1 z (coord3Bracket K 1 1 1 x y u) v +
          CommutationFactor.koszulZMod2 K (a + b) (c + d) •
            coord3Bracket K 1 1 1 z u (coord3Bracket K 1 1 1 x y v) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [
      coord3Bracket_nested_eq_zero (1 : K) 1 1
        (Or.inr (Or.inr (coord3Bracket_lt3_eq_zero 1 1 1 _ _ _))),
      coord3Bracket_nested_eq_zero (1 : K) 1 1
        (Or.inl (coord3Bracket_lt3_eq_zero 1 1 1 _ _ _)),
      coord3Bracket_nested_eq_zero (1 : K) 1 1
        (Or.inr (Or.inl (coord3Bracket_lt3_eq_zero 1 1 1 _ _ _))),
      smul_zero, add_zero]

private def witPLSymmLie (K : Type*) [Field K] :
    Lie3ColorAlg (witPLSymmGrading K) (CommutationFactor.koszulZMod2 K) where
  bracket := coord3Bracket K 1 1 1
  bracket_even := witPLSymm_even K
  skew_12 := witPLSymm_skew12 K
  skew_23 := witPLSymm_skew23 K
  fundamental := witPLSymm_fundamental K

private lemma witPLSymm_alpha_bracket (K : Type*) [Field K] :
    ∀ ⦃a b c : ZMod 2⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLSymmGrading K a → y ∈ witPLSymmGrading K b → z ∈ witPLSymmGrading K c →
      diagLinPL4 ![2, 2, 3, (12 : K)] ((witPLSymmLie K).bracket x y z) =
        (witPLSymmLie K).bracket (diagLinPL4 ![2, 2, 3, 12] x)
          (diagLinPL4 ![2, 2, 3, 12] y) (diagLinPL4 ![2, 2, 3, 12] z) :=
  fun _ _ _ x y z _ _ _ ↦ by
    have h12 : (12 : K) = 2 * 2 * 3 := by norm_num
    simpa only [witPLSymmLie, h12] using diagLinPL4_coord3Bracket 1 1 1 2 2 3 x y z

private lemma witPLSymm_beta_bracket (K : Type*) [Field K] :
    ∀ ⦃a b c : ZMod 2⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ witPLSymmGrading K a → y ∈ witPLSymmGrading K b → z ∈ witPLSymmGrading K c →
      diagLinPL4 ![5, 5, 7, (175 : K)] ((witPLSymmLie K).bracket x y z) =
        (witPLSymmLie K).bracket (diagLinPL4 ![5, 5, 7, 175] x)
          (diagLinPL4 ![5, 5, 7, 175] y) (diagLinPL4 ![5, 5, 7, 175] z) :=
  fun _ _ _ x y z _ _ _ ↦ by
    have h175 : (175 : K) = 5 * 5 * 7 := by norm_num
    simpa only [witPLSymmLie, h175] using diagLinPL4_coord3Bracket 1 1 1 5 5 7 x y z

private def witPLSymmAlg (K : Type*) [Field K] :
    BiHomLie3ColorAlg (witPLSymmGrading K) (CommutationFactor.koszulZMod2 K) :=
  BiHomLie3ColorAlg.ofLie3Twist (witPLSymmLie K)
    (diagLinPL4 ![2, 2, 3, 12]) (diagLinPL4 ![5, 5, 7, 175])
    (diagLinPL4_isEven K witPLSymmDeg _) (diagLinPL4_isEven K witPLSymmDeg _)
    (diagLinPL4_comp_comm _ _) (witPLSymm_beta_bracket K)

private lemma witPLSymmAlg_isRegular (K : Type*) [Field K] [CharZero K] :
    (witPLSymmAlg K).IsRegular :=
  ⟨BiHomLie3ColorAlg.ofLie3Twist_isMultiplicative (witPLSymmLie K)
      (diagLinPL4 ![2, 2, 3, 12]) (diagLinPL4 ![5, 5, 7, 175])
      (diagLinPL4_isEven K witPLSymmDeg _) (diagLinPL4_isEven K witPLSymmDeg _)
      (diagLinPL4_comp_comm _ _) (witPLSymm_alpha_bracket K) (witPLSymm_beta_bracket K),
    diagLinPL4_bijective (d :=
      ![1 / 2, 1 / 2, 1 / 3, 1 / 12]) (fun i ↦ by fin_cases i <;> norm_num),
    diagLinPL4_bijective (d := ![1 / 5, 1 / 5, 1 / 7, 1 / 175])
      (fun i ↦ by fin_cases i <;> norm_num)⟩

private lemma witPLSymmAlg_bracket_apply (K : Type*) [Field K] (x y z : Fin 4 → K) :
    (witPLSymmAlg K).bracket x y z =
      coord3Bracket K 1 1 1 (diagLinPL4 ![2, 2, 3, 12] x)
        (diagLinPL4 ![2, 2, 3, 12] y) (diagLinPL4 ![5, 5, 7, 175] z) := rfl

private lemma diagLinPL4_comm_apply {K : Type*} [Field K] (c d : Fin 4 → K) (x : Fin 4 → K) :
    diagLinPL4 c (diagLinPL4 d x) = diagLinPL4 d (diagLinPL4 c x) :=
  LinearMap.congr_fun (diagLinPL4_comp_comm c d) x

private lemma witPLSymmAlg_isRB (K : Type*) [Field K] [CharZero K] :
    IsBiHomLie3RotaBaxter (witPLSymmAlg K) (diagLinPL4 ![1, 1, 1, (1 / 3 : K)]) where
  even := diagLinPL4_isEven K witPLSymmDeg _
  comm_alpha := diagLinPL4_comp_comm _ _
  comm_beta := diagLinPL4_comp_comm _ _
  rotaBaxter _ _ _ x y z _ _ _ := by
    simp only [witPLSymmAlg_bracket_apply,
      diagLinPL4_comm_apply ![(2 : K), 2, 3, 12] ![1, 1, 1, 1 / 3],
      diagLinPL4_comm_apply ![(5 : K), 5, 7, 175] ![1, 1, 1, 1 / 3]]
    exact coord3Bracket_rop_identity 1 1 1
      (diagLinPL4 ![2, 2, 3, 12] x) (diagLinPL4 ![2, 2, 3, 12] y) (diagLinPL4 ![5, 5, 7, 175] z)

/-- Non-degenerate symmetric-`ε` witness for `BiHomPreLie3ColorAlg`: over any characteristic-zero
field `K`, on a `4`-dimensional `(ZMod 2)`-graded `K`-algebra with the symmetric Koszul
commutation factor `koszulZMod2 K`, there exists a genuinely twisted (`B.alpha ≠ B.beta`,
`¬ B.IsPreLie3Color`) `3`-BiHom-pre-Lie color algebra `B` with both `B.brace ≠ 0` and
`B.commutator ≠ 0`. -/
theorem exists_nontrivial_bihomPreLie3_symmetric_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ZMod 2 → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ZMod 2) K)
      (B : let _ := h𝒢; BiHomPreLie3ColorAlg 𝒢 ε),
      let _ := h𝒢
      ε.IsSymmetric ∧ B.alpha ≠ B.beta ∧ ¬ B.IsPreLie3Color ∧
        (∃ x y z, B.brace x y z ≠ 0) ∧ (∃ x y z, B.commutator x y z ≠ 0) := by
  let _ := witPLSymmDecomp K
  let Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinPL4 ![1, 1, 1, 1 / 3]
  let B := BiHomPreLie3ColorAlg.ofRotaBaxter (witPLSymmAlg K) (witPLSymmAlg_isRegular K)
    Rop (witPLSymmAlg_isRB K)
  refine ⟨witPLSymmGrading K, witPLSymmDecomp K, CommutationFactor.koszulZMod2 K, B,
    CommutationFactor.isSymmetric_koszulZMod2 K, ?_, ?_, ?_, ?_⟩
  · intro hαβ
    have h0 := congrArg (· (stdVecPL4 K 0) 0) hαβ
    norm_num [B, witPLSymmAlg, diagLinPL4, stdVecPL4] at h0
  · rintro ⟨hαid, _⟩
    have h0 := congrArg (· (stdVecPL4 K 0) 0) hαid
    norm_num [B, witPLSymmAlg, diagLinPL4, stdVecPL4] at h0
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    have h3 := congrArg (· 3) h0
    norm_num [B, witPLSymmAlg, witPLSymmLie, Rop, diagLinPL4, coord3Bracket, coord3Form,
      stdVecPL4] at h3
  · refine ⟨stdVecPL4 K 0, stdVecPL4 K 1, stdVecPL4 K 2, fun h0 ↦ ?_⟩
    change B.subAdjacent.bracket (stdVecPL4 K 0) (stdVecPL4 K 1) (stdVecPL4 K 2) = 0 at h0
    rw [BiHomPreLie3ColorAlg.ofRotaBaxter_subAdjacent_eq (witPLSymmAlg K)
      (witPLSymmAlg_isRegular K) Rop (witPLSymmAlg_isRB K)
      (stdVecPL4_mem K witPLSymmDeg 0) (stdVecPL4_mem K witPLSymmDeg 1)
      (stdVecPL4_mem K witPLSymmDeg 2)] at h0
    have h3 := congrArg (· 3) h0
    norm_num [rotaBaxterBracket_apply, witPLSymmAlg, witPLSymmLie, Rop, diagLinPL4,
      coord3Bracket, coord3Form, stdVecPL4] at h3

end Witness

end Papers.arxiv_2411_01413
