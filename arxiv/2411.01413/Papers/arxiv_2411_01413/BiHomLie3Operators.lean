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
public import Papers.arxiv_2411_01413.BiHomLie3Reps

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_01413.BiHomPreLie3Defs
import TauCeti.Algebra.DirectSum.Internal

/-!
# Kupershmidt and Rota–Baxter Operators on 3-BiHom-Lie Color Algebras

Formalization of Kupershmidt operators, Rota–Baxter operators of weight zero, the semidirect-product
graph characterization, induced `3`-BiHom-Lie color algebra structures on `V` and `g`, and a
non-degenerate `(ℤ × ℤ)`-graded `K`-witness with non-symmetric commutation factor from the end of
Section 2 of Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`).

## Main declarations

- `Papers.arxiv_2411_01413.IsBiHomLie3Kupershmidt`,
  `Papers.arxiv_2411_01413.IsBiHomLie3RotaBaxter`,
  `Papers.arxiv_2411_01413.isBiHomLie3RotaBaxter_iff_kupershmidt_ad`.
- `Papers.arxiv_2411_01413.IsBiHomLie3Subalgebra`,
  `Papers.arxiv_2411_01413.kupershmidtGraph`,
  `Papers.arxiv_2411_01413.mem_kupershmidtGraph_iff`,
  `Papers.arxiv_2411_01413.isBiHomLie3Kupershmidt_iff_graph_subalgebra`.
- `Papers.arxiv_2411_01413.kupershmidtBracket`,
  `Papers.arxiv_2411_01413.kupershmidtBracket_of_mem`,
  `Papers.arxiv_2411_01413.kupershmidtBracket_even`,
  `Papers.arxiv_2411_01413.kupershmidtBracket_skew_12`,
  `Papers.arxiv_2411_01413.kupershmidtBracket_skew_23`,
  `Papers.arxiv_2411_01413.kupershmidtBracket_bihom_jacobi`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofKupershmidt`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofKupershmidt_isMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofKupershmidt_hom`.
- `Papers.arxiv_2411_01413.rotaBaxterBracket`,
  `Papers.arxiv_2411_01413.rotaBaxterBracket_apply`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofRotaBaxter`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofRotaBaxter_isMultiplicative`,
  `Papers.arxiv_2411_01413.BiHomLie3ColorAlg.ofRotaBaxter_hom`.
- `Papers.arxiv_2411_01413.exists_nontrivial_bihomLie3_rotaBaxter_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 2, lines 645–689):
  - `\label{cond-O-op-3-BiH-Lie-color1}`–`\label{cond-O-op-3-BiH-Lie-color2}`:
    `IsBiHomLie3Kupershmidt`.
  - `\label{RB-op-3-BiH-Lie-color}`: `IsBiHomLie3RotaBaxter`,
    `isBiHomLie3RotaBaxter_iff_kupershmidt_ad` (assuming regularity of `A`).
  - Graph Theorem (lines 661–676): `isBiHomLie3Kupershmidt_iff_graph_subalgebra` (requiring
    multiplicativity of `A` and bijectivity of `α`, `α_V`, `β_V` so `g ⋉ V` is defined).
  - `\label{3-BiH-Lie-color-kup}`: `kupershmidtBracket`, `BiHomLie3ColorAlg.ofKupershmidt`
    (proved directly without requiring multiplicativity or bijectivity on `A`).
  - `\label{ind-3-BiH-Lie-color-RB}`, `\label{3-BiH-Lie-color-RB}`: `rotaBaxterBracket`,
    `BiHomLie3ColorAlg.ofRotaBaxter` (proved directly without requiring regularity or
    multiplicativity).
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

/-! ### 1. Kupershmidt operators, graph theorem, and Rota–Baxter operators -/

section KupershmidtAndRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- Predicate that `T : V →ₗ[R] g` is a Kupershmidt operator on `A` with respect to `M`. -/
structure IsBiHomLie3Kupershmidt {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) : Prop where
  /-- Evenness of `T`. -/
  even : IsEvenLinear 𝒱 𝒢 T
  /-- Intertwining of `T` with `alpha` and `alphaV`. -/
  comm_alpha : A.alpha.comp T = T.comp M.alphaV
  /-- Intertwining of `T` with `beta` and `betaV`. -/
  comm_beta : A.beta.comp T = T.comp M.betaV
  /-- The ternary Kupershmidt operator identity on homogeneous elements. -/
  kupershmidt : ∀ ⦃a b c : Γ⦄ ⦃u v w : V⦄, u ∈ 𝒱 a → v ∈ 𝒱 b → w ∈ 𝒱 c →
    A.bracket (T u) (T v) (T w) =
      T (M.rho (T u) (T v) w -
        ε b c • M.rho (T u) (T ((LinearEquiv.ofBijective M.alphaV hαV).symm (M.betaV w)))
          (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm v)) +
        ε a (b + c) • M.rho (T v) (T ((LinearEquiv.ofBijective M.alphaV hαV).symm (M.betaV w)))
          (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm u)))

/-- Predicate that `Rop : g →ₗ[R] g` is a Rota–Baxter operator of weight zero on `A`. -/
structure IsBiHomLie3RotaBaxter {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) : Prop where
  /-- Evenness of `Rop`. -/
  even : IsEvenLinear 𝒢 𝒢 Rop
  /-- Commutation of `Rop` with `alpha`. -/
  comm_alpha : A.alpha.comp Rop = Rop.comp A.alpha
  /-- Commutation of `Rop` with `beta`. -/
  comm_beta : A.beta.comp Rop = Rop.comp A.beta
  /-- The ternary Rota–Baxter identity of weight zero on homogeneous elements. -/
  rotaBaxter : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
    A.bracket (Rop x) (Rop y) (Rop z) = Rop (A.bracket (Rop x) (Rop y) z +
      A.bracket (Rop x) y (Rop z) + A.bracket x (Rop y) (Rop z))

/-- On a regular multiplicative `3`-BiHom-Lie color algebra, a Rota–Baxter operator of weight
zero is a Kupershmidt operator with respect to the adjoint representation. -/
theorem isBiHomLie3RotaBaxter_iff_kupershmidt_ad [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} [DirectSum.Decomposition 𝒢] {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (hreg : A.IsRegular) (Rop : g →ₗ[R] g) :
    IsBiHomLie3RotaBaxter A Rop ↔
      IsBiHomLie3Kupershmidt A (A.adRep hreg) hreg.alpha_bijective hreg.beta_bijective Rop := by
  let eα := LinearEquiv.ofBijective A.alpha hreg.alpha_bijective
  let eβ := LinearEquiv.ofBijective A.beta hreg.beta_bijective
  have hterm : ∀ (heven : IsEvenLinear 𝒢 𝒢 Rop) (hα : A.alpha.comp Rop = Rop.comp A.alpha)
      (hβ : A.beta.comp Rop = Rop.comp A.beta) {a b c : Γ} {x y z : g},
      x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → A.bracket (Rop x) (Rop y) z -
        ε b c • A.bracket (Rop x) (Rop (eα.symm (A.beta z))) (A.alpha (eβ.symm y)) +
        ε a (b + c) • A.bracket (Rop y) (Rop (eα.symm (A.beta z))) (A.alpha (eβ.symm x)) =
      A.bracket (Rop x) (Rop y) z + A.bracket (Rop x) y (Rop z) +
        A.bracket x (Rop y) (Rop z) := by
    intro heven hα hβ a b c x y z hx hy hz
    have hα_pt : ∀ s, A.alpha (Rop s) = Rop (A.alpha s) := fun s ↦ LinearMap.congr_fun hα s
    have hβ_pt : ∀ s, A.beta (Rop s) = Rop (A.beta s) := fun s ↦ LinearMap.congr_fun hβ s
    have hRα : Rop (eα.symm (A.beta z)) = eα.symm (A.beta (Rop z)) := by
      apply hreg.alpha_bijective.1
      have h1 : A.alpha (eα.symm (A.beta (Rop z))) = A.beta (Rop z) := eα.apply_symm_apply _
      have h2 : A.alpha (eα.symm (A.beta z)) = A.beta z := eα.apply_symm_apply _
      rw [hα_pt, h2, h1, hβ_pt]
    have h2 := A.regular_skew_23 hreg (heven hx) hy (heven hz)
    have h3 : A.bracket x (Rop y) (Rop z) =
        ε a (b + c) • A.bracket (Rop y) (eα.symm (A.beta (Rop z))) (A.alpha (eβ.symm x)) := by
      have hs1 := A.regular_skew_12 hreg hx (heven hy) (heven hz)
      have hs2 := A.regular_skew_23 hreg (heven hy) hx (heven hz)
      dsimp only at hs2; rw [hs1, hs2, smul_neg, neg_neg, smul_smul, ← ε.map_add_right]
    dsimp only at h2; rw [hRα, h2, h3, sub_eq_add_neg]
  constructor
  · intro h; refine ⟨h.even, h.comm_alpha, h.comm_beta, fun _ _ _ _ _ _ hx hy hz ↦ ?_⟩
    rw [h.rotaBaxter hx hy hz, ← hterm h.even h.comm_alpha h.comm_beta hx hy hz]; rfl
  · intro h; refine ⟨h.even, h.comm_alpha, h.comm_beta, fun _ _ _ _ _ _ hx hy hz ↦ ?_⟩
    rw [h.kupershmidt hx hy hz]; exact congrArg Rop (hterm h.even h.comm_alpha h.comm_beta hx hy hz)

/-- Predicate that a submodule `S` of `g` is a subalgebra of `A`. -/
structure IsBiHomLie3Subalgebra {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (S : Submodule R g) : Prop where
  /-- Invariance under `alpha`. -/
  alpha_mem : ∀ x ∈ S, A.alpha x ∈ S
  /-- Invariance under `beta`. -/
  beta_mem : ∀ x ∈ S, A.beta x ∈ S
  /-- Closure under the ternary bracket on homogeneous elements. -/
  bracket_mem : ∀ ⦃a b c : Γ⦄ ⦃x y z : g⦄,
    x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c → x ∈ S → y ∈ S → z ∈ S → A.bracket x y z ∈ S

/-- The graph `{(T u, u) | u ∈ V}` of a linear map `T : V →ₗ[R] g`. -/
def kupershmidtGraph (T : V →ₗ[R] g) : Submodule R (g × V) := LinearMap.range (T.prod LinearMap.id)

/-- Membership in `kupershmidtGraph T` is equality `p.1 = T p.2`. -/
@[simp, grind =]
theorem mem_kupershmidtGraph_iff (T : V →ₗ[R] g) (p : g × V) :
    p ∈ kupershmidtGraph T ↔ p.1 = T p.2 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨p.2, by ext <;> [exact h.symm; rfl]⟩⟩

/-- An even linear map `T : V →ₗ[R] g` is a Kupershmidt operator on a multiplicative
`3`-BiHom-Lie color algebra `A` (with bijective `A.alpha`, `M.alphaV`, `M.betaV`) if and only if
its graph `kupershmidtGraph T` is a subalgebra of `A.semidirect M`. -/
theorem isBiHomLie3Kupershmidt_iff_graph_subalgebra [DecidableEq Γ]
    {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
    [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒱]
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hmult : A.IsMultiplicative) (hα : Function.Bijective A.alpha)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT_even : IsEvenLinear 𝒱 𝒢 T) :
    IsBiHomLie3Kupershmidt A M hαV hβV T ↔
      IsBiHomLie3Subalgebra (A.semidirect M hmult hα hβV) (kupershmidtGraph T) := by
  let eα := LinearEquiv.ofBijective A.alpha hα; let eαV := LinearEquiv.ofBijective M.alphaV hαV
  have hT_inv : A.alpha.comp T = T.comp M.alphaV → A.beta.comp T = T.comp M.betaV →
      ∀ w, eα.symm (A.beta (T w)) = T (eαV.symm (M.betaV w)) := fun hαT hβT w ↦ by
    apply hα.1
    have hα_pt : ∀ s, A.alpha (T s) = T (M.alphaV s) := fun s ↦ LinearMap.congr_fun hαT s
    have hβ_pt : ∀ s, A.beta (T s) = T (M.betaV s) := fun s ↦ LinearMap.congr_fun hβT s
    have h1 : A.alpha (eα.symm (A.beta (T w))) = A.beta (T w) := eα.apply_symm_apply _
    have h2 : M.alphaV (eαV.symm (M.betaV w)) = M.betaV w := eαV.apply_symm_apply _
    rw [h1, hα_pt, h2, hβ_pt]
  constructor
  · intro hT; refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, u⟩ hx; rw [mem_kupershmidtGraph_iff] at hx ⊢
      dsimp only at hx ⊢; rw [hx]; exact LinearMap.congr_fun hT.comm_alpha u
    · rintro ⟨x, u⟩ hx; rw [mem_kupershmidtGraph_iff] at hx ⊢
      dsimp only at hx ⊢; rw [hx]; exact LinearMap.congr_fun hT.comm_beta u
    · rintro a b c ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ hp₁ hp₂ hp₃ hx hy hz
      rw [mem_kupershmidtGraph_iff] at hx hy hz; dsimp only at hx hy hz
      subst hx; subst hy; subst hz
      obtain ⟨hx', hu'⟩ := mem_prodGrading_iff.mp hp₁
      obtain ⟨hy', hv'⟩ := mem_prodGrading_iff.mp hp₂
      obtain ⟨hz', hw'⟩ := mem_prodGrading_iff.mp hp₃
      rw [mem_kupershmidtGraph_iff]
      change (semidirectBracket M hα hβV (T u, u) (T v, v) (T w, w)).1 =
        T (semidirectBracket M hα hβV (T u, u) (T v, v) (T w, w)).2
      rw [semidirectBracket_of_mem M hα hβV hx' hu' hy' hv' hz' hw']
      simp only [eα, eαV] at hT_inv; rw [hT_inv hT.comm_alpha hT.comm_beta w]
      exact hT.kupershmidt hu' hv' hw'
  · intro hS
    have hαT : A.alpha.comp T = T.comp M.alphaV := by
      ext u; exact (mem_kupershmidtGraph_iff T _).mp
        (hS.alpha_mem (T u, u) ((mem_kupershmidtGraph_iff T (T u, u)).mpr rfl))
    have hβT : A.beta.comp T = T.comp M.betaV := by
      ext u; exact (mem_kupershmidtGraph_iff T _).mp
        (hS.beta_mem (T u, u) ((mem_kupershmidtGraph_iff T (T u, u)).mpr rfl))
    refine ⟨hT_even, hαT, hβT, fun _ _ _ u v w hu hv hw ↦ ?_⟩
    have hmem := hS.bracket_mem (mem_prodGrading_iff.mpr ⟨hT_even hu, hu⟩)
      (mem_prodGrading_iff.mpr ⟨hT_even hv, hv⟩) (mem_prodGrading_iff.mpr ⟨hT_even hw, hw⟩)
      ((mem_kupershmidtGraph_iff T (T u, u)).mpr rfl)
      ((mem_kupershmidtGraph_iff T (T v, v)).mpr rfl)
      ((mem_kupershmidtGraph_iff T (T w, w)).mpr rfl)
    rw [mem_kupershmidtGraph_iff] at hmem
    change (semidirectBracket M hα hβV (T u, u) (T v, v) (T w, w)).1 =
      T (semidirectBracket M hα hβV (T u, u) (T v, v) (T w, w)).2 at hmem
    rw [semidirectBracket_of_mem M hα hβV (hT_even hu) hu (hT_even hv) hv (hT_even hw) hw] at hmem
    simp only [eα, eαV] at hT_inv; simpa only [hT_inv hαT hβT w] using hmem

section KupershmidtInduced

variable [DecidableEq Γ] {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒱] {ε : CommutationFactor Γ R}

/-- The ternary bracket `[·, ·, ·]_T` on `V` induced by a Kupershmidt operator `T : V →ₗ[R] g`. -/
noncomputable def kupershmidtBracket {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) (T : V →ₗ[R] g) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  let αVInvβV := (LinearEquiv.ofBijective M.alphaV hαV).symm.toLinearMap.comp M.betaV
  let αVβVInv := M.alphaV.comp (LinearEquiv.ofBijective M.betaV hβV).symm.toLinearMap
  let B₁ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V := LinearMap.mk₂ R (fun u v ↦ M.rho (T u) (T v))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let B₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V := LinearMap.mk₂ R
    (fun u v ↦ ((M.rho (T u)).flip (αVβVInv v)).comp (T.comp αVInvβV))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let B₃ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V := LinearMap.mk₂ R
    (fun u v ↦ ((M.rho (T v)).flip (αVβVInv u)).comp (T.comp αVInvβV))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  B₁ - gradedTwist₃ 𝒱 𝒱 𝒱 (fun _ b c ↦ (ε b c : R)) B₂ +
    gradedTwist₃ 𝒱 𝒱 𝒱 (fun a b c ↦ (ε a (b + c) : R)) B₃

/-- Evaluation of `kupershmidtBracket` on homogeneous elements of `𝒱`. -/
theorem kupershmidtBracket_of_mem {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) (T : V →ₗ[R] g)
    {a b c : Γ} {u v w : V} (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) (hw : w ∈ 𝒱 c) :
    kupershmidtBracket M hαV hβV T u v w = M.rho (T u) (T v) w -
      ε b c • M.rho (T u) (T ((LinearEquiv.ofBijective M.alphaV hαV).symm (M.betaV w)))
        (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm v)) +
      ε a (b + c) • M.rho (T v) (T ((LinearEquiv.ofBijective M.alphaV hαV).symm (M.betaV w)))
        (M.alphaV ((LinearEquiv.ofBijective M.betaV hβV).symm u)) := by
  simp only [kupershmidtBracket, LinearMap.add_apply, LinearMap.sub_apply,
    gradedTwist₃_of_mem 𝒱 𝒱 𝒱 _ _ hu hv hw, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, Units.smul_def]

/-- Degree-zero homogeneity of `kupershmidtBracket M hαV hβV T` whenever `T` is even. -/
theorem kupershmidtBracket_even {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) {T : V →ₗ[R] g}
    (hT_even : IsEvenLinear 𝒱 𝒢 T) :
    IsEvenTrilinear 𝒱 𝒱 𝒱 𝒱 (kupershmidtBracket M hαV hβV T) := by
  intro a b c u v w hu hv hw
  rw [kupershmidtBracket_of_mem M hαV hβV T hu hv hw]
  have hw' := M.alphaV_even.symm_of_linearEquiv (e := LinearEquiv.ofBijective M.alphaV hαV)
    (M.betaV_even hw)
  have hv' := M.alphaV_even (M.betaV_even.symm_of_linearEquiv
    (e := LinearEquiv.ofBijective M.betaV hβV) hv)
  have hu' := M.alphaV_even (M.betaV_even.symm_of_linearEquiv
    (e := LinearEquiv.ofBijective M.betaV hβV) hu)
  have h1 := M.rho_even (hT_even hu) (hT_even hv) hw
  have h2 := M.rho_even (hT_even hu) (hT_even hw') hv'
  have h3 := M.rho_even (hT_even hv) (hT_even hw') hu'
  rw [show a + c + b = a + b + c by abel] at h2
  rw [show b + c + a = a + b + c by abel] at h3
  exact Submodule.add_mem _ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2))
    (Submodule.smul_mem _ _ h3)

/-- BiHom-skew-symmetry of `kupershmidtBracket M hαV hβV T` in the first two arguments. -/
theorem kupershmidtBracket_skew_12 {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) {T : V →ₗ[R] g}
    (hT_even : IsEvenLinear 𝒱 𝒢 T) {a b c : Γ} {u v w : V}
    (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) (hw : w ∈ 𝒱 c) :
    kupershmidtBracket M hαV hβV T (M.betaV u) (M.betaV v) (M.alphaV w) =
      -(ε a b • kupershmidtBracket M hαV hβV T (M.betaV v) (M.betaV u) (M.alphaV w)) := by
  let eαV := LinearEquiv.ofBijective M.alphaV hαV
  let eβV := LinearEquiv.ofBijective M.betaV hβV
  have hcomm_pt : ∀ s, M.betaV (M.alphaV s) = M.alphaV (M.betaV s) :=
    fun s ↦ (LinearMap.congr_fun M.comm s).symm
  have hα_s : ∀ s, eαV.symm (M.betaV (M.alphaV s)) = M.betaV s := fun s ↦ by
    rw [hcomm_pt]; exact eαV.symm_apply_apply (M.betaV s)
  have hβ_s : ∀ s, eβV.symm (M.betaV s) = s := fun s ↦ eβV.symm_apply_apply s
  rw [kupershmidtBracket_of_mem M hαV hβV T (M.betaV_even hu) (M.betaV_even hv) (M.alphaV_even hw),
    kupershmidtBracket_of_mem M hαV hβV T (M.betaV_even hv) (M.betaV_even hu) (M.alphaV_even hw)]
  dsimp only [eαV, eβV] at hα_s hβ_s
  rw [hα_s w, hβ_s v, hβ_s u]
  have hsk := LinearMap.congr_fun
    (M.rho_skew (hT_even (M.betaV_even hv)) (hT_even (M.betaV_even hu))) (M.alphaV w)
  simp only [LinearMap.neg_apply, LinearMap.smul_apply] at hsk
  rw [hsk]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, neg_add, neg_sub',
    ε.map_add_right, Units.smul_def, Units.val_mul]
  have h1 : (ε a b : R) * (ε b a : R) = 1 := by
    rw [← Units.val_mul, ε.mul_swap, Units.val_one]
  simp only [← mul_assoc, h1, one_mul]
  module

/-- BiHom-skew-symmetry of `kupershmidtBracket M hαV hβV T` in the last two arguments. -/
theorem kupershmidtBracket_skew_23 {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) {T : V →ₗ[R] g}
    (hT_even : IsEvenLinear 𝒱 𝒢 T) {a b c : Γ} {u v w : V}
    (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) (hw : w ∈ 𝒱 c) :
    kupershmidtBracket M hαV hβV T (M.betaV u) (M.betaV v) (M.alphaV w) =
      -(ε b c • kupershmidtBracket M hαV hβV T (M.betaV u) (M.betaV w) (M.alphaV v)) := by
  let eαV := LinearEquiv.ofBijective M.alphaV hαV
  let eβV := LinearEquiv.ofBijective M.betaV hβV
  have hcomm_pt : ∀ s, M.betaV (M.alphaV s) = M.alphaV (M.betaV s) :=
    fun s ↦ (LinearMap.congr_fun M.comm s).symm
  have hα_s : ∀ s, eαV.symm (M.betaV (M.alphaV s)) = M.betaV s := fun s ↦ by
    rw [hcomm_pt]; exact eαV.symm_apply_apply (M.betaV s)
  have hβ_s : ∀ s, eβV.symm (M.betaV s) = s := fun s ↦ eβV.symm_apply_apply s
  rw [kupershmidtBracket_of_mem M hαV hβV T (M.betaV_even hu) (M.betaV_even hv) (M.alphaV_even hw),
    kupershmidtBracket_of_mem M hαV hβV T (M.betaV_even hu) (M.betaV_even hw) (M.alphaV_even hv)]
  dsimp only [eαV, eβV] at hα_s hβ_s
  rw [hα_s w, hα_s v, hβ_s v, hβ_s w, hβ_s u]
  have hsk := LinearMap.congr_fun
    (M.rho_skew (hT_even (M.betaV_even hw)) (hT_even (M.betaV_even hv))) (M.alphaV u)
  simp only [LinearMap.neg_apply, LinearMap.smul_apply] at hsk
  rw [hsk]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, neg_add, neg_sub',
    ε.map_add_right, Units.smul_def, Units.val_mul]
  have h1 : (ε b c : R) * (ε c b : R) = 1 := by
    rw [← Units.val_mul, ε.mul_swap, Units.val_one]
  have h2 : (ε b c : R) * ((ε a c : R) * (ε a b : R) * (ε c b : R)) =
      (ε a b : R) * (ε a c : R) :=
    calc (ε b c : R) * ((ε a c : R) * (ε a b : R) * (ε c b : R))
        = ((ε b c : R) * (ε c b : R)) * ((ε a b : R) * (ε a c : R)) := by ring
      _ = (ε a b : R) * (ε a c : R) := by rw [h1, one_mul]
  rw [h1, h2]
  module

/-- BiHom-Jacobi identity for `kupershmidtBracket M hαV hβV T`, derived directly via the
underlying `BiHomPreLie3ColorAlg` on `V` without requiring multiplicativity or regularity of `A`.
-/
theorem kupershmidtBracket_bihom_jacobi {A : BiHomLie3ColorAlg 𝒢 ε} (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) {T : V →ₗ[R] g}
    (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) {a b c d e : Γ} {x y z u v : V}
    (hx : x ∈ 𝒱 a) (hy : y ∈ 𝒱 b) (hz : z ∈ 𝒱 c) (hu : u ∈ 𝒱 d) (hv : v ∈ 𝒱 e) :
    kupershmidtBracket M hαV hβV T (M.betaV (M.betaV x)) (M.betaV (M.betaV y))
        (kupershmidtBracket M hαV hβV T (M.betaV z) (M.betaV u) (M.alphaV v)) =
      ε (a + b + c) (d + e) • kupershmidtBracket M hαV hβV T (M.betaV (M.betaV u))
          (M.betaV (M.betaV v))
          (kupershmidtBracket M hαV hβV T (M.betaV x) (M.betaV y) (M.alphaV z)) -
        (ε (a + b) (c + e) * ε d e) • kupershmidtBracket M hαV hβV T (M.betaV (M.betaV z))
          (M.betaV (M.betaV v))
          (kupershmidtBracket M hαV hβV T (M.betaV x) (M.betaV y) (M.alphaV u)) +
        ε (a + b) (c + d) • kupershmidtBracket M hαV hβV T (M.betaV (M.betaV z))
          (M.betaV (M.betaV u))
          (kupershmidtBracket M hαV hβV T (M.betaV x) (M.betaV y) (M.alphaV v)) := by
  let brace : V →ₗ[R] V →ₗ[R] V →ₗ[R] V := (M.rho.comp T).compl₂ T
  have hαT : ∀ s, A.alpha (T s) = T (M.alphaV s) := fun s ↦ LinearMap.congr_fun hT.comm_alpha s
  have hβT : ∀ s, A.beta (T s) = T (M.betaV s) := fun s ↦ LinearMap.congr_fun hT.comm_beta s
  let eα := LinearEquiv.ofBijective M.alphaV hαV
  have hα_s : ∀ s, M.alphaV (eα.symm s) = s := fun s ↦ eα.apply_symm_apply s
  have hcomm_pt : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
    fun s ↦ LinearMap.congr_fun M.comm s
  have hcomm_αβ : ∀ s, M.betaV (eα.symm s) = eα.symm (M.betaV s) := fun s ↦ by
    apply hαV.1; rw [hcomm_pt, hα_s, hα_s]
  have hT_comm : ∀ ⦃p q r : Γ⦄ ⦃s₁ s₂ s₃ : V⦄, s₁ ∈ 𝒱 p → s₂ ∈ 𝒱 q → s₃ ∈ 𝒱 r →
      T (preLie3Commutator 𝒱 ε brace M.alphaV M.betaV hαV hβV s₁ s₂ s₃) =
        A.bracket (T s₁) (T s₂) (T s₃) := by
    intro p q r s₁ s₂ s₃ hs₁ hs₂ hs₃
    rw [preLie3Commutator_of_mem 𝒱 ε brace M.alphaV M.betaV hαV hβV hs₁ hs₂ hs₃]
    dsimp only [brace]
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    dsimp only [eα] at hcomm_αβ
    rw [hcomm_αβ s₃]
    exact (hT.kupershmidt hs₁ hs₂ hs₃).symm
  let P : BiHomPreLie3ColorAlg 𝒱 ε :=
    { brace := brace
      alpha := M.alphaV
      beta := M.betaV
      brace_even := fun _ _ _ _ _ _ hs₁ hs₂ hs₃ ↦ M.rho_even (hT.even hs₁) (hT.even hs₂) hs₃
      alpha_even := M.alphaV_even
      beta_even := M.betaV_even
      comm := M.comm
      alpha_bijective := hαV
      beta_bijective := hβV
      alpha_brace := fun _ _ _ s₁ s₂ s₃ hs₁ hs₂ _ ↦ by
        have h := LinearMap.congr_fun (M.rho_alpha (hT.even hs₁) (hT.even hs₂)) s₃
        dsimp only [brace]
        simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, hαT] at h ⊢
        exact h.symm
      beta_brace := fun _ _ _ s₁ s₂ s₃ hs₁ hs₂ _ ↦ by
        have h := LinearMap.congr_fun (M.rho_beta (hT.even hs₁) (hT.even hs₂)) s₃
        dsimp only [brace]
        simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, hβT] at h ⊢
        exact h.symm
      brace_skew_12 := fun _ _ _ s₁ s₂ s₃ hs₁ hs₂ _ ↦ by
        have h := LinearMap.congr_fun
          (M.rho_skew (hT.even (M.betaV_even hs₁)) (hT.even (M.betaV_even hs₂))) (M.alphaV s₃)
        dsimp only [brace]
        simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.neg_apply,
          LinearMap.smul_apply] using h
      preLie_id1 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        have hcomp := LinearMap.congr_fun
          (M.rho_comp (hT.even hx₄) (hT.even hx₅) (hT.even hx₁) (hT.even hx₂)) x₃
        dsimp only [brace]
        simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply] at hcomp ⊢
        rw [hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₁,
          hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₂,
          ← hαT, ← hαT, ← hαT, ← hαT, ← hβT, ← hβT, ← hβT, ← hβT, hcomp]
        abel
      preLie_id2 := fun _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅ ↦ by
        have hbr := LinearMap.congr_fun
          (M.rho_bracket (hT.even hx₄) (hT.even hx₅) (hT.even hx₁) (hT.even hx₂)) x₃
        dsimp only [brace]
        simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply] at hbr ⊢
        rw [hT_comm (M.betaV_even hx₄) (M.betaV_even hx₅) hx₁,
          ← hαT, ← hαT, ← hαT, ← hαT, ← hβT, ← hβT, ← hβT, ← hβT, hbr] }
  have hk_eq : ∀ {p q r : Γ} {s₁ s₂ s₃ : V}, s₁ ∈ 𝒱 p → s₂ ∈ 𝒱 q → s₃ ∈ 𝒱 r →
      kupershmidtBracket M hαV hβV T s₁ s₂ s₃ = P.subAdjacent.bracket s₁ s₂ s₃ := by
    intro p q r s₁ s₂ s₃ hs₁ hs₂ hs₃
    rw [kupershmidtBracket_of_mem M hαV hβV T hs₁ hs₂ hs₃]
    change _ = preLie3Commutator 𝒱 ε brace M.alphaV M.betaV hαV hβV s₁ s₂ s₃
    rw [preLie3Commutator_of_mem 𝒱 ε brace M.alphaV M.betaV hαV hβV hs₁ hs₂ hs₃]
    dsimp only [brace]
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    dsimp only [eα] at hcomm_αβ
    rw [hcomm_αβ s₃]
  have hJ := P.subAdjacent.bihom_jacobi hx hy hz hu hv
  have h1 := hk_eq (M.betaV_even hz) (M.betaV_even hu) (M.alphaV_even hv)
  have h2 := hk_eq (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hz)
  have h3 := hk_eq (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hu)
  have h4 := hk_eq (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hv)
  have hb1 : P.subAdjacent.bracket (M.betaV z) (M.betaV u) (M.alphaV v) ∈ 𝒱 (c + d + e) :=
    P.subAdjacent.bracket_even (M.betaV_even hz) (M.betaV_even hu) (M.alphaV_even hv)
  have hb2 : P.subAdjacent.bracket (M.betaV x) (M.betaV y) (M.alphaV z) ∈ 𝒱 (a + b + c) :=
    P.subAdjacent.bracket_even (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hz)
  have hb3 : P.subAdjacent.bracket (M.betaV x) (M.betaV y) (M.alphaV u) ∈ 𝒱 (a + b + d) :=
    P.subAdjacent.bracket_even (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hu)
  have hb4 : P.subAdjacent.bracket (M.betaV x) (M.betaV y) (M.alphaV v) ∈ 𝒱 (a + b + e) :=
    P.subAdjacent.bracket_even (M.betaV_even hx) (M.betaV_even hy) (M.alphaV_even hv)
  rw [h1, h2, h3, h4,
    hk_eq (M.betaV_even (M.betaV_even hx)) (M.betaV_even (M.betaV_even hy)) hb1,
    hk_eq (M.betaV_even (M.betaV_even hu)) (M.betaV_even (M.betaV_even hv)) hb2,
    hk_eq (M.betaV_even (M.betaV_even hz)) (M.betaV_even (M.betaV_even hv)) hb3,
    hk_eq (M.betaV_even (M.betaV_even hz)) (M.betaV_even (M.betaV_even hu)) hb4]
  exact hJ

/-- A Kupershmidt operator `T : V →ₗ[R] g` on a `3`-BiHom-Lie color algebra `A` with respect to
a representation `M` (with bijective `M.alphaV`, `M.betaV`) induces a multiplicative `3`-BiHom-Lie
color algebra structure `(V, [·, ·, ·]_T, ε, α_V, β_V)` on `V` (`main.tex` lines 678–683). -/
noncomputable def BiHomLie3ColorAlg.ofKupershmidt (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) : BiHomLie3ColorAlg 𝒱 ε where
  bracket := kupershmidtBracket M hαV hβV T; alpha := M.alphaV; beta := M.betaV
  bracket_even _ _ _ _ _ _ hu hv hw :=
    kupershmidtBracket_even M hαV hβV hT.even hu hv hw
  alpha_even := M.alphaV_even; beta_even := M.betaV_even
  skew_12 _ _ _ _ _ _ hu hv hw := kupershmidtBracket_skew_12 M hαV hβV hT.even hu hv hw
  skew_23 _ _ _ _ _ _ hu hv hw := kupershmidtBracket_skew_23 M hαV hβV hT.even hu hv hw
  bihom_jacobi _ _ _ _ _ _ _ _ _ _ hx hy hz hu hv :=
    kupershmidtBracket_bihom_jacobi M hαV hβV hT hx hy hz hu hv

/-- Ternary bracket of `BiHomLie3ColorAlg.ofKupershmidt`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofKupershmidt_bracket (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (A.ofKupershmidt M hαV hβV T hT).bracket = kupershmidtBracket M hαV hβV T := rfl

/-- First twisting map of `BiHomLie3ColorAlg.ofKupershmidt`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofKupershmidt_alpha (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (A.ofKupershmidt M hαV hβV T hT).alpha = M.alphaV := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.ofKupershmidt`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofKupershmidt_beta (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (A.ofKupershmidt M hαV hβV T hT).beta = M.betaV := rfl

/-- `BiHomLie3ColorAlg.ofKupershmidt` is multiplicative. -/
theorem BiHomLie3ColorAlg.ofKupershmidt_isMultiplicative (A : BiHomLie3ColorAlg 𝒢 ε)
    (M : BiHomLie3Rep A 𝒱) (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
    (T : V →ₗ[R] g) (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    (A.ofKupershmidt M hαV hβV T hT).IsMultiplicative := by
  let eαV := LinearEquiv.ofBijective M.alphaV hαV
  let eβV := LinearEquiv.ofBijective M.betaV hβV
  have hαT : ∀ s, A.alpha (T s) = T (M.alphaV s) := fun s ↦ LinearMap.congr_fun hT.comm_alpha s
  have hβT : ∀ s, A.beta (T s) = T (M.betaV s) := fun s ↦ LinearMap.congr_fun hT.comm_beta s
  have hcomm_pt : ∀ s, M.alphaV (M.betaV s) = M.betaV (M.alphaV s) :=
    fun s ↦ LinearMap.congr_fun M.comm s
  have hαV_s : ∀ s, M.alphaV (eαV.symm s) = s := fun s ↦ eαV.apply_symm_apply s
  have hαV_ss : ∀ s, eαV.symm (M.alphaV s) = s := fun s ↦ eαV.symm_apply_apply s
  have hβV_s : ∀ s, M.betaV (eβV.symm s) = s := fun s ↦ eβV.apply_symm_apply s
  have hβV_ss : ∀ s, eβV.symm (M.betaV s) = s := fun s ↦ eβV.symm_apply_apply s
  have hα_eαβ : ∀ s, M.alphaV (eαV.symm (M.betaV s)) =
      eαV.symm (M.betaV (M.alphaV s)) := fun s ↦ by
    rw [hαV_s, ← hcomm_pt, hαV_ss]
  have hβ_eαβ : ∀ s, M.betaV (eαV.symm (M.betaV s)) =
      eαV.symm (M.betaV (M.betaV s)) := fun s ↦ by
    apply hαV.1
    rw [hcomm_pt, hαV_s, hαV_s]
  have hα_eβ : ∀ s, M.alphaV (eβV.symm s) = eβV.symm (M.alphaV s) := fun s ↦ by
    apply hβV.1
    rw [← hcomm_pt, hβV_s, hβV_s]
  have hβ_eβ : ∀ s, M.betaV (eβV.symm s) = eβV.symm (M.betaV s) := fun s ↦ by
    rw [hβV_s, hβV_ss]
  refine ⟨M.comm, fun a b c u v w hu hv hw ↦ ?_, fun a b c u v w hu hv hw ↦ ?_⟩
  · change M.alphaV (kupershmidtBracket M hαV hβV T u v w) =
      kupershmidtBracket M hαV hβV T (M.alphaV u) (M.alphaV v) (M.alphaV w)
    rw [kupershmidtBracket_of_mem M hαV hβV T hu hv hw,
      kupershmidtBracket_of_mem M hαV hβV T
        (M.alphaV_even hu) (M.alphaV_even hv) (M.alphaV_even hw)]
    have hw' : eαV.symm (M.betaV w) ∈ 𝒱 c :=
      M.alphaV_even.symm_of_linearEquiv (e := eαV) (M.betaV_even hw)
    have h1 := LinearMap.congr_fun (M.rho_alpha (hT.even hu) (hT.even hv)) w
    have h2 := LinearMap.congr_fun (M.rho_alpha (hT.even hu) (hT.even hw'))
      (M.alphaV (eβV.symm v))
    have h3 := LinearMap.congr_fun (M.rho_alpha (hT.even hv) (hT.even hw'))
      (M.alphaV (eβV.symm u))
    dsimp only [eαV, eβV] at hα_eαβ hα_eβ h2 h3 ⊢
    simp only [LinearMap.comp_apply, hαT] at h1 h2 h3
    simp only [map_add, map_sub, LinearMap.map_smul_of_tower]
    rw [← h1, ← h2, ← h3, hα_eαβ w, hα_eβ v, hα_eβ u]
  · change M.betaV (kupershmidtBracket M hαV hβV T u v w) =
      kupershmidtBracket M hαV hβV T (M.betaV u) (M.betaV v) (M.betaV w)
    rw [kupershmidtBracket_of_mem M hαV hβV T hu hv hw,
      kupershmidtBracket_of_mem M hαV hβV T
        (M.betaV_even hu) (M.betaV_even hv) (M.betaV_even hw)]
    have hw' : eαV.symm (M.betaV w) ∈ 𝒱 c :=
      M.alphaV_even.symm_of_linearEquiv (e := eαV) (M.betaV_even hw)
    have h1 := LinearMap.congr_fun (M.rho_beta (hT.even hu) (hT.even hv)) w
    have h2 := LinearMap.congr_fun (M.rho_beta (hT.even hu) (hT.even hw'))
      (M.alphaV (eβV.symm v))
    have h3 := LinearMap.congr_fun (M.rho_beta (hT.even hv) (hT.even hw'))
      (M.alphaV (eβV.symm u))
    dsimp only [eαV, eβV] at hβ_eαβ hβ_eβ h2 h3 ⊢
    simp only [LinearMap.comp_apply, hβT] at h1 h2 h3
    simp only [map_add, map_sub, LinearMap.map_smul_of_tower]
    rw [← h1, ← h2, ← h3, hβ_eαβ w, ← hcomm_pt, ← hcomm_pt, hβ_eβ v, hβ_eβ u]

/-- `T` is a morphism of `3`-BiHom-Lie color algebras from `ofKupershmidt` to `A`. -/
theorem BiHomLie3ColorAlg.ofKupershmidt_hom (A : BiHomLie3ColorAlg 𝒢 ε) (M : BiHomLie3Rep A 𝒱)
    (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV) (T : V →ₗ[R] g)
    (hT : IsBiHomLie3Kupershmidt A M hαV hβV T) :
    IsBiHomLie3ColorHom (A.ofKupershmidt M hαV hβV T hT) A T where
  even := hT.even; map_alpha := hT.comm_alpha.symm; map_beta := hT.comm_beta.symm
  map_bracket _ _ _ u v w hu hv hw := by
    change T (kupershmidtBracket M hαV hβV T u v w) = A.bracket (T u) (T v) (T w)
    rw [kupershmidtBracket_of_mem M hαV hβV T hu hv hw, hT.kupershmidt hu hv hw]

end KupershmidtInduced

/-- The ternary bracket `[x, y, z]_R = [R x, R y, z] + [R x, y, R z] + [x, R y, R z]`. -/
def rotaBaxterBracket {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g →ₗ[R] g :=
  LinearMap.mk₂ R (fun x y ↦ A.bracket (Rop x) (Rop y) + (A.bracket (Rop x) y).comp Rop +
      (A.bracket x (Rop y)).comp Rop)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])

/-- Evaluation of `rotaBaxterBracket` at `x, y, z`. -/
@[simp, grind =]
theorem rotaBaxterBracket_apply {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) (x y z : g) :
    rotaBaxterBracket A Rop x y z = A.bracket (Rop x) (Rop y) z + A.bracket (Rop x) y (Rop z) +
      A.bracket x (Rop y) (Rop z) := rfl

/-- Any Rota–Baxter operator `Rop` of weight zero on a possibly non-multiplicative
`3`-BiHom-Lie color algebra `A` induces a `3`-BiHom-Lie color algebra on `g`. -/
def BiHomLie3ColorAlg.ofRotaBaxter {𝒢 : Γ → Submodule R g} {ε : CommutationFactor Γ R}
    (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g) (hR : IsBiHomLie3RotaBaxter A Rop) :
    BiHomLie3ColorAlg 𝒢 ε where
  bracket := rotaBaxterBracket A Rop; alpha := A.alpha; beta := A.beta
  bracket_even _ _ _ _ _ _ hx hy hz :=
    Submodule.add_mem _ (Submodule.add_mem _ (A.bracket_even (hR.even hx) (hR.even hy) hz)
      (A.bracket_even (hR.even hx) hy (hR.even hz))) (A.bracket_even hx (hR.even hy) (hR.even hz))
  alpha_even := A.alpha_even; beta_even := A.beta_even
  skew_12 _ _ _ x y z hx hy hz := by
    have hα : ∀ s, Rop (A.alpha s) = A.alpha (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_alpha s).symm
    have hβ : ∀ s, Rop (A.beta s) = A.beta (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_beta s).symm
    simp only [rotaBaxterBracket_apply, hα, hβ]
    rw [A.skew_12 (hR.even hx) (hR.even hy) hz, A.skew_12 (hR.even hx) hy (hR.even hz),
      A.skew_12 hx (hR.even hy) (hR.even hz)]
    simp only [smul_add, neg_add]; abel
  skew_23 _ _ _ x y z hx hy hz := by
    have hα : ∀ s, Rop (A.alpha s) = A.alpha (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_alpha s).symm
    have hβ : ∀ s, Rop (A.beta s) = A.beta (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_beta s).symm
    simp only [rotaBaxterBracket_apply, hα, hβ]
    rw [A.skew_23 (hR.even hx) (hR.even hy) hz, A.skew_23 (hR.even hx) hy (hR.even hz),
      A.skew_23 hx (hR.even hy) (hR.even hz)]
    simp only [smul_add, neg_add]; abel
  bihom_jacobi _ _ _ _ _ x y z u v hx hy hz hu hv := by
    have hα : ∀ s, Rop (A.alpha s) = A.alpha (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_alpha s).symm
    have hβ : ∀ s, Rop (A.beta s) = A.beta (Rop s) :=
      fun s ↦ (LinearMap.congr_fun hR.comm_beta s).symm
    have he : ∀ ⦃p q r s t : Γ⦄ ⦃x₁ y₁ z₁ u₁ v₁ : g⦄,
        x₁ ∈ 𝒢 p → y₁ ∈ 𝒢 q → z₁ ∈ 𝒢 r → u₁ ∈ 𝒢 s → v₁ ∈ 𝒢 t →
          rotaBaxterBracket A Rop (A.beta (A.beta x₁)) (A.beta (A.beta y₁))
              (rotaBaxterBracket A Rop (A.beta z₁) (A.beta u₁) (A.alpha v₁)) =
            A.bracket (A.beta (A.beta (Rop x₁))) (A.beta (A.beta (Rop y₁)))
                (A.bracket (A.beta (Rop z₁)) (A.beta (Rop u₁)) (A.alpha v₁)) +
              A.bracket (A.beta (A.beta (Rop x₁))) (A.beta (A.beta (Rop y₁)))
                (A.bracket (A.beta (Rop z₁)) (A.beta u₁) (A.alpha (Rop v₁))) +
              A.bracket (A.beta (A.beta (Rop x₁))) (A.beta (A.beta (Rop y₁)))
                (A.bracket (A.beta z₁) (A.beta (Rop u₁)) (A.alpha (Rop v₁))) +
              A.bracket (A.beta (A.beta (Rop x₁))) (A.beta (A.beta y₁))
                (A.bracket (A.beta (Rop z₁)) (A.beta (Rop u₁)) (A.alpha (Rop v₁))) +
              A.bracket (A.beta (A.beta x₁)) (A.beta (A.beta (Rop y₁)))
                (A.bracket (A.beta (Rop z₁)) (A.beta (Rop u₁)) (A.alpha (Rop v₁))) := by
      intro _ _ _ _ _ _ _ z₁ u₁ v₁ _ _ hz₁ hu₁ hv₁; simp only [rotaBaxterBracket_apply]
      rw [← hR.rotaBaxter (A.beta_even hz₁) (A.beta_even hu₁) (A.alpha_even hv₁)]
      simp only [map_add, hα, hβ]
    rw [he hx hy hz hu hv, he hu hv hx hy hz, he hz hv hx hy hu, he hz hu hx hy hv,
      A.bihom_jacobi (hR.even hx) (hR.even hy) (hR.even hz) (hR.even hu) hv,
      A.bihom_jacobi (hR.even hx) (hR.even hy) (hR.even hz) hu (hR.even hv),
      A.bihom_jacobi (hR.even hx) (hR.even hy) hz (hR.even hu) (hR.even hv),
      A.bihom_jacobi (hR.even hx) hy (hR.even hz) (hR.even hu) (hR.even hv),
      A.bihom_jacobi hx (hR.even hy) (hR.even hz) (hR.even hu) (hR.even hv)]
    simp only [smul_add]; abel

/-- Ternary bracket of `BiHomLie3ColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofRotaBaxter_bracket {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g)
    (hR : IsBiHomLie3RotaBaxter A Rop) :
    (A.ofRotaBaxter Rop hR).bracket = rotaBaxterBracket A Rop := rfl

/-- First twisting map of `BiHomLie3ColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofRotaBaxter_alpha {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g)
    (hR : IsBiHomLie3RotaBaxter A Rop) : (A.ofRotaBaxter Rop hR).alpha = A.alpha := rfl

/-- Second twisting map of `BiHomLie3ColorAlg.ofRotaBaxter`. -/
@[simp]
theorem BiHomLie3ColorAlg.ofRotaBaxter_beta {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g)
    (hR : IsBiHomLie3RotaBaxter A Rop) : (A.ofRotaBaxter Rop hR).beta = A.beta := rfl

/-- If `A` is multiplicative, then `BiHomLie3ColorAlg.ofRotaBaxter` is multiplicative. -/
theorem BiHomLie3ColorAlg.ofRotaBaxter_isMultiplicative {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g)
    (hmult : A.IsMultiplicative) (hR : IsBiHomLie3RotaBaxter A Rop) :
    (A.ofRotaBaxter Rop hR).IsMultiplicative where
  comm := hmult.comm
  alpha_bracket _ _ _ x y z hx hy hz := by
    have hα : ∀ s, A.alpha (Rop s) = Rop (A.alpha s) := fun s ↦ LinearMap.congr_fun hR.comm_alpha s
    change A.alpha (rotaBaxterBracket A Rop x y z) =
      rotaBaxterBracket A Rop (A.alpha x) (A.alpha y) (A.alpha z)
    simp only [rotaBaxterBracket_apply, map_add, hmult.alpha_bracket (hR.even hx) (hR.even hy) hz,
      hmult.alpha_bracket (hR.even hx) hy (hR.even hz),
      hmult.alpha_bracket hx (hR.even hy) (hR.even hz), hα]
  beta_bracket _ _ _ x y z hx hy hz := by
    have hβ : ∀ s, A.beta (Rop s) = Rop (A.beta s) := fun s ↦ LinearMap.congr_fun hR.comm_beta s
    change A.beta (rotaBaxterBracket A Rop x y z) =
      rotaBaxterBracket A Rop (A.beta x) (A.beta y) (A.beta z)
    simp only [rotaBaxterBracket_apply, map_add, hmult.beta_bracket (hR.even hx) (hR.even hy) hz,
      hmult.beta_bracket (hR.even hx) hy (hR.even hz),
      hmult.beta_bracket hx (hR.even hy) (hR.even hz), hβ]

/-- `Rop` is a morphism of `3`-BiHom-Lie color algebras from `ofRotaBaxter` to `A`. -/
theorem BiHomLie3ColorAlg.ofRotaBaxter_hom {𝒢 : Γ → Submodule R g}
    {ε : CommutationFactor Γ R} (A : BiHomLie3ColorAlg 𝒢 ε) (Rop : g →ₗ[R] g)
    (hR : IsBiHomLie3RotaBaxter A Rop) :
    IsBiHomLie3ColorHom (A.ofRotaBaxter Rop hR) A Rop where
  even := hR.even; map_alpha := hR.comm_alpha.symm; map_beta := hR.comm_beta.symm
  map_bracket _ _ _ _ _ _ hx hy hz := (hR.rotaBaxter hx hy hz).symm

end KupershmidtAndRotaBaxter

/-! ### 2. Non-degenerate twisted Rota–Baxter witness -/

section Witness

private def stdVec3 (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : Fin n → R :=
  LinearMap.single R (fun _ : Fin n ↦ R) i 1

private def finSpanGrading3 (R : Type*) [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (a : Γ) : Submodule R (Fin n → R) :=
  Submodule.span R (stdVec3 R '' {i | d i = a})

private lemma stdVec3_mem_finSpanGrading3 {R : Type*} [CommRing R] {Γ : Type*} {n : ℕ}
    (d : Fin n → Γ) (i : Fin n) : stdVec3 R i ∈ finSpanGrading3 R d (d i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma smul_units_comm3 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (u : Rˣ) (m : M) : r • u • m = u • r • m := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

@[instance_reducible]
private noncomputable def decompositionFinSpanGrading3 (R : Type*) [CommRing R] {Γ : Type*}
    [DecidableEq Γ] {n : ℕ} (d : Fin n → Γ) : DirectSum.Decomposition (finSpanGrading3 R d) := by
  have h := (_root_.Pi.basisFun R (Fin n)).isInternal_span_image_fiber d
  have hfam : (fun a : Γ ↦ Submodule.span R (_root_.Pi.basisFun R (Fin n) '' {i | d i = a})) =
      finSpanGrading3 R d := by funext a; congr 1; ext v; simp [_root_.Pi.basisFun_apply, stdVec3]
  rw [hfam] at h; exact h.chooseDecomposition

private lemma isEvenTrilinear_finSpanGrading3 {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hcoord : ∀ (i j k l : Fin n), d l ≠ d i + d j + d k →
      B (stdVec3 R i) (stdVec3 R j) (stdVec3 R k) l = 0) :
    IsEvenTrilinear (finSpanGrading3 R d) (finSpanGrading3 R d)
      (finSpanGrading3 R d) (finSpanGrading3 R d) B := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun u _ ↦ B u y z ∈ finSpanGrading3 R d (a + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ B (stdVec3 R i) v z ∈ finSpanGrading3 R d (d i + b + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun w _ ↦ B (stdVec3 R i) (stdVec3 R j) w ∈ finSpanGrading3 R d (d i + d j + c))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : B (stdVec3 R i) (stdVec3 R j) (stdVec3 R k) =
      ∑ l : Fin n, B (stdVec3 R i) (stdVec3 R j) (stdVec3 R k) l • stdVec3 R l := by
    funext t; simp [stdVec3, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl : d l = d i + d j + d k
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVec3_mem_finSpanGrading3 d l)
  · rw [hcoord i j k l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma trilinear_skew12_finSpanGrading3 {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) (ε : CommutationFactor Γ R)
    {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hgen : ∀ i j k : Fin n, B (stdVec3 R i) (stdVec3 R j) (stdVec3 R k) =
      -(ε (d i) (d j) • B (stdVec3 R j) (stdVec3 R i) (stdVec3 R k))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin n → R⦄, x ∈ finSpanGrading3 R d a →
      y ∈ finSpanGrading3 R d b → z ∈ finSpanGrading3 R d c →
      B x y z = -(ε a b • B y x z) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε a b • B y x' z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm3]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVec3 R i) y' z = -(ε (d i) b • B y' (stdVec3 R i) z))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm3]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVec3 R i) (stdVec3 R j) z' = -(ε (d i) (d j) • B (stdVec3 R j) (stdVec3 R i) z'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by simp only [map_smul]; rw [h1, smul_neg, smul_units_comm3]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private lemma trilinear_skew23_finSpanGrading3 {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    {n : ℕ} (d : Fin n → Γ) (ε : CommutationFactor Γ R)
    {B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (hgen : ∀ i j k : Fin n, B (stdVec3 R i) (stdVec3 R j) (stdVec3 R k) =
      -(ε (d j) (d k) • B (stdVec3 R i) (stdVec3 R k) (stdVec3 R j))) :
    ∀ ⦃a b c : Γ⦄ ⦃x y z : Fin n → R⦄, x ∈ finSpanGrading3 R d a →
      y ∈ finSpanGrading3 R d b → z ∈ finSpanGrading3 R d c →
      B x y z = -(ε b c • B x z y) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction (p := fun x' _ ↦ B x' y z = -(ε b c • B x' z y))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm3]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ B (stdVec3 R i) y' z = -(ε b c • B (stdVec3 R i) z y'))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm3]) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦
      B (stdVec3 R i) (stdVec3 R j) z' = -(ε (d j) c • B (stdVec3 R i) z' (stdVec3 R j)))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm3]) hz
  rintro _ ⟨k, rfl, rfl⟩; exact hgen i j k

private def witLieDeg : Fin 4 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (2, 1)

private def witLieTerm {K : Type*} [Field K] (x y z : Fin 4 → K) : K :=
  4 * (x 0 * y 1 - y 0 * x 1) * z 2 + 2 * (z 0 * x 1 - x 0 * z 1) * y 2 +
    (y 0 * z 1 - z 0 * y 1) * x 2

private lemma witLieTerm_stdVec3 (K : Type*) [Field K] (i j k : Fin 4) :
    witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) =
      match i, j, k with
      | 0, 1, 2 => 4
      | 1, 0, 2 => -4
      | 1, 2, 0 => 2
      | 0, 2, 1 => -2
      | 2, 0, 1 => 1
      | 2, 1, 0 => -1
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witLieTerm, stdVec3]

private lemma witLieTerm_stdVec3_skew12 (K : Type*) [Field K] [CharZero K] (i j k : Fin 4) :
    witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) =
      -((2 : K) ^ ((witLieDeg i).1 * (witLieDeg j).2 - (witLieDeg i).2 * (witLieDeg j).1) *
        witLieTerm (stdVec3 K j) (stdVec3 K i) (stdVec3 K k)) := by
  rw [witLieTerm_stdVec3 K, witLieTerm_stdVec3 K]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witLieDeg]

private lemma witLieTerm_stdVec3_skew23 (K : Type*) [Field K] [CharZero K] (i j k : Fin 4) :
    witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) =
      -((2 : K) ^ ((witLieDeg j).1 * (witLieDeg k).2 - (witLieDeg j).2 * (witLieDeg k).1) *
        witLieTerm (stdVec3 K i) (stdVec3 K k) (stdVec3 K j)) := by
  rw [witLieTerm_stdVec3 K, witLieTerm_stdVec3 K]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witLieDeg]

private def witLieBracket (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z l ↦ match l with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => witLieTerm x y z
        map_add' := fun _ _ ↦ by funext l; fin_cases l <;> simp [witLieTerm]; ring
        map_smul' := fun _ _ ↦ by funext l; fin_cases l <;> simp [witLieTerm]; ring })
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witLieTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witLieTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witLieTerm]; ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp [witLieTerm]; ring)

private def diagLinLie4 {K : Type*} [Field K] (c : Fin 4 → K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x i := c i * x i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

private lemma diagLinLie4_isEven (K : Type*) [Field K] (c : Fin 4 → K) :
    IsEvenLinear (finSpanGrading3 K witLieDeg)
      (finSpanGrading3 K witLieDeg) (diagLinLie4 c) := by
  intro a x hx
  refine Submodule.span_induction
    (p := fun u _ ↦ diagLinLie4 c u ∈ finSpanGrading3 K witLieDeg a)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simpa using Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by simpa using Submodule.smul_mem _ r hu) hx
  rintro _ ⟨i, rfl, rfl⟩
  have hdiag : diagLinLie4 c (stdVec3 K i) = c i • stdVec3 K i := by
    funext k; by_cases hki : k = i
    · subst hki; simp [diagLinLie4, stdVec3]
    · simp [diagLinLie4, stdVec3, hki]
  rw [hdiag]; exact Submodule.smul_mem _ _ (stdVec3_mem_finSpanGrading3 witLieDeg i)

/-- Non-degenerate witness on a `4`-dimensional `(ℤ × ℤ)`-graded algebra over a
characteristic-zero field `K` (`[Field K] [CharZero K]`) with non-symmetric commutation factor
`skewExpIntProd 2`: there exist a regular, multiplicative, genuinely twisted (`α ≠ β`,
`¬ A.IsLie3Color`) `3`-BiHom-Lie color algebra `A` and a weight-zero Rota–Baxter operator `Rop` for
which both `A.bracket (Rop x) (Rop y) (Rop z)` and `rotaBaxterBracket A Rop x y z` take nonzero
values. -/
theorem exists_nontrivial_bihomLie3_rotaBaxter_witness {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 4 → K)) (h𝒢 : DirectSum.Decomposition 𝒢)
      (ε : CommutationFactor (ℤ × ℤ) K) (A : BiHomLie3ColorAlg 𝒢 ε)
      (Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K)),
      let _ := h𝒢
      ¬ ε.IsSymmetric ∧ A.IsRegular ∧ A.alpha ≠ A.beta ∧ ¬ A.IsLie3Color ∧
        IsBiHomLie3RotaBaxter A Rop ∧
        (∃ x y z, A.bracket (Rop x) (Rop y) (Rop z) ≠ 0) ∧
        (∃ x y z, rotaBaxterBracket A Rop x y z ≠ 0) := by
  let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let ε := CommutationFactor.skewExpIntProd u
  let 𝒢 := finSpanGrading3 K witLieDeg
  let h𝒢 : DirectSum.Decomposition 𝒢 := decompositionFinSpanGrading3 K witLieDeg
  have hEven : IsEvenTrilinear 𝒢 𝒢 𝒢 𝒢 (witLieBracket K) := by
    refine isEvenTrilinear_finSpanGrading3 witLieDeg fun i j k l hdeg ↦ ?_
    fin_cases l
    · rfl
    · rfl
    · rfl
    · change witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) = 0
      rw [witLieTerm_stdVec3 K]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hdeg | rfl
  let L : Lie3ColorAlg 𝒢 ε :=
    { bracket := witLieBracket K
      bracket_even := hEven
      skew_12 := trilinear_skew12_finSpanGrading3 witLieDeg ε fun i j k ↦ by
        rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply]
        funext l; fin_cases l
        · simp [witLieBracket]
        · simp [witLieBracket]
        · simp [witLieBracket]
        · change witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) =
            -((u ^ ((witLieDeg i).1 * (witLieDeg j).2 -
              (witLieDeg i).2 * (witLieDeg j).1) : Kˣ) *
              witLieTerm (stdVec3 K j) (stdVec3 K i) (stdVec3 K k))
          rw [Units.val_zpow_eq_zpow_val]
          exact witLieTerm_stdVec3_skew12 K i j k
      skew_23 := trilinear_skew23_finSpanGrading3 witLieDeg ε fun i j k ↦ by
        rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply]
        funext l; fin_cases l
        · simp [witLieBracket]
        · simp [witLieBracket]
        · simp [witLieBracket]
        · change witLieTerm (stdVec3 K i) (stdVec3 K j) (stdVec3 K k) =
            -((u ^ ((witLieDeg j).1 * (witLieDeg k).2 -
              (witLieDeg j).2 * (witLieDeg k).1) : Kˣ) *
              witLieTerm (stdVec3 K i) (stdVec3 K k) (stdVec3 K j))
          rw [Units.val_zpow_eq_zpow_val]
          exact witLieTerm_stdVec3_skew23 K i j k
      fundamental := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
        rw [Units.smul_def, Units.smul_def]
        funext l; fin_cases l <;> simp [witLieBracket, witLieTerm] }
  let α : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinLie4 ![2, 2, 3, 12]
  let β : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinLie4 ![5, 5, 7, 175]
  let Rop : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := diagLinLie4 ![1, 1, 1, 1 / 3]
  have hcomm : α.comp β = β.comp α := by
    ext x l; fin_cases l <;> simp [α, β, diagLinLie4] <;> ring
  have hα_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      α (L.bracket x y z) = L.bracket (α x) (α y) (α z) := fun _ _ _ _ _ _ _ _ _ ↦ by
    funext l; fin_cases l <;> simp [L, α, diagLinLie4, witLieBracket, witLieTerm]; ring
  have hβ_br : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄, x ∈ 𝒢 a → y ∈ 𝒢 b → z ∈ 𝒢 c →
      β (L.bracket x y z) = L.bracket (β x) (β y) (β z) := fun _ _ _ _ _ _ _ _ _ ↦ by
    funext l; fin_cases l <;> simp [L, β, diagLinLie4, witLieBracket, witLieTerm]; ring
  let A := BiHomLie3ColorAlg.ofLie3Twist L α β (diagLinLie4_isEven K _) (diagLinLie4_isEven K _)
    hcomm hβ_br
  have hdiag_bij : ∀ {c d : Fin 4 → K}, (∀ i, c i * d i = 1) →
      Function.Bijective (diagLinLie4 c) := fun {c d} hcd ↦
    ⟨fun x y h ↦ by
        funext i; have hi := congrArg (· i) h; dsimp [diagLinLie4] at hi
        calc x i = (c i * d i) * x i := by rw [hcd i, one_mul]
          _ = d i * (c i * x i) := by ring
          _ = d i * (c i * y i) := by rw [hi]
          _ = (c i * d i) * y i := by ring
          _ = y i := by rw [hcd i, one_mul],
      fun y ↦ ⟨diagLinLie4 d y, by
        funext i; dsimp [diagLinLie4]
        calc c i * (d i * y i) = (c i * d i) * y i := by ring
          _ = y i := by rw [hcd i, one_mul]⟩⟩
  have hα_bij : Function.Bijective α :=
    hdiag_bij (d := ![1 / 2, 1 / 2, 1 / 3, 1 / 12]) (fun i ↦ by fin_cases i <;> norm_num)
  have hβ_bij : Function.Bijective β :=
    hdiag_bij (d := ![1 / 5, 1 / 5, 1 / 7, 1 / 175]) (fun i ↦ by fin_cases i <;> norm_num)
  have hRB : IsBiHomLie3RotaBaxter A Rop :=
    { even := diagLinLie4_isEven K _
      comm_alpha := by ext x l; fin_cases l <;> simp [A, α, Rop, diagLinLie4]; ring
      comm_beta := by ext x l; fin_cases l <;> simp [A, β, Rop, diagLinLie4]; ring
      rotaBaxter := fun _ _ _ _ _ _ _ _ _ ↦ by
        funext l; fin_cases l <;>
          simp [A, BiHomLie3ColorAlg.ofLie3Twist_bracket, twistBracket_apply, L, α, β, Rop,
            diagLinLie4, witLieBracket, witLieTerm]; norm_num; ring }
  have hu : u ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [u] using congrArg Units.val h
    norm_num at hval
  refine ⟨𝒢, h𝒢, ε, A, Rop, CommutationFactor.not_isSymmetric_skewExpIntProd hu,
    ⟨BiHomLie3ColorAlg.ofLie3Twist_isMultiplicative L α β (diagLinLie4_isEven K _)
      (diagLinLie4_isEven K _) hcomm hα_br hβ_br, hα_bij, hβ_bij⟩,
    fun hαβ ↦ by
      have h0 := congrArg (· (stdVec3 K 0) 0) hαβ; norm_num [A, α, β, diagLinLie4, stdVec3] at h0,
    fun ⟨hαid, _⟩ ↦ by
      have h0 := congrArg (· (stdVec3 K 0) 0) hαid; norm_num [A, α, diagLinLie4, stdVec3] at h0,
    hRB,
    ⟨stdVec3 K 0, stdVec3 K 1, stdVec3 K 2, fun h0 ↦ by
      have h3 := congrArg (· 3) h0
      norm_num [A, BiHomLie3ColorAlg.ofLie3Twist_bracket, BiHomLie3ColorAlg.ofLie3Twist_alpha,
        BiHomLie3ColorAlg.ofLie3Twist_beta, twistBracket_apply, L, α, β, Rop, diagLinLie4,
        witLieBracket, witLieTerm, stdVec3] at h3⟩,
    ⟨stdVec3 K 0, stdVec3 K 1, stdVec3 K 2, fun h0 ↦ by
      have h3 := congrArg (· 3) h0
      norm_num [rotaBaxterBracket, A, BiHomLie3ColorAlg.ofLie3Twist_bracket,
        BiHomLie3ColorAlg.ofLie3Twist_alpha, BiHomLie3ColorAlg.ofLie3Twist_beta,
        twistBracket_apply, L, α, β, Rop, diagLinLie4, witLieBracket, witLieTerm, stdVec3] at h3⟩⟩

end Witness

end Papers.arxiv_2411_01413
