module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2409_09017.CentralSeries
public import Papers.arxiv_2409_09017.CurrentLieAlgebra
public import Papers.arxiv_2409_09017.QuadraticNilpotent
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# 9-Dimensional Nilpotent Quadratic Lie Algebra Extending the 3D Heisenberg Algebra

This module formalizes the worked example in Section 2.5 (lines 558–666) of R. García-Delgado,
*Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`).

Starting from the canonical 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg 𝔽`
(`[x_1, x_2] = x_3`), the 3-dimensional trivial `(TauCeti.heisenberg 𝔽)`-module `A = Fin 3 → 𝔽`
equipped with the standard inner product `dotBilinForm`, and the coadjoint module
`Dual 𝔽 (TauCeti.heisenberg 𝔽)`, we construct the `1`-cocycle `φ`, the `ξ`-parametric
`2`-cocycle `(λ_ξ, μ_ξ)`, the resulting 9-dimensional Lie algebra `heisExtLieAlg ξ`, the linear
map `L_ξ(x) = ξ • x` witnessing Proposition 2.4 (`admits_invariantMetric_of_coboundary_cyclic`),
and the explicit invariant metric `heisExtMetric ξ` (`B(x_j, x_k) = ξ² δ_{jk}`,
`B(x_j, u_k) = -ξ δ_{jk}`, `B(u_j, u_k) = B(x_j, α_k) = δ_{jk}`). We further prove that
`heisExtLieAlg ξ` is non-abelian, 5-step nilpotent (`lowerCentralSeries 5 = ⊥`), has canonical
ideals `i(g) = H*` and `J(g) = A ⊕ H*`, and provides an explicit non-degenerate intended-domain
witness for Theorem 3.1 (`CurrentLieAlgebra`).

## Main declarations

* `Papers.arxiv_2409_09017.heisPhi`, `Papers.arxiv_2409_09017.heisLam`,
  `Papers.arxiv_2409_09017.heisMu`, `Papers.arxiv_2409_09017.heisExtCocycle`:
  cocycle data on `TauCeti.heisenberg 𝔽` for Section 2.5.
* `Papers.arxiv_2409_09017.heisExtLieAlg`: the 9-dimensional nilpotent quadratic Lie algebra
  `h(λ_ξ, μ_ξ, φ, ad_h^*)`.
* `Papers.arxiv_2409_09017.heisExtMetric`: explicit invariant metric on `heisExtLieAlg ξ`.
* `Papers.arxiv_2409_09017.heisExtLieAlg_lowerCentralSeries_five`,
  `Papers.arxiv_2409_09017.heisExtLieAlg_idealJ_iff`: nilpotency and canonical ideals.
* `Papers.arxiv_2409_09017.heisExtLieAlg_current_witness`: non-degenerate witness for Theorem 3.1.

## Source correspondence

* Section 2.5, equations (598)–(665): `heisPhi`, `heisLam`, `heisMu`,
  `heisExtCocycle`, `heisExtLieAlg`, `heisExtMetric`, `heisExtLieAlg_lowerCentralSeries_five`,
  `heisExtLieAlg_idealJ_iff`.

## Formalization Notes

* Line 653 omits `B(x_j, x_k) = ξ² δ_{jk}` when stating the pullback invariant metric; see
  `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open LieAlgebra LieSubmodule TensorProduct
open Module (Dual)
open scoped TensorProduct

section Example25

variable {𝔽 : Type*} [Field 𝔽]

private lemma heisenbergEquivFun_bracket (x y : TauCeti.heisenberg 𝔽) :
    TauCeti.heisenbergEquivFun 𝔽 ⁅x, y⁆ =
      Pi.single 2 (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
        TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0) := by
  ext i
  rw [TauCeti.lie_eq_smul_heisenbergZ, map_smul]
  fin_cases i <;> simp [TauCeti.heisenbergEquivFun_apply]
  ring

private lemma heisenbergEquivFun_X :
    TauCeti.heisenbergEquivFun 𝔽 (TauCeti.heisenbergX 𝔽) = Pi.single 0 1 := by
  ext j; fin_cases j <;> simp [TauCeti.heisenbergEquivFun_apply]

private lemma heisenbergEquivFun_Y :
    TauCeti.heisenbergEquivFun 𝔽 (TauCeti.heisenbergY 𝔽) = Pi.single 1 1 := by
  ext j; fin_cases j <;> simp [TauCeti.heisenbergEquivFun_apply]

private lemma heisenbergEquivFun_Z :
    TauCeti.heisenbergEquivFun 𝔽 (TauCeti.heisenbergZ 𝔽) = Pi.single 2 1 := by
  ext j; fin_cases j <;> simp [TauCeti.heisenbergEquivFun_apply]

/-- Standard Euclidean symmetric bilinear form `B_A(u, v) = u_0 v_0 + u_1 v_1 + u_2 v_2` on
`A = Fin 3 → 𝔽`. -/
def dotBilinForm : LinearMap.BilinForm 𝔽 (Fin 3 → 𝔽) :=
  LinearMap.mk₂ 𝔽
    (fun u v ↦ u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
theorem dotBilinForm_apply (u v : Fin 3 → 𝔽) :
    dotBilinForm u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl

theorem isSymm_dotBilinForm : (dotBilinForm (𝔽 := 𝔽)).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [dotBilinForm_apply]
  ring

theorem nondegenerate_dotBilinForm : (dotBilinForm (𝔽 := 𝔽)).Nondegenerate := by
  have hleft : (dotBilinForm (𝔽 := 𝔽)).SeparatingLeft := by
    intro u hu
    ext i
    have h0 := hu (Pi.single i 1)
    fin_cases i
    · simpa using h0
    · simpa using h0
    · simpa using h0
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (isSymm_dotBilinForm.eq v u).trans (hv u)⟩

/-- Determinant pairing `det(x, u, y)` in `𝔽³` defining `heisPhi`. -/
def tripleDet (x : TauCeti.heisenberg 𝔽) (u : Fin 3 → 𝔽) (y : TauCeti.heisenberg 𝔽) : 𝔽 :=
  TauCeti.heisenbergEquivFun 𝔽 x 0 * u 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
    TauCeti.heisenbergEquivFun 𝔽 x 1 * u 0 * TauCeti.heisenbergEquivFun 𝔽 y 2 +
    TauCeti.heisenbergEquivFun 𝔽 x 1 * u 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
    TauCeti.heisenbergEquivFun 𝔽 x 2 * u 1 * TauCeti.heisenbergEquivFun 𝔽 y 0 +
    TauCeti.heisenbergEquivFun 𝔽 x 2 * u 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
    TauCeti.heisenbergEquivFun 𝔽 x 0 * u 2 * TauCeti.heisenbergEquivFun 𝔽 y 1

@[simp]
theorem tripleDet_apply (x : TauCeti.heisenberg 𝔽) (u : Fin 3 → 𝔽) (y : TauCeti.heisenberg 𝔽) :
    tripleDet x u y =
      TauCeti.heisenbergEquivFun 𝔽 x 0 * u 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
        TauCeti.heisenbergEquivFun 𝔽 x 1 * u 0 * TauCeti.heisenbergEquivFun 𝔽 y 2 +
        TauCeti.heisenbergEquivFun 𝔽 x 1 * u 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
        TauCeti.heisenbergEquivFun 𝔽 x 2 * u 1 * TauCeti.heisenbergEquivFun 𝔽 y 0 +
        TauCeti.heisenbergEquivFun 𝔽 x 2 * u 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
        TauCeti.heisenbergEquivFun 𝔽 x 0 * u 2 * TauCeti.heisenbergEquivFun 𝔽 y 1 := rfl

/-- The `1`-cocycle
`φ : TauCeti.heisenberg 𝔽 →ₗ[𝔽] ((Fin 3 → 𝔽) →ₗ[𝔽] Dual 𝔽 (TauCeti.heisenberg 𝔽))`
of Section 2.5 given by `φ(x_1)(u_2) = α_3`, `φ(x_2)(u_3) = α_1`, `φ(x_3)(u_1) = α_2`. -/
def heisPhi :
    TauCeti.heisenberg 𝔽 →ₗ[𝔽] ((Fin 3 → 𝔽) →ₗ[𝔽] Dual 𝔽 (TauCeti.heisenberg 𝔽)) where
  toFun x :=
    { toFun := fun u ↦
        { toFun := fun y ↦ tripleDet x u y
          map_add' := fun _ _ ↦ by simp [tripleDet]; ring
          map_smul' := fun _ _ ↦ by simp [tripleDet]; ring }
      map_add' := fun _ _ ↦ by ext y; simp [tripleDet]; ring
      map_smul' := fun _ _ ↦ by ext y; simp [tripleDet]; ring }
  map_add' _ _ := by ext u y; simp [tripleDet]; ring
  map_smul' _ _ := by ext u y; simp [tripleDet]; ring

@[simp]
theorem heisPhi_apply (x : TauCeti.heisenberg 𝔽) (u : Fin 3 → 𝔽) (y : TauCeti.heisenberg 𝔽) :
    heisPhi x u y = tripleDet x u y := rfl

theorem isCocycleOne_heisPhi : IsCocycleOne (heisPhi (𝔽 := 𝔽)) := by
  intro x y u
  ext z
  simp only [heisPhi_apply, tripleDet, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, LinearMap.sub_apply, Module.Dual.lie_apply]
  ring

/-- The skew-symmetric bilinear map
`λ_ξ : TauCeti.heisenberg 𝔽 →ₗ[𝔽] TauCeti.heisenberg 𝔽 →ₗ[𝔽] (Fin 3 → 𝔽)`
defined by `λ_ξ(x_1, x_2) = (1 + ξ) u_3`, `λ_ξ(x_2, x_3) = u_1`, `λ_ξ(x_3, x_1) = u_2`. -/
def heisLam (ξ : 𝔽) :
    TauCeti.heisenberg 𝔽 →ₗ[𝔽] TauCeti.heisenberg 𝔽 →ₗ[𝔽] (Fin 3 → 𝔽) where
  toFun x :=
    { toFun := fun y ↦
        ![TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
            TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 1,
          TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
            TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 2,
          (1 + ξ) * (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
            TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

@[simp]
theorem heisLam_apply_zero (ξ : 𝔽) (x y : TauCeti.heisenberg 𝔽) :
    heisLam ξ x y 0 =
      TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
        TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 1 := rfl
@[simp]
theorem heisLam_apply_one (ξ : 𝔽) (x y : TauCeti.heisenberg 𝔽) :
    heisLam ξ x y 1 =
      TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
        TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 2 := rfl
@[simp]
theorem heisLam_apply_two (ξ : 𝔽) (x y : TauCeti.heisenberg 𝔽) :
    heisLam ξ x y 2 =
      (1 + ξ) * (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
        TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0) := rfl

/-- The skew-symmetric bilinear map
`μ_ξ : TauCeti.heisenberg 𝔽 →ₗ[𝔽] TauCeti.heisenberg 𝔽 →ₗ[𝔽] Dual 𝔽 (TauCeti.heisenberg 𝔽)`
defined by `μ_ξ(x_1, x_2) = -2ξ α_3`, `μ_ξ(x_2, x_3) = -2ξ α_1`, `μ_ξ(x_3, x_1) = -2ξ α_2`. -/
def heisMu (ξ : 𝔽) :
    TauCeti.heisenberg 𝔽 →ₗ[𝔽] TauCeti.heisenberg 𝔽 →ₗ[𝔽] Dual 𝔽 (TauCeti.heisenberg 𝔽) where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            -2 * ξ *
              ((TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
                  TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 1) *
                TauCeti.heisenbergEquivFun 𝔽 z 0 +
              (TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
                  TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 2) *
                TauCeti.heisenbergEquivFun 𝔽 z 1 +
              (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
                  TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0) *
                TauCeti.heisenbergEquivFun 𝔽 z 2)
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext z; simp; ring
      map_smul' := fun _ _ ↦ by ext z; simp; ring }
  map_add' _ _ := by ext y z; simp; ring
  map_smul' _ _ := by ext y z; simp; ring

@[simp]
theorem heisMu_apply (ξ : 𝔽) (x y z : TauCeti.heisenberg 𝔽) :
    heisMu ξ x y z =
      -2 * ξ *
        ((TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 2 -
            TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 1) *
          TauCeti.heisenbergEquivFun 𝔽 z 0 +
        (TauCeti.heisenbergEquivFun 𝔽 x 2 * TauCeti.heisenbergEquivFun 𝔽 y 0 -
            TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 2) *
          TauCeti.heisenbergEquivFun 𝔽 z 1 +
        (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
            TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0) *
          TauCeti.heisenbergEquivFun 𝔽 z 2) := rfl

theorem heisMu_cyclic (ξ : 𝔽) (x y z : TauCeti.heisenberg 𝔽) :
    heisMu ξ x y z = heisMu ξ y z x := by
  simp only [heisMu_apply]
  ring

/-- The triple `(φ, λ_ξ, μ_ξ)` is a valid split abelian extension `2`-cocycle for every `ξ : 𝔽`. -/
theorem heisExtCocycle (ξ : 𝔽) :
    IsExtCocycle (heisPhi (𝔽 := 𝔽)) (heisLam ξ) (heisMu ξ) where
  cocycle_φ := isCocycleOne_heisPhi
  alt_lam x := by
    ext i
    fin_cases i <;> dsimp [heisLam] <;> ring
  alt_mu x := by
    ext z
    simp only [heisMu, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    ring
  closed_lam x y z := by
    ext i
    simp only [dTrivialTwo_apply, heisLam, LinearMap.coe_mk, AddHom.coe_mk,
      heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Pi.add_apply]
    fin_cases i <;> simp <;> ring
  closed_mu x y z := by
    ext w
    simp only [ePhiTwo_apply, dModTwo_apply, Module.Dual.lie_apply, heisPhi, tripleDet_apply,
      heisLam_apply_zero, heisLam_apply_one, heisLam_apply_two, heisMu,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.zero_apply, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    ring

/-- The 9-dimensional Lie algebra `h(λ_ξ, μ_ξ, φ, ad_h^*)` of Section 2.5. -/
abbrev heisExtLieAlg (ξ : 𝔽) := AbelianExtLieAlgebra (heisExtCocycle ξ)

/-- The linear map `L_ξ(x_j) = ξ u_j` witnessing Proposition 2.4 (`nilp cuad 2`). -/
def heisL (ξ : 𝔽) : TauCeti.heisenberg 𝔽 →ₗ[𝔽] (Fin 3 → 𝔽) :=
  ξ • (TauCeti.heisenbergEquivFun 𝔽).toLinearMap

@[simp]
theorem heisL_apply (ξ : 𝔽) (x : TauCeti.heisenberg 𝔽) (i : Fin 3) :
    heisL ξ x i = ξ * TauCeti.heisenbergEquivFun 𝔽 x i := rfl

theorem lambdaPhi_heisPhi_eq (ξ : 𝔽) :
    lambdaPhi (dotBilinForm (𝔽 := 𝔽)) nondegenerate_dotBilinForm (heisPhi (𝔽 := 𝔽)) =
      heisLam ξ + dTrivialOne (heisL ξ) := by
  symm
  apply lambdaPhi_unique
  intro x y u
  change tripleDet x u y = -dotBilinForm ((heisLam ξ + dTrivialOne (heisL ξ)) x y) u
  simp only [tripleDet, LinearMap.add_apply, dTrivialOne_apply, dotBilinForm_apply,
    Pi.add_apply, Pi.neg_apply, heisLam_apply_zero, heisLam_apply_one, heisLam_apply_two,
    heisL_apply, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq]
  ring

theorem heisL_cyclic (ξ : 𝔽) (x y z : TauCeti.heisenberg 𝔽) :
    dotBilinForm
        (lambdaPhi (dotBilinForm (𝔽 := 𝔽)) nondegenerate_dotBilinForm (heisPhi (𝔽 := 𝔽)) y z)
        (heisL ξ x) =
      dotBilinForm
        (lambdaPhi (dotBilinForm (𝔽 := 𝔽)) nondegenerate_dotBilinForm (heisPhi (𝔽 := 𝔽)) x y)
        (heisL ξ z) := by
  rw [lambdaPhi_heisPhi_eq ξ]
  simp only [LinearMap.add_apply, dTrivialOne_apply, dotBilinForm_apply, Pi.add_apply, Pi.neg_apply,
    heisLam_apply_zero, heisLam_apply_one, heisLam_apply_two, heisL_apply,
    heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Existence of an invariant metric on `heisExtLieAlg ξ` via Proposition 2.4 (`nilp cuad 2`). -/
theorem heisExtLieAlg_admits_invariantMetric (ξ : 𝔽) :
    ∃ B : LinearMap.BilinForm 𝔽 (heisExtLieAlg ξ),
      B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant (heisExtLieAlg ξ) :=
  admits_invariantMetric_of_coboundary_cyclic (heisExtCocycle ξ) (heisMu_cyclic ξ)
    dotBilinForm nondegenerate_dotBilinForm isSymm_dotBilinForm
    (heisL ξ) (lambdaPhi_heisPhi_eq ξ) (heisL_cyclic ξ)

/-- Explicit invariant metric on `heisExtLieAlg ξ` obtained by pulling back `extLieBilinForm`
along `Ψ(x, u, α) = (x, u - ξ x, α)` (`B(x_j, x_k) = ξ² δ_{jk}`, `B(x_j, u_k) = -ξ δ_{jk}`,
`B(u_j, u_k) = B(x_j, α_k) = δ_{jk}`; Section 2.5, line 653). -/
noncomputable def heisExtMetric (ξ : 𝔽) : LinearMap.BilinForm 𝔽 (heisExtLieAlg ξ) :=
  LinearMap.mk₂ 𝔽
    (fun p q ↦
      p.toExt.i q.toExt.h + q.toExt.i p.toExt.h +
        dotBilinForm p.toExt.a q.toExt.a -
        ξ * (dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h) q.toExt.a +
          dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h) p.toExt.a) +
        ξ ^ 2 * dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h)
          (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h))
    (fun _ _ _ ↦ by simp [map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h, AbelianExt.smul_a,
        AbelianExt.smul_i, map_smul, dotBilinForm_apply, smul_eq_mul, LinearMap.smul_apply]
      ring)
    (fun _ _ _ ↦ by simp [map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h, AbelianExt.smul_a,
        AbelianExt.smul_i, map_smul, dotBilinForm_apply, smul_eq_mul, LinearMap.smul_apply]
      ring)

@[simp]
theorem heisExtMetric_apply (ξ : 𝔽) (p q : heisExtLieAlg ξ) :
    heisExtMetric ξ p q =
      p.toExt.i q.toExt.h + q.toExt.i p.toExt.h +
        dotBilinForm p.toExt.a q.toExt.a -
        ξ * (dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h) q.toExt.a +
          dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h) p.toExt.a) +
        ξ ^ 2 * dotBilinForm (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h)
          (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h) := rfl

theorem isSymm_heisExtMetric (ξ : 𝔽) : (heisExtMetric ξ).IsSymm := by
  refine ⟨fun p q ↦ ?_⟩
  simp only [heisExtMetric_apply, isSymm_dotBilinForm.eq p.toExt.a q.toExt.a,
    isSymm_dotBilinForm.eq (TauCeti.heisenbergEquivFun 𝔽 p.toExt.h)
      (TauCeti.heisenbergEquivFun 𝔽 q.toExt.h)]
  ring

theorem nondegenerate_heisExtMetric (ξ : 𝔽) : (heisExtMetric ξ).Nondegenerate := by
  have hleft : (heisExtMetric ξ).SeparatingLeft := by
    intro p hp
    have hph : p.toExt.h = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff 𝔽 p.toExt.h).mp
      intro β
      have h0 := hp ⟨⟨0, 0, β⟩⟩
      simpa using h0
    have hpa : p.toExt.a = 0 := by
      apply nondegenerate_dotBilinForm.1 p.toExt.a
      intro v
      have h0 := hp ⟨⟨0, v, 0⟩⟩
      simp only [heisExtMetric_apply, hph, map_zero, LinearMap.zero_apply,
        add_zero, zero_add, mul_zero, sub_zero] at h0
      exact h0
    have hpi : p.toExt.i = 0 := by
      ext y
      have h0 := hp ⟨⟨y, 0, 0⟩⟩
      simp only [heisExtMetric_apply, hph, hpa, map_zero, LinearMap.zero_apply,
        mul_zero, add_zero, sub_zero] at h0
      exact h0
    apply AbelianExtLieAlgebra.ext
    change p.toExt = 0
    rw [AbelianExt.ext_iff]
    exact ⟨hph, hpa, hpi⟩
  exact ⟨hleft, fun q hq ↦ hleft q fun p ↦ (isSymm_heisExtMetric ξ).eq q p ▸ hq p⟩

private lemma dual_heisenberg_bracket (α : Dual 𝔽 (TauCeti.heisenberg 𝔽))
    (x y : TauCeti.heisenberg 𝔽) :
    α ⁅x, y⁆ = α (TauCeti.heisenbergZ 𝔽) *
      (TauCeti.heisenbergEquivFun 𝔽 x 0 * TauCeti.heisenbergEquivFun 𝔽 y 1 -
        TauCeti.heisenbergEquivFun 𝔽 x 1 * TauCeti.heisenbergEquivFun 𝔽 y 0) := by
  rw [TauCeti.lie_eq_smul_heisenbergZ, map_smul, smul_eq_mul, mul_comm]
  simp only [TauCeti.heisenbergEquivFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem lieInvariant_heisExtMetric (ξ : 𝔽) :
    (heisExtMetric ξ).lieInvariant (heisExtLieAlg ξ) := by
  intro p q r
  simp only [heisExtMetric_apply, AbelianExtLieAlgebra.bracket_toExt, extBracket_h, extBracket_a,
    extBracket_i, LinearMap.add_apply, LinearMap.sub_apply, Module.Dual.lie_apply,
    heisPhi_apply, tripleDet, heisLam_apply_zero, heisLam_apply_one, heisLam_apply_two,
    heisMu_apply, dotBilinForm_apply, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, dual_heisenberg_bracket]
  ring

theorem heisExtLieAlg_not_isLieAbelian (ξ : 𝔽) : ¬ IsLieAbelian (heisExtLieAlg ξ) := by
  intro hab
  have h := hab.trivial ⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ ⟨⟨TauCeti.heisenbergY 𝔽, 0, 0⟩⟩
  have h2 := congrArg (fun p : heisExtLieAlg ξ ↦ TauCeti.heisenbergEquivFun 𝔽 p.toExt.h 2) h
  change TauCeti.heisenbergEquivFun 𝔽 ⁅TauCeti.heisenbergX 𝔽, TauCeti.heisenbergY 𝔽⁆ 2 =
    TauCeti.heisenbergEquivFun 𝔽 0 2 at h2
  simp only [heisenbergEquivFun_bracket, heisenbergEquivFun_X, heisenbergEquivFun_Y,
    Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
    sub_zero, map_zero, Pi.zero_apply] at h2

theorem heisExtLieAlg_lowerCentralSeries_five (ξ : 𝔽) :
    LieModule.lowerCentralSeries ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ) 5 = ⊥ := by
  have h1 : ∀ p ∈ LieModule.lowerCentralSeries ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ) 1,
      TauCeti.heisenbergEquivFun 𝔽 p.toExt.h 0 = 0 ∧
        TauCeti.heisenbergEquivFun 𝔽 p.toExt.h 1 = 0 := by
    intro p hp
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.mem_lieSpan] at hp
    refine hp ⟨⟨⟨⟨{q | TauCeti.heisenbergEquivFun 𝔽 q.toExt.h 0 = 0 ∧
          TauCeti.heisenbergEquivFun 𝔽 q.toExt.h 1 = 0},
        fun {a b} ha hb ↦
          ⟨by change TauCeti.heisenbergEquivFun 𝔽 (a.toExt.h + b.toExt.h) 0 = 0
              simp only [map_add, Pi.add_apply, ha.1, hb.1, add_zero],
           by change TauCeti.heisenbergEquivFun 𝔽 (a.toExt.h + b.toExt.h) 1 = 0
              simp only [map_add, Pi.add_apply, ha.2, hb.2, add_zero]⟩⟩,
        ⟨by change TauCeti.heisenbergEquivFun 𝔽 0 0 = 0; simp only [map_zero, Pi.zero_apply],
         by change TauCeti.heisenbergEquivFun 𝔽 0 1 = 0; simp only [map_zero, Pi.zero_apply]⟩⟩,
        fun c {a} ha ↦
          ⟨by change TauCeti.heisenbergEquivFun 𝔽 (c • a.toExt.h) 0 = 0
              simp only [map_zsmul, Pi.smul_apply, ha.1, smul_zero],
           by change TauCeti.heisenbergEquivFun 𝔽 (c • a.toExt.h) 1 = 0
              simp only [map_zsmul, Pi.smul_apply, ha.2, smul_zero]⟩⟩,
        fun _ ↦ ⟨by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
            heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte],
          by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
            heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]⟩⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    exact ⟨by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte],
      by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]⟩
  have h2 : ∀ p ∈ LieModule.lowerCentralSeries ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ) 2,
      p.toExt.h = 0 := by
    intro p hp
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
      LieSubmodule.mem_lieSpan] at hp
    refine hp ⟨⟨⟨⟨{q | q.toExt.h = 0},
        fun {a b} ha hb ↦ by
          change a.toExt.h + b.toExt.h = 0
          rw [ha, hb, add_zero]⟩,
        rfl⟩,
        fun c {a} ha ↦ by change c • a.toExt.h = 0; rw [ha, smul_zero]⟩,
        fun {x m} hm ↦ by
          change m.toExt.h = 0 at hm
          apply (TauCeti.heisenbergEquivFun 𝔽).injective
          ext i
          simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
            heisenbergEquivFun_bracket, hm, map_zero, Pi.zero_apply, mul_zero,
            sub_zero, Pi.single_zero]⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨hb0, hb1⟩ := h1 b b.2
    apply (TauCeti.heisenbergEquivFun 𝔽).injective
    ext i
    simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
      heisenbergEquivFun_bracket, hb0, hb1, map_zero, Pi.zero_apply, mul_zero,
      sub_zero, Pi.single_zero]
  have h3 : ∀ p ∈ LieModule.lowerCentralSeries ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ) 3,
      p.toExt.h = 0 ∧ p.toExt.a = 0 := by
    intro p hp
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
      LieSubmodule.mem_lieSpan] at hp
    refine hp ⟨⟨⟨⟨{q | q.toExt.h = 0 ∧ q.toExt.a = 0},
        fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩⟩,
        ⟨rfl, rfl⟩⟩,
        fun c {a} ha ↦
          ⟨by change c • a.toExt.h = 0; rw [ha.1, smul_zero],
           by change c • a.toExt.a = 0; rw [ha.2, smul_zero]⟩⟩,
        fun {x m} hm ↦
          ⟨by simp [hm.1], by ext i; fin_cases i <;> simp [hm.1]⟩⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    have hbh := h2 b b.2
    refine ⟨by simp [hbh], by ext i; fin_cases i <;> simp [hbh]⟩
  have h4 : ∀ p ∈ LieModule.lowerCentralSeries ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ) 4,
      p.toExt.h = 0 ∧ p.toExt.a = 0 ∧ p.toExt.i (TauCeti.heisenbergZ 𝔽) = 0 := by
    intro p hp
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
      LieSubmodule.mem_lieSpan] at hp
    refine hp ⟨⟨⟨⟨{q | q.toExt.h = 0 ∧ q.toExt.a = 0 ∧ q.toExt.i (TauCeti.heisenbergZ 𝔽) = 0},
        fun {a b} ha hb ↦
          ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩⟩,
        ⟨rfl, rfl, rfl⟩⟩,
        fun c {a} ha ↦
          ⟨by change c • a.toExt.h = 0; rw [ha.1, smul_zero],
           by change c • a.toExt.a = 0; rw [ha.2.1, smul_zero],
           by change (c • a.toExt.i) (TauCeti.heisenbergZ 𝔽) = 0; simp [ha.2.2]⟩⟩,
        fun {x m} hm ↦ by
          have hmh : m.toExt.h = 0 := hm.1
          have hma : m.toExt.a = 0 := hm.2.1
          refine ⟨by simp [hmh], by ext i; fin_cases i <;> simp [hmh], ?_⟩
          simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i,
            hmh, hma, map_zero, add_zero, zero_lie, sub_zero, zero_add, LinearMap.zero_apply,
            Module.Dual.lie_apply, TauCeti.lie_heisenbergZ, neg_zero]⟩ ?_
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨hbh, hba⟩ := h3 b b.2
    refine ⟨by simp [hbh], by ext i; fin_cases i <;> simp [hbh], ?_⟩
    simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, hbh, hba, map_zero,
      add_zero, zero_lie, sub_zero, zero_add, LinearMap.zero_apply, Module.Dual.lie_apply,
      TauCeti.lie_heisenbergZ, neg_zero]
  rw [_root_.eq_bot_iff]
  intro p hp
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
    LieSubmodule.mem_lieSpan] at hp
  refine hp (⊥ : LieSubmodule ℤ (heisExtLieAlg ξ) (heisExtLieAlg ξ)) ?_
  rintro _ ⟨a, b, rfl⟩
  obtain ⟨hbh, hba, hbi2⟩ := h4 b b.2
  rw [LieSubmodule.mem_coe, LieSubmodule.mem_bot]
  apply AbelianExtLieAlgebra.ext
  change _ = (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽) (Dual 𝔽 (TauCeti.heisenberg 𝔽)))
  rw [AbelianExt.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [hbh]
  · ext i; fin_cases i <;> simp [hbh]
  · ext y
    simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, hbh, hba, map_zero,
      add_zero, zero_lie, sub_zero, zero_add, LinearMap.zero_apply,
      AbelianExt.zero_i, Module.Dual.lie_apply, dual_heisenberg_bracket, hbi2, zero_mul, neg_zero]

private def heisExtProdEquiv (ξ : 𝔽) :
    heisExtLieAlg ξ ≃ₗ[𝔽]
      TauCeti.heisenberg 𝔽 × (Fin 3 → 𝔽) × Dual 𝔽 (TauCeti.heisenberg 𝔽) where
  toFun p := (p.toExt.h, p.toExt.a, p.toExt.i)
  invFun q := ⟨⟨q.1, q.2.1, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalHeisExtLieAlg (ξ : 𝔽) :
    FiniteDimensional 𝔽 (heisExtLieAlg ξ) :=
  LinearEquiv.finiteDimensional (heisExtProdEquiv ξ).symm

instance instIsNilpotentHeisExtLieAlg (ξ : 𝔽) :
    LieModule.IsNilpotent (heisExtLieAlg ξ) (heisExtLieAlg ξ) :=
  ⟨⟨5, heisExtLieAlg_lowerCentralSeries_five ξ⟩⟩

private def heisDualCoord (i : Fin 3) : Dual 𝔽 (TauCeti.heisenberg 𝔽) :=
  LinearMap.proj i ∘ₗ (TauCeti.heisenbergEquivFun 𝔽).toLinearMap

private lemma heisDualCoord_apply (i : Fin 3) (y : TauCeti.heisenberg 𝔽) :
    heisDualCoord i y = TauCeti.heisenbergEquivFun 𝔽 y i := rfl

private lemma heisZ2_vanish (ξ : 𝔽) :
    ∀ z ∈ upperCentralSeries 𝔽 (heisExtLieAlg ξ) 2,
      z.toExt.h = 0 ∧ z.toExt.a 0 = 0 ∧ z.toExt.a 1 = 0 := by
  intro z hz
  rw [mem_upperCentralSeries_succ_iff] at hz
  have hz1_comm : ∀ w u : heisExtLieAlg ξ, ⁅u, ⁅w, z⁆⁆ = 0 := by
    intro w u
    have hw := hz w
    rw [upperCentralSeries_one, LieModule.mem_maxTrivSubmodule] at hw
    exact hw u
  have hc0 := hz1_comm ⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ ⟨⟨TauCeti.heisenbergY 𝔽, 0, 0⟩⟩
  have hc1 := hz1_comm ⟨⟨TauCeti.heisenbergY 𝔽, 0, 0⟩⟩ ⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩
  have hc2 := hz1_comm ⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ ⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩
  have hch : z.toExt.h = 0 := by
    apply (TauCeti.heisenbergEquivFun 𝔽).injective
    ext i
    simp only [map_zero, Pi.zero_apply]
    fin_cases i
    · have ha1 := congrArg (fun r : heisExtLieAlg ξ ↦ r.toExt.a 1) hc1
      change _ =
        (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).a 1 at ha1
      simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_a, extBracket_h,
        heisLam_apply_one, heisenbergEquivFun_bracket, heisenbergEquivFun_X,
        heisenbergEquivFun_Y, Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
        Fin.reduceEq, AbelianExt.zero_a, Pi.zero_apply, one_mul, mul_zero, zero_mul,
        zero_sub, neg_neg] at ha1
      exact ha1
    · have ha0 := congrArg (fun r : heisExtLieAlg ξ ↦ r.toExt.a 0) hc0
      change _ =
        (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).a 0 at ha0
      simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_a, extBracket_h,
        heisLam_apply_zero, heisenbergEquivFun_bracket, heisenbergEquivFun_X,
        heisenbergEquivFun_Y, Pi.single_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, one_ne_zero, AbelianExt.zero_a, Pi.zero_apply,
        one_mul, mul_zero, zero_mul, sub_zero] at ha0
      exact ha0
    · have ha20 :=
        congrArg (fun r : heisExtLieAlg ξ ↦ r.toExt.i (TauCeti.heisenbergX 𝔽)) hc2
      change _ =
        (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).i (TauCeti.heisenbergX 𝔽) at ha20
      rw [AbelianExtLieAlgebra.bracket_toExt, extBracket_i,
        AbelianExtLieAlgebra.bracket_toExt, extBracket_h, extBracket_a] at ha20
      simp only [Module.Dual.lie_apply, heisPhi_apply, tripleDet_apply, heisLam_apply_zero,
        heisLam_apply_one, heisLam_apply_two, heisMu_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        heisenbergEquivFun_bracket, dual_heisenberg_bracket,
        heisenbergEquivFun_X, heisenbergEquivFun_Z, Pi.single_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, one_ne_zero, Pi.zero_apply,
        AbelianExt.zero_i, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        neg_zero, zero_sub, neg_neg] at ha20
      exact ha20
  have ha01 : z.toExt.a 0 = 0 ∧ z.toExt.a 1 = 0 := by
    refine ⟨?_, ?_⟩
    · have hi0 :=
        congrArg (fun r : heisExtLieAlg ξ ↦ r.toExt.i (TauCeti.heisenbergY 𝔽)) hc1
      change _ =
        (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).i (TauCeti.heisenbergY 𝔽) at hi0
      rw [AbelianExtLieAlgebra.bracket_toExt, extBracket_i,
        AbelianExtLieAlgebra.bracket_toExt, extBracket_h, extBracket_a, extBracket_i] at hi0
      simp only [Module.Dual.lie_apply, heisPhi_apply, tripleDet_apply, heisMu_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        heisenbergEquivFun_bracket, dual_heisenberg_bracket, hch, map_zero, Pi.zero_apply,
        heisenbergEquivFun_X, heisenbergEquivFun_Y, heisenbergEquivFun_Z,
        Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.reduceEq, one_ne_zero,
        AbelianExt.zero_i, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
        zero_add, neg_zero, zero_sub, neg_neg] at hi0
      exact hi0
    · have hi1 :=
        congrArg (fun r : heisExtLieAlg ξ ↦ r.toExt.i (TauCeti.heisenbergX 𝔽)) hc0
      change _ =
        (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).i (TauCeti.heisenbergX 𝔽) at hi1
      rw [AbelianExtLieAlgebra.bracket_toExt, extBracket_i,
        AbelianExtLieAlgebra.bracket_toExt, extBracket_h, extBracket_a, extBracket_i] at hi1
      simp only [Module.Dual.lie_apply, heisPhi_apply, tripleDet_apply, heisMu_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        heisenbergEquivFun_bracket, dual_heisenberg_bracket, hch, map_zero, Pi.zero_apply,
        heisenbergEquivFun_X, heisenbergEquivFun_Y, heisenbergEquivFun_Z,
        Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.reduceEq, one_ne_zero,
        AbelianExt.zero_i, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
        zero_add, neg_zero, zero_sub, neg_mul, mul_neg, neg_neg] at hi1
      exact hi1
  exact ⟨hch, ha01.1, ha01.2⟩

private lemma heisL1_a2 (ξ : 𝔽) :
    ∀ w ∈ LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 1,
      w.toExt.a 2 = (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 w.toExt.h 2 := by
  intro w hw
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.mem_lieSpan] at hw
  refine hw ⟨⟨⟨⟨{r | r.toExt.a 2 = (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 r.toExt.h 2},
      fun {a b} ha hb ↦ by
        change a.toExt.a 2 + b.toExt.a 2 =
          (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 (a.toExt.h + b.toExt.h) 2
        rw [map_add, Pi.add_apply, ha, hb, mul_add]⟩,
      by
        change (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
          (Dual 𝔽 (TauCeti.heisenberg 𝔽))).a 2 =
          (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 0 2
        simp only [AbelianExt.zero_a, Pi.zero_apply, map_zero, mul_zero]⟩,
      fun c {a} ha ↦ by
        change c * a.toExt.a 2 =
          (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 (c • a.toExt.h) 2
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ha]; ring⟩,
      fun {x m} _ ↦ by
        change (1 + ξ) * (TauCeti.heisenbergEquivFun 𝔽 x.toExt.h 0 *
          TauCeti.heisenbergEquivFun 𝔽 m.toExt.h 1 -
          TauCeti.heisenbergEquivFun 𝔽 x.toExt.h 1 *
          TauCeti.heisenbergEquivFun 𝔽 m.toExt.h 0) =
          (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽 ⁅x.toExt.h, m.toExt.h⁆ 2
        simp only [heisenbergEquivFun_bracket, Pi.single_eq_same]⟩ ?_
  rintro _ ⟨u, v, rfl⟩
  change (1 + ξ) * (TauCeti.heisenbergEquivFun 𝔽 (u : heisExtLieAlg ξ).toExt.h 0 *
    TauCeti.heisenbergEquivFun 𝔽 (v : heisExtLieAlg ξ).toExt.h 1 -
    TauCeti.heisenbergEquivFun 𝔽 (u : heisExtLieAlg ξ).toExt.h 1 *
    TauCeti.heisenbergEquivFun 𝔽 (v : heisExtLieAlg ξ).toExt.h 0) =
    (1 + ξ) * TauCeti.heisenbergEquivFun 𝔽
      ⁅(u : heisExtLieAlg ξ).toExt.h, (v : heisExtLieAlg ξ).toExt.h⁆ 2
  simp only [heisenbergEquivFun_bracket, Pi.single_eq_same]

private lemma heisL2_a2 (ξ : 𝔽) :
    ∀ w ∈ LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 2,
      w.toExt.h = 0 ∧ w.toExt.a 2 = 0 := by
  intro w hw
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
    LieSubmodule.mem_lieSpan] at hw
  refine hw ⟨⟨⟨⟨{r | r.toExt.h = 0 ∧ r.toExt.a 2 = 0},
      fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩⟩,
      ⟨rfl, rfl⟩⟩,
      fun c {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩⟩,
      fun {x m} hm ↦
        ⟨by simp [hm.1], by
          simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_a,
            heisLam_apply_two, hm.1, map_zero, Pi.zero_apply, mul_zero, sub_self]⟩⟩ ?_
  rintro _ ⟨a, ⟨b0, hb0⟩, rfl⟩
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.mem_lieSpan] at hb0
  have hb01 : TauCeti.heisenbergEquivFun 𝔽 b0.toExt.h 0 = 0 ∧
      TauCeti.heisenbergEquivFun 𝔽 b0.toExt.h 1 = 0 := by
    refine hb0 ⟨⟨⟨⟨{r | TauCeti.heisenbergEquivFun 𝔽 r.toExt.h 0 = 0 ∧
          TauCeti.heisenbergEquivFun 𝔽 r.toExt.h 1 = 0},
        fun {u v} hu hv ↦
          ⟨by change TauCeti.heisenbergEquivFun 𝔽 (u.toExt.h + v.toExt.h) 0 = 0
              simp only [map_add, Pi.add_apply, hu.1, hv.1, add_zero],
           by change TauCeti.heisenbergEquivFun 𝔽 (u.toExt.h + v.toExt.h) 1 = 0
              simp only [map_add, Pi.add_apply, hu.2, hv.2, add_zero]⟩⟩,
        ⟨by change TauCeti.heisenbergEquivFun 𝔽 0 0 = 0; simp only [map_zero, Pi.zero_apply],
         by change TauCeti.heisenbergEquivFun 𝔽 0 1 = 0; simp only [map_zero, Pi.zero_apply]⟩⟩,
        fun c {u} hu ↦
          ⟨by change TauCeti.heisenbergEquivFun 𝔽 (c • u.toExt.h) 0 = 0
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, hu.1, mul_zero],
           by change TauCeti.heisenbergEquivFun 𝔽 (c • u.toExt.h) 1 = 0
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, hu.2, mul_zero]⟩⟩,
        fun _ ↦ ⟨by simp only [AbelianExtLieAlgebra.bracket_toExt,
            extBracket_h, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
            Fin.reduceEq, ↓reduceIte],
          by simp only [AbelianExtLieAlgebra.bracket_toExt,
            extBracket_h, heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue,
            Fin.reduceEq, ↓reduceIte]⟩⟩ ?_
    rintro _ ⟨u, v, rfl⟩
    exact ⟨by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte],
      by simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        heisenbergEquivFun_bracket, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]⟩
  refine ⟨?_, by simp [hb01.1, hb01.2]⟩
  apply (TauCeti.heisenbergEquivFun 𝔽).injective
  ext i
  simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
    heisenbergEquivFun_bracket, hb01.1, hb01.2, map_zero, Pi.zero_apply, mul_zero,
    sub_zero, Pi.single_zero]

private lemma heisL3_ha (ξ : 𝔽) :
    ∀ w ∈ LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 3,
      w.toExt.h = 0 ∧ w.toExt.a = 0 := by
  intro w hw
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span,
    LieSubmodule.mem_lieSpan] at hw
  refine hw ⟨⟨⟨⟨{r | r.toExt.h = 0 ∧ r.toExt.a = 0},
      fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩⟩,
      ⟨rfl, rfl⟩⟩,
      fun c {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩⟩,
      fun {x m} hm ↦
        ⟨by simp [hm.1], by ext i; fin_cases i <;> simp [hm.1]⟩⟩ ?_
  rintro _ ⟨a, ⟨b0, hb0⟩, rfl⟩
  have hb0h := (heisL2_a2 ξ b0 hb0).1
  refine ⟨by simp [hb0h], by ext i; fin_cases i <;> simp [hb0h]⟩

private lemma heisExtLieAlg_idealI_iff (ξ : 𝔽) (q : heisExtLieAlg ξ) :
    q ∈ idealI 𝔽 (heisExtLieAlg ξ) ↔ q.toExt.h = 0 ∧ q.toExt.a = 0 := by
  constructor
  · intro hq
    let P : Submodule 𝔽 (heisExtLieAlg ξ) :=
      { carrier := {r | r.toExt.h = 0 ∧ r.toExt.a = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' := fun c _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
    have hle : (idealI 𝔽 (heisExtLieAlg ξ)).toSubmodule ≤ P := by
      rw [idealI_def, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun k r hr ↦ ?_
      rcases k with _ | _ | _ | k
      · have hr0 : r = 0 := (LieSubmodule.mem_bot _).mp hr.1
        rw [hr0]
        exact ⟨rfl, rfl⟩
      · have hz2 : r ∈ upperCentralSeries 𝔽 (heisExtLieAlg ξ) 2 :=
          upperCentralSeries_mono (Nat.le_succ 1) hr.1
        obtain ⟨hrh, hra0, hra1⟩ := heisZ2_vanish ξ r hz2
        have hra2 : r.toExt.a 2 = 0 := by
          have hrel := heisL1_a2 ξ r hr.2
          rw [hrh, map_zero, Pi.zero_apply, mul_zero] at hrel
          exact hrel
        refine ⟨hrh, ?_⟩
        ext i
        fin_cases i
        · exact hra0
        · exact hra1
        · exact hra2
      · obtain ⟨hrh, hra0, hra1⟩ := heisZ2_vanish ξ r hr.1
        have hra2 := (heisL2_a2 ξ r hr.2).2
        refine ⟨hrh, ?_⟩
        ext i
        fin_cases i
        · exact hra0
        · exact hra1
        · exact hra2
      · exact heisL3_ha ξ r (LieModule.antitone_lowerCentralSeries 𝔽 _ _ (Nat.le_add_left 3 k) hr.2)
    exact hle hq
  · rintro ⟨hqh, hqa⟩
    have hmem : ∀ i : Fin 3,
        (⟨⟨0, 0, heisDualCoord i⟩⟩ : heisExtLieAlg ξ) ∈ idealI 𝔽 (heisExtLieAlg ξ) := by
      intro i
      fin_cases i
      · have hbr : (⟨⟨0, 0, heisDualCoord 0⟩⟩ : heisExtLieAlg ξ) =
            ⁅(⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ)⁆ := by
          apply AbelianExtLieAlgebra.ext
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, heisDualCoord_apply,
              LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
              heisPhi_apply, tripleDet, heisenbergEquivFun_Z, map_zero,
              lie_zero, Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
              Fin.reduceEq]
            ring
        have hZ : ⁅(⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            upperCentralSeries 𝔽 (heisExtLieAlg ξ) 1 := by
          rw [upperCentralSeries_one, LieModule.mem_maxTrivSubmodule]
          intro r
          apply AbelianExtLieAlgebra.ext
          change _ =
            (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
              (Dual 𝔽 (TauCeti.heisenberg 𝔽)))
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, extBracket_h,
              extBracket_a, Module.Dual.lie_apply, heisPhi_apply, tripleDet, heisenbergEquivFun_Z,
              heisenbergEquivFun_bracket, LinearMap.add_apply, LinearMap.sub_apply,
              LinearMap.zero_apply, AbelianExt.zero_i, map_zero, lie_zero, zero_lie,
              Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
            ring
        have hL : ⁅(⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 1 := by
          rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
        exact (congrArg (· ∈ idealI 𝔽 (heisExtLieAlg ξ)) hbr).mpr
          (LieSubmodule.mem_iSup_of_mem 1 ⟨hZ, hL⟩)
      · have hbr : (⟨⟨0, 0, heisDualCoord 1⟩⟩ : heisExtLieAlg ξ) =
            ⁅(⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨0, Pi.single 0 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ := by
          apply AbelianExtLieAlgebra.ext
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, heisDualCoord_apply,
              LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
              heisPhi_apply, tripleDet, heisenbergEquivFun_Z, map_zero,
              lie_zero, Pi.single_apply, Fin.isValue, ↓reduceIte,
              Fin.reduceEq, one_ne_zero]
            ring
        have hZ : ⁅(⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨0, Pi.single 0 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            upperCentralSeries 𝔽 (heisExtLieAlg ξ) 1 := by
          rw [upperCentralSeries_one, LieModule.mem_maxTrivSubmodule]
          intro r
          apply AbelianExtLieAlgebra.ext
          change _ =
            (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
              (Dual 𝔽 (TauCeti.heisenberg 𝔽)))
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, extBracket_h,
              extBracket_a, Module.Dual.lie_apply, heisPhi_apply, tripleDet, heisenbergEquivFun_Z,
              heisenbergEquivFun_bracket, LinearMap.add_apply, LinearMap.sub_apply,
              LinearMap.zero_apply, AbelianExt.zero_i, map_zero, lie_zero, zero_lie,
              Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
            ring
        have hL : ⁅(⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨0, Pi.single 0 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 1 := by
          rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
        exact (congrArg (· ∈ idealI 𝔽 (heisExtLieAlg ξ)) hbr).mpr
          (LieSubmodule.mem_iSup_of_mem 1 ⟨hZ, hL⟩)
      · have hbr : (⟨⟨0, 0, heisDualCoord 2⟩⟩ : heisExtLieAlg ξ) =
            ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ := by
          apply AbelianExtLieAlgebra.ext
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, heisDualCoord_apply,
              LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
              heisPhi_apply, tripleDet, heisenbergEquivFun_X, map_zero,
              lie_zero, Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
              Fin.reduceEq, one_ne_zero]
            ring
        have hZ : ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            upperCentralSeries 𝔽 (heisExtLieAlg ξ) 2 := by
          rw [mem_upperCentralSeries_succ_iff]
          intro r
          rw [upperCentralSeries_one, LieModule.mem_maxTrivSubmodule]
          intro s
          apply AbelianExtLieAlgebra.ext
          change _ =
            (0 : AbelianExt (TauCeti.heisenberg 𝔽) (Fin 3 → 𝔽)
              (Dual 𝔽 (TauCeti.heisenberg 𝔽)))
          rw [AbelianExt.ext_iff]
          refine ⟨?_, ?_, ?_⟩
          · simp [extBracket_h]
          · ext j; fin_cases j <;> simp [extBracket_a]
          · ext y
            simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, extBracket_h,
              extBracket_a, Module.Dual.lie_apply, heisPhi_apply, tripleDet, heisenbergEquivFun_X,
              heisenbergEquivFun_bracket, LinearMap.add_apply, LinearMap.sub_apply,
              LinearMap.zero_apply, AbelianExt.zero_i, map_zero, lie_zero, zero_lie,
              Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
            ring
        have hL : ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
            (⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ ∈
            LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 2 := by
          let w1 : heisExtLieAlg ξ :=
            ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨TauCeti.heisenbergZ 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ)⁆
          have hw1 :
              w1 ∈ LieModule.lowerCentralSeries 𝔽 (heisExtLieAlg ξ) (heisExtLieAlg ξ) 1 := by
            rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
          have h01 : ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ)⁆ =
              ⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ), -w1⁆ := by
            rw [lie_neg]
            apply AbelianExtLieAlgebra.ext
            change (⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ),
              (⟨⟨0, Pi.single 1 1, 0⟩⟩ : heisExtLieAlg ξ)⁆).toExt =
              -(⁅(⟨⟨TauCeti.heisenbergX 𝔽, 0, 0⟩⟩ : heisExtLieAlg ξ), w1⁆).toExt
            rw [AbelianExt.ext_iff]
            refine ⟨?_, ?_, ?_⟩
            · simp [w1, extBracket_h]
            · ext j; fin_cases j <;> simp [w1, extBracket_a]
            · ext y
              simp only [w1, AbelianExtLieAlgebra.bracket_toExt, extBracket_i,
                extBracket_h, extBracket_a, Module.Dual.lie_apply, heisPhi_apply,
                tripleDet_apply, heisLam_apply_zero, heisLam_apply_one, heisLam_apply_two,
                heisMu_apply, heisenbergEquivFun_X, heisenbergEquivFun_Z,
                dual_heisenberg_bracket, heisenbergEquivFun_bracket, LinearMap.neg_apply,
                LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
                AbelianExt.neg_i, map_zero, lie_zero, Pi.single_apply, Fin.isValue,
                zero_ne_one, ↓reduceIte, Fin.reduceEq, one_ne_zero]
              ring
          rw [h01, LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _)
            (Submodule.neg_mem _ hw1)
        exact (congrArg (· ∈ idealI 𝔽 (heisExtLieAlg ξ)) hbr).mpr
          (LieSubmodule.mem_iSup_of_mem 2 ⟨hZ, hL⟩)
    have hq_eq : q =
        q.toExt.i (TauCeti.heisenbergX 𝔽) •
          (⟨⟨0, 0, heisDualCoord 0⟩⟩ : heisExtLieAlg ξ) +
        q.toExt.i (TauCeti.heisenbergY 𝔽) •
          (⟨⟨0, 0, heisDualCoord 1⟩⟩ : heisExtLieAlg ξ) +
        q.toExt.i (TauCeti.heisenbergZ 𝔽) •
          (⟨⟨0, 0, heisDualCoord 2⟩⟩ : heisExtLieAlg ξ) := by
      apply AbelianExtLieAlgebra.ext
      rw [AbelianExt.ext_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp [hqh]
      · simp [hqa]
      · ext y
        have hy : y =
            TauCeti.heisenbergEquivFun 𝔽 y 0 • TauCeti.heisenbergX 𝔽 +
            TauCeti.heisenbergEquivFun 𝔽 y 1 • TauCeti.heisenbergY 𝔽 +
            TauCeti.heisenbergEquivFun 𝔽 y 2 • TauCeti.heisenbergZ 𝔽 := by
          apply (TauCeti.heisenbergEquivFun 𝔽).injective
          ext j
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            heisenbergEquivFun_X, heisenbergEquivFun_Y, heisenbergEquivFun_Z]
          fin_cases j <;> simp
        conv_lhs => rw [hy]
        simp only [AbelianExtLieAlgebra.add_toExt, AbelianExtLieAlgebra.smul_toExt,
          AbelianExt.add_i, AbelianExt.smul_i, LinearMap.add_apply, LinearMap.smul_apply,
          heisDualCoord_apply, smul_eq_mul, map_add, map_smul]
        ring
    rw [hq_eq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem 0))
      (Submodule.smul_mem _ _ (hmem 1))) (Submodule.smul_mem _ _ (hmem 2))

/-- The canonical ideal `J(heisExtLieAlg ξ)` is `{p | p.toExt.h = 0} = A ⊕ H*` (line 665). -/
theorem heisExtLieAlg_idealJ_iff (ξ : 𝔽) (p : heisExtLieAlg ξ) :
    p ∈ idealJ 𝔽 (heisExtLieAlg ξ) ↔ p.toExt.h = 0 := by
  rw [← orthogonal_idealI_eq_idealJ (heisExtMetric ξ) (nondegenerate_heisExtMetric ξ)
    (isSymm_heisExtMetric ξ) (lieInvariant_heisExtMetric ξ)]
  rw [LieAlgebra.InvariantForm.mem_orthogonal]
  constructor
  · intro hp
    apply (Module.forall_dual_apply_eq_zero_iff 𝔽 p.toExt.h).mp
    intro β
    have h0 := hp ⟨⟨0, 0, β⟩⟩ ((heisExtLieAlg_idealI_iff ξ _).mpr ⟨rfl, rfl⟩)
    simpa using h0
  · intro hph x hx
    obtain ⟨hxh, hxa⟩ := (heisExtLieAlg_idealI_iff ξ x).mp hx
    simp [hph, hxh, hxa]

/-- Joint non-degenerate witness for Theorem 3.1 (`exists_centroid_bilinMap_of_current_quadratic`):
on `heisExtLieAlg (0 : ℚ)` tensored with `𝒮 = ℚ`, every hypothesis of Theorem 3.1 holds jointly. -/
theorem heisExtLieAlg_current_witness :
    ∃ eps : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] centroid ℚ (TauCeti.heisenberg ℚ),
      (∀ s t : ℚ, eps s t = eps (s * t) 1) ∧
      (∀ s : ℚ, (∀ t : ℚ, eps s t = 0) → s = 0) := by
  let G := heisExtLieAlg (0 : ℚ)
  let B0 := extLieBilinForm (heisExtCocycle (0 : ℚ)) (dotBilinForm (𝔽 := ℚ))
  have hB0_inv : B0.lieInvariant G := by
    have h := lieInvariant_heisExtMetric (0 : ℚ)
    convert h using 1
    ext p q
    simp [B0, heisExtMetric]
  let e : (ℚ ⊗[ℚ] G) ≃ₗ[ℚ] G := TensorProduct.lid ℚ G
  let Bbar : LinearMap.BilinForm ℚ (ℚ ⊗[ℚ] G) := B0.compl₁₂ e.toLinearMap e.toLinearMap
  have hB0_nd : B0.Nondegenerate :=
    nondegenerate_extLieBilinForm (heisExtCocycle (0 : ℚ)) nondegenerate_dotBilinForm
  have hBbar_nd : Bbar.Nondegenerate := by
    refine ⟨fun x hx ↦ e.injective (hB0_nd.1 (e x) fun y ↦ ?_),
      fun y hy ↦ e.injective (hB0_nd.2 (e y) fun x ↦ ?_)⟩
    · obtain ⟨y', rfl⟩ := e.surjective y
      exact hx y'
    · obtain ⟨x', rfl⟩ := e.surjective x
      exact hy x'
  have hBbar_inv : Bbar.lieInvariant (ℚ ⊗[ℚ] G) := by
    intro X Y Z
    induction X using TensorProduct.inductionOn with
    | tmul s x =>
      induction Y using TensorProduct.inductionOn with
      | tmul t y =>
        induction Z using TensorProduct.inductionOn with
        | tmul u z =>
          change B0 (e ⁅s ⊗ₜ[ℚ] x, t ⊗ₜ[ℚ] y⁆) (e (u ⊗ₜ[ℚ] z)) =
            -B0 (e (t ⊗ₜ[ℚ] y)) (e ⁅s ⊗ₜ[ℚ] x, u ⊗ₜ[ℚ] z⁆)
          simp only [e, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.lid_tmul, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hB0_inv x y z]
          ring
        | add Z₁ Z₂ ih1 ih2 =>
          rw [lie_add, map_add, ih1, ih2, ← neg_add, ← map_add]
      | add Y₁ Y₂ ih1 ih2 =>
        simp only [lie_add, map_add, LinearMap.add_apply, ih1, ih2]
        abel
    | add X₁ X₂ ih1 ih2 =>
      simp only [add_lie, map_add, LinearMap.add_apply, ih1, ih2]
      abel
  exact exists_centroid_bilinMap_of_current_quadratic
    (heisExtCocycle (0 : ℚ)) dotBilinForm nondegenerate_dotBilinForm isSymm_dotBilinForm
    hB0_inv (heisExtLieAlg_idealJ_iff (0 : ℚ)) (TauCeti.not_isLieAbelian_heisenberg ℚ)
    Bbar hBbar_nd hBbar_inv

end Example25

end Papers.arxiv_2409_09017
