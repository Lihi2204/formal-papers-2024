module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification3Full
public import Papers.arxiv_2410_07957.Method

import Mathlib.Algebra.Lie.Engel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Structural Lie Invariants for Four-Dimensional Complex Lie Algebras

Structural Lie invariants (derived series, lower central series, center, solvability, and
nilpotency) for all twelve `BurdeSteinhoff4` model families from Burde and Steinhoff (1999,
Lemma 3), together with the canonical parameter restriction `BurdeSteinhoff4.IsCanonical`, the
coordinate basis isomorphism constructor `lieEquivCoordLie4OfBasis`, and the explicit isomorphism
$\mathfrak{g}_7(0, 0) \simeq \mathfrak{g}_1$, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».BurdeSteinhoff4.IsCanonical`: canonical non-redundant subset of
  `BurdeSteinhoff4` parameters, excluding only `.g7 0 0`.
* `Papers.«arxiv-2410.07957».lieEquivCoordLie4OfBasis`: basis-matching `LieEquiv` constructor from
  `CoordLie4` into any four-dimensional complex Lie algebra.
* `Papers.«arxiv-2410.07957».lie4G7_zero_zero_equiv_g1`: explicit Lie algebra isomorphism
  $\mathfrak{g}_7(0, 0) \simeq \mathfrak{g}_1$.
* Derived-ideal, lower-central-series, center, nilpotency, and solvability invariants for all
  twelve `BurdeSteinhoff4` model families.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### Canonical Tag Predicate and Basis Isomorphism Builder -/

/-- Canonical non-redundant parameters in `BurdeSteinhoff4`: all tags except `.g7 0 0`, which is
isomorphic to `.g1`. -/
@[expose, reducible]
def BurdeSteinhoff4.IsCanonical : BurdeSteinhoff4 → Prop
  | .g7 α β => α ≠ 0 ∨ β ≠ 0
  | _ => True

/-- Construct a `LieEquiv` between `CoordLie4` and a complex Lie algebra `L` given a `Fin 4`
basis of `L` with matching upper-triangular brackets. -/
noncomputable def lieEquivCoordLie4OfBasis {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h_jacobi : ∀ x y z : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄,
      ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) (b : Module.Basis (Fin 4) ℂ L)
    (h₁₂ : ⁅b 0, b 1⁆ = c₁₂.1 • b 0 + c₁₂.2.1 • b 1 + c₁₂.2.2.1 • b 2 + c₁₂.2.2.2 • b 3)
    (h₁₃ : ⁅b 0, b 2⁆ = c₁₃.1 • b 0 + c₁₃.2.1 • b 1 + c₁₃.2.2.1 • b 2 + c₁₃.2.2.2 • b 3)
    (h₁₄ : ⁅b 0, b 3⁆ = c₁₄.1 • b 0 + c₁₄.2.1 • b 1 + c₁₄.2.2.1 • b 2 + c₁₄.2.2.2 • b 3)
    (h₂₃ : ⁅b 1, b 2⁆ = c₂₃.1 • b 0 + c₂₃.2.1 • b 1 + c₂₃.2.2.1 • b 2 + c₂₃.2.2.2 • b 3)
    (h₂₄ : ⁅b 1, b 3⁆ = c₂₄.1 • b 0 + c₂₄.2.1 • b 1 + c₂₄.2.2.1 • b 2 + c₂₄.2.2.2 • b 3)
    (h₃₄ : ⁅b 2, b 3⁆ = c₃₄.1 • b 0 + c₃₄.2.1 • b 1 + c₃₄.2.2.1 • b 2 + c₃₄.2.2.2 • b 3) :
    let _instLR : LieRing (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
      { add_lie := CoordLie4.add_lie, lie_add := CoordLie4.lie_add,
        lie_self := CoordLie4.lie_self, leibniz_lie := h_jacobi }
    let _instLA : LieAlgebra ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
      { lie_smul := CoordLie4.lie_smul }
    CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ ≃ₗ⁅ℂ⁆ L :=
  let instLR : LieRing (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) :=
    { add_lie := CoordLie4.add_lie, lie_add := CoordLie4.lie_add,
      lie_self := CoordLie4.lie_self, leibniz_lie := h_jacobi }
  let iLA : LieAlgebra ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) := { lie_smul := CoordLie4.lie_smul }
  let b0 : Module.Basis (Fin 4) ℂ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) := CoordLie4.basis
  @lieEquivOfBasis (Fin 4) _ (CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) L instLR _ iLA _ b0 b
    fun i j ↦ by
      let e := b0.equiv b (Equiv.refl (Fin 4))
      let v₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := CoordLie4.e₁
      let v₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := CoordLie4.e₂
      let v₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := CoordLie4.e₃
      let v₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ := CoordLie4.e₄
      have hb0 : e v₁ = b 0 := by rw [show v₁ = b0 0 from CoordLie4.basis_zero.symm]; simp [e]
      have hb1 : e v₂ = b 1 := by rw [show v₂ = b0 1 from CoordLie4.basis_one.symm]; simp [e]
      have hb2 : e v₃ = b 2 := by rw [show v₃ = b0 2 from CoordLie4.basis_two.symm]; simp [e]
      have hb3 : e v₄ = b 3 := by rw [show v₄ = b0 3 from CoordLie4.basis_three.symm]; simp [e]
      have c_skew (u w : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) : ⁅w, u⁆ = -⁅u, w⁆ := by ext <;> simp
      have h01 : e ⁅v₁, v₂⁆ = ⁅b 0, b 1⁆ := by
        rw [show ⁅v₁, v₂⁆ = c₁₂.1 • v₁ + c₁₂.2.1 • v₂ + c₁₂.2.2.1 • v₃ + c₁₂.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₁₂]
      have h02 : e ⁅v₁, v₃⁆ = ⁅b 0, b 2⁆ := by
        rw [show ⁅v₁, v₃⁆ = c₁₃.1 • v₁ + c₁₃.2.1 • v₂ + c₁₃.2.2.1 • v₃ + c₁₃.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₁₃]
      have h03 : e ⁅v₁, v₄⁆ = ⁅b 0, b 3⁆ := by
        rw [show ⁅v₁, v₄⁆ = c₁₄.1 • v₁ + c₁₄.2.1 • v₂ + c₁₄.2.2.1 • v₃ + c₁₄.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₁₄]
      have h12 : e ⁅v₂, v₃⁆ = ⁅b 1, b 2⁆ := by
        rw [show ⁅v₂, v₃⁆ = c₂₃.1 • v₁ + c₂₃.2.1 • v₂ + c₂₃.2.2.1 • v₃ + c₂₃.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₂₃]
      have h13 : e ⁅v₂, v₄⁆ = ⁅b 1, b 3⁆ := by
        rw [show ⁅v₂, v₄⁆ = c₂₄.1 • v₁ + c₂₄.2.1 • v₂ + c₂₄.2.2.1 • v₃ + c₂₄.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₂₄]
      have h23 : e ⁅v₃, v₄⁆ = ⁅b 2, b 3⁆ := by
        rw [show ⁅v₃, v₄⁆ = c₃₄.1 • v₁ + c₃₄.2.1 • v₂ + c₃₄.2.2.1 • v₃ + c₃₄.2.2.2 • v₄ by
          ext <;> simp [v₁, v₂, v₃, v₄]]; simp [hb0, hb1, hb2, hb3, h₃₄]
      have hb0' : b0 0 = v₁ := CoordLie4.basis_zero
      have hb1' : b0 1 = v₂ := CoordLie4.basis_one
      have hb2' : b0 2 = v₃ := CoordLie4.basis_two
      have hb3' : b0 3 = v₄ := CoordLie4.basis_three
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [CoordLie4.lie_self, map_zero, lie_self]
      · rw [hb0', hb1', h01]
      · rw [hb0', hb2', h02]
      · rw [hb0', hb3', h03]
      · rw [hb1', hb0', c_skew, map_neg, h01, ← lie_skew (b 1)]
      · rw [CoordLie4.lie_self, map_zero, lie_self]
      · rw [hb1', hb2', h12]
      · rw [hb1', hb3', h13]
      · rw [hb2', hb0', c_skew, map_neg, h02, ← lie_skew (b 2)]
      · rw [hb2', hb1', c_skew, map_neg, h12, ← lie_skew (b 2)]
      · rw [CoordLie4.lie_self, map_zero, lie_self]
      · rw [hb2', hb3', h23]
      · rw [hb3', hb0', c_skew, map_neg, h03, ← lie_skew (b 3)]
      · rw [hb3', hb1', c_skew, map_neg, h13, ← lie_skew (b 3)]
      · rw [hb3', hb2', c_skew, map_neg, h23, ← lie_skew (b 3)]
      · rw [CoordLie4.lie_self, map_zero, lie_self]

/-- Explicit Lie algebra isomorphism $\mathfrak{g}_7(0, 0) \simeq \mathfrak{g}_1$. -/
noncomputable def lie4G7_zero_zero_equiv_g1 : Lie4G7 0 0 ≃ₗ⁅ℂ⁆ Lie4G1 := by
  refine lieEquivCoordLie4OfBasis (fun x y z ↦ LieRing.leibniz_lie x y z) Lie4G1.basis
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two,
      CoordLie4.basis_three]
    ext <;> simp

/-! ### Lie Invariants Preserved by Isomorphism -/

section IsoPreservation

private lemma submodule_map_eq_of_lieIdeal_map_eq {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂)
    (I : LieIdeal ℂ L₁) (J : LieIdeal ℂ L₂) (h : I.map (e : L₁ →ₗ⁅ℂ⁆ L₂) = J) :
    (I : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂) = (J : Submodule ℂ L₂) := by
  calc (I : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂)
      = LieSubmodule.toSubmodule (I.map (e : L₁ →ₗ⁅ℂ⁆ L₂)) :=
        (LieIdeal.coe_map_of_surjective (f := (e : L₁ →ₗ⁅ℂ⁆ L₂)) e.surjective).symm
    _ = (J : Submodule ℂ L₂) := by rw [h]; rfl

/-- Any `LieEquiv` maps `[L₁, L₁]` onto `[L₂, L₂]` as `ℂ`-submodules. -/
theorem map_derivedOne_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    (LieAlgebra.derivedSeries ℂ L₁ 1 : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂) =
      (LieAlgebra.derivedSeries ℂ L₂ 1 : Submodule ℂ L₂) :=
  submodule_map_eq_of_lieIdeal_map_eq e _ _
    (LieIdeal.derivedSeries_map_eq 1 (f := (e : L₁ →ₗ⁅ℂ⁆ L₂)) e.surjective)

/-- Any `LieEquiv` maps `Z(L₁)` onto `Z(L₂)` as `ℂ`-submodules. -/
theorem map_center_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    (LieAlgebra.center ℂ L₁ : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂) =
      (LieAlgebra.center ℂ L₂ : Submodule ℂ L₂) := by
  ext y; rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ LieAlgebra.center ℂ L₁ := hx; rw [LieModule.mem_maxTrivSubmodule] at hx'
    change e x ∈ LieAlgebra.center ℂ L₂; rw [LieModule.mem_maxTrivSubmodule]
    intro z; obtain ⟨w, rfl⟩ := e.surjective z
    change ⁅e w, e x⁆ = 0; rw [← e.map_lie, hx' w, map_zero]
  · intro hy
    have hy' : y ∈ LieAlgebra.center ℂ L₂ := hy; rw [LieModule.mem_maxTrivSubmodule] at hy'
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change e.symm y ∈ LieAlgebra.center ℂ L₁; rw [LieModule.mem_maxTrivSubmodule]
    intro w; apply e.injective; change e ⁅w, e.symm y⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, map_zero, hy' (e w)]

/-- Any `LieEquiv` preserves the complex dimension of each lower central series term. -/
theorem finrank_lcs_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (k : ℕ) :
    Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L₁ L₁ k) =
      Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L₂ L₂ k) := by
  have he := submodule_map_eq_of_lieIdeal_map_eq e _ _
    (LieIdeal.lowerCentralSeries_map_eq k (f := (e : L₁ →ₗ⁅ℂ⁆ L₂)) e.surjective)
  exact ((Submodule.equivMapOfInjective (e : L₁ →ₗ[ℂ] L₂) e.injective
    (LieModule.lowerCentralSeries ℂ L₁ L₁ k : Submodule ℂ L₁)).trans
    (LinearEquiv.ofEq _ _ he)).finrank_eq

/-- Any `LieEquiv` preserves membership in `[L, L]`. -/
theorem mem_derivedOne_map_of_lieEquiv {A B : Type*} [LieRing A] [LieRing B]
    [LieAlgebra ℂ A] [LieAlgebra ℂ B] (f : A ≃ₗ⁅ℂ⁆ B) {x : A}
    (hx : x ∈ LieAlgebra.derivedSeries ℂ A 1) : f x ∈ LieAlgebra.derivedSeries ℂ B 1 := by
  have hmem : (f : A →ₗ[ℂ] B) x ∈
      (LieAlgebra.derivedSeries ℂ A 1 : Submodule ℂ A).map (f : A →ₗ[ℂ] B) :=
    Submodule.mem_map_of_mem hx
  rwa [map_derivedOne_eq_of_lieEquiv f] at hmem

/-- Any `LieEquiv` preserves membership in `Z(L)`. -/
theorem mem_center_map_of_lieEquiv {A B : Type*} [LieRing A] [LieRing B]
    [LieAlgebra ℂ A] [LieAlgebra ℂ B] (f : A ≃ₗ⁅ℂ⁆ B) {x : A}
    (hx : x ∈ LieAlgebra.center ℂ A) : f x ∈ LieAlgebra.center ℂ B := by
  have hmem : (f : A →ₗ[ℂ] B) x ∈ (LieAlgebra.center ℂ A : Submodule ℂ A).map (f : A →ₗ[ℂ] B) :=
    Submodule.mem_map_of_mem hx
  rwa [map_center_eq_of_lieEquiv f] at hmem

/-- Any `LieEquiv` preserves abelianness of the derived ideal `[L, L]`. -/
theorem abelian_derivedOne_iff_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    (∀ x y : L₁, x ∈ LieAlgebra.derivedSeries ℂ L₁ 1 →
      y ∈ LieAlgebra.derivedSeries ℂ L₁ 1 → ⁅x, y⁆ = 0) ↔
    (∀ x y : L₂, x ∈ LieAlgebra.derivedSeries ℂ L₂ 1 →
      y ∈ LieAlgebra.derivedSeries ℂ L₂ 1 → ⁅x, y⁆ = 0) := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · have h1 := congr_arg e (h (e.symm x) (e.symm y)
      (mem_derivedOne_map_of_lieEquiv e.symm hx) (mem_derivedOne_map_of_lieEquiv e.symm hy))
    change e ⁅e.symm x, e.symm y⁆ = e 0 at h1
    rwa [e.map_lie, e.apply_symm_apply, e.apply_symm_apply, map_zero] at h1
  · have h0 := h (e x) (e y)
      (mem_derivedOne_map_of_lieEquiv e hx) (mem_derivedOne_map_of_lieEquiv e hy)
    rw [← e.map_lie] at h0; exact e.injective (h0.trans (map_zero e).symm)

/-- The first lower central series term coincides with the derived ideal as a `ℂ`-submodule. -/
theorem coe_lcs_one_eq_derivedOne {L : Type*} [LieRing L] [LieAlgebra ℂ L] :
    (LieModule.lowerCentralSeries ℂ L L 1 : Submodule ℂ L) =
      (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  change (LieSubmodule.toSubmodule (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L)) = _
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', LieAlgebra.coe_derivedSeries_one_eq]
  congr 1; ext z; simp

end IsoPreservation

section CoordHelpers

/-- Dimension of a pair span in `CoordLie4`. -/
theorem span_coordLie4_pair_finrank {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ}
    (u v : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) (hli : LinearIndependent ℂ ![u, v]) :
    Module.finrank ℂ (Submodule.span ℂ {u, v}) = 2 := by
  rw [show Submodule.span ℂ {u, v} = Submodule.span ℂ (Set.range ![u, v]) by
    congr 1; ext x; simp; tauto, finrank_span_eq_card hli, Fintype.card_fin]

/-- Dimension of a triple span in `CoordLie4`. -/
theorem span_coordLie4_triple_finrank {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ}
    (u v w : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) (hli : LinearIndependent ℂ ![u, v, w]) :
    Module.finrank ℂ (Submodule.span ℂ {u, v, w}) = 3 := by
  rw [show Submodule.span ℂ {u, v, w} = Submodule.span ℂ (Set.range ![u, v, w]) by
    congr 1; ext x; simp; tauto, finrank_span_eq_card hli, Fintype.card_fin]

/-- Basis vector $e_2$ of `CoordLie4` is nonzero. -/
theorem coordLie4_e₂_ne_zero {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    (CoordLie4.e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_arg CoordLie4.x₂ h)

/-- Basis vector $e_3$ of `CoordLie4` is nonzero. -/
theorem coordLie4_e₃_ne_zero {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    (CoordLie4.e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_arg CoordLie4.x₃ h)

/-- Basis vector $e_4$ of `CoordLie4` is nonzero. -/
theorem coordLie4_e₄_ne_zero {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    (CoordLie4.e₄ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_arg CoordLie4.x₄ h)

/-- Linear independence of $(e_1, e_2, e_3)$ in `CoordLie4`. -/
theorem linearIndependent_coordLie4_e₁_e₂_e₃ {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    LinearIndependent ℂ ![(CoordLie4.e₁ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
      CoordLie4.e₂, CoordLie4.e₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i <;>
    [simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₁ hc;
      simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₂ hc;
      simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₃ hc]

/-- Linear independence of $(e_2, e_3, e_4)$ in `CoordLie4`. -/
theorem linearIndependent_coordLie4_e₂_e₃_e₄ {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    LinearIndependent ℂ ![(CoordLie4.e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄),
      CoordLie4.e₃, CoordLie4.e₄] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i <;>
    [simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₂ hc;
      simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₃ hc;
      simpa [Fin.sum_univ_three] using congr_arg CoordLie4.x₄ hc]

/-- Linear independence of $(e_2, e_4)$ in `CoordLie4`. -/
theorem linearIndependent_coordLie4_e₂_e₄ {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    LinearIndependent ℂ ![(CoordLie4.e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄), CoordLie4.e₄] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i <;>
    [simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₂ hc;
      simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₄ hc]

/-- Linear independence of $(e_3, e_4)$ in `CoordLie4`. -/
theorem linearIndependent_coordLie4_e₃_e₄ {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    LinearIndependent ℂ ![(CoordLie4.e₃ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄), CoordLie4.e₄] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i <;>
    [simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₃ hc;
      simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₄ hc]

/-- Linear independence of $(e_2, e_3)$ in `CoordLie4`. -/
theorem linearIndependent_coordLie4_e₂_e₃ {c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ × ℂ × ℂ × ℂ} :
    LinearIndependent ℂ ![(CoordLie4.e₂ : CoordLie4 c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄), CoordLie4.e₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i <;>
    [simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₂ hc;
      simpa [Fin.sum_univ_two] using congr_arg CoordLie4.x₃ hc]

/-- Derived ideal of any four-dimensional Lie algebra as the span of the six upper-triangular
basis brackets. -/
theorem derivedOne_eq_span_of_basis4 {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (b : Module.Basis (Fin 4) ℂ L) :
    (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) =
      Submodule.span ℂ
        {⁅b 0, b 1⁆, ⁅b 0, b 2⁆, ⁅b 0, b 3⁆, ⁅b 1, b 2⁆, ⁅b 1, b 3⁆, ⁅b 2, b 3⁆} := by
  let S : Set L := {⁅b 0, b 1⁆, ⁅b 0, b 2⁆, ⁅b 0, b 3⁆, ⁅b 1, b 2⁆, ⁅b 1, b 3⁆, ⁅b 2, b 3⁆}
  have hij : ∀ i j : Fin 4, ⁅b i, b j⁆ ∈ Submodule.span ℂ S := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [lie_self]; exact Submodule.zero_mem _)
      | (apply Submodule.subset_span; simp [S]; done)
      | (rw [← lie_skew]; apply Submodule.neg_mem; apply Submodule.subset_span; simp [S])
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩; change ⁅x, y⁆ ∈ Submodule.span ℂ S
    rw [← b.sum_repr x, ← b.sum_repr y]; simp only [sum_lie, lie_sum, smul_lie, lie_smul]
    exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (hij _ _))
  · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · change _ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
      rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨_, _, rfl⟩

/-- Induction principle for predicates closed under `0`, `+`, `•` holding on all brackets. -/
theorem derivedOne_induction {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {P : L → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : ℂ) a, P a → P (c • a)) (hlie : ∀ u v : L, P ⁅u, v⁆)
    {z : L} (hz : z ∈ LieAlgebra.derivedSeries ℂ L 1) : P z := by
  have hz' : z ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := hz
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hz'
  refine Submodule.span_induction ?_ h0 (fun a b _ _ ha hb ↦ hadd a b ha hb)
    (fun c a _ ha ↦ hsmul c a ha) hz'
  rintro _ ⟨u, v, rfl⟩; exact hlie u v

private lemma zero_lie_mem {M : Type*} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M)
    {v : M} (hv : v = 0) : v ∈ S := hv ▸ S.zero_mem

private lemma finrank_derivedOne_of_eq {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {S : Submodule ℂ L} (h : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = S) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = Module.finrank ℂ S := by
  change Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = _; rw [h]

private lemma finrank_center_eq_zero_of_forall {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h : ∀ x : L, (∀ y : L, ⁅y, x⁆ = 0) → x = 0) :
    Module.finrank ℂ (LieAlgebra.center ℂ L) = 0 := by
  have hZ : (LieAlgebra.center ℂ L : Submodule ℂ L) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hx' : x ∈ LieAlgebra.center ℂ L := hx
    rw [LieModule.mem_maxTrivSubmodule] at hx'
    rw [Submodule.mem_bot]; exact h x hx'
  change Module.finrank ℂ (LieAlgebra.center ℂ L : Submodule ℂ L) = 0
  rw [hZ, finrank_bot ℂ L]

private lemma finrank_center_eq_one_of_span {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {v : L} (hv : v ≠ 0) (h0 : ∀ y : L, ⁅y, v⁆ = 0)
    (hle : ∀ x : L, (∀ y : L, ⁅y, x⁆ = 0) → ∃ c : ℂ, c • v = x) :
    Module.finrank ℂ (LieAlgebra.center ℂ L) = 1 := by
  have hZ : (LieAlgebra.center ℂ L : Submodule ℂ L) = ℂ ∙ v := le_antisymm
    (fun x hx ↦ by
      have hx' : x ∈ LieAlgebra.center ℂ L := hx
      rw [LieModule.mem_maxTrivSubmodule] at hx'
      exact Submodule.mem_span_singleton.mpr (hle x hx'))
    (by
      rw [Submodule.span_singleton_le_iff_mem]
      change v ∈ LieAlgebra.center ℂ L; rw [LieModule.mem_maxTrivSubmodule]; exact h0)
  change Module.finrank ℂ (LieAlgebra.center ℂ L : Submodule ℂ L) = 1
  rw [hZ]; exact finrank_span_singleton hv

private lemma not_isNilpotent_of_lie_eq_right {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (x y : L) (hy : y ≠ 0) (hxy : ⁅x, y⁆ = y) :
    ¬ LieRing.IsNilpotent L := by
  intro h; rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)] at h; obtain ⟨n, hn⟩ := h x
  have hpow : ∀ k : ℕ, ((LieAlgebra.ad ℂ L x) ^ k) y = y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact hxy
  have h0 := congr_arg (fun f : Module.End ℂ L ↦ f y) hn
  rw [LinearMap.zero_apply, hpow n] at h0; exact hy h0

private lemma solvable_of_abelian_derivedOne {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h : ∀ x y : L, x ∈ LieAlgebra.derivedSeries ℂ L 1 →
      y ∈ LieAlgebra.derivedSeries ℂ L 1 → ⁅x, y⁆ = 0) :
    LieAlgebra.IsSolvable L := by
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]; refine ⟨2, ?_⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_eq_bot_iff]
  exact fun x hx y hy ↦ h x y hx hy

private lemma solvable_of_derivedOne_lie_span {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (w : L) (hw : ⁅w, w⁆ = 0)
    (hbr : ∀ a b : L, a ∈ LieAlgebra.derivedSeries ℂ L 1 →
      b ∈ LieAlgebra.derivedSeries ℂ L 1 → ∃ c : ℂ, ⁅a, b⁆ = c • w) :
    LieAlgebra.IsSolvable L := by
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]; refine ⟨3, ?_⟩
  have hmem2 : ∀ z ∈ (LieAlgebra.derivedSeries ℂ L 2 : Submodule ℂ L), ∃ c : ℂ, z = c • w := by
    intro z hz
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def] at hz
    change z ∈ (⁅LieAlgebra.derivedSeries ℂ L 1, LieAlgebra.derivedSeries ℂ L 1⁆ : LieIdeal ℂ L)
      at hz
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [hc₁, hc₂, add_smul]⟩)
      (fun k _ _ ⟨c, hc⟩ ↦ ⟨k * c, by rw [hc, smul_smul]⟩) hz
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact hbr a b ha hb
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_eq_bot_iff]
  intro a ha b hb
  obtain ⟨c₁, rfl⟩ := hmem2 a ha; obtain ⟨c₂, rfl⟩ := hmem2 b hb
  rw [smul_lie, lie_smul, hw, smul_zero, smul_zero]

private lemma lcs_two_eq_of_derivedOne {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (S T : Set L)
    (hD : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = Submodule.span ℂ S)
    (hle : ∀ (a b : L), b ∈ Submodule.span ℂ S → ⁅a, b⁆ ∈ Submodule.span ℂ T)
    (hge : T ⊆ (Submodule.span ℂ {⁅a, b⁆ | (a : L) (b ∈ Submodule.span ℂ S)} : Set L)) :
    (LieModule.lowerCentralSeries ℂ L L 2 : Submodule ℂ L) = Submodule.span ℂ T := by
  rw [LieModule.lowerCentralSeries_succ]
  change (LieSubmodule.toSubmodule (⁅(⊤ : LieIdeal ℂ L),
    LieModule.lowerCentralSeries ℂ L L 1⁆ : LieIdeal ℂ L)) = _
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
  have hlcs1 : ∀ b : L, b ∈ LieModule.lowerCentralSeries ℂ L L 1 ↔ b ∈ Submodule.span ℂ S := by
    intro b; change b ∈ (LieModule.lowerCentralSeries ℂ L L 1 : Submodule ℂ L) ↔ _
    rw [coe_lcs_one_eq_derivedOne, hD]
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨a, _, b, hb, rfl⟩; exact hle a b ((hlcs1 b).mp hb)
  · rw [Submodule.span_le]; intro x hx
    refine Submodule.span_mono ?_ (hge hx)
    rintro _ ⟨a, b, hb, rfl⟩; exact ⟨a, trivial, b, (hlcs1 b).mpr hb, rfl⟩

private lemma lcs_two_eq_derivedOne_of_subset {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (S : Set L) (hD : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = Submodule.span ℂ S)
    (hge : S ⊆ (Submodule.span ℂ {⁅a, b⁆ | (a : L) (b ∈ Submodule.span ℂ S)} : Set L)) :
    (LieModule.lowerCentralSeries ℂ L L 2 : Submodule ℂ L) = Submodule.span ℂ S :=
  lcs_two_eq_of_derivedOne S S hD
    (fun a b _ ↦ by
      rw [← hD, LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨a, b, rfl⟩)
    hge

private lemma finrank_lcs_two_of_pair {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {u v : L} (hD : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = Submodule.span ℂ {u, v})
    (hfin : Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set L)) = 2)
    (hu : u ∈ Submodule.span ℂ
      {x : L | ∃ a : L, ∃ b ∈ Submodule.span ℂ ({u, v} : Set L), ⁅a, b⁆ = x})
    (hv : v ∈ Submodule.span ℂ
      {x : L | ∃ a : L, ∃ b ∈ Submodule.span ℂ ({u, v} : Set L), ⁅a, b⁆ = x}) :
    Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L L 2) = 2 := by
  have h2 := lcs_two_eq_derivedOne_of_subset {u, v} hD (by rintro _ (rfl | rfl); exacts [hu, hv])
  change Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L L 2 : Submodule ℂ L) = 2
  rw [h2]; exact hfin

end CoordHelpers

/-! ### Structural Invariants of Each `BurdeSteinhoff4` Model -/

section ModelInvariants

/-- `Lie4Abelian` is abelian (`dim [L, L] = 0`). -/
theorem finrank_derivedOne_lie4Abelian :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4Abelian 1) = 0 := by
  have hbot : (LieAlgebra.derivedSeries ℂ Lie4Abelian 1 : Submodule ℂ Lie4Abelian) = ⊥ := by
    rw [derivedOne_eq_span_of_basis4 Lie4Abelian.basis, eq_bot_iff, Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_bot] <;> exact Lie4Abelian.lie_eq_zero _ _
  exact (finrank_derivedOne_of_eq hbot).trans (finrank_bot ℂ Lie4Abelian)

/-- `Lie4Abelian` is solvable. -/
theorem isSolvable_lie4Abelian : LieAlgebra.IsSolvable Lie4Abelian :=
  solvable_of_abelian_derivedOne fun x y _ _ ↦ Lie4Abelian.lie_eq_zero x y

/-- Explicit derived ideal of `Lie4G1`. -/
theorem derivedOne_lie4G1 :
    (LieAlgebra.derivedSeries ℂ Lie4G1 1 : Submodule ℂ Lie4G1) = ℂ ∙ Lie4G1.e₂ := by
  rw [derivedOne_eq_span_of_basis4 Lie4G1.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G1.lie_e₁_e₂]; exact Submodule.mem_span_singleton_self _
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ rfl; rw [SetLike.mem_coe, ← Lie4G1.lie_e₁_e₂]; exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4G1` has dimension $1$. -/
theorem finrank_derivedOne_lie4G1 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4G1 1) = 1 :=
  (finrank_derivedOne_of_eq derivedOne_lie4G1).trans (finrank_span_singleton coordLie4_e₂_ne_zero)

/-- `Lie4G1` is solvable. -/
theorem isSolvable_lie4G1 : LieAlgebra.IsSolvable Lie4G1 :=
  solvable_of_abelian_derivedOne fun x y hx hy ↦ by
    have hx1 : x.x₁ = 0 := derivedOne_induction (P := fun z : Lie4G1 ↦ z.x₁ = 0) rfl
      (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hx
    have hy1 : y.x₁ = 0 := derivedOne_induction (P := fun z : Lie4G1 ↦ z.x₁ = 0) rfl
      (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hy
    ext <;> simp [hx1, hy1]

/-- `Lie4G1` is not nilpotent. -/
theorem not_isNilpotent_lie4G1 : ¬ LieRing.IsNilpotent Lie4G1 :=
  not_isNilpotent_of_lie_eq_right Lie4G1.e₁ Lie4G1.e₂ coordLie4_e₂_ne_zero Lie4G1.lie_e₁_e₂

/-- Explicit derived ideal of `Lie4G2`. -/
theorem derivedOne_lie4G2 :
    (LieAlgebra.derivedSeries ℂ Lie4G2 1 : Submodule ℂ Lie4G2) = ℂ ∙ Lie4G2.e₃ := by
  rw [derivedOne_eq_span_of_basis4 Lie4G2.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G2.lie_e₁_e₂]; exact Submodule.mem_span_singleton_self _
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ rfl; rw [SetLike.mem_coe, ← Lie4G2.lie_e₁_e₂]; exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4G2` has dimension $1$. -/
theorem finrank_derivedOne_lie4G2 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4G2 1) = 1 :=
  (finrank_derivedOne_of_eq derivedOne_lie4G2).trans (finrank_span_singleton coordLie4_e₃_ne_zero)

/-- `Lie4G2` is nilpotent. -/
theorem isNilpotent_lie4G2 : LieRing.IsNilpotent Lie4G2 := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
  intro x; refine ⟨2, ?_⟩
  ext y <;> [change ⁅x, ⁅x, y⁆⁆.x₁ = 0; change ⁅x, ⁅x, y⁆⁆.x₂ = 0;
    change ⁅x, ⁅x, y⁆⁆.x₃ = 0; change ⁅x, ⁅x, y⁆⁆.x₄ = 0] <;> simp

/-- `Lie4G2` is solvable. -/
theorem isSolvable_lie4G2 : LieAlgebra.IsSolvable Lie4G2 :=
  have := isNilpotent_lie4G2; LieAlgebra.isSolvable_of_isNilpotent Lie4G2

/-- Explicit derived ideal of `Lie4G3`. -/
theorem derivedOne_lie4G3 :
    (LieAlgebra.derivedSeries ℂ Lie4G3 1 : Submodule ℂ Lie4G3) =
      Submodule.span ℂ {Lie4G3.e₂, Lie4G3.e₄} := by
  rw [derivedOne_eq_span_of_basis4 Lie4G3.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G3.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · rw [Lie4G3.lie_e₃_e₄]; exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl) <;> [rw [SetLike.mem_coe, ← Lie4G3.lie_e₁_e₂];
      rw [SetLike.mem_coe, ← Lie4G3.lie_e₃_e₄]] <;> exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4G3` has dimension $2$. -/
theorem finrank_derivedOne_lie4G3 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4G3 1) = 2 :=
  (finrank_derivedOne_of_eq derivedOne_lie4G3).trans
    (span_coordLie4_pair_finrank Lie4G3.e₂ Lie4G3.e₄ linearIndependent_coordLie4_e₂_e₄)

/-- The center of `Lie4G3` has dimension $0$. -/
theorem finrank_center_lie4G3 :
    Module.finrank ℂ (LieAlgebra.center ℂ Lie4G3) = 0 :=
  finrank_center_eq_zero_of_forall fun x hx ↦ by
    have hx2 : x.x₂ = 0 := by simpa using congr_arg CoordLie4.x₂ (hx Lie4G3.e₁)
    have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₂ (hx Lie4G3.e₂)
    have hx4 : x.x₄ = 0 := by simpa using congr_arg CoordLie4.x₄ (hx Lie4G3.e₃)
    have hx3 : x.x₃ = 0 := by simpa using congr_arg CoordLie4.x₄ (hx Lie4G3.e₄)
    ext <;> simp [hx1, hx2, hx3, hx4]

/-- `Lie4G3` is solvable. -/
theorem isSolvable_lie4G3 : LieAlgebra.IsSolvable Lie4G3 :=
  solvable_of_abelian_derivedOne fun x y hx hy ↦ by
    have hx' : x ∈ (LieAlgebra.derivedSeries ℂ Lie4G3 1 : Submodule ℂ Lie4G3) := hx
    have hy' : y ∈ (LieAlgebra.derivedSeries ℂ Lie4G3 1 : Submodule ℂ Lie4G3) := hy
    rw [derivedOne_lie4G3, Submodule.mem_span_pair] at hx' hy'
    rcases hx' with ⟨a₂, a₄, rfl⟩; rcases hy' with ⟨b₂, b₄, rfl⟩; ext <;> simp

/-- `Lie4G3` is not nilpotent. -/
theorem not_isNilpotent_lie4G3 : ¬ LieRing.IsNilpotent Lie4G3 :=
  not_isNilpotent_of_lie_eq_right Lie4G3.e₁ Lie4G3.e₂ coordLie4_e₂_ne_zero Lie4G3.lie_e₁_e₂

/-- Explicit derived ideal of `Lie4G4`. -/
theorem derivedOne_lie4G4 :
    (LieAlgebra.derivedSeries ℂ Lie4G4 1 : Submodule ℂ Lie4G4) =
      Submodule.span ℂ {Lie4G4.e₃, Lie4G4.e₄} := by
  rw [derivedOne_eq_span_of_basis4 Lie4G4.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G4.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G4.lie_e₁_e₃]; exact Submodule.subset_span (by simp)
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl) <;> [rw [SetLike.mem_coe, ← Lie4G4.lie_e₁_e₂];
      rw [SetLike.mem_coe, ← Lie4G4.lie_e₁_e₃]] <;> exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4G4` has dimension $2$. -/
theorem finrank_derivedOne_lie4G4 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4G4 1) = 2 :=
  (finrank_derivedOne_of_eq derivedOne_lie4G4).trans
    (span_coordLie4_pair_finrank Lie4G4.e₃ Lie4G4.e₄ linearIndependent_coordLie4_e₃_e₄)

/-- `Lie4G4` is nilpotent. -/
theorem isNilpotent_lie4G4 : LieRing.IsNilpotent Lie4G4 := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]; intro x; refine ⟨3, ?_⟩
  ext y <;> [change ⁅x, ⁅x, ⁅x, y⁆⁆⁆.x₁ = 0; change ⁅x, ⁅x, ⁅x, y⁆⁆⁆.x₂ = 0;
    change ⁅x, ⁅x, ⁅x, y⁆⁆⁆.x₃ = 0; change ⁅x, ⁅x, ⁅x, y⁆⁆⁆.x₄ = 0] <;> simp

/-- `Lie4G4` is solvable. -/
theorem isSolvable_lie4G4 : LieAlgebra.IsSolvable Lie4G4 :=
  have := isNilpotent_lie4G4; LieAlgebra.isSolvable_of_isNilpotent Lie4G4

/-- Explicit derived ideal of `Lie4AbelianNilpExt`. -/
theorem derivedOne_lie4AbelianNilpExt :
    (LieAlgebra.derivedSeries ℂ Lie4AbelianNilpExt 1 : Submodule ℂ Lie4AbelianNilpExt) =
      Submodule.span ℂ {Lie4AbelianNilpExt.e₃, Lie4AbelianNilpExt.e₄} := by
  rw [derivedOne_eq_span_of_basis4 Lie4AbelianNilpExt.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4AbelianNilpExt.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · rw [Lie4AbelianNilpExt.lie_e₁_e₄]; exact Submodule.subset_span (by simp)
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl) <;> [rw [SetLike.mem_coe, ← Lie4AbelianNilpExt.lie_e₁_e₂];
      rw [SetLike.mem_coe, ← Lie4AbelianNilpExt.lie_e₁_e₄]] <;>
      exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4AbelianNilpExt` has dimension $2$. -/
theorem finrank_derivedOne_lie4AbelianNilpExt :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4AbelianNilpExt 1) = 2 :=
  (finrank_derivedOne_of_eq derivedOne_lie4AbelianNilpExt).trans
    (span_coordLie4_pair_finrank Lie4AbelianNilpExt.e₃ Lie4AbelianNilpExt.e₄
      linearIndependent_coordLie4_e₃_e₄)

/-- The center of `Lie4AbelianNilpExt` has dimension $1$. -/
theorem finrank_center_lie4AbelianNilpExt :
    Module.finrank ℂ (LieAlgebra.center ℂ Lie4AbelianNilpExt) = 1 :=
  finrank_center_eq_one_of_span coordLie4_e₃_ne_zero
    (fun y ↦ by change ⁅y, (CoordLie4.e₃ : Lie4AbelianNilpExt)⁆ = 0; ext <;> simp)
    (fun x hx ↦ by
      have h1 := hx Lie4AbelianNilpExt.e₁
      have hx4 : x.x₄ = 0 := by simpa using congr_arg CoordLie4.x₄ h1
      have hx2 : x.x₂ = 0 := by simpa using congr_arg CoordLie4.x₃ h1
      have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₃ (hx Lie4AbelianNilpExt.e₂)
      exact ⟨x.x₃, by
        change x.x₃ • (CoordLie4.e₃ : Lie4AbelianNilpExt) = x; ext <;> simp [hx1, hx2, hx4]⟩)

/-- `Lie4AbelianNilpExt` is solvable. -/
theorem isSolvable_lie4AbelianNilpExt : LieAlgebra.IsSolvable Lie4AbelianNilpExt :=
  solvable_of_abelian_derivedOne fun x y hx hy ↦ by
    have hx' : x ∈ (LieAlgebra.derivedSeries ℂ Lie4AbelianNilpExt 1 :
      Submodule ℂ Lie4AbelianNilpExt) := hx
    have hy' : y ∈ (LieAlgebra.derivedSeries ℂ Lie4AbelianNilpExt 1 :
      Submodule ℂ Lie4AbelianNilpExt) := hy
    rw [derivedOne_lie4AbelianNilpExt, Submodule.mem_span_pair] at hx' hy'
    rcases hx' with ⟨a₃, a₄, rfl⟩; rcases hy' with ⟨b₃, b₄, rfl⟩; ext <;> simp

/-- `Lie4AbelianNilpExt` is not nilpotent. -/
theorem not_isNilpotent_lie4AbelianNilpExt : ¬ LieRing.IsNilpotent Lie4AbelianNilpExt :=
  not_isNilpotent_of_lie_eq_right Lie4AbelianNilpExt.e₁ Lie4AbelianNilpExt.e₄
    coordLie4_e₄_ne_zero Lie4AbelianNilpExt.lie_e₁_e₄

/-- The second lower central series term of `Lie4AbelianNilpExt` has dimension $1$. -/
theorem finrank_lcs_two_lie4AbelianNilpExt :
    Module.finrank ℂ
      (LieModule.lowerCentralSeries ℂ Lie4AbelianNilpExt Lie4AbelianNilpExt 2) = 1 := by
  have h2 := lcs_two_eq_of_derivedOne {Lie4AbelianNilpExt.e₃, Lie4AbelianNilpExt.e₄}
    {Lie4AbelianNilpExt.e₄} derivedOne_lie4AbelianNilpExt
    (fun a b hb ↦ by
      rcases Submodule.mem_span_pair.mp hb with ⟨c₃, c₄, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨a.x₁ * c₄, ?_⟩
      change (a.x₁ * c₄) • (CoordLie4.e₄ : Lie4AbelianNilpExt) =
        ⁅a, c₃ • (CoordLie4.e₃ : Lie4AbelianNilpExt) + c₄ • CoordLie4.e₄⁆
      ext <;> simp [mul_comm])
    (by rintro _ rfl; exact Submodule.subset_span ⟨Lie4AbelianNilpExt.e₁,
      Lie4AbelianNilpExt.e₄, Submodule.subset_span (by simp), Lie4AbelianNilpExt.lie_e₁_e₄⟩)
  change Module.finrank ℂ (LieModule.lowerCentralSeries ℂ Lie4AbelianNilpExt
    Lie4AbelianNilpExt 2 : Submodule ℂ Lie4AbelianNilpExt) = 1
  rw [h2]; exact finrank_span_singleton coordLie4_e₄_ne_zero

/-- Explicit derived ideal of `Lie4G5 0`. -/
theorem derivedOne_lie4G5_zero :
    (LieAlgebra.derivedSeries ℂ (Lie4G5 0) 1 : Submodule ℂ (Lie4G5 0)) =
      Submodule.span ℂ {Lie4G5.e₂ 0, Lie4G5.e₃ 0} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4G5.basis 0)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G5.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G5.lie_e₁_e₃]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G5.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G5.e₃ 0 = ⁅Lie4G5.e₁ 0, Lie4G5.e₃ 0⁆ -
        ⁅Lie4G5.e₁ 0, Lie4G5.e₂ 0⁆ by rw [Lie4G5.lie_e₁_e₃, Lie4G5.lie_e₁_e₂]; ext <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

/-- Explicit derived ideal of `Lie4G5 α` for `α ≠ 0`. -/
theorem derivedOne_lie4G5_ne_zero {α : ℂ} (hα : α ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 : Submodule ℂ (Lie4G5 α)) =
      Submodule.span ℂ {Lie4G5.e₂ α, Lie4G5.e₃ α, Lie4G5.e₄ α} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4G5.basis α)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G5.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G5.lie_e₁_e₃]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [Lie4G5.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G5.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G5.e₃ α = ⁅Lie4G5.e₁ α, Lie4G5.e₃ α⁆ -
        ⁅Lie4G5.e₁ α, Lie4G5.e₂ α⁆ by rw [Lie4G5.lie_e₁_e₃, Lie4G5.lie_e₁_e₂]; ext <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [SetLike.mem_coe, show Lie4G5.e₄ α = α⁻¹ • ⁅Lie4G5.e₁ α, Lie4G5.e₄ α⁆ by
        rw [Lie4G5.lie_e₁_e₄, smul_smul, inv_mul_cancel₀ hα, one_smul]]
      exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span (by simp))

/-- Derived-ideal dimension of `Lie4G5 α`. -/
theorem finrank_derivedOne_lie4G5 (α : ℂ) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1) =
      if α = 0 then 2 else 3 := by
  split_ifs with hα
  · subst hα; exact (finrank_derivedOne_of_eq derivedOne_lie4G5_zero).trans
      (span_coordLie4_pair_finrank (Lie4G5.e₂ 0) (Lie4G5.e₃ 0) linearIndependent_coordLie4_e₂_e₃)
  · exact (finrank_derivedOne_of_eq (derivedOne_lie4G5_ne_zero hα)).trans
      (span_coordLie4_triple_finrank (Lie4G5.e₂ α) (Lie4G5.e₃ α) (Lie4G5.e₄ α)
        linearIndependent_coordLie4_e₂_e₃_e₄)

/-- Second lower central series dimension of `Lie4G5 0`. -/
theorem finrank_lcs_two_lie4G5_zero :
    Module.finrank ℂ (LieModule.lowerCentralSeries ℂ (Lie4G5 0) (Lie4G5 0) 2) = 2 :=
  finrank_lcs_two_of_pair derivedOne_lie4G5_zero
    (span_coordLie4_pair_finrank (Lie4G5.e₂ 0) (Lie4G5.e₃ 0) linearIndependent_coordLie4_e₂_e₃)
    (Submodule.subset_span ⟨Lie4G5.e₁ 0, Lie4G5.e₂ 0, Submodule.subset_span (by simp),
      Lie4G5.lie_e₁_e₂⟩)
    (by
      let S := Submodule.span ℂ ({Lie4G5.e₂ 0, Lie4G5.e₃ 0} : Set (Lie4G5 0))
      have hm : ⁅Lie4G5.e₁ 0, Lie4G5.e₃ 0⁆ - ⁅Lie4G5.e₁ 0, Lie4G5.e₂ 0⁆ ∈
          Submodule.span ℂ {x : Lie4G5 0 | ∃ a, ∃ b ∈ S, ⁅a, b⁆ = x} :=
        Submodule.sub_mem _
          (Submodule.subset_span ⟨Lie4G5.e₁ 0, Lie4G5.e₃ 0, Submodule.subset_span (by simp), rfl⟩)
          (Submodule.subset_span ⟨Lie4G5.e₁ 0, Lie4G5.e₂ 0, Submodule.subset_span (by simp), rfl⟩)
      have hsub : ⁅Lie4G5.e₁ 0, Lie4G5.e₃ 0⁆ - ⁅Lie4G5.e₁ 0, Lie4G5.e₂ 0⁆ = Lie4G5.e₃ 0 := by
        rw [Lie4G5.lie_e₁_e₃, Lie4G5.lie_e₁_e₂]; ext <;> simp
      rwa [hsub] at hm)

/-- Center dimension of `Lie4G5 0`. -/
theorem finrank_center_lie4G5_zero :
    Module.finrank ℂ (LieAlgebra.center ℂ (Lie4G5 0)) = 1 :=
  finrank_center_eq_one_of_span coordLie4_e₄_ne_zero
    (fun y ↦ by change ⁅y, (CoordLie4.e₄ : Lie4G5 0)⁆ = 0; ext <;> simp)
    (fun x hx ↦ by
      have h1 := hx (Lie4G5.e₁ 0)
      have hx3 : x.x₃ = 0 := by simpa using congr_arg CoordLie4.x₃ h1
      have hx2 : x.x₂ = 0 := by simpa [hx3] using congr_arg CoordLie4.x₂ h1
      have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₂ (hx (Lie4G5.e₂ 0))
      exact ⟨x.x₄, by change x.x₄ • (CoordLie4.e₄ : Lie4G5 0) = x; ext <;> simp [hx1, hx2, hx3]⟩)

/-- Vanishing of the $x_1$-coordinate on `[L, L]` in `Lie4G5 α`. -/
theorem derivedOne_lie4G5_x₁_eq_zero {α : ℂ} {z : Lie4G5 α}
    (hz : z ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1) : z.x₁ = 0 :=
  derivedOne_induction (P := fun w : Lie4G5 α ↦ w.x₁ = 0) rfl
    (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hz

/-- `Lie4G5 α` has abelian derived ideal `[L, L]`. -/
theorem abelian_derivedOne_lie4G5 (α : ℂ) :
    ∀ x y : Lie4G5 α, x ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 →
      y ∈ LieAlgebra.derivedSeries ℂ (Lie4G5 α) 1 → ⁅x, y⁆ = 0 := by
  intro x y hx hy
  ext <;> simp [derivedOne_lie4G5_x₁_eq_zero hx, derivedOne_lie4G5_x₁_eq_zero hy]

/-- `Lie4G5 α` is solvable. -/
theorem isSolvable_lie4G5 (α : ℂ) : LieAlgebra.IsSolvable (Lie4G5 α) :=
  solvable_of_abelian_derivedOne (abelian_derivedOne_lie4G5 α)

/-- `Lie4G5 α` is not nilpotent. -/
theorem not_isNilpotent_lie4G5 (α : ℂ) : ¬ LieRing.IsNilpotent (Lie4G5 α) :=
  not_isNilpotent_of_lie_eq_right (Lie4G5.e₁ α) (Lie4G5.e₂ α)
    coordLie4_e₂_ne_zero Lie4G5.lie_e₁_e₂

/-- Explicit derived ideal of `Lie4G6`. -/
theorem derivedOne_lie4G6 :
    (LieAlgebra.derivedSeries ℂ Lie4G6 1 : Submodule ℂ Lie4G6) =
      Submodule.span ℂ {Lie4G6.e₂, Lie4G6.e₃, Lie4G6.e₄} := by
  rw [derivedOne_eq_span_of_basis4 Lie4G6.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G6.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G6.lie_e₁_e₃]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [Lie4G6.lie_e₁_e₄]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G6.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G6.e₃ = ⁅Lie4G6.e₁, Lie4G6.e₃⁆ - ⁅Lie4G6.e₁, Lie4G6.e₂⁆ by
        rw [Lie4G6.lie_e₁_e₃, Lie4G6.lie_e₁_e₂]; ext <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [SetLike.mem_coe, show Lie4G6.e₄ = ⁅Lie4G6.e₁, Lie4G6.e₄⁆ -
        (⁅Lie4G6.e₁, Lie4G6.e₃⁆ - ⁅Lie4G6.e₁, Lie4G6.e₂⁆) by
          rw [Lie4G6.lie_e₁_e₄, Lie4G6.lie_e₁_e₃, Lie4G6.lie_e₁_e₂]; ext <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))

/-- The derived ideal of `Lie4G6` has dimension $3$. -/
theorem finrank_derivedOne_lie4G6 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4G6 1) = 3 :=
  (finrank_derivedOne_of_eq derivedOne_lie4G6).trans
    (span_coordLie4_triple_finrank Lie4G6.e₂ Lie4G6.e₃ Lie4G6.e₄
      linearIndependent_coordLie4_e₂_e₃_e₄)

/-- Vanishing of the $x_1$-coordinate on `[L, L]` in `Lie4G6`. -/
theorem derivedOne_lie4G6_x₁_eq_zero {z : Lie4G6}
    (hz : z ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1) : z.x₁ = 0 :=
  derivedOne_induction (P := fun w : Lie4G6 ↦ w.x₁ = 0) rfl
    (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hz

/-- `Lie4G6` has abelian derived ideal `[L, L]`. -/
theorem abelian_derivedOne_lie4G6 :
    ∀ x y : Lie4G6, x ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1 →
      y ∈ LieAlgebra.derivedSeries ℂ Lie4G6 1 → ⁅x, y⁆ = 0 := by
  intro x y hx hy
  ext <;> simp [derivedOne_lie4G6_x₁_eq_zero hx, derivedOne_lie4G6_x₁_eq_zero hy]

/-- `Lie4G6` is solvable. -/
theorem isSolvable_lie4G6 : LieAlgebra.IsSolvable Lie4G6 :=
  solvable_of_abelian_derivedOne abelian_derivedOne_lie4G6

/-- `Lie4G6` is not nilpotent. -/
theorem not_isNilpotent_lie4G6 : ¬ LieRing.IsNilpotent Lie4G6 :=
  not_isNilpotent_of_lie_eq_right Lie4G6.e₁ Lie4G6.e₂ coordLie4_e₂_ne_zero Lie4G6.lie_e₁_e₂

/-- Vanishing of the $x_1$-coordinate on `[L, L]` in `Lie4G7 α β`. -/
theorem derivedOne_lie4G7_x₁_eq_zero {α β : ℂ} {z : Lie4G7 α β}
    (hz : z ∈ LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1) : z.x₁ = 0 :=
  derivedOne_induction (P := fun w : Lie4G7 α β ↦ w.x₁ = 0) rfl
    (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hz

/-- Vanishing of the $x_1$-coordinate on `Z(L)` in `Lie4G7 α β`. -/
theorem center_lie4G7_x₁_eq_zero {α β : ℂ} {z : Lie4G7 α β}
    (hz : z ∈ LieAlgebra.center ℂ (Lie4G7 α β)) : z.x₁ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hz
  simpa using congr_arg CoordLie4.x₂ (hz (Lie4G7.e₂ α β))

/-- For all `α β : ℂ`, `[L, L] ⊔ Z(L)` in `Lie4G7 α β` equals `span{e₂, e₃, e₄}`. -/
theorem derivedOne_sup_center_lie4G7 (α β : ℂ) :
    (LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1 : Submodule ℂ (Lie4G7 α β)) ⊔
      (LieAlgebra.center ℂ (Lie4G7 α β) : Submodule ℂ (Lie4G7 α β)) =
      Submodule.span ℂ {Lie4G7.e₂ α β, Lie4G7.e₃ α β, Lie4G7.e₄ α β} := by
  have hmem_span : ∀ x : Lie4G7 α β, x.x₁ = 0 →
      x ∈ Submodule.span ℂ {Lie4G7.e₂ α β, Lie4G7.e₃ α β, Lie4G7.e₄ α β} := fun x hx1 ↦ by
    rw [show x = x.x₂ • Lie4G7.e₂ α β + x.x₃ • Lie4G7.e₃ α β + x.x₄ • Lie4G7.e₄ α β by
      ext <;> simp [hx1]]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  apply le_antisymm
  · rw [sup_le_iff]
    exact ⟨fun x hx ↦ hmem_span x (derivedOne_lie4G7_x₁_eq_zero hx),
      fun x hx ↦ hmem_span x (center_lie4G7_x₁_eq_zero hx)⟩
  · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · refine Submodule.mem_sup_left ?_
      rw [LieAlgebra.coe_derivedSeries_one_eq, ← Lie4G7.lie_e₁_e₂]
      exact Submodule.subset_span ⟨_, _, rfl⟩
    · by_cases hα : α = 0
      · subst hα; refine Submodule.mem_sup_right ?_
        change Lie4G7.e₃ 0 β ∈ LieAlgebra.center ℂ (Lie4G7 0 β)
        rw [LieModule.mem_maxTrivSubmodule]
        intro y; change ⁅y, (CoordLie4.e₃ : Lie4G7 0 β)⁆ = 0; ext <;> simp
      · refine Submodule.mem_sup_left ?_
        have hsub : α⁻¹ • ⁅Lie4G7.e₁ α β, Lie4G7.e₃ α β⁆ = Lie4G7.e₃ α β := by
          rw [Lie4G7.lie_e₁_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]
        rw [← hsub, LieAlgebra.coe_derivedSeries_one_eq]
        exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span ⟨_, _, rfl⟩)
    · by_cases hβ : β = 0
      · subst hβ; refine Submodule.mem_sup_right ?_
        change Lie4G7.e₄ α 0 ∈ LieAlgebra.center ℂ (Lie4G7 α 0)
        rw [LieModule.mem_maxTrivSubmodule]
        intro y; change ⁅y, (CoordLie4.e₄ : Lie4G7 α 0)⁆ = 0; ext <;> simp
      · refine Submodule.mem_sup_left ?_
        have hsub : β⁻¹ • ⁅Lie4G7.e₁ α β, Lie4G7.e₄ α β⁆ = Lie4G7.e₄ α β := by
          rw [Lie4G7.lie_e₁_e₄, smul_smul, inv_mul_cancel₀ hβ, one_smul]
        rw [← hsub, LieAlgebra.coe_derivedSeries_one_eq]
        exact Submodule.smul_mem _ β⁻¹ (Submodule.subset_span ⟨_, _, rfl⟩)

/-- `Lie4G7 α β` has abelian derived ideal `[L, L]`. -/
theorem abelian_derivedOne_lie4G7 (α β : ℂ) :
    ∀ x y : Lie4G7 α β, x ∈ LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1 →
      y ∈ LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1 → ⁅x, y⁆ = 0 := fun x y hx hy ↦ by
  ext <;> simp [derivedOne_lie4G7_x₁_eq_zero hx, derivedOne_lie4G7_x₁_eq_zero hy]

/-- `Lie4G7 α β` is solvable. -/
theorem isSolvable_lie4G7 (α β : ℂ) : LieAlgebra.IsSolvable (Lie4G7 α β) :=
  solvable_of_abelian_derivedOne (abelian_derivedOne_lie4G7 α β)

/-- `Lie4G7 α β` is not nilpotent. -/
theorem not_isNilpotent_lie4G7 (α β : ℂ) : ¬ LieRing.IsNilpotent (Lie4G7 α β) :=
  not_isNilpotent_of_lie_eq_right (Lie4G7.e₁ α β) (Lie4G7.e₂ α β)
    coordLie4_e₂_ne_zero Lie4G7.lie_e₁_e₂

/-- Explicit derived ideal of `Lie4G7 α β` when `α ≠ 0` and `β ≠ 0`. -/
theorem derivedOne_lie4G7_of_both_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1 : Submodule ℂ (Lie4G7 α β)) =
      Submodule.span ℂ {Lie4G7.e₂ α β, Lie4G7.e₃ α β, Lie4G7.e₄ α β} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4G7.basis α β)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G7.lie_e₁_e₃]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Lie4G7.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G7.e₃ α β = α⁻¹ • ⁅Lie4G7.e₁ α β, Lie4G7.e₃ α β⁆ by
        rw [Lie4G7.lie_e₁_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]]
      exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span (by simp))
    · rw [SetLike.mem_coe, show Lie4G7.e₄ α β = β⁻¹ • ⁅Lie4G7.e₁ α β, Lie4G7.e₄ α β⁆ by
        rw [Lie4G7.lie_e₁_e₄, smul_smul, inv_mul_cancel₀ hβ, one_smul]]
      exact Submodule.smul_mem _ β⁻¹ (Submodule.subset_span (by simp))

/-- Derived-ideal dimension of `Lie4G7 α β` when `α ≠ 0` and `β ≠ 0`. -/
theorem finrank_derivedOne_lie4G7_of_both_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4G7 α β) 1) = 3 :=
  (finrank_derivedOne_of_eq (derivedOne_lie4G7_of_both_ne_zero hα hβ)).trans
    (span_coordLie4_triple_finrank (Lie4G7.e₂ α β) (Lie4G7.e₃ α β) (Lie4G7.e₄ α β)
      linearIndependent_coordLie4_e₂_e₃_e₄)

/-- Explicit derived ideal of `Lie4G7 α 0` when `α ≠ 0`. -/
theorem derivedOne_lie4G7_of_one_zero {α : ℂ} (hα : α ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie4G7 α 0) 1 : Submodule ℂ (Lie4G7 α 0)) =
      Submodule.span ℂ {Lie4G7.e₂ α 0, Lie4G7.e₃ α 0} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4G7.basis α 0)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4G7.lie_e₁_e₃]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G7.e₃ α 0 = α⁻¹ • ⁅Lie4G7.e₁ α 0, Lie4G7.e₃ α 0⁆ by
        rw [Lie4G7.lie_e₁_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]]
      exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span (by simp))

/-- Derived-ideal dimension of `Lie4G7 α 0` when `α ≠ 0`. -/
theorem finrank_derivedOne_lie4G7_of_one_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4G7 α 0) 1) = 2 :=
  (finrank_derivedOne_of_eq (derivedOne_lie4G7_of_one_zero hα)).trans
    (span_coordLie4_pair_finrank (Lie4G7.e₂ α 0) (Lie4G7.e₃ α 0) linearIndependent_coordLie4_e₂_e₃)

/-- Explicit derived ideal of `Lie4G7 0 β` when `β ≠ 0`. -/
theorem derivedOne_lie4G7_of_zero_one {β : ℂ} (hβ : β ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie4G7 0 β) 1 : Submodule ℂ (Lie4G7 0 β)) =
      Submodule.span ℂ {Lie4G7.e₂ 0 β, Lie4G7.e₄ 0 β} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4G7.basis 0 β)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · rw [Lie4G7.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4G7.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4G7.e₄ 0 β = β⁻¹ • ⁅Lie4G7.e₁ 0 β, Lie4G7.e₄ 0 β⁆ by
        rw [Lie4G7.lie_e₁_e₄, smul_smul, inv_mul_cancel₀ hβ, one_smul]]
      exact Submodule.smul_mem _ β⁻¹ (Submodule.subset_span (by simp))

/-- Derived-ideal dimension of `Lie4G7 0 β` when `β ≠ 0`. -/
theorem finrank_derivedOne_lie4G7_of_zero_one {β : ℂ} (hβ : β ≠ 0) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4G7 0 β) 1) = 2 :=
  (finrank_derivedOne_of_eq (derivedOne_lie4G7_of_zero_one hβ)).trans
    (span_coordLie4_pair_finrank (Lie4G7.e₂ 0 β) (Lie4G7.e₄ 0 β) linearIndependent_coordLie4_e₂_e₄)

/-- Derived-ideal dimension of `Lie4G7 0 0`. -/
theorem finrank_derivedOne_lie4G7_zero_zero :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4G7 0 0) 1) = 1 :=
  (finrank_derivedOne_eq_of_lieEquiv lie4G7_zero_zero_equiv_g1).trans finrank_derivedOne_lie4G1

/-- Center dimension of `Lie4G7 α 0` when `α ≠ 0`. -/
theorem finrank_center_lie4G7_of_one_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (LieAlgebra.center ℂ (Lie4G7 α 0)) = 1 :=
  finrank_center_eq_one_of_span coordLie4_e₄_ne_zero
    (fun y ↦ by change ⁅y, (CoordLie4.e₄ : Lie4G7 α 0)⁆ = 0; ext <;> simp)
    (fun x hx ↦ by
      have h1 := hx (Lie4G7.e₁ α 0)
      have hx2 : x.x₂ = 0 := by simpa using congr_arg CoordLie4.x₂ h1
      have hx3 : x.x₃ = 0 :=
        (mul_eq_zero.mp (by simpa using congr_arg CoordLie4.x₃ h1)).resolve_right hα
      have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₂ (hx (Lie4G7.e₂ α 0))
      exact ⟨x.x₄, by change x.x₄ • (CoordLie4.e₄ : Lie4G7 α 0) = x; ext <;> simp [hx1, hx2, hx3]⟩)

/-- Center dimension of `Lie4G7 0 β` when `β ≠ 0`. -/
theorem finrank_center_lie4G7_of_zero_one {β : ℂ} (hβ : β ≠ 0) :
    Module.finrank ℂ (LieAlgebra.center ℂ (Lie4G7 0 β)) = 1 :=
  finrank_center_eq_one_of_span coordLie4_e₃_ne_zero
    (fun y ↦ by change ⁅y, (CoordLie4.e₃ : Lie4G7 0 β)⁆ = 0; ext <;> simp)
    (fun x hx ↦ by
      have h1 := hx (Lie4G7.e₁ 0 β)
      have hx2 : x.x₂ = 0 := by simpa using congr_arg CoordLie4.x₂ h1
      have hx4 : x.x₄ = 0 :=
        (mul_eq_zero.mp (by simpa using congr_arg CoordLie4.x₄ h1)).resolve_right hβ
      have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₂ (hx (Lie4G7.e₂ 0 β))
      exact ⟨x.x₃, by change x.x₃ • (CoordLie4.e₃ : Lie4G7 0 β) = x; ext <;> simp [hx1, hx2, hx4]⟩)

/-- Second lower central series dimension of `Lie4G7 α 0` when `α ≠ 0`. -/
theorem finrank_lcs_two_lie4G7_of_one_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (LieModule.lowerCentralSeries ℂ (Lie4G7 α 0) (Lie4G7 α 0) 2) = 2 :=
  finrank_lcs_two_of_pair (derivedOne_lie4G7_of_one_zero hα)
    (span_coordLie4_pair_finrank (Lie4G7.e₂ α 0) (Lie4G7.e₃ α 0) linearIndependent_coordLie4_e₂_e₃)
    (Submodule.subset_span ⟨Lie4G7.e₁ α 0, Lie4G7.e₂ α 0, Submodule.subset_span (by simp),
      Lie4G7.lie_e₁_e₂⟩)
    (by
      let S := Submodule.span ℂ ({Lie4G7.e₂ α 0, Lie4G7.e₃ α 0} : Set (Lie4G7 α 0))
      have hm : α⁻¹ • ⁅Lie4G7.e₁ α 0, Lie4G7.e₃ α 0⁆ ∈
          Submodule.span ℂ {x : Lie4G7 α 0 | ∃ a, ∃ b ∈ S, ⁅a, b⁆ = x} :=
        Submodule.smul_mem _ α⁻¹
          (Submodule.subset_span ⟨Lie4G7.e₁ α 0, Lie4G7.e₃ α 0,
            Submodule.subset_span (by simp), rfl⟩)
      have hsub : α⁻¹ • ⁅Lie4G7.e₁ α 0, Lie4G7.e₃ α 0⁆ = Lie4G7.e₃ α 0 := by
        rw [Lie4G7.lie_e₁_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]
      rwa [hsub] at hm)

/-- Second lower central series dimension of `Lie4G7 0 β` when `β ≠ 0`. -/
theorem finrank_lcs_two_lie4G7_of_zero_one {β : ℂ} (hβ : β ≠ 0) :
    Module.finrank ℂ (LieModule.lowerCentralSeries ℂ (Lie4G7 0 β) (Lie4G7 0 β) 2) = 2 :=
  finrank_lcs_two_of_pair (derivedOne_lie4G7_of_zero_one hβ)
    (span_coordLie4_pair_finrank (Lie4G7.e₂ 0 β) (Lie4G7.e₄ 0 β) linearIndependent_coordLie4_e₂_e₄)
    (Submodule.subset_span ⟨Lie4G7.e₁ 0 β, Lie4G7.e₂ 0 β, Submodule.subset_span (by simp),
      Lie4G7.lie_e₁_e₂⟩)
    (by
      let S := Submodule.span ℂ ({Lie4G7.e₂ 0 β, Lie4G7.e₄ 0 β} : Set (Lie4G7 0 β))
      have hm : β⁻¹ • ⁅Lie4G7.e₁ 0 β, Lie4G7.e₄ 0 β⁆ ∈
          Submodule.span ℂ {x : Lie4G7 0 β | ∃ a, ∃ b ∈ S, ⁅a, b⁆ = x} :=
        Submodule.smul_mem _ β⁻¹
          (Submodule.subset_span ⟨Lie4G7.e₁ 0 β, Lie4G7.e₄ 0 β,
            Submodule.subset_span (by simp), rfl⟩)
      have hsub : β⁻¹ • ⁅Lie4G7.e₁ 0 β, Lie4G7.e₄ 0 β⁆ = Lie4G7.e₄ 0 β := by
        rw [Lie4G7.lie_e₁_e₄, smul_smul, inv_mul_cancel₀ hβ, one_smul]
      rwa [hsub] at hm)

/-- Explicit derived ideal of `Lie4HeisDiag 0`. -/
theorem derivedOne_lie4HeisDiag_zero :
    (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag 0) 1 : Submodule ℂ (Lie4HeisDiag 0)) =
      Submodule.span ℂ {Lie4HeisDiag.e₂ 0, Lie4HeisDiag.e₄ 0} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4HeisDiag.basis 0)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4HeisDiag.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · exact zero_lie_mem _ (by ext <;> simp)
    · rw [Lie4HeisDiag.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Lie4HeisDiag.lie_e₂_e₃]; exact Submodule.subset_span (by simp)
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl) <;> [rw [SetLike.mem_coe, ← Lie4HeisDiag.lie_e₁_e₂];
      rw [SetLike.mem_coe, ← Lie4HeisDiag.lie_e₂_e₃]] <;> exact Submodule.subset_span (by simp)

/-- Explicit derived ideal of `Lie4HeisDiag α` when `α ≠ 0`. -/
theorem derivedOne_lie4HeisDiag_ne_zero {α : ℂ} (hα : α ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 : Submodule ℂ (Lie4HeisDiag α)) =
      Submodule.span ℂ {Lie4HeisDiag.e₂ α, Lie4HeisDiag.e₃ α, Lie4HeisDiag.e₄ α} := by
  rw [derivedOne_eq_span_of_basis4 (Lie4HeisDiag.basis α)]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4HeisDiag.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4HeisDiag.lie_e₁_e₃]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Lie4HeisDiag.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Lie4HeisDiag.lie_e₂_e₃]; exact Submodule.subset_span (by simp)
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4HeisDiag.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4HeisDiag.e₃ α = α⁻¹ • ⁅Lie4HeisDiag.e₁ α, Lie4HeisDiag.e₃ α⁆ by
        rw [Lie4HeisDiag.lie_e₁_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]]
      exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span (by simp))
    · rw [SetLike.mem_coe, ← Lie4HeisDiag.lie_e₂_e₃]; exact Submodule.subset_span (by simp)

/-- Derived-ideal dimension of `Lie4HeisDiag α`. -/
theorem finrank_derivedOne_lie4HeisDiag (α : ℂ) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1) =
      if α = 0 then 2 else 3 := by
  split_ifs with hα
  · subst hα; exact (finrank_derivedOne_of_eq derivedOne_lie4HeisDiag_zero).trans
      (span_coordLie4_pair_finrank (Lie4HeisDiag.e₂ 0) (Lie4HeisDiag.e₄ 0)
        linearIndependent_coordLie4_e₂_e₄)
  · exact (finrank_derivedOne_of_eq (derivedOne_lie4HeisDiag_ne_zero hα)).trans
      (span_coordLie4_triple_finrank (Lie4HeisDiag.e₂ α) (Lie4HeisDiag.e₃ α)
        (Lie4HeisDiag.e₄ α) linearIndependent_coordLie4_e₂_e₃_e₄)

/-- Center dimension of `Lie4HeisDiag 0`. -/
theorem finrank_center_lie4HeisDiag_zero :
    Module.finrank ℂ (LieAlgebra.center ℂ (Lie4HeisDiag 0)) = 0 :=
  finrank_center_eq_zero_of_forall fun x hx ↦ by
    have h1 := hx (Lie4HeisDiag.e₁ 0); have h2 := hx (Lie4HeisDiag.e₂ 0)
    have hx2 : x.x₂ = 0 := by simpa using congr_arg CoordLie4.x₂ h1
    have hx4 : x.x₄ = 0 := by simpa using congr_arg CoordLie4.x₄ h1
    have hx1 : x.x₁ = 0 := by simpa using congr_arg CoordLie4.x₂ h2
    have hx3 : x.x₃ = 0 := by simpa [hx1] using congr_arg CoordLie4.x₄ h2
    ext <;> simp [hx1, hx2, hx3, hx4]

/-- Vanishing of the $x_1$-coordinate on `[L, L]` in `Lie4HeisDiag α`. -/
theorem derivedOne_lie4HeisDiag_x₁_eq_zero {α : ℂ} {z : Lie4HeisDiag α}
    (hz : z ∈ LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1) : z.x₁ = 0 :=
  derivedOne_induction (P := fun w : Lie4HeisDiag α ↦ w.x₁ = 0) rfl
    (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hz

/-- `Lie4HeisDiag α` is not nilpotent. -/
theorem not_isNilpotent_lie4HeisDiag (α : ℂ) : ¬ LieRing.IsNilpotent (Lie4HeisDiag α) :=
  not_isNilpotent_of_lie_eq_right (Lie4HeisDiag.e₁ α) (Lie4HeisDiag.e₂ α)
    coordLie4_e₂_ne_zero Lie4HeisDiag.lie_e₁_e₂

/-- `Lie4HeisDiag α` is solvable. -/
theorem isSolvable_lie4HeisDiag (α : ℂ) : LieAlgebra.IsSolvable (Lie4HeisDiag α) :=
  solvable_of_derivedOne_lie_span (Lie4HeisDiag.e₄ α) (lie_self _) fun a b ha hb ↦
    ⟨a.x₂ * b.x₃ - a.x₃ * b.x₂, by
      ext <;> simp [derivedOne_lie4HeisDiag_x₁_eq_zero ha, derivedOne_lie4HeisDiag_x₁_eq_zero hb]⟩

/-- For `α ≠ 0`, the derived ideal of `Lie4HeisDiag α` is non-abelian. -/
theorem not_abelian_derivedOne_lie4HeisDiag_ne_zero {α : ℂ} (hα : α ≠ 0) :
    ¬ (∀ x y : Lie4HeisDiag α, x ∈ LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 →
      y ∈ LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 → ⁅x, y⁆ = 0) := fun h ↦ by
  have he2 : Lie4HeisDiag.e₂ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 :
      Submodule ℂ (Lie4HeisDiag α)) := by
    rw [derivedOne_lie4HeisDiag_ne_zero hα]; exact Submodule.subset_span (by simp)
  have he3 : Lie4HeisDiag.e₃ α ∈ (LieAlgebra.derivedSeries ℂ (Lie4HeisDiag α) 1 :
      Submodule ℂ (Lie4HeisDiag α)) := by
    rw [derivedOne_lie4HeisDiag_ne_zero hα]; exact Submodule.subset_span (by simp)
  have h0 := h _ _ he2 he3; rw [Lie4HeisDiag.lie_e₂_e₃] at h0; exact coordLie4_e₄_ne_zero h0

/-- Explicit derived ideal of `Lie4HeisJordan`. -/
theorem derivedOne_lie4HeisJordan :
    (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 : Submodule ℂ Lie4HeisJordan) =
      Submodule.span ℂ {Lie4HeisJordan.e₂, Lie4HeisJordan.e₃, Lie4HeisJordan.e₄} := by
  rw [derivedOne_eq_span_of_basis4 Lie4HeisJordan.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4HeisJordan.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4HeisJordan.lie_e₁_e₃]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [Lie4HeisJordan.lie_e₁_e₄]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Lie4HeisJordan.lie_e₂_e₃]; exact Submodule.subset_span (by simp)
    all_goals exact zero_lie_mem _ (by ext <;> simp)
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4HeisJordan.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4HeisJordan.e₃ = ⁅Lie4HeisJordan.e₁, Lie4HeisJordan.e₃⁆ -
        ⁅Lie4HeisJordan.e₁, Lie4HeisJordan.e₂⁆ by
          rw [Lie4HeisJordan.lie_e₁_e₃, Lie4HeisJordan.lie_e₁_e₂]; ext <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [SetLike.mem_coe, ← Lie4HeisJordan.lie_e₂_e₃]; exact Submodule.subset_span (by simp)

/-- The derived ideal of `Lie4HeisJordan` has dimension $3$. -/
theorem finrank_derivedOne_lie4HeisJordan :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1) = 3 :=
  (finrank_derivedOne_of_eq derivedOne_lie4HeisJordan).trans
    (span_coordLie4_triple_finrank Lie4HeisJordan.e₂ Lie4HeisJordan.e₃
      Lie4HeisJordan.e₄ linearIndependent_coordLie4_e₂_e₃_e₄)

/-- Vanishing of the $x_1$-coordinate on `[L, L]` in `Lie4HeisJordan`. -/
theorem derivedOne_lie4HeisJordan_x₁_eq_zero {z : Lie4HeisJordan}
    (hz : z ∈ LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1) : z.x₁ = 0 :=
  derivedOne_induction (P := fun w : Lie4HeisJordan ↦ w.x₁ = 0) rfl
    (fun a b ha hb ↦ by simp [ha, hb]) (fun c a ha ↦ by simp [ha]) (fun u v ↦ by simp) hz

/-- The derived ideal of `Lie4HeisJordan` is non-abelian. -/
theorem not_abelian_derivedOne_lie4HeisJordan :
    ¬ (∀ x y : Lie4HeisJordan, x ∈ LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 →
      y ∈ LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 → ⁅x, y⁆ = 0) := fun h ↦ by
  have he2 : Lie4HeisJordan.e₂ ∈
      (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 : Submodule ℂ Lie4HeisJordan) := by
    rw [derivedOne_lie4HeisJordan]; exact Submodule.subset_span (by simp)
  have he3 : Lie4HeisJordan.e₃ ∈
      (LieAlgebra.derivedSeries ℂ Lie4HeisJordan 1 : Submodule ℂ Lie4HeisJordan) := by
    rw [derivedOne_lie4HeisJordan]; exact Submodule.subset_span (by simp)
  have h0 := h _ _ he2 he3; rw [Lie4HeisJordan.lie_e₂_e₃] at h0; exact coordLie4_e₄_ne_zero h0

/-- `Lie4HeisJordan` is solvable. -/
theorem isSolvable_lie4HeisJordan : LieAlgebra.IsSolvable Lie4HeisJordan :=
  solvable_of_derivedOne_lie_span Lie4HeisJordan.e₄ (lie_self _) fun a b ha hb ↦
    ⟨a.x₂ * b.x₃ - a.x₃ * b.x₂, by
      ext <;> simp [derivedOne_lie4HeisJordan_x₁_eq_zero ha,
        derivedOne_lie4HeisJordan_x₁_eq_zero hb]⟩

/-- `Lie4HeisJordan` is not nilpotent. -/
theorem not_isNilpotent_lie4HeisJordan : ¬ LieRing.IsNilpotent Lie4HeisJordan :=
  not_isNilpotent_of_lie_eq_right Lie4HeisJordan.e₁ Lie4HeisJordan.e₂
    coordLie4_e₂_ne_zero Lie4HeisJordan.lie_e₁_e₂

/-- Explicit derived ideal of `Lie4Sl2PlusC`. -/
theorem derivedOne_lie4Sl2PlusC :
    (LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC 1 : Submodule ℂ Lie4Sl2PlusC) =
      Submodule.span ℂ {Lie4Sl2PlusC.e₁, Lie4Sl2PlusC.e₂, Lie4Sl2PlusC.e₃} := by
  rw [derivedOne_eq_span_of_basis4 Lie4Sl2PlusC.basis]
  simp only [CoordLie4.basis_zero, CoordLie4.basis_one, CoordLie4.basis_two, CoordLie4.basis_three]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Lie4Sl2PlusC.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [Lie4Sl2PlusC.lie_e₁_e₃]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rw [Lie4Sl2PlusC.lie_e₁_e₄]; exact Submodule.zero_mem _
    · rw [Lie4Sl2PlusC.lie_e₂_e₃]; exact Submodule.subset_span (by simp)
    · rw [Lie4Sl2PlusC.lie_e₂_e₄]; exact Submodule.zero_mem _
    · rw [Lie4Sl2PlusC.lie_e₃_e₄]; exact Submodule.zero_mem _
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← Lie4Sl2PlusC.lie_e₂_e₃]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, ← Lie4Sl2PlusC.lie_e₁_e₂]; exact Submodule.subset_span (by simp)
    · rw [SetLike.mem_coe, show Lie4Sl2PlusC.e₃ = -⁅Lie4Sl2PlusC.e₁, Lie4Sl2PlusC.e₃⁆ by
        rw [Lie4Sl2PlusC.lie_e₁_e₃, neg_neg]]
      exact Submodule.neg_mem _ (Submodule.subset_span (by simp))

/-- The derived ideal of `Lie4Sl2PlusC` has dimension $3$. -/
theorem finrank_derivedOne_lie4Sl2PlusC :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC 1) = 3 :=
  (finrank_derivedOne_of_eq derivedOne_lie4Sl2PlusC).trans
    (span_coordLie4_triple_finrank Lie4Sl2PlusC.e₁ Lie4Sl2PlusC.e₂ Lie4Sl2PlusC.e₃
      linearIndependent_coordLie4_e₁_e₂_e₃)

/-- `Lie4Sl2PlusC` is not solvable. -/
theorem not_isSolvable_lie4Sl2PlusC : ¬ LieAlgebra.IsSolvable Lie4Sl2PlusC := by
  intro h; rw [LieAlgebra.isSolvable_iff (R := ℂ)] at h; obtain ⟨k, hk⟩ := h
  have hmem : ∀ n : ℕ, Lie4Sl2PlusC.e₁ ∈ LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC n ∧
      Lie4Sl2PlusC.e₂ ∈ LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC n ∧
      Lie4Sl2PlusC.e₃ ∈ LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ← Lie4Sl2PlusC.lie_e₂_e₃]
        exact LieSubmodule.lie_mem_lie ih.2.1 ih.2.2
      · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ← Lie4Sl2PlusC.lie_e₁_e₂]
        exact LieSubmodule.lie_mem_lie ih.1 ih.2.1
      · have h3 : -⁅Lie4Sl2PlusC.e₁, Lie4Sl2PlusC.e₃⁆ ∈
            LieAlgebra.derivedSeries ℂ Lie4Sl2PlusC (n + 1) := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def]
          exact neg_mem (LieSubmodule.lie_mem_lie ih.1 ih.2.2)
        rwa [Lie4Sl2PlusC.lie_e₁_e₃, neg_neg] at h3
  have he1 : Lie4Sl2PlusC.e₁ ∈ (⊥ : LieIdeal ℂ Lie4Sl2PlusC) := hk ▸ (hmem k).1
  rw [LieSubmodule.mem_bot] at he1; exact one_ne_zero (congr_arg CoordLie4.x₁ he1)

end ModelInvariants

end Papers.arxiv_2410_07957
