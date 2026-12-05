module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Bernardo Leite da Cunha,
   Samuel A. Lopes, "A classification of nilpotent compatible Lie algebras", arXiv:2406.04036v2,
   https://arxiv.org/abs/2406.04036, DOI: https://doi.org/10.1007/s12215-024-01126-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Papers.arxiv_2406_04036.CohomologyOrbits
public import Papers.arxiv_2406_04036.Dim3Classification
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SkjelbredSund

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dimension-4 Nilpotent Compatible Lie Algebras with Center Dimension ≥ 2 and Base Reduction

This module formalizes two structural steps of the dimension-4 classification in Section 4.4 of
Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes, *A classification of nilpotent
compatible Lie algebras* (`arXiv:2406.04036v2`), over standard Lean axioms (and any field `K`):

* **Uniqueness of the `2`-dimensional Grassmannian orbit of `NCL₂`**
  (`admissibleGrassmannian_ncl2_two_subsingleton`, `ncl2_admissibleGrassmannian_two_single_orbit`):
  since `dim H²(NCL₂, K) = 2`, `T₂(NCL₂)` is a singleton and therefore consists of a single
  `Aut(NCL₂)`-orbit, corresponding to `NCL₄,₂₀`.
* **Complete classification when `dim Z(L) ≥ 2` (`dim4_finrank_center_ge_two_classification`)**:
  if `dim L = 4` and `L` is nilpotent with `dim Z(L) ≥ 2`, then either `dim Z(L) ≥ 3` (giving the
  abelian algebra `NCL₄,₁`) or `dim Z(L) = 2`, in which case `L` is a full central extension of
  `NCL₂` by `K²` and is isomorphic to `NCL₄,₂`, `NCL₄,₃`, `NCL₄,₄^α` (`α ≠ 0`, algebras with a
  `1`-dimensional central component), or `NCL₄,₂₀` (the omitted `2`-dimensional central extension of
  `NCL₂` with no central components).
* **Base reduction for `dim Z(L) = 1` (`dim4_finrank_center_one_cases`)**:
  if `dim L = 4` and `L` is nilpotent with `dim Z(L) = 1`, then `L` is isomorphic to an admissible
  `1`-dimensional central extension `H_ω` for `H` among `NCL₃,₁`, `NCL₃,₂`, `NCL₃,₃`, or
  `NCL₃,₄^α` (`α ≠ 0`).
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section Ncl2TwoDimExtensions

universe u v

/-- **Section 4.4 (`T₂(NCL₂)` is a singleton)**: because `dim H²(NCL₂, K) = 2`, every element
of `admissibleGrassmannian K (ncl2 K) 2` has submodule `⊤`, so `T₂(NCL₂)` is a subsingleton. -/
theorem admissibleGrassmannian_ncl2_two_subsingleton (K : Type u) [Field K] :
    Subsingleton (admissibleGrassmannian K (ncl2 K) 2) := by
  have hfin : FiniteDimensional K (CompatibleSecondCohomology K (ncl2 K) K) :=
    (secondCohomologyNcl2Equiv K).symm.finiteDimensional
  have hdim : Module.finrank K (CompatibleSecondCohomology K (ncl2 K) K) = 2 :=
    finrank_secondCohomology_ncl2_eq_two K
  refine ⟨fun W₁ W₂ ↦ ?_⟩
  apply Subtype.ext
  apply Grassmannian.ext
  have ht1 : W₁.1.submodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (W₁.1.finrank_submodule.trans hdim.symm)
  have ht2 : W₂.1.submodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (W₂.1.finrank_submodule.trans hdim.symm)
  exact ht1.trans ht2.symm

/-- **Section 4.4 (`T₂(NCL₂)` single `Aut(NCL₂)`-orbit)**: `T₂(NCL₂)` is nonempty and consists of
a single `Aut(NCL₂)`-orbit. -/
theorem ncl2_admissibleGrassmannian_two_single_orbit (K : Type u) [Field K] :
    Nonempty (admissibleGrassmannian K (ncl2 K) 2) ∧
      ∀ W₁ W₂ : admissibleGrassmannian K (ncl2 K) 2,
        ∃ φ : CompatibleLieEquiv K (ncl2 K) (ncl2 K), grassmannianActAut φ W₁.1 = W₂.1 := by
  have hsub : Subsingleton (admissibleGrassmannian K (ncl2 K) 2) :=
    admissibleGrassmannian_ncl2_two_subsingleton K
  refine ⟨admissibleGrassmannian_ncl2_two_nonempty K, fun W₁ W₂ ↦ ?_⟩
  refine ⟨CompatibleLieEquiv.refl, ?_⟩
  rw [grassmannianActAut_refl, hsub.elim W₁ W₂]

private def ncl2AltBilin (K : Type u) [Field K] (v : Fin 2 → K) :
    ncl2 K →ₗ[K] ncl2 K →ₗ[K] (Fin 2 → K) where
  toFun x :=
    { toFun := fun y ↦ (x.val 0 * y.val 1 - x.val 1 * y.val 0) • v
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]; ring
      map_smul' := fun _ _ ↦ by ext i; simp [smul_eq_mul]; ring }
  map_add' _ _ := by ext y i; simp [add_mul]; ring
  map_smul' _ _ := by ext y i; simp [smul_eq_mul]; ring

private def ncl2CollinearCocycle (K : Type u) [Field K] (a b : K) :
    CompatibleTwoCocycle K (ncl2 K) (Fin 2 → K) :=
  CompatibleTwoCocycle.ofBilin
    (ncl2AltBilin K (vec2 a 0))
    (ncl2AltBilin K (vec2 b 0))
    (fun x ↦ by simp [ncl2AltBilin, mul_comm])
    (fun x ↦ by simp [ncl2AltBilin, mul_comm])
    (fun x y z ↦ by
      simp only [bracket₁_ncl2, map_zero, LinearMap.zero_apply, add_zero])
    (fun x y z ↦ by
      simp only [bracket₂_ncl2, map_zero, LinearMap.zero_apply, add_zero])
    (fun x y z ↦ by
      simp only [bracket₁_ncl2, bracket₂_ncl2, map_zero, LinearMap.zero_apply, add_zero])

@[simp]
private theorem ncl2CollinearCocycle_val₁ (K : Type u) [Field K] (a b : K) (x y : ncl2 K) :
    (ncl2CollinearCocycle K a b).val₁ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) • vec2 a 0 :=
  rfl

@[simp]
private theorem ncl2CollinearCocycle_val₂ (K : Type u) [Field K] (a b : K) (x y : ncl2 K) :
    (ncl2CollinearCocycle K a b).val₂ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) • vec2 b 0 :=
  rfl

private def ncl2Ext2ToCoord4 (K : Type u) [Field K] (a b : K) :
    CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) (ncl2CollinearCocycle K a b))
      (CoordCompatibleLie K 4 (mkBilin4Param K a 0 0 0) (mkBilin4Param K b 0 0 0)) where
  toFun p := ⟨vec4 (p.base.val 0) (p.base.val 1) (p.fiber 0) (p.fiber 1)⟩
  invFun q := ⟨⟨vec2 (q.val 0) (q.val 1)⟩, vec2 (q.val 2) (q.val 3)⟩
  left_inv p := by
    refine CompatibleCentralExtension.ext ?_ ?_
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl
  map_bracket₁' p q := by
    ext i
    change (vec4 0 0 ((ncl2CollinearCocycle K a b).val₁ p.base q.base 0)
        ((ncl2CollinearCocycle K a b).val₁ p.base q.base 1)) i =
      (mkBilin4Param K a 0 0 0 (vec4 (p.base.val 0) (p.base.val 1) (p.fiber 0) (p.fiber 1))
        (vec4 (q.base.val 0) (q.base.val 1) (q.fiber 0) (q.fiber 1))) i
    fin_cases i <;> simp [smul_eq_mul, mul_comm]
  map_bracket₂' p q := by
    ext i
    change (vec4 0 0 ((ncl2CollinearCocycle K a b).val₂ p.base q.base 0)
        ((ncl2CollinearCocycle K a b).val₂ p.base q.base 1)) i =
      (mkBilin4Param K b 0 0 0 (vec4 (p.base.val 0) (p.base.val 1) (p.fiber 0) (p.fiber 1))
        (vec4 (q.base.val 0) (q.base.val 1) (q.fiber 0) (q.fiber 1))) i
    fin_cases i <;> simp [smul_eq_mul, mul_comm]

private def centralExtIsoOfEq2 {R : Type u} {L : Type*} {V : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] {ω θ : CompatibleTwoCocycle R L V} (h : ω = θ) :
    CompatibleLieEquiv R (CompatibleCentralExtension R L V ω)
      (CompatibleCentralExtension R L V θ) := by
  subst h
  exact CompatibleLieEquiv.refl

private def scaleCoord4Third {K : Type u} [Field K] {a b a' b' : K} (c : K) (hc : c ≠ 0)
    (ha : a' = c * a) (hb : b' = c * b) :
    CompatibleLieEquiv K
      (CoordCompatibleLie K 4 (mkBilin4Param K a 0 0 0) (mkBilin4Param K b 0 0 0))
      (CoordCompatibleLie K 4 (mkBilin4Param K a' 0 0 0) (mkBilin4Param K b' 0 0 0)) where
  toFun x := ⟨vec4 (x.val 0) (x.val 1) (c * x.val 2) (x.val 3)⟩
  invFun y := ⟨vec4 (y.val 0) (y.val 1) (c⁻¹ * y.val 2) (y.val 3)⟩
  left_inv x := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hc]
  right_inv y := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hc]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp; ring
  map_bracket₁' x y := by
    ext i
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [ha]; ring
  map_bracket₂' x y := by
    ext i
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [hb]; ring

private theorem ncl2_extension_fin2_classification {K : Type u} [Field K]
    (θ : CompatibleTwoCocycle K (ncl2 K) (Fin 2 → K)) (hθ : θ.IsAdmissible) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ) (ncl4_2 K)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ) (ncl4_3 K)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ) (ncl4_4 K α))) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ) (ncl4_20 K)) := by
  let e₀ : ncl2 K := ⟨vec2 1 0⟩
  let e₁ : ncl2 K := ⟨vec2 0 1⟩
  let v₁ : Fin 2 → K := θ.val₁ e₀ e₁
  let v₂ : Fin 2 → K := θ.val₂ e₀ e₁
  have hcoord : ∀ x : ncl2 K, x = x.val 0 • e₀ + x.val 1 • e₁ := fun x ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hskew₁ : θ.val₁ e₁ e₀ = -v₁ := θ.val₁_skew e₁ e₀
  have hskew₂ : θ.val₂ e₁ e₀ = -v₂ := θ.val₂_skew e₁ e₀
  have hθ₁ : ∀ x y : ncl2 K, θ.val₁ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) • v₁ := by
    intro x y
    rw [hcoord x, hcoord y]
    simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
      CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
      CompatibleTwoCocycle.val₁_self, hskew₁, smul_neg]
    dsimp only [v₁]
    ext i
    simp only [CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, e₀, e₁, vec2_zero, vec2_one, smul_eq_mul]
    ring
  have hθ₂ : ∀ x y : ncl2 K, θ.val₂ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) • v₂ := by
    intro x y
    rw [hcoord x, hcoord y]
    simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
      CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
      CompatibleTwoCocycle.val₂_self, hskew₂, smul_neg]
    dsimp only [v₂]
    ext i
    simp only [CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, e₀, e₁, vec2_zero, vec2_one, smul_eq_mul]
    ring
  have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have hann : θ.annihilator = ⊤ := by
      ext x
      simp only [CompatibleTwoCocycle.mem_annihilator_iff, Submodule.mem_top, iff_true]
      exact ⟨fun y ↦ by rw [hθ₁, hboth.1, smul_zero], fun y ↦ by rw [hθ₂, hboth.2, smul_zero]⟩
    have hZtop : (center K (ncl2 K)).toSubmodule = ⊤ := by
      ext x; simp [mem_center_iff]
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, hann, top_inf_eq] at hθ
    have he₀ : e₀ ∈ (⊤ : Submodule K (ncl2 K)) := trivial
    rw [hθ, Submodule.mem_bot] at he₀
    exact one_ne_zero (congr_arg (fun z ↦ z.val 0) he₀)
  by_cases hli : LinearIndependent K ![v₁, v₂]
  · right; right; right
    let d : K := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    have hd : d ≠ 0 := by
      intro hd0
      have hv1_ne : v₁ ≠ 0 := by
        intro hv10
        have h0 : (1 : K) = 0 := by
          simpa using Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [hv10]) 0
        exact one_ne_zero h0
      by_cases ha0 : v₁ 0 = 0
      · have hb_ne : v₁ 1 ≠ 0 := fun hb0 ↦ hv1_ne (by ext i; fin_cases i <;> assumption)
        have hcomb : (-v₂ 1) • v₁ + v₁ 1 • v₂ = 0 := by
          ext i; fin_cases i
          · change (-v₂ 1) * v₁ 0 + v₁ 1 * v₂ 0 = 0
            linear_combination -hd0
          · change (-v₂ 1) * v₁ 1 + v₁ 1 * v₂ 1 = 0
            ring
        have hsum : ∑ i : Fin 2, (![-v₂ 1, v₁ 1] i) • (![v₁, v₂] i) = 0 := by
          simpa [Fin.sum_univ_two] using hcomb
        have h1 : v₁ 1 = 0 := by
          simpa using Fintype.linearIndependent_iff.mp hli ![-v₂ 1, v₁ 1] hsum 1
        exact hb_ne h1
      · have hcomb : (-v₂ 0) • v₁ + v₁ 0 • v₂ = 0 := by
          ext i; fin_cases i
          · change (-v₂ 0) * v₁ 0 + v₁ 0 * v₂ 0 = 0
            ring
          · change (-v₂ 0) * v₁ 1 + v₁ 0 * v₂ 1 = 0
            linear_combination hd0
        have hsum : ∑ i : Fin 2, (![-v₂ 0, v₁ 0] i) • (![v₁, v₂] i) = 0 := by
          simpa [Fin.sum_univ_two] using hcomb
        have h1 : v₁ 0 = 0 := by
          simpa using Fintype.linearIndependent_iff.mp hli ![-v₂ 0, v₁ 0] hsum 1
        exact ha0 h1
    let g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun w ↦ vec2 (d⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1)) (d⁻¹ * (v₁ 0 * w 1 - v₁ 1 * w 0))
        invFun := fun u ↦ vec2 (u 0 * v₁ 0 + u 1 * v₂ 0) (u 0 * v₁ 1 + u 1 * v₂ 1)
        left_inv := fun w ↦ by
          ext i; fin_cases i
          · change d⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 0 +
                d⁻¹ * (v₁ 0 * w 1 - v₁ 1 * w 0) * v₂ 0 = w 0
            rw [show d⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 0 +
                d⁻¹ * (v₁ 0 * w 1 - v₁ 1 * w 0) * v₂ 0 =
              d⁻¹ * (d * w 0) by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
          · change d⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 1 +
                d⁻¹ * (v₁ 0 * w 1 - v₁ 1 * w 0) * v₂ 1 = w 1
            rw [show d⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 1 +
                d⁻¹ * (v₁ 0 * w 1 - v₁ 1 * w 0) * v₂ 1 =
              d⁻¹ * (d * w 1) by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
        right_inv := fun u ↦ by
          ext i; fin_cases i
          · change d⁻¹ * (v₂ 1 * (u 0 * v₁ 0 + u 1 * v₂ 0) -
                v₂ 0 * (u 0 * v₁ 1 + u 1 * v₂ 1)) = u 0
            rw [show v₂ 1 * (u 0 * v₁ 0 + u 1 * v₂ 0) - v₂ 0 * (u 0 * v₁ 1 + u 1 * v₂ 1) =
              d * u 0 by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
          · change d⁻¹ * (v₁ 0 * (u 0 * v₁ 1 + u 1 * v₂ 1) -
                v₁ 1 * (u 0 * v₁ 0 + u 1 * v₂ 0)) = u 1
            rw [show v₁ 0 * (u 0 * v₁ 1 + u 1 * v₂ 1) - v₁ 1 * (u 0 * v₁ 0 + u 1 * v₂ 0) =
              d * u 1 by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
        map_add' := fun u w ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring }
    have hgv₁ : g v₁ = vec2 1 0 := by
      ext i; fin_cases i
      · change d⁻¹ * (v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1) = 1
        rw [show v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 = d * 1 by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
      · change d⁻¹ * (v₁ 0 * v₁ 1 - v₁ 1 * v₁ 0) = 0
        rw [show v₁ 0 * v₁ 1 - v₁ 1 * v₁ 0 = 0 by ring, mul_zero]
    have hgv₂ : g v₂ = vec2 0 1 := by
      ext i; fin_cases i
      · change d⁻¹ * (v₂ 1 * v₂ 0 - v₂ 0 * v₂ 1) = 0
        rw [show v₂ 1 * v₂ 0 - v₂ 0 * v₂ 1 = 0 by ring, mul_zero]
      · change d⁻¹ * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 1
        rw [show v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = d * 1 by dsimp only [d]; ring, inv_mul_cancel_left₀ hd]
    let Ψ : CompatibleLieEquiv K (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ)
        (ncl4_20 K) :=
      { toFun := fun p ↦ ⟨vec4 (p.base.val 0) (p.base.val 1) (g p.fiber 0) (g p.fiber 1)⟩
        invFun := fun q ↦ ⟨⟨vec2 (q.val 0) (q.val 1)⟩, g.symm (vec2 (q.val 2) (q.val 3))⟩
        left_inv := fun p ↦ by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i; fin_cases i <;> rfl
          · have hvec : vec2 (g p.fiber 0) (g p.fiber 1) = g p.fiber := by
              ext i; fin_cases i <;> rfl
            simp [hvec]
        right_inv := fun q ↦ by ext i; fin_cases i <;> simp
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp
        map_bracket₁' := fun p q ↦ by
          ext i
          change (vec4 0 0 (g (θ.val₁ p.base q.base) 0) (g (θ.val₁ p.base q.base) 1)) i =
            (mkBilin4Param K 1 0 0 0
              (vec4 (p.base.val 0) (p.base.val 1) (g p.fiber 0) (g p.fiber 1))
              (vec4 (q.base.val 0) (q.base.val 1) (g q.fiber 0) (g q.fiber 1))) i
          rw [hθ₁, g.map_smul, hgv₁]
          fin_cases i <;> simp [smul_eq_mul]
        map_bracket₂' := fun p q ↦ by
          ext i
          change (vec4 0 0 (g (θ.val₂ p.base q.base) 0) (g (θ.val₂ p.base q.base) 1)) i =
            (mkBilin4Param K 0 0 0 1
              (vec4 (p.base.val 0) (p.base.val 1) (g p.fiber 0) (g p.fiber 1))
              (vec4 (q.base.val 0) (q.base.val 1) (g q.fiber 0) (g q.fiber 1))) i
          rw [hθ₂, g.map_smul, hgv₂]
          fin_cases i <;> simp [smul_eq_mul] }
    exact ⟨Ψ⟩
  · have hcol : ∃ (w : Fin 2 → K) (a b : K), w ≠ 0 ∧ (a, b) ≠ (0, 0) ∧
        v₁ = a • w ∧ v₂ = b • w := by
      by_cases hv1 : v₁ = 0
      · have hv2 : v₂ ≠ 0 := hne.resolve_left (not_not.mpr hv1)
        exact ⟨v₂, 0, 1, hv2, fun h ↦ one_ne_zero (congr_arg Prod.snd h),
          by rw [hv1, zero_smul], by rw [one_smul]⟩
      · rw [Fintype.not_linearIndependent_iff] at hli
        rcases hli with ⟨c, hsum, i₀, hci₀⟩
        have hcomb : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hsum
        have hc1 : c 1 ≠ 0 := by
          intro h1
          have hi_zero : i₀ = 0 := by
            fin_cases i₀
            · rfl
            · exact absurd h1 hci₀
          have hc0 : c 0 ≠ 0 := hi_zero ▸ hci₀
          rw [h1, zero_smul, add_zero] at hcomb
          exact hv1 ((smul_eq_zero.mp hcomb).resolve_left hc0)
        refine ⟨v₁, 1, -(c 0 / c 1), hv1, fun h ↦ one_ne_zero (congr_arg Prod.fst h),
          (one_smul K v₁).symm, ?_⟩
        apply eq_of_sub_eq_zero
        have hsmul : c 1 • (v₂ - (-(c 0 / c 1)) • v₁) = 0 := by
          ext i
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
          have hi := congr_fun hcomb i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          field_simp [hc1]
          linear_combination hi
        exact (smul_eq_zero.mp hsmul).resolve_left hc1
    rcases hcol with ⟨w, a, b, hw, hab, hv1_eq, hv2_eq⟩
    have hbasis : ∃ g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K), g w = vec2 1 0 := by
      by_cases hw0 : w 0 = 0
      · have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (by ext i; fin_cases i <;> assumption)
        refine ⟨{ toFun := fun u ↦ vec2 ((w 1)⁻¹ * u 1) (u 0)
                  invFun := fun y ↦ vec2 (y 1) (w 1 * y 0)
                  left_inv := fun u ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hw1]
                  right_inv := fun y ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hw1]
                  map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
                  map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp; ring }, ?_⟩
        ext i; fin_cases i <;> simp [hw0, inv_mul_cancel₀ hw1]
      · refine ⟨{ toFun := fun u ↦ vec2 ((w 0)⁻¹ * u 0) (u 1 - (w 1 * (w 0)⁻¹) * u 0)
                  invFun := fun y ↦ vec2 (w 0 * y 0) (w 1 * y 0 + y 1)
                  left_inv := fun u ↦ by
                    ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hw0]; field_simp [hw0]; ring
                  right_inv := fun y ↦ by
                    ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hw0]; field_simp [hw0]; ring
                  map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
                  map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring }, ?_⟩
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hw0]; field_simp [hw0]; ring
    rcases hbasis with ⟨g, hgw⟩
    have hgv₁ : g v₁ = vec2 a 0 := by
      rw [hv1_eq, map_smul, hgw]; ext i; fin_cases i <;> simp [smul_eq_mul]
    have hgv₂ : g v₂ = vec2 b 0 := by
      rw [hv2_eq, map_smul, hgw]; ext i; fin_cases i <;> simp [smul_eq_mul]
    let θ' : CompatibleTwoCocycle K (ncl2 K) (Fin 2 → K) := ncl2CollinearCocycle K a b
    have hrefl : ∀ z : ncl2 K, (CompatibleLieEquiv.refl (R := K)).symm z = z := fun z ↦ by
      have h := (CompatibleLieEquiv.refl (R := K) (L := ncl2 K)).symm_apply_apply z
      rwa [CompatibleLieEquiv.refl_apply] at h
    have htrans : cocycleTransport CompatibleLieEquiv.refl g θ = θ' := by
      ext x y
      · simp [θ', hθ₁, hgv₁, hrefl]
      · simp [θ', hθ₂, hgv₂, hrefl]
    let Φg : CompatibleLieEquiv K (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ)
        (CoordCompatibleLie K 4 (mkBilin4Param K a 0 0 0) (mkBilin4Param K b 0 0 0)) :=
      ((centralExtensionTransportEquiv CompatibleLieEquiv.refl g θ).trans
        (centralExtIsoOfEq2 htrans)).trans (ncl2Ext2ToCoord4 K a b)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h0 ↦ hab (Prod.ext ha h0)
      right; left
      exact ⟨Φg.trans (scaleCoord4Third b⁻¹ (inv_ne_zero hb)
        (by rw [ha, mul_zero]) (by rw [inv_mul_cancel₀ hb]))⟩
    · by_cases hb : b = 0
      · left
        exact ⟨Φg.trans (scaleCoord4Third a⁻¹ (inv_ne_zero ha)
          (by rw [inv_mul_cancel₀ ha]) (by rw [hb, mul_zero]))⟩
      · right; right; left
        refine ⟨b / a, div_ne_zero hb ha, ?_⟩
        exact ⟨Φg.trans (scaleCoord4Third a⁻¹ (inv_ne_zero ha)
          (by rw [inv_mul_cancel₀ ha]) (by rw [inv_mul_eq_div]))⟩

/-- **Section 4.4 (`dim Z(L) ≥ 2` classification in dimension 4)**: every `4`-dimensional nilpotent
compatible Lie algebra `L` over a field `K` with `2 ≤ Module.finrank K (center K L).toSubmodule`
is isomorphic to `ncl4_1 K`, `ncl4_2 K`, `ncl4_3 K`, `ncl4_4 K α` (`α ≠ 0`), or `ncl4_20 K`. -/
theorem dim4_finrank_center_ge_two_classification {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 4) (hnilp : IsNilpotent K L)
    (hZ : 2 ≤ Module.finrank K (center K L).toSubmodule) :
    Nonempty (CompatibleLieEquiv K L (ncl4_1 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_2 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_3 K)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_4 K α))) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_20 K)) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  let Z := (center K L).toSubmodule
  change 2 ≤ Module.finrank K Z at hZ
  have hadd : Module.finrank K (L ⧸ Z) + Module.finrank K Z = 4 := by
    rw [Submodule.finrank_quotient_add_finrank Z, hdim]
  by_cases hZge3 : 3 ≤ Module.finrank K Z
  · have hqle : Module.finrank K (L ⧸ Z) ≤ 1 := by omega
    have hab := isAbelian_of_finrank_quotient_center_le_one hqle
    left
    let e : L ≃ₗ[K] ncl4_1 K :=
      LinearEquiv.ofFinrankEq L (ncl4_1 K) (by rw [hdim, CoordCompatibleLie.finrank_eq])
    exact ⟨{
      toLinearEquiv := e
      map_bracket₁' := fun x y ↦ by
        rw [hab.1 x y, map_zero]
        ext i; simp only [bracket₁_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases i <;> simp
      map_bracket₂' := fun x y ↦ by
        rw [hab.2 x y, map_zero]
        ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases i <;> simp }⟩
  · have hZ2 : Module.finrank K Z = 2 := by omega
    have hq2 : Module.finrank K (L ⧸ Z) = 2 := by omega
    have hnilpQ : IsNilpotent K (L ⧸ Z) := isNilpotent_iff_quotient_center.mp hnilp
    obtain ⟨φ⟩ := dim2_iso_ncl2_of_isNilpotent hq2 hnilpQ
    obtain ⟨ω, hω, ⟨Φ⟩⟩ := exists_centralExtension_of_quotientCenter (K := K) (L := L)
    let fZ : Z ≃ₗ[K] (Fin 2 → K) :=
      LinearEquiv.ofFinrankEq Z (Fin 2 → K) (by rw [hZ2, Module.finrank_fin_fun])
    let θ := cocycleTransport φ fZ ω
    have hθ : θ.IsAdmissible := cocycleTransport_isAdmissible φ fZ hω
    let Ψ : CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl2 K) (Fin 2 → K) θ) :=
      Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω)
    rcases ncl2_extension_fin2_classification θ hθ with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨α, hα, ⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
    · exact Or.inr (Or.inl ⟨Ψ.trans ψ⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Ψ.trans ψ⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, hα, ⟨Ψ.trans ψ⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Ψ.trans ψ⟩)))

/-- **Section 4.4 (`dim Z(L) = 1` base reduction in dimension 4)**: every `4`-dimensional nilpotent
compatible Lie algebra `L` over a field `K` with `Module.finrank K (center K L).toSubmodule = 1`
is isomorphic to an admissible `1`-dimensional central extension `H_ω` where `H` is one of
`ncl3_1 K`, `ncl3_2 K`, `ncl3_3 K`, or `ncl3_4 K α` (`α ≠ 0`). -/
theorem dim4_finrank_center_one_cases {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 4) (hnilp : IsNilpotent K L)
    (hZ1 : Module.finrank K (center K L).toSubmodule = 1) :
    (∃ ω : CompatibleTwoCocycle K (ncl3_1 K) K, ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl3_1 K) K ω))) ∨
    (∃ ω : CompatibleTwoCocycle K (ncl3_2 K) K, ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl3_2 K) K ω))) ∨
    (∃ ω : CompatibleTwoCocycle K (ncl3_3 K) K, ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl3_3 K) K ω))) ∨
    (∃ (α : K), α ≠ 0 ∧ ∃ ω : CompatibleTwoCocycle K (ncl3_4 K α) K, ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl3_4 K α) K ω))) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  let Z := (center K L).toSubmodule
  change Module.finrank K Z = 1 at hZ1
  have hq3 : Module.finrank K (L ⧸ Z) = 3 := by
    have hadd : Module.finrank K (L ⧸ Z) + Module.finrank K Z = 4 := by
      rw [Submodule.finrank_quotient_add_finrank Z, hdim]
    omega
  have hnilpQ : IsNilpotent K (L ⧸ Z) := isNilpotent_iff_quotient_center.mp hnilp
  obtain ⟨ω₀, hω₀, ⟨Φ⟩⟩ := exists_centralExtension_of_quotientCenter (K := K) (L := L)
  let fZ : Z ≃ₗ[K] K := LinearEquiv.ofFinrankEq Z K (by rw [hZ1, Module.finrank_self])
  rcases dim3_nilpotent_classification hq3 hnilpQ with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨α, hα, ⟨φ⟩⟩
  · left
    exact ⟨cocycleTransport φ fZ ω₀, cocycleTransport_isAdmissible φ fZ hω₀,
      ⟨Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω₀)⟩⟩
  · right; left
    exact ⟨cocycleTransport φ fZ ω₀, cocycleTransport_isAdmissible φ fZ hω₀,
      ⟨Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω₀)⟩⟩
  · right; right; left
    exact ⟨cocycleTransport φ fZ ω₀, cocycleTransport_isAdmissible φ fZ hω₀,
      ⟨Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω₀)⟩⟩
  · right; right; right
    exact ⟨α, hα, cocycleTransport φ fZ ω₀, cocycleTransport_isAdmissible φ fZ hω₀,
      ⟨Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω₀)⟩⟩

end Ncl2TwoDimExtensions

end Papers.arxiv_2406_04036
