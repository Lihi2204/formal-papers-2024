module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core 4D Real Superspace Infrastructure for Backhouse's Classification

This module builds the canonical four-dimensional real superspace carrier `Fin 4 → ℝ` together with
its standard basis `stdBasis4` (`e1`, `e2`, `e3`, `e4`), explicit coordinate constructor `vec4`,
coordinate evaluation helpers (`fin4_cases`, `zero4_apply`, `add4_apply`, `sub4_apply`,
`neg4_apply`, `smul4_apply`), coordinate `ZMod 2`-gradings `coordGrading` (specializing to
superdimensions `2|2`, `3|1`, and `1|3`), and structure-constant constructors for four-dimensional
real Lie superalgebras (`bilinOfTable`, `skewTable`, `mkLieSuper4`, and `mkLieSuper4OfUpperEq`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Standard basis and explicit coordinate vectors on `Fin 4 → ℝ` -/

/-- Explicit four-coordinate vector constructor on `Fin 4 → ℝ`. -/
@[expose] def vec4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Definitional characterization of `vec4`. -/
theorem vec4_def (a b c d : ℝ) : vec4 a b c d = ![a, b, c, d] := by
  funext k; fin_cases k <;> rfl

/-- Coordinate `0` of `vec4`. -/
@[simp] theorem vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := by rfl

/-- Coordinate `1` of `vec4`. -/
@[simp] theorem vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := by rfl

/-- Coordinate `2` of `vec4`. -/
@[simp] theorem vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := by rfl

/-- Coordinate `3` of `vec4`. -/
@[simp] theorem vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := by rfl

/-- Exhaustive case split on `Fin 4` producing literal numerals `0`, `1`, `2`, `3`. -/
theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

/-- Coordinate evaluation of zero in `Fin 4 → ℝ`. -/
theorem zero4_apply (k : Fin 4) : (0 : Fin 4 → ℝ) k = 0 := by rfl

/-- Coordinate evaluation of vector addition in `Fin 4 → ℝ`. -/
theorem add4_apply (u v : Fin 4 → ℝ) (k : Fin 4) : (u + v) k = u k + v k := by rfl

/-- Coordinate evaluation of vector subtraction in `Fin 4 → ℝ`. -/
theorem sub4_apply (u v : Fin 4 → ℝ) (k : Fin 4) : (u - v) k = u k - v k := by rfl

/-- Coordinate evaluation of vector negation in `Fin 4 → ℝ`. -/
theorem neg4_apply (u : Fin 4 → ℝ) (k : Fin 4) : (-u) k = -(u k) := by rfl

/-- Coordinate evaluation of scalar multiplication in `Fin 4 → ℝ`. -/
theorem smul4_apply (c : ℝ) (u : Fin 4 → ℝ) (k : Fin 4) : (c • u) k = c * u k := by rfl

/-- First standard basis vector `e₁` of `Fin 4 → ℝ`. -/
def e1 : Fin 4 → ℝ := Pi.single 0 1

/-- Second standard basis vector `e₂` of `Fin 4 → ℝ`. -/
def e2 : Fin 4 → ℝ := Pi.single 1 1

/-- Third standard basis vector `e₃` of `Fin 4 → ℝ`. -/
def e3 : Fin 4 → ℝ := Pi.single 2 1

/-- Fourth standard basis vector `e₄` of `Fin 4 → ℝ`. -/
def e4 : Fin 4 → ℝ := Pi.single 3 1

/-- Definitional characterization of `e1`. -/
theorem e1_def : e1 = Pi.single 0 1 := by rfl

/-- Definitional characterization of `e2`. -/
theorem e2_def : e2 = Pi.single 1 1 := by rfl

/-- Definitional characterization of `e3`. -/
theorem e3_def : e3 = Pi.single 2 1 := by rfl

/-- Definitional characterization of `e4`. -/
theorem e4_def : e4 = Pi.single 3 1 := by rfl

/-- Coordinate evaluation of `e1`. -/
@[simp] theorem e1_apply (k : Fin 4) : e1 k = if k = 0 then 1 else 0 := by
  simp [e1_def, Pi.single_apply]

/-- Coordinate evaluation of `e2`. -/
@[simp] theorem e2_apply (k : Fin 4) : e2 k = if k = 1 then 1 else 0 := by
  simp [e2_def, Pi.single_apply]

/-- Coordinate evaluation of `e3`. -/
@[simp] theorem e3_apply (k : Fin 4) : e3 k = if k = 2 then 1 else 0 := by
  simp [e3_def, Pi.single_apply]

/-- Coordinate evaluation of `e4`. -/
@[simp] theorem e4_apply (k : Fin 4) : e4 k = if k = 3 then 1 else 0 := by
  simp [e4_def, Pi.single_apply]

/-- Standard `ℝ`-basis `(e₁, e₂, e₃, e₄)` of `Fin 4 → ℝ`. -/
noncomputable def stdBasis4 : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Pi.basisFun ℝ (Fin 4)

/-- Definitional characterization of `stdBasis4`. -/
theorem stdBasis4_def : stdBasis4 = Pi.basisFun ℝ (Fin 4) := by rfl

/-- Coordinate evaluation of `stdBasis4 i`. -/
@[simp] theorem stdBasis4_apply (i k : Fin 4) : stdBasis4 i k = if k = i then 1 else 0 := by
  simp [stdBasis4_def, Pi.basisFun_apply, Pi.single_apply]

/-- Representation of a vector in `stdBasis4` is coordinate evaluation. -/
@[simp] theorem stdBasis4_repr (x : Fin 4 → ℝ) (i : Fin 4) : stdBasis4.repr x i = x i := by
  simp [stdBasis4_def]

/-- `stdBasis4 0` is `e1`. -/
@[simp] theorem stdBasis4_zero : stdBasis4 0 = e1 := by funext k; simp

/-- `stdBasis4 1` is `e2`. -/
@[simp] theorem stdBasis4_one : stdBasis4 1 = e2 := by funext k; simp

/-- `stdBasis4 2` is `e3`. -/
@[simp] theorem stdBasis4_two : stdBasis4 2 = e3 := by funext k; simp

/-- `stdBasis4 3` is `e4`. -/
@[simp] theorem stdBasis4_three : stdBasis4 3 = e4 := by funext k; simp

/-- Expansion of a vector `x : Fin 4 → ℝ` in the basis `e1, e2, e3, e4`. -/
theorem vec4_eq_sum_e (x : Fin 4 → ℝ) :
    x = x 0 • e1 + x 1 • e2 + x 2 • e3 + x 3 • e4 := by
  funext k; fin_cases k <;> simp

/-! ### Parity profiles and coordinate `ZMod 2`-gradings -/

/-- Parity profile for superdimension `2|2` (`e₁, e₂` even; `e₃, e₄` odd). -/
def par22 : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

/-- Parity profile for superdimension `3|1` (`e₁, e₂, e₃` even; `e₄` odd). -/
def par31 : Fin 4 → ZMod 2 := ![0, 0, 0, 1]

/-- Parity profile for superdimension `1|3` (`e₁` even; `e₂, e₃, e₄` odd). -/
def par13 : Fin 4 → ZMod 2 := ![0, 1, 1, 1]

/-- Definitional characterization of `par22`. -/
theorem par22_def : par22 = ![0, 0, 1, 1] := by rfl

/-- Definitional characterization of `par31`. -/
theorem par31_def : par31 = ![0, 0, 0, 1] := by rfl

/-- Definitional characterization of `par13`. -/
theorem par13_def : par13 = ![0, 1, 1, 1] := by rfl

@[simp] theorem par22_zero : par22 0 = 0 := by rfl
@[simp] theorem par22_one : par22 1 = 0 := by rfl
@[simp] theorem par22_two : par22 2 = 1 := by rfl
@[simp] theorem par22_three : par22 3 = 1 := by rfl
@[simp] theorem par31_zero : par31 0 = 0 := by rfl
@[simp] theorem par31_one : par31 1 = 0 := by rfl
@[simp] theorem par31_two : par31 2 = 0 := by rfl
@[simp] theorem par31_three : par31 3 = 1 := by rfl
@[simp] theorem par13_zero : par13 0 = 0 := by rfl
@[simp] theorem par13_one : par13 1 = 1 := by rfl
@[simp] theorem par13_two : par13 2 = 1 := by rfl
@[simp] theorem par13_three : par13 3 = 1 := by rfl

/-- Coordinate `ZMod 2`-grading on `Fin 4 → ℝ` determined by a parity profile `p`. -/
def coordGrading (p : Fin 4 → ZMod 2) (i : ZMod 2) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | ∀ k : Fin 4, p k ≠ i → x k = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := rfl
  smul_mem' r {x} hx k hk := by simp [hx k hk]

/-- Membership criterion for `coordGrading p i`. -/
@[simp] theorem mem_coordGrading_iff {p : Fin 4 → ZMod 2} {i : ZMod 2} {x : Fin 4 → ℝ} :
    x ∈ coordGrading p i ↔ ∀ k : Fin 4, p k ≠ i → x k = 0 := by rfl

/-- Computable internal `DirectSum.Decomposition` for `coordGrading p`. -/
instance instDecompositionCoordGrading (p : Fin 4 → ZMod 2) :
    DirectSum.Decomposition (coordGrading p) :=
  let mkProj (i : ZMod 2) : (Fin 4 → ℝ) →ₗ[ℝ] ↥(coordGrading p i) :=
    { toFun := fun x ↦ ⟨fun k ↦ if p k = i then x k else 0,
        mem_coordGrading_iff.mpr fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun k ↦ by
        change (if p k = i then (x + y) k else 0) =
          (if p k = i then x k else 0) + (if p k = i then y k else 0)
        split_ifs <;> simp
      map_smul' := fun r x ↦ Subtype.ext <| funext fun k ↦ by
        change (if p k = i then (r • x) k else 0) = r • (if p k = i then x k else 0)
        split_ifs <;> simp }
  DirectSum.Decomposition.ofLinearMap (coordGrading p)
    ((DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(coordGrading p i)) 0).comp (mkProj 0) +
      (DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(coordGrading p i)) 1).comp (mkProj 1))
    (LinearMap.ext fun x ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply, mkProj, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.add_apply]
      rcases eq_zero_or_eq_one (p k) with h | h <;> simp [h])
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : mkProj 0 (y : Fin 4 → ℝ) = y := Subtype.ext <| funext fun k ↦ by
          change (if p k = 0 then (y : Fin 4 → ℝ) k else 0) = (y : Fin 4 → ℝ) k
          split_ifs with hk
          · rfl
          · exact (y.2 k hk).symm
        have h1 : mkProj 1 (y : Fin 4 → ℝ) = 0 := Subtype.ext <| funext fun k ↦ by
          change (if p k = 1 then (y : Fin 4 → ℝ) k else 0) = 0
          split_ifs with hk
          · exact y.2 k (by rw [hk]; decide)
          · rfl
        rw [h0, h1, map_zero, add_zero]
      · have h0 : mkProj 0 (y : Fin 4 → ℝ) = 0 := Subtype.ext <| funext fun k ↦ by
          change (if p k = 0 then (y : Fin 4 → ℝ) k else 0) = 0
          split_ifs with hk
          · exact y.2 k (by rw [hk]; decide)
          · rfl
        have h1 : mkProj 1 (y : Fin 4 → ℝ) = y := Subtype.ext <| funext fun k ↦ by
          change (if p k = 1 then (y : Fin 4 → ℝ) k else 0) = (y : Fin 4 → ℝ) k
          split_ifs with hk
          · rfl
          · exact (y.2 k hk).symm
        rw [h0, h1, map_zero, zero_add])

/-- Coordinate evaluation of the homogeneous projection `Superalgebra.proj (coordGrading p) i`. -/
@[simp] theorem proj_coordGrading_apply (p : Fin 4 → ZMod 2) (i : ZMod 2)
    (x : Fin 4 → ℝ) (k : Fin 4) :
    Superalgebra.proj (coordGrading p) i x k = if p k = i then x k else 0 := by
  let x₀ : Fin 4 → ℝ := fun j ↦ if p j = 0 then x j else 0
  let x₁ : Fin 4 → ℝ := fun j ↦ if p j = 1 then x j else 0
  have hx : x₀ + x₁ = x := funext fun j ↦ by
    change (if p j = 0 then x j else 0) + (if p j = 1 then x j else 0) = x j
    rcases eq_zero_or_eq_one (p j) with h | h <;> simp [h]
  have h0 : x₀ ∈ coordGrading p 0 := fun j hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hj)
  have h1 : x₁ ∈ coordGrading p 1 := fun j hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hj)
  have hproj : Superalgebra.proj (coordGrading p) i x = fun j ↦ if p j = i then x j else 0 := by
    conv_lhs => rw [← hx]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
    · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]
  exact congrFun hproj k

/-- Each standard basis vector `stdBasis4 k` is homogeneous of degree `p k`. -/
theorem stdBasis4_mem_coordGrading (p : Fin 4 → ZMod 2) (k : Fin 4) :
    stdBasis4 k ∈ coordGrading p (p k) := fun j hj ↦ by
  rw [stdBasis4_apply]; exact ite_eq_right_iff.mpr fun hjk ↦ absurd (congrArg p hjk) hj

private def coordGradingEquiv (p : Fin 4 → ZMod 2) (i : ZMod 2) :
    ↥(coordGrading p i) ≃ₗ[ℝ] ({k : Fin 4 // p k = i} → ℝ) where
  toFun x k := (x : Fin 4 → ℝ) k.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun k ↦ if h : p k = i then f ⟨k, h⟩ else 0,
    fun k hk ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
  left_inv x := Subtype.ext <| funext fun k ↦ by
    by_cases h : p k = i <;> simp [h, x.2 k]
  right_inv f := funext fun ⟨k, hk⟩ ↦ by simp [hk]

/-- Dimension of the `i`-th homogeneous summand of `coordGrading p`. -/
theorem finrank_coordGrading (p : Fin 4 → ZMod 2) (i : ZMod 2) :
    Module.finrank ℝ (coordGrading p i) = Fintype.card {k : Fin 4 // p k = i} := by
  rw [(coordGradingEquiv p i).finrank_eq, Module.finrank_pi]

/-- Dimension of the even part of `coordGrading p`. -/
theorem finrank_coordGrading_zero (p : Fin 4 → ZMod 2) :
    Module.finrank ℝ (coordGrading p 0) = Fintype.card {k : Fin 4 // p k = 0} :=
  finrank_coordGrading p 0

/-- Dimension of the odd part of `coordGrading p`. -/
theorem finrank_coordGrading_one (p : Fin 4 → ZMod 2) :
    Module.finrank ℝ (coordGrading p 1) = Fintype.card {k : Fin 4 // p k = 1} :=
  finrank_coordGrading p 1

/-! ### Concrete gradings of superdimensions `2|2`, `3|1`, and `1|3` -/

/-- The `2|2`-grading on `Fin 4 → ℝ` (`e₁, e₂` even; `e₃, e₄` odd). -/
abbrev grading22 : ZMod 2 → Submodule ℝ (Fin 4 → ℝ) := coordGrading par22

/-- The `3|1`-grading on `Fin 4 → ℝ` (`e₁, e₂, e₃` even; `e₄` odd). -/
abbrev grading31 : ZMod 2 → Submodule ℝ (Fin 4 → ℝ) := coordGrading par31

/-- The `1|3`-grading on `Fin 4 → ℝ` (`e₁` even; `e₂, e₃, e₄` odd). -/
abbrev grading13 : ZMod 2 → Submodule ℝ (Fin 4 → ℝ) := coordGrading par13

/-- Membership criterion for the even part of `grading22`. -/
theorem mem_grading22_zero_iff {x : Fin 4 → ℝ} : x ∈ grading22 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ ⟨h 2 (by decide), h 3 (by decide)⟩,
    fun ⟨h2, h3⟩ k hk ↦ by fin_cases k <;> simp_all⟩

/-- Membership criterion for the odd part of `grading22`. -/
theorem mem_grading22_one_iff {x : Fin 4 → ℝ} : x ∈ grading22 1 ↔ x 0 = 0 ∧ x 1 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩,
    fun ⟨h0, h1⟩ k hk ↦ by fin_cases k <;> simp_all⟩

/-- Membership criterion for the even part of `grading31`. -/
theorem mem_grading31_zero_iff {x : Fin 4 → ℝ} : x ∈ grading31 0 ↔ x 3 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ h 3 (by decide), fun h3 k hk ↦ by fin_cases k <;> simp_all⟩

/-- Membership criterion for the odd part of `grading31`. -/
theorem mem_grading31_one_iff {x : Fin 4 → ℝ} :
    x ∈ grading31 1 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩,
    fun ⟨h0, h1, h2⟩ k hk ↦ by fin_cases k <;> simp_all⟩

/-- Membership criterion for the even part of `grading13`. -/
theorem mem_grading13_zero_iff {x : Fin 4 → ℝ} :
    x ∈ grading13 0 ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
    fun ⟨h1, h2, h3⟩ k hk ↦ by fin_cases k <;> simp_all⟩

/-- Membership criterion for the odd part of `grading13`. -/
theorem mem_grading13_one_iff {x : Fin 4 → ℝ} : x ∈ grading13 1 ↔ x 0 = 0 := by
  simp only [mem_coordGrading_iff]
  exact ⟨fun h ↦ h 0 (by decide), fun h0 k hk ↦ by fin_cases k <;> simp_all⟩

theorem e1_mem_grading22 : e1 ∈ grading22 0 := mem_grading22_zero_iff.mpr ⟨by simp, by simp⟩
theorem e2_mem_grading22 : e2 ∈ grading22 0 := mem_grading22_zero_iff.mpr ⟨by simp, by simp⟩
theorem e3_mem_grading22 : e3 ∈ grading22 1 := mem_grading22_one_iff.mpr ⟨by simp, by simp⟩
theorem e4_mem_grading22 : e4 ∈ grading22 1 := mem_grading22_one_iff.mpr ⟨by simp, by simp⟩
theorem e1_mem_grading31 : e1 ∈ grading31 0 := mem_grading31_zero_iff.mpr (by simp)
theorem e2_mem_grading31 : e2 ∈ grading31 0 := mem_grading31_zero_iff.mpr (by simp)
theorem e3_mem_grading31 : e3 ∈ grading31 0 := mem_grading31_zero_iff.mpr (by simp)
theorem e4_mem_grading31 : e4 ∈ grading31 1 :=
  mem_grading31_one_iff.mpr ⟨by simp, by simp, by simp⟩
theorem e1_mem_grading13 : e1 ∈ grading13 0 :=
  mem_grading13_zero_iff.mpr ⟨by simp, by simp, by simp⟩
theorem e2_mem_grading13 : e2 ∈ grading13 1 := mem_grading13_one_iff.mpr (by simp)
theorem e3_mem_grading13 : e3 ∈ grading13 1 := mem_grading13_one_iff.mpr (by simp)
theorem e4_mem_grading13 : e4 ∈ grading13 1 := mem_grading13_one_iff.mpr (by simp)

theorem finrank_grading22_zero : Module.finrank ℝ (grading22 0) = 2 := by
  rw [finrank_coordGrading_zero]; decide
theorem finrank_grading22_one : Module.finrank ℝ (grading22 1) = 2 := by
  rw [finrank_coordGrading_one]; decide
theorem finrank_grading31_zero : Module.finrank ℝ (grading31 0) = 3 := by
  rw [finrank_coordGrading_zero]; decide
theorem finrank_grading31_one : Module.finrank ℝ (grading31 1) = 1 := by
  rw [finrank_coordGrading_one]; decide
theorem finrank_grading13_zero : Module.finrank ℝ (grading13 0) = 1 := by
  rw [finrank_coordGrading_zero]; decide
theorem finrank_grading13_one : Module.finrank ℝ (grading13 1) = 3 := by
  rw [finrank_coordGrading_one]; decide

/-! ### Bilinear maps and Lie superalgebras from structure constants -/

/-- `ℝ`-bilinear map on `Fin 4 → ℝ` defined by a structure-constant table `c i j k`. -/
def bilinOfTable (c : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x :=
    { toFun := fun y k ↦ ∑ i : Fin 4, ∑ j : Fin 4, x i * y j * c i j k
      map_add' := fun y z ↦ funext fun k ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r y ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' x y := LinearMap.ext fun z ↦ funext fun k ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' r x := LinearMap.ext fun z ↦ funext fun k ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate evaluation of `bilinOfTable c`. -/
@[simp] theorem bilinOfTable_apply (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x y : Fin 4 → ℝ) (k : Fin 4) :
    bilinOfTable c x y k = ∑ i : Fin 4, ∑ j : Fin 4, x i * y j * c i j k := by rfl

/-- Evaluation of `bilinOfTable c` on standard basis vectors recovers `c i j`. -/
@[simp] theorem bilinOfTable_stdBasis4 (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    bilinOfTable c (stdBasis4 i) (stdBasis4 j) = c i j := by
  funext k; rw [bilinOfTable_apply]
  have h1 : ∀ a : Fin 4, (∑ b : Fin 4, stdBasis4 i a * stdBasis4 j b * c a b k) =
      if a = i then c i j k else 0 := fun a ↦ by
    rw [Finset.sum_eq_single j]
    · simp only [stdBasis4_apply, ↓reduceIte, mul_one]; split_ifs with ha <;> simp [ha]
    · intro b _ hbj; simp [stdBasis4_apply, hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [h1]; simp

private theorem koszulSign_zsmul_real (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem bilinOfTable_mem_grading (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrad : ∀ i j k, c i j k ≠ 0 → p i + p j = p k)
    {a b : ZMod 2} {x y : Fin 4 → ℝ} (hx : x ∈ coordGrading p a) (hy : y ∈ coordGrading p b) :
    bilinOfTable c x y ∈ coordGrading p (a + b) := fun k hk ↦ by
  rw [bilinOfTable_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : p i = a
  · by_cases hj : p j = b
    · have hcij : c i j k = 0 := by
        by_contra hne; exact hk (by rw [← hgrad i j k hne, hi, hj])
      simp [hcij]
    · simp [hy j hj]
  · simp [hx i hi]

private theorem bilinOfTable_skew (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hskew : ∀ i j k, c i j k = -((koszulSign (p i) (p j) : ℤ) : ℝ) * c j i k)
    {a b : ZMod 2} {x y : Fin 4 → ℝ} (hx : x ∈ coordGrading p a) (hy : y ∈ coordGrading p b) :
    bilinOfTable c x y = -(koszulSign a b • bilinOfTable c y x) := by
  funext k
  rw [Pi.neg_apply, Pi.smul_apply, koszulSign_zsmul_real, bilinOfTable_apply, bilinOfTable_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i = a
  · by_cases hj : p j = b
    · rw [hskew i j k, hi, hj]; ring
    · rw [hy j hj]; ring
  · rw [hx i hi]; ring

private theorem bilinOfTable_jacobi (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hjac : ∀ i j k l,
      ∑ m : Fin 4, c j k m * c i m l =
        ∑ m : Fin 4, c i j m * c m k l +
          ((koszulSign (p i) (p j) : ℤ) : ℝ) * ∑ m : Fin 4, c i k m * c j m l)
    {a b : ZMod 2} {x y : Fin 4 → ℝ} (z : Fin 4 → ℝ)
    (hx : x ∈ coordGrading p a) (hy : y ∈ coordGrading p b) :
    bilinOfTable c x (bilinOfTable c y z) =
      bilinOfTable c (bilinOfTable c x y) z +
        koszulSign a b • bilinOfTable c y (bilinOfTable c x z) := by
  funext l
  rw [Pi.add_apply, Pi.smul_apply, koszulSign_zsmul_real]; simp only [bilinOfTable_apply]
  have expL : ∀ u v w : Fin 4 → ℝ,
      (∑ i, ∑ m, u i * (∑ j, ∑ k, v j * w k * c j k m) * c i m l) =
        ∑ i, ∑ j, ∑ k, u i * v j * w k * (∑ m, c j k m * c i m l) := fun u v w ↦ by
    trans ∑ i, ∑ m, ∑ j, ∑ k, u i * v j * w k * (c j k m * c i m l)
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
  have expR :
      (∑ m, ∑ k, (∑ i, ∑ j, x i * y j * c i j m) * z k * c m k l) =
        ∑ i, ∑ j, ∑ k, x i * y j * z k * (∑ m, c i j m * c m k l) := by
    trans ∑ m, ∑ k, ∑ i, ∑ j, x i * y j * z k * (c i j m * c m k l)
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_comm]
      trans ∑ k, ∑ i, ∑ j, ∑ m, x i * y j * z k * (c i j m * c m k l)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
  rw [expL x y z, expR, expL y x z]
  have swapYX :
      (∑ j, ∑ i, ∑ k, y j * x i * z k * (∑ m, c i k m * c j m l)) =
        ∑ i, ∑ j, ∑ k, x i * y j * z k * (∑ m, c i k m * c j m l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [swapYX, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hi : p i = a
  · by_cases hj : p j = b
    · rw [hjac i j k l, hi, hj]; ring
    · simp [hy j hj]
  · simp [hx i hi]

/-- Construct a `LieSuperalgebra ℝ (coordGrading p)` from a structure-constant table `c`
satisfying grading compatibility, graded skew-symmetry, and the graded Jacobi identity. -/
@[instance_reducible]
def mkLieSuper4 (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrad : ∀ i j k, c i j k ≠ 0 → p i + p j = p k)
    (hskew : ∀ i j k, c i j k = -((koszulSign (p i) (p j) : ℤ) : ℝ) * c j i k)
    (hjac : ∀ i j k l,
      ∑ m : Fin 4, c j k m * c i m l =
        ∑ m : Fin 4, c i j m * c m k l +
          ((koszulSign (p i) (p j) : ℤ) : ℝ) * ∑ m : Fin 4, c i k m * c j m l) :
    LieSuperalgebra ℝ (coordGrading p) where
  bracket := bilinOfTable c
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ bilinOfTable_mem_grading p c hgrad hx hy
  bracket_skew := fun {_ _ _ _} hx hy ↦ bilinOfTable_skew p c hskew hx hy
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ bilinOfTable_jacobi p c hjac z hx hy

/-- Definitional bracket equality for `mkLieSuper4`. -/
theorem mkLieSuper4_bracket_def (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrad hskew hjac) : (mkLieSuper4 p c hgrad hskew hjac).bracket = bilinOfTable c := by rfl

/-- Evaluation of the bracket of `mkLieSuper4`. -/
@[simp] theorem mkLieSuper4_bracket_apply (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrad hskew hjac) (x y : Fin 4 → ℝ) :
    (mkLieSuper4 p c hgrad hskew hjac).bracket x y = bilinOfTable c x y := by rfl

/-- Basis evaluation of the bracket of `mkLieSuper4`. -/
theorem mkLieSuper4_bracket_stdBasis4 (p : Fin 4 → ZMod 2) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgrad hskew hjac) (i j : Fin 4) :
    (mkLieSuper4 p c hgrad hskew hjac).bracket (stdBasis4 i) (stdBasis4 j) = c i j := by
  rw [mkLieSuper4_bracket_def]; exact bilinOfTable_stdBasis4 c i j

/-- Graded skew-symmetrization of an upper-triangular structure-constant table `upper`:
entries with `i < j` are copied directly, diagonal entries `i = j` are kept only when `p i = 1`,
and entries with `j < i` are determined by graded skew-symmetry. -/
def skewTable (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k ↦
    if i < j then upper i j k
    else if i = j then if p i = 1 then upper i i k else 0
    else -((koszulSign (p i) (p j) : ℤ) : ℝ) * upper j i k

/-- Evaluation of `skewTable` above the diagonal. -/
theorem skewTable_apply_lt (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    {i j : Fin 4} (h : i < j) (k : Fin 4) :
    skewTable p upper i j k = upper i j k := by simp [skewTable, h]

/-- Evaluation of `skewTable` on the diagonal. -/
theorem skewTable_apply_eq (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i k : Fin 4) :
    skewTable p upper i i k = if p i = 1 then upper i i k else 0 := by simp [skewTable]

/-- Evaluation of `skewTable` below the diagonal. -/
theorem skewTable_apply_gt (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    {i j : Fin 4} (h : j < i) (k : Fin 4) :
    skewTable p upper i j k = -((koszulSign (p i) (p j) : ℤ) : ℝ) * upper j i k := by
  simp [skewTable, not_lt_of_gt h, ne_of_gt h]

/-- `skewTable p upper` automatically satisfies graded skew-symmetry. -/
theorem skewTable_skew (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k : Fin 4) :
    skewTable p upper i j k =
      -((koszulSign (p i) (p j) : ℤ) : ℝ) * skewTable p upper j i k := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewTable_apply_lt p upper hij, skewTable_apply_gt p upper hij, koszulSign_comm (p j) (p i)]
    rcases eq_zero_or_eq_one (p i) with hi | hi <;>
      rcases eq_zero_or_eq_one (p j) with hj | hj <;> simp [hi, hj]
  · rw [skewTable_apply_eq]; rcases eq_zero_or_eq_one (p i) with hi | hi <;> simp [hi]
  · rw [skewTable_apply_gt p upper hji, skewTable_apply_lt p upper hji]

/-- Grading compatibility for `skewTable p upper` follows from the upper triangle `i ≤ j`. -/
theorem skewTable_grad (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : ∀ i j k, i ≤ j → upper i j k ≠ 0 → p i + p j = p k) :
    ∀ i j k, skewTable p upper i j k ≠ 0 → p i + p j = p k := by
  intro i j k hne
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewTable_apply_lt p upper hij] at hne; exact h i j k (le_of_lt hij) hne
  · rw [skewTable_apply_eq] at hne
    split_ifs at hne with hi
    · exact h i i k le_rfl hne
    · exact absurd rfl hne
  · rw [skewTable_apply_gt p upper hji] at hne
    rw [add_comm]; exact h j i k (le_of_lt hji) (right_ne_zero_of_mul hne)

/-- Upper-triangular bracket table for superdimension `2|2` given the eight independent pairs
`[e₁,e₂]`, `[e₁,e₃]`, `[e₁,e₄]`, `[e₂,e₃]`, `[e₂,e₄]`, `[e₃,e₃]`, `[e₃,e₄]`, `[e₄,e₄]`. -/
def mkUpper22 (u01 u02 u03 u12 u13 u22 u23 u33 : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1 => u01 | 0, 2 => u02 | 0, 3 => u03
  | 1, 2 => u12 | 1, 3 => u13
  | 2, 2 => u22 | 2, 3 => u23 | 3, 3 => u33
  | _, _ => 0

/-- Upper-triangular bracket table for superdimension `3|1` given the seven independent pairs
`[e₁,e₂]`, `[e₁,e₃]`, `[e₁,e₄]`, `[e₂,e₃]`, `[e₂,e₄]`, `[e₃,e₄]`, `[e₄,e₄]`. -/
def mkUpper31 (u01 u02 u03 u12 u13 u23 u33 : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1 => u01 | 0, 2 => u02 | 0, 3 => u03
  | 1, 2 => u12 | 1, 3 => u13 | 2, 3 => u23 | 3, 3 => u33
  | _, _ => 0

/-- Upper-triangular bracket table for superdimension `1|3` given the nine independent pairs
`[e₁,e₂]`, `[e₁,e₃]`, `[e₁,e₄]`, `[e₂,e₂]`, `[e₂,e₃]`, `[e₂,e₄]`, `[e₃,e₃]`, `[e₃,e₄]`,
and `[e₄,e₄]`. -/
def mkUpper13 (u01 u02 u03 u11 u12 u13 u22 u23 u33 : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1 => u01 | 0, 2 => u02 | 0, 3 => u03
  | 1, 1 => u11 | 1, 2 => u12 | 1, 3 => u13
  | 2, 2 => u22 | 2, 3 => u23 | 3, 3 => u33
  | _, _ => 0

/-- Explicit 8-term coordinate expansion of `bilinOfTable (skewTable par22 (mkUpper22 ...))`. -/
theorem bilinOfTable_skewTable_mkUpper22 (u01 u02 u03 u12 u13 u22 u23 u33 x y : Fin 4 → ℝ)
    (k : Fin 4) :
    bilinOfTable (skewTable par22 (mkUpper22 u01 u02 u03 u12 u13 u22 u23 u33)) x y k =
      (x 0 * y 1 - x 1 * y 0) * u01 k + (x 0 * y 2 - x 2 * y 0) * u02 k +
      (x 0 * y 3 - x 3 * y 0) * u03 k + (x 1 * y 2 - x 2 * y 1) * u12 k +
      (x 1 * y 3 - x 3 * y 1) * u13 k + (x 2 * y 2) * u22 k +
      (x 2 * y 3 + x 3 * y 2) * u23 k + (x 3 * y 3) * u33 k := by
  simp only [bilinOfTable_apply, Fin.sum_univ_four, skewTable, mkUpper22, par22_zero, par22_one,
    par22_two, par22_three, coe_koszulSign]
  norm_num; ring

/-- Explicit 7-term coordinate expansion of `bilinOfTable (skewTable par31 (mkUpper31 ...))`. -/
theorem bilinOfTable_skewTable_mkUpper31 (u01 u02 u03 u12 u13 u23 u33 x y : Fin 4 → ℝ)
    (k : Fin 4) :
    bilinOfTable (skewTable par31 (mkUpper31 u01 u02 u03 u12 u13 u23 u33)) x y k =
      (x 0 * y 1 - x 1 * y 0) * u01 k + (x 0 * y 2 - x 2 * y 0) * u02 k +
      (x 0 * y 3 - x 3 * y 0) * u03 k + (x 1 * y 2 - x 2 * y 1) * u12 k +
      (x 1 * y 3 - x 3 * y 1) * u13 k + (x 2 * y 3 - x 3 * y 2) * u23 k +
      (x 3 * y 3) * u33 k := by
  simp only [bilinOfTable_apply, Fin.sum_univ_four, skewTable, mkUpper31, par31_zero, par31_one,
    par31_two, par31_three, coe_koszulSign]
  norm_num; ring

/-- Explicit 9-term coordinate expansion of `bilinOfTable (skewTable par13 (mkUpper13 ...))`. -/
theorem bilinOfTable_skewTable_mkUpper13 (u01 u02 u03 u11 u12 u13 u22 u23 u33 x y : Fin 4 → ℝ)
    (k : Fin 4) :
    bilinOfTable (skewTable par13 (mkUpper13 u01 u02 u03 u11 u12 u13 u22 u23 u33)) x y k =
      (x 0 * y 1 - x 1 * y 0) * u01 k + (x 0 * y 2 - x 2 * y 0) * u02 k +
      (x 0 * y 3 - x 3 * y 0) * u03 k + (x 1 * y 1) * u11 k +
      (x 1 * y 2 + x 2 * y 1) * u12 k + (x 1 * y 3 + x 3 * y 1) * u13 k +
      (x 2 * y 2) * u22 k + (x 2 * y 3 + x 3 * y 2) * u23 k + (x 3 * y 3) * u33 k := by
  simp only [bilinOfTable_apply, Fin.sum_univ_four, skewTable, mkUpper13, par13_zero, par13_one,
    par13_two, par13_three, coe_koszulSign]
  norm_num; ring

/-- Construct a `LieSuperalgebra ℝ (coordGrading p)` from an upper-triangular structure-constant
table `upper` and a closed-form bracket formula `F` proved equivalent to `bilinOfTable` of
`skewTable p upper`. Graded skew-symmetry is discharged automatically, while grading preservation
and the graded Jacobi identity are verified directly on `F`. -/
@[instance_reducible]
def mkLieSuper4OfUpperEq (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hF : ∀ x y k, bilinOfTable (skewTable p upper) x y k = F x y k)
    (hgrad : ∀ i j : ZMod 2, ∀ x y : Fin 4 → ℝ,
      x ∈ coordGrading p i → y ∈ coordGrading p j → F x y ∈ coordGrading p (i + j))
    (hjac : ∀ i j : ZMod 2, ∀ x y z : Fin 4 → ℝ,
      x ∈ coordGrading p i → y ∈ coordGrading p j →
      ∀ k : Fin 4, F x (F y z) k =
        F (F x y) z k + ((koszulSign i j : ℤ) : ℝ) * F y (F x z) k) :
    LieSuperalgebra ℝ (coordGrading p) where
  bracket := bilinOfTable (skewTable p upper)
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    have hEq : bilinOfTable (skewTable p upper) x y = F x y := funext (hF x y)
    rw [hEq]; exact hgrad i j x y hx hy
  bracket_skew := fun {_ _ _ _} hx hy ↦
    bilinOfTable_skew p (skewTable p upper) (skewTable_skew p upper) hx hy
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ by
    have hEq : ∀ u v, bilinOfTable (skewTable p upper) u v = F u v := fun u v ↦ funext (hF u v)
    simp only [hEq]; funext k
    rw [Pi.add_apply, Pi.smul_apply, koszulSign_zsmul_real]
    exact hjac _ _ _ _ z hx hy k

/-- Evaluation of the bracket built by `mkLieSuper4OfUpperEq` yields the closed-form formula `F`. -/
theorem mkLieSuper4OfUpperEq_bracket (p : Fin 4 → ZMod 2) (upper : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) (hF hgrad hjac) (x y : Fin 4 → ℝ) :
    (mkLieSuper4OfUpperEq p upper F hF hgrad hjac).bracket x y = F x y := by
  exact funext (hF x y)

end Papers.arxiv_2410_01520
