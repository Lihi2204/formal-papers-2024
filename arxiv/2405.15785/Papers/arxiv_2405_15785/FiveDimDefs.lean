module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. El bourkadi, M. W. Mansouri,
   "Cosymplectic Jacobi-Jordan Algebras", arXiv:2405.15785, https://arxiv.org/abs/2405.15785.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15785/README.md.
-/

public import Papers.arxiv_2405_15785.Defs
public import PaperLib.Algebra.NonAssociative.JacobiJordan.LowDimSymplectic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Five-Dimensional Models and Endomorphism Normal Forms for Cosymplectic JJ-Algebras

Concrete 5-dimensional cosymplectic Jacobi–Jordan algebras `J51`, `J52`, `J53`, `J50`, pairwise
non-isomorphism of `J51`, `J52`, `J53`, the corrected `J50 ≃ J52` isomorphism vs. literal `Φ`
counterexample and cosymplectic non-isomorphism, admissible endomorphisms of `H4`, and `D² = 0`
endomorphism normal forms on `K⁴` (`TrivialH4`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_15785

open Module

/-! ### 1. Shared `Fin 5 → K` linear-form and bilinear-form helpers -/

private def fin5Alpha {K : Type*} [CommRing K] : Module.Dual K (Fin 5 → K) :=
  ⟨⟨fun u ↦ u 4, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def fin5Bilin {K : Type*} [CommRing K] (c : K) : LinearMap.BilinForm K (Fin 5 → K) :=
  LinearMap.mk₂ K (fun u v ↦ (u 0 * v 3 - u 3 * v 0) + c * (u 1 * v 2 - u 2 * v 1))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

private theorem isAlmostCosymplectic_fin5 {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (e : A ≃ₗ[K] (Fin 5 → K)) {c : K} (hc : c ≠ 0) :
    IsAlmostCosymplectic (fin5Alpha.comp e.toLinearMap)
      ((fin5Bilin c).comp e.toLinearMap e.toLinearMap) := by
  let α := fin5Alpha.comp e.toLinearMap; let ω := (fin5Bilin c).comp e.toLinearMap e.toLinearMap
  have halt : ω.IsAlt := fun u ↦ by
    change (e u 0 * e u 3 - e u 3 * e u 0) + c * (e u 1 * e u 2 - e u 2 * e u 1) = 0; ring
  have hne : α ≠ 0 := fun h0 ↦ by
    simpa [α, fin5Alpha] using LinearMap.congr_fun h0 (e.symm (Pi.single 4 1))
  have hleft : ∀ u : LinearMap.ker α, (∀ y : LinearMap.ker α, ω.restrict _ u y = 0) → u = 0 :=
    fun u hu ↦ Subtype.ext <| e.injective <| funext fun i ↦ by
      have hk (k : Fin 5) (hk : k ≠ 4 := by decide) : ω u.1 (e.symm (Pi.single k 1)) = 0 :=
        hu ⟨e.symm (Pi.single k 1), by simp [α, LinearMap.mem_ker, fin5Alpha, hk]⟩
      simp only [ZeroMemClass.coe_zero, map_zero, Pi.zero_apply]
      have hmz {x : K} (h : c * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left hc
      fin_cases i
      · simpa [ω, fin5Bilin, Pi.single_apply] using hk 3
      · exact hmz (by simpa [ω, fin5Bilin, Pi.single_apply] using hk 2)
      · exact neg_eq_zero.mp (hmz (by simpa [ω, fin5Bilin, Pi.single_apply] using hk 1))
      · exact neg_eq_zero.mp (by simpa [ω, fin5Bilin, Pi.single_apply] using hk 0)
      · simpa [α, fin5Alpha] using LinearMap.mem_ker.mp u.2
  exact ⟨halt, hne, hleft, fun u hu ↦ hleft u fun y ↦
    neg_eq_zero.mp (by change -(ω u.1 y.1) = 0; rw [halt.neg_eq]; exact hu y)⟩

/-! ### 2. Five-dimensional models `J51`, `J52`, `J53`, and `J50` -/

/-- Five-dimensional JJ-algebra `J_{5,1}`: `e₁²=e₂`, `e₁e₃=e₄`, `e₁e₅=e₃`, `e₂e₅=-2e₄`. -/
@[expose] def J51 (K : Type*) : Type _ := Fin 5 → K
namespace J51
variable {K : Type*}
local notation "J" => J51 K
/-- Wrap a `Fin 5 → K` coordinate tuple as an element of `J51 K`. -/
def ofTuple : (Fin 5 → K) ≃ J := Equiv.refl _
/-- Unwrap an element of `J51 K` to its `Fin 5 → K` coordinate tuple. -/
def toTuple : J ≃ (Fin 5 → K) := ofTuple.symm
@[simp, grind =] theorem toTuple_ofTuple (v : Fin 5 → K) : toTuple (ofTuple v) = v := by rfl
@[simp, grind =] theorem ofTuple_toTuple (u : J) : ofTuple u.toTuple = u := by rfl
@[ext] theorem ext {u v : J} (h : u.toTuple = v.toTuple) : u = v := toTuple.injective h
/-- Standard basis vector `eᵢ` of `J51 K` (`0 ≤ i < 5`). -/
def eVec [Zero K] [One K] (i : Fin 5) : J := ofTuple (Pi.single i 1)
@[simp, grind =] theorem toTuple_eVec [Zero K] [One K] (i : Fin 5) :
    (eVec i : J).toTuple = Pi.single i 1 := by rfl
instance instAddCommGroup [AddCommGroup K] : AddCommGroup J :=
  inferInstanceAs (AddCommGroup (Fin 5 → K))
instance instModule [Ring K] : Module K J := inferInstanceAs (Module K (Fin 5 → K))
/-- Linear equivalence `J51 K ≃ₗ[K] (Fin 5 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : J51 K ≃ₗ[K] (Fin 5 → K) :=
  { toEquiv := toTuple, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
@[simp, grind =] theorem toLinearEquiv_apply [CommRing K] (u : J) :
    toLinearEquiv K u = u.toTuple := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply [CommRing K] (v : Fin 5 → K) :
    (toLinearEquiv K).symm v = ofTuple v := by rfl
/-- Canonical 1-form `α = e⁵` on `J51 K`. -/
def stdAlpha5 (K : Type*) [CommRing K] : Module.Dual K (J51 K) :=
  fin5Alpha.comp (toLinearEquiv K).toLinearMap
/-- Canonical 2-form `ω = e¹⁴ + 2e²³` on `J51 K`. -/
def stdOmega5 (K : Type*) [CommRing K] : LinearMap.BilinForm K (J51 K) :=
  (fin5Bilin (2 : K)).comp (toLinearEquiv K).toLinearMap (toLinearEquiv K).toLinearMap
variable [CommRing K]
instance instMul : Mul J := ⟨fun u v ↦ ofTuple ![0, u.toTuple 0 * v.toTuple 0,
  u.toTuple 0 * v.toTuple 4 + u.toTuple 4 * v.toTuple 0, (u.toTuple 0 * v.toTuple 2 +
    u.toTuple 2 * v.toTuple 0) - 2 * (u.toTuple 1 * v.toTuple 4 + u.toTuple 4 * v.toTuple 1), 0]⟩
@[simp, grind =] theorem toTuple_zero : (0 : J).toTuple = 0 := by rfl
@[simp, grind =] theorem toTuple_neg (u : J) : (-u).toTuple = -u.toTuple := by rfl
@[simp, grind =] theorem toTuple_add (u v : J) : (u + v).toTuple = u.toTuple + v.toTuple := by rfl
@[simp, grind =] theorem toTuple_sub (u v : J) : (u - v).toTuple = u.toTuple - v.toTuple := by rfl
@[simp, grind =] theorem toTuple_smul (r : K) (u : J) : (r • u).toTuple = r • u.toTuple := by rfl
@[simp, grind =] theorem toTuple_mul (u v : J) : (u * v).toTuple =
    ![0, u.toTuple 0 * v.toTuple 0, u.toTuple 0 * v.toTuple 4 + u.toTuple 4 * v.toTuple 0,
      (u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0) -
        2 * (u.toTuple 1 * v.toTuple 4 + u.toTuple 4 * v.toTuple 1), 0] := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing J where
  left_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  zero_mul _ := by ext i; fin_cases i <;> simp
  mul_zero _ := by ext i; fin_cases i <;> simp
  mul_comm _ _ := by ext i; fin_cases i <;> simp <;> ring
instance instST : IsScalarTower K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instSC : SMulCommClass K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instJJ : IsJacobiJordan J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring⟩
instance instFiniteDimensional : Module.Finite K J := Module.Finite.equiv (toLinearEquiv K).symm
theorem finrank_eq_five [StrongRankCondition K] : Module.finrank K J = 5 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]
theorem nonabelian [Nontrivial K] : (eVec 0 : J) * eVec 0 ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : J ↦ u.toTuple 1) h
@[simp, grind =] theorem stdAlpha5_apply (u : J) : stdAlpha5 K u = u.toTuple 4 := by rfl
@[simp, grind =] theorem stdOmega5_apply (u v : J) : stdOmega5 K u v =
    (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
end J51

/-- Five-dimensional JJ-algebra `J_{5,2}`: `e₁²=e₂`, `e₁e₃=e₄`, `e₁e₅=e₂`, `e₃e₅=2e₄`. -/
@[expose] def J52 (K : Type*) : Type _ := Fin 5 → K
namespace J52
variable {K : Type*}
local notation "J" => J52 K
/-- Wrap a `Fin 5 → K` coordinate tuple as an element of `J52 K`. -/
def ofTuple : (Fin 5 → K) ≃ J := Equiv.refl _
/-- Unwrap an element of `J52 K` to its `Fin 5 → K` coordinate tuple. -/
def toTuple : J ≃ (Fin 5 → K) := ofTuple.symm
@[simp, grind =] theorem toTuple_ofTuple (v : Fin 5 → K) : toTuple (ofTuple v) = v := by rfl
@[simp, grind =] theorem ofTuple_toTuple (u : J) : ofTuple u.toTuple = u := by rfl
@[ext] theorem ext {u v : J} (h : u.toTuple = v.toTuple) : u = v := toTuple.injective h
/-- Standard basis vector `eᵢ` of `J52 K` (`0 ≤ i < 5`). -/
def eVec [Zero K] [One K] (i : Fin 5) : J := ofTuple (Pi.single i 1)
@[simp, grind =] theorem toTuple_eVec [Zero K] [One K] (i : Fin 5) :
    (eVec i : J).toTuple = Pi.single i 1 := by rfl
instance instAddCommGroup [AddCommGroup K] : AddCommGroup J :=
  inferInstanceAs (AddCommGroup (Fin 5 → K))
instance instModule [Ring K] : Module K J := inferInstanceAs (Module K (Fin 5 → K))
/-- Linear equivalence `J52 K ≃ₗ[K] (Fin 5 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : J52 K ≃ₗ[K] (Fin 5 → K) :=
  { toEquiv := toTuple, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
@[simp, grind =] theorem toLinearEquiv_apply [CommRing K] (u : J) :
    toLinearEquiv K u = u.toTuple := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply [CommRing K] (v : Fin 5 → K) :
    (toLinearEquiv K).symm v = ofTuple v := by rfl
/-- Canonical 1-form `α = e⁵` on `J52 K`. -/
def stdAlpha5 (K : Type*) [CommRing K] : Module.Dual K (J52 K) :=
  fin5Alpha.comp (toLinearEquiv K).toLinearMap
/-- Canonical 2-form `ω = e¹⁴ + 2e²³` on `J52 K`. -/
def stdOmega5 (K : Type*) [CommRing K] : LinearMap.BilinForm K (J52 K) :=
  (fin5Bilin (2 : K)).comp (toLinearEquiv K).toLinearMap (toLinearEquiv K).toLinearMap
variable [CommRing K]
instance instMul : Mul J := ⟨fun u v ↦ ofTuple ![0, u.toTuple 0 * v.toTuple 0 +
  (u.toTuple 0 * v.toTuple 4 + u.toTuple 4 * v.toTuple 0), 0, (u.toTuple 0 * v.toTuple 2 +
    u.toTuple 2 * v.toTuple 0) + 2 * (u.toTuple 2 * v.toTuple 4 + u.toTuple 4 * v.toTuple 2), 0]⟩
@[simp, grind =] theorem toTuple_zero : (0 : J).toTuple = 0 := by rfl
@[simp, grind =] theorem toTuple_neg (u : J) : (-u).toTuple = -u.toTuple := by rfl
@[simp, grind =] theorem toTuple_add (u v : J) : (u + v).toTuple = u.toTuple + v.toTuple := by rfl
@[simp, grind =] theorem toTuple_sub (u v : J) : (u - v).toTuple = u.toTuple - v.toTuple := by rfl
@[simp, grind =] theorem toTuple_smul (r : K) (u : J) : (r • u).toTuple = r • u.toTuple := by rfl
@[simp, grind =] theorem toTuple_mul (u v : J) : (u * v).toTuple =
    ![0, u.toTuple 0 * v.toTuple 0 + (u.toTuple 0 * v.toTuple 4 + u.toTuple 4 * v.toTuple 0), 0,
      (u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0) +
        2 * (u.toTuple 2 * v.toTuple 4 + u.toTuple 4 * v.toTuple 2), 0] := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing J where
  left_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  zero_mul _ := by ext i; fin_cases i <;> simp
  mul_zero _ := by ext i; fin_cases i <;> simp
  mul_comm _ _ := by ext i; fin_cases i <;> simp <;> ring
instance instST : IsScalarTower K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instSC : SMulCommClass K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instJJ : IsJacobiJordan J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp⟩
instance instFiniteDimensional : Module.Finite K J := Module.Finite.equiv (toLinearEquiv K).symm
theorem finrank_eq_five [StrongRankCondition K] : Module.finrank K J = 5 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]
theorem nonabelian [Nontrivial K] : (eVec 0 : J) * eVec 0 ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : J ↦ u.toTuple 1) h
@[simp, grind =] theorem stdAlpha5_apply (u : J) : stdAlpha5 K u = u.toTuple 4 := by rfl
@[simp, grind =] theorem stdOmega5_apply (u v : J) : stdOmega5 K u v =
    (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
end J52

/-- Five-dimensional JJ-algebra `J_{5,3}`: `e₁²=e₂` and `e₁e₃=e₄`. -/
@[expose] def J53 (K : Type*) : Type _ := Fin 5 → K
namespace J53
variable {K : Type*}
local notation "J" => J53 K
/-- Wrap a `Fin 5 → K` coordinate tuple as an element of `J53 K`. -/
def ofTuple : (Fin 5 → K) ≃ J := Equiv.refl _
/-- Unwrap an element of `J53 K` to its `Fin 5 → K` coordinate tuple. -/
def toTuple : J ≃ (Fin 5 → K) := ofTuple.symm
@[simp, grind =] theorem toTuple_ofTuple (v : Fin 5 → K) : toTuple (ofTuple v) = v := by rfl
@[simp, grind =] theorem ofTuple_toTuple (u : J) : ofTuple u.toTuple = u := by rfl
@[ext] theorem ext {u v : J} (h : u.toTuple = v.toTuple) : u = v := toTuple.injective h
/-- Standard basis vector `eᵢ` of `J53 K` (`0 ≤ i < 5`). -/
def eVec [Zero K] [One K] (i : Fin 5) : J := ofTuple (Pi.single i 1)
@[simp, grind =] theorem toTuple_eVec [Zero K] [One K] (i : Fin 5) :
    (eVec i : J).toTuple = Pi.single i 1 := by rfl
instance instAddCommGroup [AddCommGroup K] : AddCommGroup J :=
  inferInstanceAs (AddCommGroup (Fin 5 → K))
instance instModule [Ring K] : Module K J := inferInstanceAs (Module K (Fin 5 → K))
/-- Linear equivalence `J53 K ≃ₗ[K] (Fin 5 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : J53 K ≃ₗ[K] (Fin 5 → K) :=
  { toEquiv := toTuple, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
@[simp, grind =] theorem toLinearEquiv_apply [CommRing K] (u : J) :
    toLinearEquiv K u = u.toTuple := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply [CommRing K] (v : Fin 5 → K) :
    (toLinearEquiv K).symm v = ofTuple v := by rfl
/-- Canonical 1-form `α = e⁵` on `J53 K`. -/
def stdAlpha5 (K : Type*) [CommRing K] : Module.Dual K (J53 K) :=
  fin5Alpha.comp (toLinearEquiv K).toLinearMap
/-- Canonical 2-form `ω = e¹⁴ + 2e²³` on `J53 K`. -/
def stdOmega5 (K : Type*) [CommRing K] : LinearMap.BilinForm K (J53 K) :=
  (fin5Bilin (2 : K)).comp (toLinearEquiv K).toLinearMap (toLinearEquiv K).toLinearMap
variable [CommRing K]
instance instMul : Mul J := ⟨fun u v ↦ ofTuple ![0, u.toTuple 0 * v.toTuple 0, 0,
  u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0, 0]⟩
@[simp, grind =] theorem toTuple_zero : (0 : J).toTuple = 0 := by rfl
@[simp, grind =] theorem toTuple_neg (u : J) : (-u).toTuple = -u.toTuple := by rfl
@[simp, grind =] theorem toTuple_add (u v : J) : (u + v).toTuple = u.toTuple + v.toTuple := by rfl
@[simp, grind =] theorem toTuple_sub (u v : J) : (u - v).toTuple = u.toTuple - v.toTuple := by rfl
@[simp, grind =] theorem toTuple_smul (r : K) (u : J) : (r • u).toTuple = r • u.toTuple := by rfl
@[simp, grind =] theorem toTuple_mul (u v : J) : (u * v).toTuple =
    ![0, u.toTuple 0 * v.toTuple 0, 0,
      u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0, 0] := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing J where
  left_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  zero_mul _ := by ext i; fin_cases i <;> simp
  mul_zero _ := by ext i; fin_cases i <;> simp
  mul_comm _ _ := by ext i; fin_cases i <;> simp <;> ring
instance instST : IsScalarTower K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instSC : SMulCommClass K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instJJ : IsJacobiJordan J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp⟩
instance instFiniteDimensional : Module.Finite K J := Module.Finite.equiv (toLinearEquiv K).symm
theorem finrank_eq_five [StrongRankCondition K] : Module.finrank K J = 5 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]
theorem nonabelian [Nontrivial K] : (eVec 0 : J) * eVec 0 ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : J ↦ u.toTuple 1) h
@[simp, grind =] theorem stdAlpha5_apply (u : J) : stdAlpha5 K u = u.toTuple 4 := by rfl
@[simp, grind =] theorem stdOmega5_apply (u v : J) : stdOmega5 K u v =
    (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
end J53

/-- Five-dimensional JJ-algebra `J_{5,0}`: `e₂e₅=e₁` and `e₄e₅=e₃`. -/
@[expose] def J50 (K : Type*) : Type _ := Fin 5 → K
namespace J50
variable {K : Type*}
local notation "J" => J50 K
/-- Wrap a `Fin 5 → K` coordinate tuple as an element of `J50 K`. -/
def ofTuple : (Fin 5 → K) ≃ J := Equiv.refl _
/-- Unwrap an element of `J50 K` to its `Fin 5 → K` coordinate tuple. -/
def toTuple : J ≃ (Fin 5 → K) := ofTuple.symm
@[simp, grind =] theorem toTuple_ofTuple (v : Fin 5 → K) : toTuple (ofTuple v) = v := by rfl
@[simp, grind =] theorem ofTuple_toTuple (u : J) : ofTuple u.toTuple = u := by rfl
@[ext] theorem ext {u v : J} (h : u.toTuple = v.toTuple) : u = v := toTuple.injective h
/-- Standard basis vector `eᵢ` of `J50 K` (`0 ≤ i < 5`). -/
def eVec [Zero K] [One K] (i : Fin 5) : J := ofTuple (Pi.single i 1)
@[simp, grind =] theorem toTuple_eVec [Zero K] [One K] (i : Fin 5) :
    (eVec i : J).toTuple = Pi.single i 1 := by rfl
instance instAddCommGroup [AddCommGroup K] : AddCommGroup J :=
  inferInstanceAs (AddCommGroup (Fin 5 → K))
instance instModule [Ring K] : Module K J := inferInstanceAs (Module K (Fin 5 → K))
/-- Linear equivalence `J50 K ≃ₗ[K] (Fin 5 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : J50 K ≃ₗ[K] (Fin 5 → K) :=
  { toEquiv := toTuple, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
@[simp, grind =] theorem toLinearEquiv_apply [CommRing K] (u : J) :
    toLinearEquiv K u = u.toTuple := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply [CommRing K] (v : Fin 5 → K) :
    (toLinearEquiv K).symm v = ofTuple v := by rfl
/-- Canonical 1-form `α₀ = e⁵` on `J50 K`. -/
def stdAlpha5 (K : Type*) [CommRing K] : Module.Dual K (J50 K) :=
  fin5Alpha.comp (toLinearEquiv K).toLinearMap
/-- Canonical 2-form `ω₀ = e¹⁴ + e²³` on `J50 K`. -/
def omega50 (K : Type*) [CommRing K] : LinearMap.BilinForm K (J50 K) :=
  (fin5Bilin (1 : K)).comp (toLinearEquiv K).toLinearMap (toLinearEquiv K).toLinearMap
variable [CommRing K]
instance instMul : Mul J := ⟨fun u v ↦ ofTuple ![u.toTuple 1 * v.toTuple 4 +
  u.toTuple 4 * v.toTuple 1, 0, u.toTuple 3 * v.toTuple 4 + u.toTuple 4 * v.toTuple 3, 0, 0]⟩
@[simp, grind =] theorem toTuple_zero : (0 : J).toTuple = 0 := by rfl
@[simp, grind =] theorem toTuple_neg (u : J) : (-u).toTuple = -u.toTuple := by rfl
@[simp, grind =] theorem toTuple_add (u v : J) : (u + v).toTuple = u.toTuple + v.toTuple := by rfl
@[simp, grind =] theorem toTuple_sub (u v : J) : (u - v).toTuple = u.toTuple - v.toTuple := by rfl
@[simp, grind =] theorem toTuple_smul (r : K) (u : J) : (r • u).toTuple = r • u.toTuple := by rfl
@[simp, grind =] theorem toTuple_mul (u v : J) : (u * v).toTuple =
    ![u.toTuple 1 * v.toTuple 4 + u.toTuple 4 * v.toTuple 1, 0,
      u.toTuple 3 * v.toTuple 4 + u.toTuple 4 * v.toTuple 3, 0, 0] := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing J where
  left_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  zero_mul _ := by ext i; fin_cases i <;> simp
  mul_zero _ := by ext i; fin_cases i <;> simp
  mul_comm _ _ := by ext i; fin_cases i <;> simp <;> ring
instance instST : IsScalarTower K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instSC : SMulCommClass K J J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
instance instJJ : IsJacobiJordan J := ⟨fun _ _ _ ↦ by ext i; fin_cases i <;> simp⟩
instance instFiniteDimensional : Module.Finite K J := Module.Finite.equiv (toLinearEquiv K).symm
theorem finrank_eq_five [StrongRankCondition K] : Module.finrank K J = 5 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]
theorem nonabelian [Nontrivial K] : (eVec 1 : J) * eVec 4 ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : J ↦ u.toTuple 0) h
@[simp, grind =] theorem stdAlpha5_apply (u : J) : stdAlpha5 K u = u.toTuple 4 := by rfl
@[simp, grind =] theorem omega50_apply (u v : J) : omega50 K u v = (u.toTuple 0 * v.toTuple 3 -
    u.toTuple 3 * v.toTuple 0) + (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by
  simp [omega50, fin5Bilin, toLinearEquiv]
end J50

/-! ### 3. Cosymplectic verification and pairwise non-isomorphism of `J51`, `J52`, `J53` -/

theorem isCosymplectic_J51 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCosymplectic (J51.stdAlpha5 K) (J51.stdOmega5 K) :=
  ⟨isAlmostCosymplectic_fin5 (J51.toLinearEquiv K) h2, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp; ring⟩

theorem isCosymplectic_J52 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCosymplectic (J52.stdAlpha5 K) (J52.stdOmega5 K) :=
  ⟨isAlmostCosymplectic_fin5 (J52.toLinearEquiv K) h2, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp; ring⟩

theorem isCosymplectic_J53 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCosymplectic (J53.stdAlpha5 K) (J53.stdOmega5 K) :=
  ⟨isAlmostCosymplectic_fin5 (J53.toLinearEquiv K) h2, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp; ring⟩

theorem isCosymplectic_J50 {K : Type*} [Field K] :
    IsCosymplectic (J50.stdAlpha5 K) (J50.omega50 K) :=
  ⟨isAlmostCosymplectic_fin5 (J50.toLinearEquiv K) one_ne_zero,
    fun _ _ ↦ rfl, fun _ _ _ ↦ by simp; ring⟩

section
open JacobiJordan (annihilatorSubmodule mem_annihilatorSubmodule_iff)

private def annihilatorEquiv_of_equiv {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B]
    (e : JacobiJordanEquiv K A B) : annihilatorSubmodule K A ≃ₗ[K] annihilatorSubmodule K B where
  toFun x := ⟨e x.1, mem_annihilatorSubmodule_iff.mpr fun y ↦ by
    rw [← e.apply_symm_apply y, ← map_mul, mem_annihilatorSubmodule_iff.mp x.2 _, map_zero]⟩
  invFun y := ⟨e.symm y.1, mem_annihilatorSubmodule_iff.mpr fun x ↦ by
    rw [← e.symm_apply_apply x, ← map_mul, mem_annihilatorSubmodule_iff.mp y.2 _, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _); map_smul' _ _ := Subtype.ext (map_smul e _ _)

theorem finrank_annihilatorSubmodule_J51 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (annihilatorSubmodule K (J51 K)) = 1 := by
  let e : annihilatorSubmodule K (J51 K) ≃ₗ[K] K :=
    { toFun := fun u ↦ u.1.toTuple 3
      invFun := fun c ↦ ⟨c • J51.eVec 3,
        mem_annihilatorSubmodule_iff.mpr fun _ ↦ by ext i; fin_cases i <;> simp⟩
      left_inv := fun u ↦ Subtype.ext <| by
        have h (x) := mem_annihilatorSubmodule_iff.mp u.2 x
        have c0 : u.1.toTuple 0 = 0 := by simpa using congrArg (·.toTuple 1) (h (J51.eVec 0))
        have c2 : u.1.toTuple 2 = 0 := by simpa using congrArg (·.toTuple 3) (h (J51.eVec 0))
        have c4 : u.1.toTuple 4 = 0 := by simpa using congrArg (·.toTuple 2) (h (J51.eVec 0))
        have c1 : u.1.toTuple 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by
          simpa using congrArg (·.toTuple 3) (h (J51.eVec 4))))).resolve_left h2
        ext i; fin_cases i <;> simp [c0, c1, c2, c4]
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

theorem finrank_annihilatorSubmodule_J52 {K : Type*} [Field K] :
    Module.finrank K (annihilatorSubmodule K (J52 K)) = 2 := by
  let e : annihilatorSubmodule K (J52 K) ≃ₗ[K] (K × K) :=
    { toFun := fun u ↦ (u.1.toTuple 1, u.1.toTuple 3)
      invFun := fun p ↦ ⟨p.1 • J52.eVec 1 + p.2 • J52.eVec 3,
        mem_annihilatorSubmodule_iff.mpr fun _ ↦ by ext i; fin_cases i <;> simp⟩
      left_inv := fun u ↦ Subtype.ext <| by
        have h (x) := mem_annihilatorSubmodule_iff.mp u.2 x
        have c0 : u.1.toTuple 0 = 0 := by simpa using congrArg (·.toTuple 1) (h (J52.eVec 4))
        have c2 : u.1.toTuple 2 = 0 := by simpa using congrArg (·.toTuple 3) (h (J52.eVec 0))
        have c4 : u.1.toTuple 4 = 0 := by simpa [c0] using congrArg (·.toTuple 1) (h (J52.eVec 0))
        ext i; fin_cases i <;> simp [c0, c2, c4]
      right_inv := fun _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem finrank_annihilatorSubmodule_J53 {K : Type*} [Field K] :
    Module.finrank K (annihilatorSubmodule K (J53 K)) = 3 := by
  let e : annihilatorSubmodule K (J53 K) ≃ₗ[K] (K × K × K) :=
    { toFun := fun u ↦ (u.1.toTuple 1, u.1.toTuple 3, u.1.toTuple 4)
      invFun := fun p ↦ ⟨p.1 • J53.eVec 1 + p.2.1 • J53.eVec 3 + p.2.2 • J53.eVec 4,
        mem_annihilatorSubmodule_iff.mpr fun _ ↦ by ext i; fin_cases i <;> simp⟩
      left_inv := fun u ↦ Subtype.ext <| by
        have h := mem_annihilatorSubmodule_iff.mp u.2 (J53.eVec 0)
        have c0 : u.1.toTuple 0 = 0 := by simpa using congrArg (·.toTuple 1) h
        have c2 : u.1.toTuple 2 = 0 := by simpa using congrArg (·.toTuple 3) h
        ext i; fin_cases i <;> simp [c0, c2]
      right_inv := fun _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
end

theorem not_nonempty_jacobiJordanEquiv_J51_J52 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ Nonempty (JacobiJordanEquiv K (J51 K) (J52 K)) := fun ⟨e⟩ ↦ by
  have h := (annihilatorEquiv_of_equiv e).finrank_eq
  rw [finrank_annihilatorSubmodule_J51 h2, finrank_annihilatorSubmodule_J52] at h; omega

theorem not_nonempty_jacobiJordanEquiv_J51_J53 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ Nonempty (JacobiJordanEquiv K (J51 K) (J53 K)) := fun ⟨e⟩ ↦ by
  have h := (annihilatorEquiv_of_equiv e).finrank_eq
  rw [finrank_annihilatorSubmodule_J51 h2, finrank_annihilatorSubmodule_J53] at h; omega

theorem not_nonempty_jacobiJordanEquiv_J52_J53 {K : Type*} [Field K] :
    ¬ Nonempty (JacobiJordanEquiv K (J52 K) (J53 K)) := fun ⟨e⟩ ↦ by
  have h := (annihilatorEquiv_of_equiv e).finrank_eq
  rw [finrank_annihilatorSubmodule_J52, finrank_annihilatorSubmodule_J53] at h; omega

/-! ### 4. `J50 ≃ J52` isomorphism, literal `Φ` disproof, and cosymplectic non-isomorphism -/

/-- Corrected JJ-isomorphism `J_{5,0} ≃ J_{5,2}` (`e₁↦2e₂`, `e₂↦2e₁-e₅`, `e₃↦2e₄`, `e₄↦e₃`). -/
def j50EquivJ52 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    JacobiJordanEquiv K (J50 K) (J52 K) where
  toFun u := J52.ofTuple
    ![2 * u.toTuple 1, 2 * u.toTuple 0, u.toTuple 3, 2 * u.toTuple 2, -u.toTuple 1 + u.toTuple 4]
  invFun v := J50.ofTuple
    ![2⁻¹ * v.toTuple 1, 2⁻¹ * v.toTuple 0, 2⁻¹ * v.toTuple 3, v.toTuple 2,
      2⁻¹ * v.toTuple 0 + v.toTuple 4]
  left_inv u := by ext i; fin_cases i <;> simp [h2]
  right_inv v := by ext i; fin_cases i <;> simp [h2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_mul' u v := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem j50EquivJ52_apply {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (u : J50 K) : j50EquivJ52 h2 u = J52.ofTuple ![2 * u.toTuple 1, 2 * u.toTuple 0,
      u.toTuple 3, 2 * u.toTuple 2, -u.toTuple 1 + u.toTuple 4] := by rfl
@[simp, grind =] theorem j50EquivJ52_symm_apply {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (v : J52 K) : (j50EquivJ52 h2).symm v = J50.ofTuple ![2⁻¹ * v.toTuple 1, 2⁻¹ * v.toTuple 0,
      2⁻¹ * v.toTuple 3, v.toTuple 2, 2⁻¹ * v.toTuple 0 + v.toTuple 4] := by rfl
theorem toTuple_j50EquivJ52 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u : J50 K) :
    (j50EquivJ52 h2 u).toTuple = ![2 * u.toTuple 1, 2 * u.toTuple 0, u.toTuple 3,
      2 * u.toTuple 2, -u.toTuple 1 + u.toTuple 4] := by rfl
theorem toTuple_j50EquivJ52_symm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (v : J52 K) :
    ((j50EquivJ52 h2).symm v).toTuple = ![2⁻¹ * v.toTuple 1, 2⁻¹ * v.toTuple 0,
      2⁻¹ * v.toTuple 3, v.toTuple 2, 2⁻¹ * v.toTuple 0 + v.toTuple 4] := by rfl

/-- The literal linear map `Φ : J_{5,0} → J_{5,2}` from `main.tex:743`. -/
def literalPhiJ50J52 {K : Type*} [Field K] : J50 K →ₗ[K] J52 K where
  toFun u := J52.ofTuple
    ![2 * u.toTuple 1, 2 * u.toTuple 0, 2⁻¹ * u.toTuple 3, u.toTuple 2,
      -(2⁻¹ * u.toTuple 0) + u.toTuple 4]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem toTuple_literalPhiJ50J52 {K : Type*} [Field K] (u : J50 K) :
    (literalPhiJ50J52 u).toTuple = ![2 * u.toTuple 1, 2 * u.toTuple 0, 2⁻¹ * u.toTuple 3,
      u.toTuple 2, -(2⁻¹ * u.toTuple 0) + u.toTuple 4] := by rfl

/-- Erratum: `literalPhiJ50J52` fails multiplicativity whenever `(2 : K) ≠ 0`. -/
theorem not_isMulHom_literalPhi_J50_J52 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    literalPhiJ50J52 ((J50.eVec 1 : J50 K) * J50.eVec 4) ≠
      literalPhiJ50J52 (J50.eVec 1) * literalPhiJ50J52 (J50.eVec 4) := fun h ↦ h2 <| by
  simpa [inv_eq_zero] using congrArg (fun z : J52 K ↦ z.toTuple 4) h

/-- `(J_{5,0}, α₀, ω₀)` and `(J_{5,2}, α, ω)` admit no `CosymplecticEquiv` over any field `K`. -/
theorem not_nonempty_cosymplecticEquiv_J50_J52 {K : Type*} [Field K] :
    ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
      (J52.stdAlpha5 K) (J52.stdOmega5 K)) := fun ⟨Φ⟩ ↦ by
  have hu4 : (Φ.symm (J52.eVec 0)).toTuple 4 = 0 := by
    rw [← J50.stdAlpha5_apply, Φ.symm.map_alpha]; simp
  have h00 : (J52.eVec 0 : J52 K) * J52.eVec 0 = 0 := EquivLike.injective Φ.symm <| by
    rw [map_mul, map_zero]; ext i; fin_cases i <;> simp [hu4]
  have h1 := congrArg (fun z : J52 K ↦ z.toTuple 1) h00; simp at h1

/-! ### 5. Admissible endomorphisms of `H4 K` -/

section H4End
open JacobiJordan (H4 adjointRep_apply)
open JacobiJordan.H4 (eVec)

/-- Matrix of `h4AdmissibleEnd a₂₁ a₃₁` in the basis `{e₁, e₂, e₃, e₄}` of `H4 K`. -/
def h4AdmissibleMatrix {K : Type*} [CommRing K] (a₂₁ a₃₁ : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![0, 0, 0, 0], ![a₂₁, 0, 0, 0], ![a₃₁, 0, 0, 0], ![0, -2 * a₃₁, 2 * a₂₁, 0]]
theorem h4AdmissibleMatrix_def {K : Type*} [CommRing K] (a₂₁ a₃₁ : K) :
    h4AdmissibleMatrix a₂₁ a₃₁ =
      ![![0, 0, 0, 0], ![a₂₁, 0, 0, 0], ![a₃₁, 0, 0, 0], ![0, -2 * a₃₁, 2 * a₂₁, 0]] := by rfl

/-- The admissible `H4 K`-endomorphism parameterized by `(a₂₁, a₃₁)`. -/
def h4AdmissibleEnd {K : Type*} [CommRing K] (a₂₁ a₃₁ : K) : H4 K →ₗ[K] H4 K where
  toFun u := H4.ofTuple
    ![0, a₂₁ * u.toTuple 0, a₃₁ * u.toTuple 0, -2 * a₃₁ * u.toTuple 1 + 2 * a₂₁ * u.toTuple 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem toTuple_h4AdmissibleEnd {K : Type*} [CommRing K] (a₂₁ a₃₁ : K)
    (u : H4 K) : (h4AdmissibleEnd a₂₁ a₃₁ u).toTuple =
      ![0, a₂₁ * u.toTuple 0, a₃₁ * u.toTuple 0,
        -2 * a₃₁ * u.toTuple 1 + 2 * a₂₁ * u.toTuple 2] := by rfl
theorem h4AdmissibleEnd_eq_toLin' {K : Type*} [CommRing K] (a₂₁ a₃₁ : K) :
    h4AdmissibleEnd a₂₁ a₃₁ = (H4.toLinearEquiv K).symm.toLinearMap.comp
      ((Matrix.toLin' (h4AdmissibleMatrix a₂₁ a₃₁)).comp (H4.toLinearEquiv K).toLinearMap) := by
  ext u i; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    H4.toLinearEquiv_apply, H4.toLinearEquiv_symm_apply, H4.toTuple_ofTuple,
    toTuple_h4AdmissibleEnd, Matrix.toLin'_apply]
  fin_cases i <;> simp [h4AdmissibleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Characterization of square-zero self-adjoint antiderivations on `(H4 K, t • ω_H)`. -/
theorem h4_end_eq_h4AdmissibleEnd_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {t : K} (ht : t ≠ 0) (D : H4 K →ₗ[K] H4 K) :
    (JacobiJordan.IsAntiderivation (JacobiJordan.adjointRep K (H4 K)) D ∧
      (∀ x : H4 K, D (D x) = 0) ∧
      (∀ x y : H4 K, (t • H4.symplecticForm K) (D x) y = (t • H4.symplecticForm K) x (D y))) ↔
      ∃ a₂₁ a₃₁ : K, D = h4AdmissibleEnd a₂₁ a₃₁ := by
  constructor
  · rintro ⟨hAder, hD2, hSelf⟩
    have hω (x y) : H4.symplecticForm K (D x) y = H4.symplecticForm K x (D y) :=
      mul_left_cancel₀ ht (by simpa using hSelf x y)
    have h2z {c : K} (hc : 2 * c = 0) : c = 0 := (mul_eq_zero.mp hc).resolve_left h2
    have had00 := congrArg H4.toTuple (hAder (eVec 0) (eVec 0))
    have had02 := congrArg H4.toTuple (hAder (eVec 0) (eVec 2))
    have ha01 : (D (eVec 1)).toTuple 0 = 0 := by simpa [adjointRep_apply] using congrFun had00 0
    have ha21 : (D (eVec 1)).toTuple 2 = 0 := by simpa [adjointRep_apply] using congrFun had00 2
    have ha11 : (D (eVec 1)).toTuple 1 = -2 * (D (eVec 0)).toTuple 0 := by
      have h := congrFun had00 1; simp [adjointRep_apply] at h; linear_combination h
    have ha31 : (D (eVec 1)).toTuple 3 = -2 * (D (eVec 0)).toTuple 2 := by
      have h := congrFun had00 3; simp [adjointRep_apply] at h; linear_combination h
    have ha02 : (D (eVec 2)).toTuple 0 = 0 := h2z <| by
      have h := congrFun (congrArg H4.toTuple (hAder (eVec 2) (eVec 2))) 3
      simp [adjointRep_apply] at h; linear_combination h
    have ha03 : (D (eVec 3)).toTuple 0 = 0 := by simpa [adjointRep_apply] using congrFun had02 0
    have ha13 : (D (eVec 3)).toTuple 1 = 0 := by
      simpa [adjointRep_apply, ha02] using congrFun had02 1
    have ha23 : (D (eVec 3)).toTuple 2 = 0 := by simpa [adjointRep_apply] using congrFun had02 2
    have ha30 : (D (eVec 0)).toTuple 3 = 0 := h2z <| by
      have h := hω (eVec 0) (eVec 0); simp at h; linear_combination -h
    have ha12 : (D (eVec 2)).toTuple 1 = 0 := h2z <| h2z <| by
      have h := hω (eVec 2) (eVec 2); simp at h; linear_combination h
    have ha32 : (D (eVec 2)).toTuple 3 = 2 * (D (eVec 0)).toTuple 1 := by
      have h := hω (eVec 0) (eVec 2); simp at h; exact h.symm
    have ha00 : (D (eVec 0)).toTuple 0 = 0 := mul_self_eq_zero.mp <| by
      have hh : (D (D (eVec 0))).toTuple 0 = 0 := by rw [hD2 (eVec 0)]; rfl
      rw [H4.decompose (D (eVec 0))] at hh; simpa [ha01, ha02, ha03] using hh
    have ha11' : (D (eVec 1)).toTuple 1 = 0 := by rw [ha11, ha00, mul_zero]
    have ha22 : (D (eVec 2)).toTuple 2 = 0 :=
      (mul_left_cancel₀ h2 (by simpa using hω (eVec 1) (eVec 2))).symm.trans ha11'
    have ha33' : (D (eVec 3)).toTuple 3 = 0 := by
      have h := hω (eVec 0) (eVec 3); simp at h; exact h.symm.trans ha00
    refine ⟨(D (eVec 0)).toTuple 1, (D (eVec 0)).toTuple 2, LinearMap.ext fun x ↦ ?_⟩
    rw [H4.decompose x]; simp only [map_add, map_smul]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> apply congrArg (_ • ·) <;>
      ext i <;> fin_cases i <;> simp [ha00, ha30, ha01, ha11', ha21, ha31, ha02, ha12,
        ha22, ha32, ha03, ha13, ha23, ha33']
  · rintro ⟨a₂₁, a₃₁, rfl⟩; refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · ext i; fin_cases i <;> simp [adjointRep_apply]; ring
    · ext i; fin_cases i <;> simp; ring
    · simp only [LinearMap.smul_apply, smul_eq_mul, H4.symplecticForm_apply,
        toTuple_h4AdmissibleEnd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
end H4End

/-! ### 6. Trivial 4D model `TrivialH4` and `D² = 0` normal forms -/

/-- Zero square-zero endomorphism `D₀ = 0` on `Fin 4 → K`. -/
def trivialD0 (K : Type*) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := 0
@[simp, grind =] theorem trivialD0_apply {K : Type*} [CommRing K] (v : Fin 4 → K) :
    trivialD0 K v = 0 := by rfl
/-- Rank-1 square-zero endomorphism `D₁` (`e₂ ↦ e₁`) on `Fin 4 → K`. -/
def trivialD1 (K : Type*) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  ⟨⟨fun v ↦ ![v 1, 0, 0, 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
@[simp, grind =] theorem trivialD1_apply {K : Type*} [CommRing K] (v : Fin 4 → K) :
    trivialD1 K v = ![v 1, 0, 0, 0] := by rfl
/-- Rank-2 square-zero endomorphism `D₂` (`e₂ ↦ e₁`, `e₄ ↦ e₃`) on `Fin 4 → K`. -/
def trivialD2 (K : Type*) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  ⟨⟨fun v ↦ ![v 1, 0, v 3, 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
@[simp, grind =] theorem trivialD2_apply {K : Type*} [CommRing K] (v : Fin 4 → K) :
    trivialD2 K v = ![v 1, 0, v 3, 0] := by rfl

/-- The trivial (abelian) 4-dimensional Jacobi–Jordan algebra on `Fin 4 → K`. -/
@[expose] def TrivialH4 (K : Type*) : Type _ := Fin 4 → K
namespace TrivialH4
variable {K : Type*}
local notation "T" => TrivialH4 K
/-- Wrap a `Fin 4 → K` coordinate tuple as an element of `TrivialH4 K`. -/
def ofTuple : (Fin 4 → K) ≃ T := Equiv.refl _
/-- Unwrap an element of `TrivialH4 K` to its `Fin 4 → K` coordinate tuple. -/
def toTuple : T ≃ (Fin 4 → K) := ofTuple.symm
@[simp, grind =] theorem toTuple_ofTuple (v : Fin 4 → K) : toTuple (ofTuple v) = v := by rfl
@[simp, grind =] theorem ofTuple_toTuple (u : T) : ofTuple u.toTuple = u := by rfl
@[ext] theorem ext {u v : T} (h : u.toTuple = v.toTuple) : u = v := toTuple.injective h
/-- Standard basis vector `eᵢ` of `TrivialH4 K` (`0 ≤ i < 4`). -/
def eVec [Zero K] [One K] (i : Fin 4) : T := ofTuple (Pi.single i 1)
@[simp, grind =] theorem toTuple_eVec [Zero K] [One K] (i : Fin 4) :
    (eVec i : T).toTuple = Pi.single i 1 := by rfl
instance instAddCommGroup [AddCommGroup K] : AddCommGroup T :=
  inferInstanceAs (AddCommGroup (Fin 4 → K))
instance instModule [Ring K] : Module K T := inferInstanceAs (Module K (Fin 4 → K))
/-- Linear equivalence `TrivialH4 K ≃ₗ[K] (Fin 4 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : TrivialH4 K ≃ₗ[K] (Fin 4 → K) :=
  { toEquiv := toTuple, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
@[simp, grind =] theorem toLinearEquiv_apply [CommRing K] (u : T) :
    toLinearEquiv K u = u.toTuple := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply [CommRing K] (v : Fin 4 → K) :
    (toLinearEquiv K).symm v = ofTuple v := by rfl
/-- Rank-1 square-zero endomorphism `D₁` (`e₂ ↦ e₁`) transferred to `TrivialH4 K`. -/
def endD1 (K : Type*) [CommRing K] : TrivialH4 K →ₗ[K] TrivialH4 K :=
  (toLinearEquiv K).symm.toLinearMap.comp ((trivialD1 K).comp (toLinearEquiv K).toLinearMap)
/-- Rank-2 square-zero endomorphism `D₂` (`e₂ ↦ e₁`, `e₄ ↦ e₃`) transferred to `TrivialH4 K`. -/
def endD2 (K : Type*) [CommRing K] : TrivialH4 K →ₗ[K] TrivialH4 K :=
  (toLinearEquiv K).symm.toLinearMap.comp ((trivialD2 K).comp (toLinearEquiv K).toLinearMap)
theorem endD1_apply (K : Type*) [CommRing K] (u : TrivialH4 K) :
    endD1 K u = (toLinearEquiv K).symm (trivialD1 K (toLinearEquiv K u)) := by rfl
theorem endD2_apply (K : Type*) [CommRing K] (u : TrivialH4 K) :
    endD2 K u = (toLinearEquiv K).symm (trivialD2 K (toLinearEquiv K u)) := by rfl
/-- Standard symplectic form `ω₀ = e¹⁴ + e²³` on `TrivialH4 K`. -/
def stdOmega4 (K : Type*) [CommRing K] : LinearMap.BilinForm K (TrivialH4 K) :=
  have ha (a b : TrivialH4 K) : (a + b).toTuple = a.toTuple + b.toTuple := rfl
  have hs (r : K) (a : TrivialH4 K) : (r • a).toTuple = r • a.toTuple := rfl
  LinearMap.mk₂ K (fun u v ↦ (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1))
    (fun _ _ _ ↦ by simp [ha]; ring) (fun _ _ _ ↦ by simp [hs, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp [ha]; ring) (fun _ _ _ ↦ by simp [hs, smul_eq_mul]; ring)
section Basic
variable [CommRing K]
instance instMul : Mul T := ⟨fun _ _ ↦ 0⟩
@[simp, grind =] theorem toTuple_zero : (0 : T).toTuple = 0 := by rfl
@[simp, grind =] theorem toTuple_neg (u : T) : (-u).toTuple = -u.toTuple := by rfl
@[simp, grind =] theorem toTuple_add (u v : T) : (u + v).toTuple = u.toTuple + v.toTuple := by rfl
@[simp, grind =] theorem toTuple_sub (u v : T) : (u - v).toTuple = u.toTuple - v.toTuple := by rfl
@[simp, grind =] theorem toTuple_smul (r : K) (u : T) : (r • u).toTuple = r • u.toTuple := by rfl
@[simp, grind =] theorem mul_eq_zero (u v : T) : u * v = 0 := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing T :=
  { left_distrib := fun _ _ _ ↦ by simp, right_distrib := fun _ _ _ ↦ by simp
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl, mul_comm := fun _ _ ↦ rfl }
instance instST : IsScalarTower K T T := ⟨fun _ _ _ ↦ by simp⟩
instance instSC : SMulCommClass K T T := ⟨fun _ _ _ ↦ by simp⟩
instance instJJ : IsJacobiJordan T := ⟨fun _ _ _ ↦ by simp⟩
instance instFiniteDimensional : Module.Finite K T := Module.Finite.equiv (toLinearEquiv K).symm
theorem finrank_eq_four [StrongRankCondition K] : Module.finrank K T = 4 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]
theorem decompose (u : T) : u = u.toTuple 0 • eVec 0 + u.toTuple 1 • eVec 1 +
    u.toTuple 2 • eVec 2 + u.toTuple 3 • eVec 3 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem toTuple_endD1 (u : T) :
    (endD1 K u).toTuple = ![u.toTuple 1, 0, 0, 0] := by rfl
@[simp, grind =] theorem toTuple_endD2 (u : T) :
    (endD2 K u).toTuple = ![u.toTuple 1, 0, u.toTuple 3, 0] := by rfl
@[simp, grind =] theorem stdOmega4_apply (u v : T) : stdOmega4 K u v =
    (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
end Basic
theorem isSymplectic_stdOmega4 {K : Type*} [Field K] :
    JacobiJordan.IsSymplectic (stdOmega4 K) :=
  have halt : (stdOmega4 K).IsAlt := fun u ↦ by simp; ring
  have hleft : ∀ u : TrivialH4 K, (∀ v, stdOmega4 K u v = 0) → u = 0 := fun u hu ↦ by
    ext i; fin_cases i <;> [skip; skip; apply neg_eq_zero.mp; apply neg_eq_zero.mp] <;>
      [simpa [Pi.single_apply] using hu (eVec 3); simpa [Pi.single_apply] using hu (eVec 2);
       simpa [Pi.single_apply] using hu (eVec 1); simpa [Pi.single_apply] using hu (eVec 0)]
  ⟨halt, ⟨hleft, fun u hu ↦ hleft u fun v ↦ neg_eq_zero.mp (by rw [halt.neg_eq]; exact hu v)⟩,
    fun _ _ _ ↦ by simp⟩
end TrivialH4

private noncomputable def basisEquivOfLI {K : Type*} [Field K] {f : Fin 4 → Fin 4 → K}
    (hli : LinearIndependent K f) : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) :=
  (Module.Basis.mk hli (le_of_eq (hli.span_eq_top_of_card_eq_finrank (by simp)).symm)).equivFun
private lemma basisEquivOfLI_apply {K : Type*} [Field K] {f : Fin 4 → Fin 4 → K}
    (hli : LinearIndependent K f) (i : Fin 4) : basisEquivOfLI hli (f i) = Pi.single i 1 := by
  let b := Module.Basis.mk hli (le_of_eq (hli.span_eq_top_of_card_eq_finrank (by simp)).symm)
  rw [show f i = b i from (Module.Basis.mk_apply hli _ i).symm]
  ext j; change b.equivFun (b i) j = _; rw [b.equivFun_self]; simp [Pi.single_apply, eq_comm]
private lemma conj_basisEquivOfLI {K : Type*} [Field K] (D G : (Fin 4 → K) →ₗ[K] (Fin 4 → K))
    {f : Fin 4 → Fin 4 → K} (hli : LinearIndependent K f)
    (h : ∀ i, basisEquivOfLI hli (D (f i)) = G (Pi.single i 1)) :
    (basisEquivOfLI hli).conj D = G :=
  (Pi.basisFun K (Fin 4)).ext fun i ↦ by
    simp only [Pi.basisFun_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [(basisEquivOfLI hli).symm_apply_eq.mpr (basisEquivOfLI_apply hli i).symm]; exact h i

/-- Any square-zero endomorphism of `Fin 4 → K` is conjugate to `trivialD0`, `D1`, or `D2`. -/
theorem exists_changeOfBasis_D0_D1_D2 {K : Type*} [Field K]
    (D : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) (hD : D.comp D = 0) :
    ∃ T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K),
      T.conj D = trivialD0 K ∨ T.conj D = trivialD1 K ∨ T.conj D = trivialD2 K := by
  have hle : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hD x)
  have hrank : finrank K (LinearMap.range D) + finrank K (LinearMap.ker D) = 4 := by
    simpa [finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker D
  have hmono := Submodule.finrank_mono hle
  rcases (by omega : finrank K (LinearMap.range D) = 0 ∨ finrank K (LinearMap.range D) = 1 ∨
      finrank K (LinearMap.range D) = 2) with hr0 | hr1 | hr2
  · exact ⟨LinearEquiv.refl K _, Or.inl <| LinearMap.ext fun v ↦
      (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp hr0) _ ⟨v, rfl⟩⟩
  · obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 4 → K, D v₂ ≠ 0 := by
      by_contra! h
      rw [(Submodule.eq_bot_iff (LinearMap.range D)).mpr (by rintro _ ⟨x, rfl⟩; exact h x),
        finrank_bot] at hr1; omega
    let x₁ : LinearMap.ker D := ⟨D v₂, hle ⟨v₂, rfl⟩⟩
    have hx₁_ne : x₁ ≠ 0 := fun h ↦ hv₂ (congrArg Subtype.val h)
    obtain ⟨W, hSW⟩ := Submodule.exists_isCompl (Submodule.span K {x₁})
    let bW : Module.Basis (Fin 2) K W := Module.finBasisOfFinrankEq K W (by
      have := Submodule.finrank_add_eq_of_isCompl hSW
      rw [finrank_span_singleton hx₁_ne] at this; omega)
    let f : Fin 4 → Fin 4 → K := ![D v₂, v₂, (bW 0 : Fin 4 → K), (bW 1 : Fin 4 → K)]
    have hf0 : D (f 0) = 0 := LinearMap.mem_ker.mp x₁.2
    have hf2 : D (f 2) = 0 := LinearMap.mem_ker.mp (bW 0).1.2
    have hf3 : D (f 3) = 0 := LinearMap.mem_ker.mp (bW 1).1.2
    have hli : LinearIndependent K f := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hc1 : c 1 = 0 := (by
        simpa [Fin.sum_univ_four, hf0, hf2, hf3] using congrArg D hc :
          c 1 = 0 ∨ D (f 1) = 0).resolve_right hv₂
      have hc' : c 0 • x₁ + (c 2 • (bW 0).1 + c 3 • (bW 1).1) = 0 := Subtype.ext <| by
        simpa [f, Fin.sum_univ_four, hc1, x₁, add_assoc] using hc
      have hc0x : c 0 • x₁ = 0 := (Submodule.eq_bot_iff _).mp hSW.disjoint.eq_bot _
        ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), by
          rw [eq_neg_of_add_eq_zero_left hc']
          exact W.neg_mem (W.add_mem (W.smul_mem _ (bW 0).2) (W.smul_mem _ (bW 1).2))⟩
      have hlin := Fintype.linearIndependent_iff.mp bW.linearIndependent ![c 2, c 3]
        (Subtype.ext (by simpa [Fin.sum_univ_two, hc0x] using hc'))
      intro i; fin_cases i <;>
        [exact (smul_eq_zero.mp hc0x).resolve_right hx₁_ne; exact hc1; exact hlin 0; exact hlin 1]
    refine ⟨basisEquivOfLI hli, Or.inr <| Or.inl <| conj_basisEquivOfLI D _ hli fun i ↦ ?_⟩
    fin_cases i <;> dsimp <;> [rw [hf0, map_zero];
      rw [show D (f 1) = f 0 from rfl, basisEquivOfLI_apply];
      rw [hf2, map_zero]; rw [hf3, map_zero]] <;> ext j <;> fin_cases j <;> simp
  · let bR := Module.finBasisOfFinrankEq K (LinearMap.range D) hr2
    obtain ⟨v₂, hv₂⟩ := (bR 0).2; obtain ⟨v₄, hv₄⟩ := (bR 1).2
    let f : Fin 4 → Fin 4 → K := ![(bR 0 : Fin 4 → K), v₂, (bR 1 : Fin 4 → K), v₄]
    have hf0 : D (f 0) = 0 := LinearMap.mem_ker.mp (hle (bR 0).2)
    have hf2 : D (f 2) = 0 := LinearMap.mem_ker.mp (hle (bR 1).2)
    have hli : LinearIndependent K f := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have h13 := Fintype.linearIndependent_iff.mp bR.linearIndependent ![c 1, c 3] <|
        Subtype.ext <| by
          have h : c 1 • f 0 + c 3 • f 2 = 0 := by
            simpa [Fin.sum_univ_four, hf0, hf2, show D (f 1) = f 0 from hv₂,
              show D (f 3) = f 2 from hv₄] using congrArg D hc
          simpa [Fin.sum_univ_two, f] using h
      have hc1 : c 1 = 0 := h13 0; have hc3 : c 3 = 0 := h13 1
      have h02 := Fintype.linearIndependent_iff.mp bR.linearIndependent ![c 0, c 2]
        (Subtype.ext (by simpa [f, Fin.sum_univ_four, hc1, hc3] using hc))
      intro i; fin_cases i <;> [exact h02 0; exact hc1; exact h02 1; exact hc3]
    refine ⟨basisEquivOfLI hli, Or.inr <| Or.inr <| conj_basisEquivOfLI D _ hli fun i ↦ ?_⟩
    fin_cases i <;> dsimp <;> [rw [hf0, map_zero];
      rw [show D (f 1) = f 0 from hv₂, basisEquivOfLI_apply];
      rw [hf2, map_zero]; rw [show D (f 3) = f 2 from hv₄, basisEquivOfLI_apply]] <;>
      ext j <;> fin_cases j <;> simp

private lemma selfAdjoint_alt_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ω : LinearMap.BilinForm K (TrivialH4 K)} (halt : ω.IsAlt)
    {D : TrivialH4 K →ₗ[K] TrivialH4 K} (hself : ∀ x y, ω (D x) y = ω x (D y))
    {a b : TrivialH4 K} (hD : D b = a) : ω a b = 0 :=
  (mul_eq_zero.mp (by have h := hself b b; rw [hD, ← halt.neg_eq a b] at h
                      linear_combination h : 2 * ω a b = 0)).resolve_left h2

/-- No symplectic form on `TrivialH4 K` (`2 ≠ 0`) is self-adjoint wrt `TrivialH4.endD1 K`. -/
theorem trivialD1_no_symplectic_selfAdjoint {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (ω : LinearMap.BilinForm K (TrivialH4 K)) (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hself : ∀ x y : TrivialH4 K, ω (TrivialH4.endD1 K x) y = ω x (TrivialH4.endD1 K y)) :
    False := by
  let e := TrivialH4.eVec (K := K)
  have hD1 : TrivialH4.endD1 K (e 1) = e 0 := by ext i; fin_cases i <;> simp [e]
  have hD2 : TrivialH4.endD1 K (e 2) = 0 := by ext i; fin_cases i <;> simp [e]
  have hD3 : TrivialH4.endD1 K (e 3) = 0 := by ext i; fin_cases i <;> simp [e]
  have h01 : ω (e 0) (e 1) = 0 := selfAdjoint_alt_zero h2 halt hself hD1
  have h02 : ω (e 0) (e 2) = 0 := by simpa [hD1, hD2] using hself (e 1) (e 2)
  have h03 : ω (e 0) (e 3) = 0 := by simpa [hD1, hD3] using hself (e 1) (e 3)
  simpa [e] using congrArg (fun u : TrivialH4 K ↦ u.toTuple 0) <| hnd.1 (e 0) fun y ↦ by
    rw [TrivialH4.decompose y]; simp [e, halt.self_eq_zero, h01, h02, h03]

private def trivialD2ScaleEquiv {K : Type*} [Field K] (a₂₃ a₂₄ s : K) (ha : a₂₃ ≠ 0)
    (hs : s ≠ 0) : TrivialH4 K ≃ₗ[K] TrivialH4 K where
  toFun u := TrivialH4.ofTuple ![s * a₂₃⁻¹ * u.toTuple 0, s * a₂₃⁻¹ * u.toTuple 1,
    u.toTuple 2 - a₂₄ * a₂₃⁻¹ * u.toTuple 3, u.toTuple 3]
  invFun v := TrivialH4.ofTuple ![s⁻¹ * a₂₃ * v.toTuple 0, s⁻¹ * a₂₃ * v.toTuple 1,
    v.toTuple 2 + a₂₄ * a₂₃⁻¹ * v.toTuple 3, v.toTuple 3]
  left_inv u := by ext i; fin_cases i <;> simp <;> field_simp [ha, hs]
  right_inv v := by ext i; fin_cases i <;> simp <;> field_simp [ha, hs]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private lemma trivialD2_prep {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ω : LinearMap.BilinForm K (TrivialH4 K)} (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hself : ∀ x y : TrivialH4 K, ω (TrivialH4.endD2 K x) y = ω x (TrivialH4.endD2 K y)) :
    ∃ ha : ω (TrivialH4.eVec 1) (TrivialH4.eVec 2) ≠ 0, ∀ (s : K) (hs : s ≠ 0),
      let T := trivialD2ScaleEquiv _ (ω (TrivialH4.eVec 1) (TrivialH4.eVec 3)) s ha hs
      (∀ x, T (TrivialH4.endD2 K x) = TrivialH4.endD2 K (T x)) ∧
        (∀ x y, ω (T x) (T y) = s * TrivialH4.stdOmega4 K x y) := by
  let e := TrivialH4.eVec (K := K)
  have hD1 : TrivialH4.endD2 K (e 1) = e 0 := by ext i; fin_cases i <;> simp [e]
  have hD2 : TrivialH4.endD2 K (e 2) = 0 := by ext i; fin_cases i <;> simp [e]
  have hD3 : TrivialH4.endD2 K (e 3) = e 2 := by ext i; fin_cases i <;> simp [e]
  have h01 := selfAdjoint_alt_zero h2 halt hself hD1
  have h02 : ω (e 0) (e 2) = 0 := by simpa [hD1, hD2] using hself (e 1) (e 2)
  have h23 := selfAdjoint_alt_zero h2 halt hself hD3
  have h03 : ω (e 0) (e 3) = ω (e 1) (e 2) := by simpa [hD1, hD3] using hself (e 1) (e 3)
  have ha23 : ω (TrivialH4.eVec 1) (TrivialH4.eVec 2) ≠ 0 := fun hz ↦ by
    simpa [e] using congrArg (fun u : TrivialH4 K ↦ u.toTuple 0) <| hnd.1 (e 0) fun y ↦
      by rw [TrivialH4.decompose y]; simp [e, halt.self_eq_zero, h01, h02, h03, hz]
  refine ⟨ha23, fun s hs ↦ ⟨fun x ↦ by ext i; fin_cases i <;> simp [trivialD2ScaleEquiv],
    fun x y ↦ ?_⟩⟩
  have hform (u v : TrivialH4 K) : ω u v = ω (e 1) (e 2) * TrivialH4.stdOmega4 K u v +
      ω (e 1) (e 3) * (u.toTuple 1 * v.toTuple 3 - u.toTuple 3 * v.toTuple 1) := by
    conv_lhs => rw [TrivialH4.decompose u, TrivialH4.decompose v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt.self_eq_zero, TrivialH4.stdOmega4_apply]
    rw [← halt.neg_eq (e 0) (e 1), ← halt.neg_eq (e 0) (e 2), ← halt.neg_eq (e 0) (e 3),
      ← halt.neg_eq (e 1) (e 2), ← halt.neg_eq (e 1) (e 3), ← halt.neg_eq (e 2) (e 3),
      h01, h02, h23, h03]; ring
  rw [hform]
  simp only [trivialD2ScaleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    TrivialH4.stdOmega4_apply, TrivialH4.toTuple_ofTuple, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, e]
  field_simp [ha23]; ring

/-- Normalize `ω` self-adjoint wrt `endD2` on `TrivialH4 K` to `e¹⁴ + e²³`. -/
theorem trivialD2_normalize {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ω : LinearMap.BilinForm K (TrivialH4 K)} (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hself : ∀ x y : TrivialH4 K, ω (TrivialH4.endD2 K x) y = ω x (TrivialH4.endD2 K y)) :
    ∃ eqv : JacobiJordan.SymplecticEquiv (TrivialH4.stdOmega4 K) ω,
      ∀ x : TrivialH4 K, eqv (TrivialH4.endD2 K x) = TrivialH4.endD2 K (eqv x) := by
  obtain ⟨ha, hsp⟩ := trivialD2_prep h2 halt hnd hself; obtain ⟨hc, hb⟩ := hsp 1 one_ne_zero
  exact ⟨{ toLinearEquiv := trivialD2ScaleEquiv _ _ 1 ha one_ne_zero
           map_mul' := fun _ _ ↦ by simp, map_bilin' := fun x y ↦ by simpa using hb x y }, hc⟩

/-- Literal `T` (`main.tex:734-738`) commutes with `endD2` and pulls `ω` to `-stdOmega4 K`. -/
theorem trivialD2_literal_pullback {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ω : LinearMap.BilinForm K (TrivialH4 K)} (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hself : ∀ x y : TrivialH4 K, ω (TrivialH4.endD2 K x) y = ω x (TrivialH4.endD2 K y)) :
    let a23 := ω (TrivialH4.eVec 1) (TrivialH4.eVec 2)
    let a24 := ω (TrivialH4.eVec 1) (TrivialH4.eVec 3)
    ∃ T : TrivialH4 K ≃ₗ[K] TrivialH4 K,
      (∀ u, (T u).toTuple = ![-(a23⁻¹ * u.toTuple 0), -(a23⁻¹ * u.toTuple 1),
        u.toTuple 2 - a24 * a23⁻¹ * u.toTuple 3, u.toTuple 3]) ∧
      (∀ x, T (TrivialH4.endD2 K x) = TrivialH4.endD2 K (T x)) ∧
      (∀ x y, ω (T x) (T y) = -(TrivialH4.stdOmega4 K x y)) := by
  obtain ⟨ha, hsp⟩ := trivialD2_prep h2 halt hnd hself
  have hs : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero; obtain ⟨hc, hb⟩ := hsp (-1) hs
  exact ⟨trivialD2ScaleEquiv _ (ω (TrivialH4.eVec 1) (TrivialH4.eVec 3)) (-1) ha hs,
    fun u ↦ by ext i; fin_cases i <;> simp [trivialD2ScaleEquiv],
    hc, fun x y ↦ by simpa using hb x y⟩

end Papers.arxiv_2405_15785
