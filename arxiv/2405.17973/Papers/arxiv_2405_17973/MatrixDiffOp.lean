module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Derivation.Coordinates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrix Differential Operators on Open Domains

This module defines partial derivative derivations `partialDeriv`, multi-index partial derivatives
`multiIndexPartialDeriv` via `TauCeti.multiIndexDeriv`, and finite-order `m × m` matrix differential
operators `MatrixDiffOp` built on `TauCeti.differentialOperators` over the canonical space
`SmoothMap Ω ℝ` of smooth real-valued functions on an open subset
`Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`, together with explicit coordinate
representations `matrixCoordDiffOp` matching Equation (1).

## Main declarations

* `Papers.arxiv_2405_17973.coordSmoothMap`: coordinate function `x ↦ x i` as a `SmoothMap Ω ℝ`.
* `Papers.arxiv_2405_17973.partialDeriv`: partial derivative `∂/∂xᵢ` as an `ℝ`-derivation on
  `SmoothMap Ω ℝ`.
* `Papers.arxiv_2405_17973.multiIndexPartialDeriv`: multi-index partial derivative `∂^α`.
* `Papers.arxiv_2405_17973.matrixDiffOpSubalgebra`: the associative `ℝ`-subalgebra of finite-order
  `m × m` matrix differential operators inside `Module.End ℝ (Fin m → SmoothMap Ω ℝ)`.
* `Papers.arxiv_2405_17973.MatrixDiffOp`: carrier type of finite-order `m × m` matrix differential
  operators, equipped with `Ring`, `Algebra ℝ`, commutator `LieRing`, and `LieAlgebra ℝ` instances.
* `Papers.arxiv_2405_17973.matrixCoordDiffOp`: the explicit matrix differential operator
  `∑_{|α| ≤ k} A_α(x) ∂^α`.
* `Papers.arxiv_2405_17973.linearPdeResidual`, `Papers.arxiv_2405_17973.IsLinearPdeSolution`:
  the linear PDE system `L u = 0`.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 2, Equations (1)–(2), lines 58–71.

## Formalization Notes

* None.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section PartialDeriv

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The `i`-th Euclidean coordinate `x ↦ x i` as a smooth function on `Ω`. -/
def coordSmoothMap (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    SmoothMap Ω ℝ :=
  SmoothMap.ofContDiff (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

@[simp]
theorem coordSmoothMap_apply (i : Fin n) (x : Ω) :
    coordSmoothMap Ω i x = x.1.ofLp i := by
  simp [coordSmoothMap]

/-- Partial derivative `∂/∂xᵢ` on `SmoothMap Ω ℝ` as an `ℝ`-derivation, built from
`SmoothMap.partialDerivCLM`. -/
def partialDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Derivation ℝ (SmoothMap Ω ℝ) (SmoothMap Ω ℝ) where
  toLinearMap := (SmoothMap.partialDerivCLM ℝ (Ω := Ω) (F := ℝ) i).toLinearMap
  map_one_eq_zero' := SmoothMap.lineDerivCLM_const ℝ (EuclideanSpace.single i 1) (1 : ℝ)
  leibniz' f g := by
    have hfg : f * g = SmoothMap.mulLeftCLM (𝕜 := ℝ) f g := by
      ext x; simp
    have h := SmoothMap.lineDerivCLM_mulLeftCLM (𝕜 := ℝ) (EuclideanSpace.single i 1) f g
    ext x
    change SmoothMap.partialDerivCLM ℝ i (f * g) x =
      (f • SmoothMap.partialDerivCLM ℝ i g + g • SmoothMap.partialDerivCLM ℝ i f) x
    rw [hfg, SmoothMap.partialDerivCLM_def, h]
    simp [mul_comm, add_comm]

theorem partialDeriv_def (i : Fin n) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i f = SmoothMap.partialDerivCLM ℝ i f := by
  rfl

@[simp]
theorem partialDeriv_apply (i : Fin n) (f : SmoothMap Ω ℝ) (x : Ω) :
    partialDeriv Ω i f x = fderivWithin ℝ f.extend Ω x.1 (EuclideanSpace.single i 1) := by
  rfl

theorem partialDeriv_apply_eq_fderiv (i : Fin n) (f : SmoothMap Ω ℝ) (x : Ω) :
    partialDeriv Ω i f x = fderiv ℝ f.extend x.1 (EuclideanSpace.single i 1) :=
  SmoothMap.lineDerivCLM_apply_eq_fderiv ℝ (EuclideanSpace.single i 1) f x

theorem partialDeriv_ofContDiffOn_eq_fderiv (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ContDiffOn ℝ ∞ g Ω) (x : Ω) :
    partialDeriv Ω i (SmoothMap.ofContDiffOn g hg) x =
      fderiv ℝ g x.1 (EuclideanSpace.single i 1) :=
  SmoothMap.lineDerivCLM_ofContDiffOn_eq_fderiv ℝ (EuclideanSpace.single i 1) g hg x

@[simp]
theorem partialDeriv_const (i : Fin n) (c : ℝ) :
    partialDeriv Ω i (SmoothMap.const c) = 0 :=
  SmoothMap.lineDerivCLM_const ℝ (EuclideanSpace.single i 1) c

@[simp]
theorem partialDeriv_coordSmoothMap (i j : Fin n) :
    partialDeriv Ω i (coordSmoothMap Ω j) = if j = i then 1 else 0 := by
  ext x
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  change SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single i 1)
    (SmoothMap.ofContDiff pj pj.contDiff) x = _
  rw [SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, pj.fderiv]
  by_cases hji : j = i
  · subst hji; simp [pj]
  · simp [pj, hji]

/-- Mixed partial derivatives commute on `SmoothMap Ω ℝ` by Schwarz symmetry. -/
theorem partialDeriv_comm (i j : Fin n) :
    Commute (partialDeriv Ω i : Module.End ℝ (SmoothMap Ω ℝ)) (partialDeriv Ω j) := by
  ext f x
  exact DFunLike.congr_fun (SmoothMap.partialDerivCLM_comm ℝ i j f) x

/-- Multi-index partial derivative `∂^α = ∂_{x₁}^{α₁} ⋯ ∂_{xₙ}^{αₙ}` on `SmoothMap Ω ℝ` via
`TauCeti.multiIndexDeriv`. -/
def multiIndexPartialDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (α : Fin n → ℕ) : Module.End ℝ (SmoothMap Ω ℝ) :=
  TauCeti.multiIndexDeriv (partialDeriv Ω) partialDeriv_comm α

theorem multiIndexPartialDeriv_def (α : Fin n → ℕ) :
    multiIndexPartialDeriv Ω α =
      TauCeti.multiIndexDeriv (partialDeriv Ω) partialDeriv_comm α := by
  rfl

@[simp]
theorem multiIndexPartialDeriv_zero :
    multiIndexPartialDeriv Ω 0 = 1 :=
  TauCeti.multiIndexDeriv_zero _ _

theorem multiIndexPartialDeriv_add (α β : Fin n → ℕ) :
    multiIndexPartialDeriv Ω (α + β) =
      multiIndexPartialDeriv Ω α * multiIndexPartialDeriv Ω β :=
  TauCeti.multiIndexDeriv_add _ _ α β

@[simp]
theorem multiIndexPartialDeriv_single (i : Fin n) (k : ℕ) :
    multiIndexPartialDeriv Ω (Pi.single i k) =
      (partialDeriv Ω i : Module.End ℝ (SmoothMap Ω ℝ)) ^ k :=
  TauCeti.multiIndexDeriv_single _ _ i k

end PartialDeriv

section MatrixDiffOp

variable {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The associative `ℝ`-subalgebra of finite-order `m × m` matrix differential operators on
`SmoothMap Ω ℝ`, built inside `Module.End ℝ (Fin m → SmoothMap Ω ℝ)` via Grothendieck's order
filtration `TauCeti.differentialOperators`. -/
def matrixDiffOpSubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Subalgebra ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ)) where
  carrier :=
    { D | ∃ k : ℕ,
      D ∈ TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
        (Fin m → SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) k }
  mul_mem' := by
    rintro P Q ⟨k₁, hP⟩ ⟨k₂, hQ⟩
    exact ⟨k₁ + k₂, TauCeti.comp_mem_differentialOperators hP hQ⟩
  one_mem' := ⟨0, LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
    (LinearMap.id : (Fin m → SmoothMap Ω ℝ) →ₗ[SmoothMap Ω ℝ] (Fin m → SmoothMap Ω ℝ))⟩
  add_mem' := by
    rintro P Q ⟨k₁, hP⟩ ⟨k₂, hQ⟩
    refine ⟨max k₁ k₂, Submodule.add_mem _ ?_ ?_⟩
    · exact TauCeti.differentialOperators_mono (le_max_left k₁ k₂) hP
    · exact TauCeti.differentialOperators_mono (le_max_right k₁ k₂) hQ
  zero_mem' := ⟨0, Submodule.zero_mem _⟩
  algebraMap_mem' r := ⟨0, LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
    (r • (LinearMap.id : (Fin m → SmoothMap Ω ℝ) →ₗ[SmoothMap Ω ℝ] (Fin m → SmoothMap Ω ℝ)))⟩

/-- Carrier type of finite-order `m × m` matrix differential operators over `SmoothMap Ω ℝ`. -/
structure MatrixDiffOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) where
  /-- Underlying `ℝ`-linear endomorphism of `Fin m → SmoothMap Ω ℝ`. -/
  toEnd : Module.End ℝ (Fin m → SmoothMap Ω ℝ)
  /-- Proof that `toEnd` has finite differential order in `TauCeti.differentialOperators`. -/
  mem_subalgebra : toEnd ∈ matrixDiffOpSubalgebra Ω m

namespace MatrixDiffOp

/-- Equivalence between `MatrixDiffOp Ω m` and the subalgebra `matrixDiffOpSubalgebra Ω m`. -/
def equivSubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    MatrixDiffOp Ω m ≃ matrixDiffOpSubalgebra Ω m where
  toFun L := ⟨L.toEnd, L.mem_subalgebra⟩
  invFun L := ⟨L.1, L.2⟩
  left_inv L := by cases L; rfl
  right_inv L := by cases L; rfl

/-- Apply a matrix differential operator `L : MatrixDiffOp Ω m` to a tuple of smooth functions
`u : Fin m → SmoothMap Ω ℝ`. -/
def apply (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    Fin m → SmoothMap Ω ℝ :=
  L.toEnd u

theorem apply_def (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    L.apply u = L.toEnd u := by
  rfl

/-- `MatrixDiffOp.toEnd` is injective. -/
theorem toEnd_injective :
    Function.Injective (MatrixDiffOp.toEnd (Ω := Ω) (m := m)) := by
  intro a b h
  cases a; cases b; congr

@[ext]
theorem ext {L₁ L₂ : MatrixDiffOp Ω m}
    (h : ∀ u : Fin m → SmoothMap Ω ℝ, L₁.apply u = L₂.apply u) : L₁ = L₂ := by
  apply toEnd_injective
  exact LinearMap.ext h

instance instZero : Zero (MatrixDiffOp Ω m) where
  zero := ⟨0, (matrixDiffOpSubalgebra Ω m).zero_mem⟩

instance instOne : One (MatrixDiffOp Ω m) where
  one := ⟨1, (matrixDiffOpSubalgebra Ω m).one_mem⟩

instance instAdd : Add (MatrixDiffOp Ω m) where
  add P Q := ⟨P.toEnd + Q.toEnd, (matrixDiffOpSubalgebra Ω m).add_mem P.2 Q.2⟩

instance instNeg : Neg (MatrixDiffOp Ω m) where
  neg P := ⟨-P.toEnd, (matrixDiffOpSubalgebra Ω m).neg_mem P.2⟩

instance instSub : Sub (MatrixDiffOp Ω m) where
  sub P Q := ⟨P.toEnd - Q.toEnd, (matrixDiffOpSubalgebra Ω m).sub_mem P.2 Q.2⟩

instance instMul : Mul (MatrixDiffOp Ω m) where
  mul P Q := ⟨P.toEnd * Q.toEnd, (matrixDiffOpSubalgebra Ω m).mul_mem P.2 Q.2⟩

instance instSMulNat : SMul ℕ (MatrixDiffOp Ω m) where
  smul k P := ⟨k • P.toEnd, nsmul_mem P.2 k⟩

instance instSMulInt : SMul ℤ (MatrixDiffOp Ω m) where
  smul k P := ⟨k • P.toEnd, zsmul_mem P.2 k⟩

instance instPowNat : Pow (MatrixDiffOp Ω m) ℕ where
  pow P k := ⟨P.toEnd ^ k, (matrixDiffOpSubalgebra Ω m).pow_mem P.2 k⟩

instance instNatCast : NatCast (MatrixDiffOp Ω m) where
  natCast k := ⟨k, SetLike.coe_mem (k : matrixDiffOpSubalgebra Ω m)⟩

instance instIntCast : IntCast (MatrixDiffOp Ω m) where
  intCast k := ⟨k, SetLike.coe_mem (k : matrixDiffOpSubalgebra Ω m)⟩

/-- Associative ring structure on `MatrixDiffOp Ω m` under operator composition. -/
instance instRing : Ring (MatrixDiffOp Ω m) :=
  toEnd_injective.ring MatrixDiffOp.toEnd rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Real scalar multiplication on `MatrixDiffOp Ω m`. -/
instance instSMulReal : SMul ℝ (MatrixDiffOp Ω m) where
  smul r P := ⟨r • P.toEnd, (matrixDiffOpSubalgebra Ω m).smul_mem P.2 r⟩

/-- Associative `ℝ`-algebra structure on `MatrixDiffOp Ω m`. -/
instance instAlgebra : Algebra ℝ (MatrixDiffOp Ω m) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ _ r, (matrixDiffOpSubalgebra Ω m).algebraMap_mem r⟩
      map_one' := by
        apply toEnd_injective
        exact map_one (algebraMap ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ)))
      map_mul' := fun a b ↦ by
        apply toEnd_injective
        exact map_mul (algebraMap ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ))) a b
      map_zero' := by
        apply toEnd_injective
        exact map_zero (algebraMap ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ)))
      map_add' := fun a b ↦ by
        apply toEnd_injective
        exact map_add (algebraMap ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ))) a b }
  commutes' r P := by apply toEnd_injective; exact Algebra.commutes r P.toEnd
  smul_def' r P := by apply toEnd_injective; exact Algebra.smul_def r P.toEnd

/-- Commutator Lie ring structure `⁅P, Q⁆ = P * Q - Q * P` on `MatrixDiffOp Ω m`. -/
instance instLieRing : LieRing (MatrixDiffOp Ω m) :=
  LieRing.ofAssociativeRing

/-- Commutator Lie `ℝ`-algebra structure on `MatrixDiffOp Ω m`. -/
instance instLieAlgebra : LieAlgebra ℝ (MatrixDiffOp Ω m) :=
  LieAlgebra.ofAssociativeAlgebra

theorem lie_eq (P Q : MatrixDiffOp Ω m) : ⁅P, Q⁆ = P * Q - Q * P :=
  LieRing.of_associative_ring_bracket P Q

@[simp]
theorem apply_one (u : Fin m → SmoothMap Ω ℝ) :
    (1 : MatrixDiffOp Ω m).apply u = u := by
  rfl

@[simp]
theorem apply_zero (u : Fin m → SmoothMap Ω ℝ) :
    (0 : MatrixDiffOp Ω m).apply u = 0 := by
  rfl

@[simp]
theorem apply_add (L₁ L₂ : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    (L₁ + L₂).apply u = L₁.apply u + L₂.apply u := by
  rfl

@[simp]
theorem apply_neg (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    (-L).apply u = -L.apply u := by
  rfl

@[simp]
theorem apply_sub (L₁ L₂ : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    (L₁ - L₂).apply u = L₁.apply u - L₂.apply u := by
  rfl

@[simp]
theorem apply_smul (c : ℝ) (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    (c • L).apply u = c • L.apply u := by
  rfl

@[simp]
theorem apply_mul (L₁ L₂ : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    (L₁ * L₂).apply u = L₁.apply (L₂.apply u) := by
  rfl

@[simp]
theorem apply_algebraMap (r : ℝ) (u : Fin m → SmoothMap Ω ℝ) :
    (algebraMap ℝ (MatrixDiffOp Ω m) r).apply u = r • u := by
  change (algebraMap ℝ (Module.End ℝ (Fin m → SmoothMap Ω ℝ)) r) u = r • u
  simp

@[simp]
theorem apply_map_add (L : MatrixDiffOp Ω m) (u v : Fin m → SmoothMap Ω ℝ) :
    L.apply (u + v) = L.apply u + L.apply v :=
  L.toEnd.map_add u v

@[simp]
theorem apply_map_zero (L : MatrixDiffOp Ω m) :
    L.apply 0 = 0 :=
  L.toEnd.map_zero

@[simp]
theorem apply_map_neg (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    L.apply (-u) = -L.apply u :=
  L.toEnd.map_neg u

@[simp]
theorem apply_map_sub (L : MatrixDiffOp Ω m) (u v : Fin m → SmoothMap Ω ℝ) :
    L.apply (u - v) = L.apply u - L.apply v :=
  L.toEnd.map_sub u v

@[simp]
theorem apply_map_smul (L : MatrixDiffOp Ω m) (c : ℝ) (u : Fin m → SmoothMap Ω ℝ) :
    L.apply (c • u) = c • L.apply u :=
  L.toEnd.map_smul c u

@[simp]
theorem apply_sum {ι : Type*} (s : Finset ι) (f : ι → MatrixDiffOp Ω m)
    (u : Fin m → SmoothMap Ω ℝ) :
    (∑ k ∈ s, f k).apply u = ∑ k ∈ s, (f k).apply u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact apply_zero u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (apply_add (f a) (∑ k ∈ s, f k) u).trans (congrArg (apply (f a) u + ·) ih)

theorem apply_map_sum {ι : Type*} (L : MatrixDiffOp Ω m) (s : Finset ι)
    (f : ι → Fin m → SmoothMap Ω ℝ) :
    L.apply (∑ k ∈ s, f k) = ∑ k ∈ s, L.apply (f k) :=
  map_sum L.toEnd f s

end MatrixDiffOp

/-- Single multi-index matrix differential operator `u ↦ A(x) ∂^α u` as an `ℝ`-linear endomorphism
of `Fin m → SmoothMap Ω ℝ`. -/
def matrixMonomialEnd (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) :
    Module.End ℝ (Fin m → SmoothMap Ω ℝ) where
  toFun u i := ∑ j : Fin m, A i j * multiIndexPartialDeriv Ω α (u j)
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    ext i
    simp [Algebra.mul_smul_comm, Finset.smul_sum]

@[simp]
theorem matrixMonomialEnd_apply (α : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) (u : Fin m → SmoothMap Ω ℝ) (i : Fin m) :
    matrixMonomialEnd Ω α A u i = ∑ j : Fin m, A i j * multiIndexPartialDeriv Ω α (u j) := by
  rfl

private theorem matrixMonomialEnd_mem_differentialOperators (α : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) :
    matrixMonomialEnd Ω α A ∈
      TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
        (Fin m → SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) (∑ i, α i) := by
  let projR (j : Fin m) : (Fin m → SmoothMap Ω ℝ) →ₗ[ℝ] SmoothMap Ω ℝ :=
    (LinearMap.proj (R := SmoothMap Ω ℝ) (φ := fun _ : Fin m ↦ SmoothMap Ω ℝ) j).restrictScalars ℝ
  let mulR (i j : Fin m) : SmoothMap Ω ℝ →ₗ[ℝ] SmoothMap Ω ℝ :=
    (LinearMap.toSpanSingleton (SmoothMap Ω ℝ) (SmoothMap Ω ℝ) (A i j)).restrictScalars ℝ
  let singleR (i : Fin m) : SmoothMap Ω ℝ →ₗ[ℝ] (Fin m → SmoothMap Ω ℝ) :=
    (LinearMap.single (R := SmoothMap Ω ℝ)
      (φ := fun _ : Fin m ↦ SmoothMap Ω ℝ) i).restrictScalars ℝ
  have hterm : ∀ i j : Fin m,
      (singleR i ∘ₗ (mulR i j ∘ₗ (multiIndexPartialDeriv Ω α ∘ₗ projR j))) ∈
        TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
          (Fin m → SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) (∑ l, α l) := by
    intro i j
    have hproj : projR j ∈
        TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
          (Fin m → SmoothMap Ω ℝ) (SmoothMap Ω ℝ) 0 :=
      LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
        (LinearMap.proj (R := SmoothMap Ω ℝ) (φ := fun _ : Fin m ↦ SmoothMap Ω ℝ) j)
    have hderiv : multiIndexPartialDeriv Ω α ∈
        TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
          (SmoothMap Ω ℝ) (SmoothMap Ω ℝ) (∑ l, α l) :=
      TauCeti.multiIndexDeriv_mem_differentialOperators _ _ α
    have hmul : mulR i j ∈
        TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
          (SmoothMap Ω ℝ) (SmoothMap Ω ℝ) 0 :=
      LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
        (LinearMap.toSpanSingleton (SmoothMap Ω ℝ) (SmoothMap Ω ℝ) (A i j))
    have hsingle : singleR i ∈
        TauCeti.differentialOperators ℝ (SmoothMap Ω ℝ)
          (SmoothMap Ω ℝ) (Fin m → SmoothMap Ω ℝ) 0 :=
      LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
        (LinearMap.single (R := SmoothMap Ω ℝ) (φ := fun _ : Fin m ↦ SmoothMap Ω ℝ) i)
    have h1 := TauCeti.comp_mem_differentialOperators hderiv hproj
    rw [Nat.add_zero] at h1
    have h2 := TauCeti.comp_mem_differentialOperators hmul h1
    rw [Nat.zero_add] at h2
    have h3 := TauCeti.comp_mem_differentialOperators hsingle h2
    rw [Nat.zero_add] at h3
    exact h3
  have heq : matrixMonomialEnd Ω α A =
      ∑ i : Fin m, ∑ j : Fin m,
        singleR i ∘ₗ (mulR i j ∘ₗ (multiIndexPartialDeriv Ω α ∘ₗ projR j)) := by
    ext u i x
    simp [projR, mulR, singleR, Pi.single_apply, Finset.sum_apply, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ hterm i j

/-- Single multi-index matrix differential operator `A(x) ∂^α` as an element of
`MatrixDiffOp Ω m`. -/
def matrixMonomialDiffOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) : MatrixDiffOp Ω m :=
  ⟨matrixMonomialEnd Ω α A, ⟨∑ i, α i, matrixMonomialEnd_mem_differentialOperators α A⟩⟩

@[simp]
theorem matrixMonomialDiffOp_apply (α : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) (u : Fin m → SmoothMap Ω ℝ) (i : Fin m) :
    (matrixMonomialDiffOp Ω α A).apply u i =
      ∑ j : Fin m, A i j * multiIndexPartialDeriv Ω α (u j) := by
  rfl

/-- Explicit matrix differential operator of order `k`:
`L u = ∑_{|α| ≤ k} A_α(x) ∂^α u`, matching Equation (1). -/
def matrixCoordDiffOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) :
    MatrixDiffOp Ω m :=
  ∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s, matrixMonomialDiffOp Ω α (A α)

theorem matrixCoordDiffOp_def (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ)) :
    matrixCoordDiffOp Ω k A =
      ∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s, matrixMonomialDiffOp Ω α (A α) := by
  rfl

@[simp]
theorem matrixCoordDiffOp_apply (k : ℕ)
    (A : (Fin n → ℕ) → Matrix (Fin m) (Fin m) (SmoothMap Ω ℝ))
    (u : Fin m → SmoothMap Ω ℝ) (i : Fin m) :
    (matrixCoordDiffOp Ω k A).apply u i =
      ∑ s ∈ range (k + 1), ∑ α ∈ piAntidiag univ s,
        ∑ j : Fin m, A α i j * multiIndexPartialDeriv Ω α (u j) := by
  rw [matrixCoordDiffOp_def]
  simp [Finset.sum_apply]

/-- The left-hand side `L u` of the linear PDE system `L u = 0`. -/
def linearPdeResidual (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    Fin m → SmoothMap Ω ℝ :=
  L.apply u

@[simp]
theorem linearPdeResidual_apply (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    linearPdeResidual L u = L.apply u := by
  rfl

/-- Solution predicate `L u = 0` for a system of linear partial differential equations
(Equation (2)). -/
def IsLinearPdeSolution (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) : Prop :=
  L.apply u = 0

@[simp]
theorem isLinearPdeSolution_iff (L : MatrixDiffOp Ω m) (u : Fin m → SmoothMap Ω ℝ) :
    IsLinearPdeSolution L u ↔ L.apply u = 0 :=
  Iff.rfl

end MatrixDiffOp

end Papers.arxiv_2405_17973
