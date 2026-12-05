module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy G. Bardakov, Nafaa Chbili, Tatyana
   A. Kozlovskaya, "Extensions of braid group representations to the monoid of singular braids",
   arXiv:2403.00516, https://arxiv.org/abs/2403.00516v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2403_00516.KrammerRep
public import TauCeti.KnotTheory.Burau.Basic

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Exterior Square of the Burau Representation and Representation Defects

This module formalizes Section 5 of Valeriy G. Bardakov, Nafaa Chbili, and
Tatyana A. Kozlovskaya, *Extensions of braid group representations to the monoid of singular
braids* (`arXiv:2403.00516v1`), under standard Lean axioms.

Given two group representations `φ, ψ : G →* GL l R`, we define the additive defect
`d_g = φ(g) - ψ(g)` and multiplicative defect `k_g = φ(g)⁻¹ ψ(g)`. We construct the second exterior
power `doubleBurauRep` (`φ_{DB}`) of `TauCeti.KnotTheory.burau` genuinely on Mathlib's exterior
square `⋀[R]^2 (Fin n → R)` in the ordered wedge basis `wedgeStrandBasis R n`
(`u_{k, l} = e_k ∧ e_l` for `k < l`), derive the six-case action of `φ_{DB}(σ_i)` and its inverse,
compute the additive and multiplicative defects comparing `doubleBurauRep` with `lkbRep`, and
evaluate all explicit `3 × 3` and `6 × 6` generator matrices on `B_3` and `B_4`.

## Main declarations

- `Papers.arxiv_2403_00516.additiveDefect`, `Papers.arxiv_2403_00516.multiplicativeDefect`:
  additive and multiplicative defects of linear group representations and cocycle identities.
- `Papers.arxiv_2403_00516.wedgeStrandBasis`, `Papers.arxiv_2403_00516.exteriorSquareMatrix`,
  `Papers.arxiv_2403_00516.exteriorSquareGL`, `Papers.arxiv_2403_00516.doubleBurauMatrix`,
  `Papers.arxiv_2403_00516.doubleBurauRep`: ordered wedge basis of `⋀[R]^2 (Fin n → R)`,
  covariant row-action exterior square, and exterior-square Burau representation `φ_{DB}`.
- `Papers.arxiv_2403_00516.doubleBurau_wedgeStrandBasis_adjPair`,
  `Papers.arxiv_2403_00516.row_doubleBurauMatrix_adjPair`,
  `Papers.arxiv_2403_00516.paperDoubleBurauMatrix`,
  `Papers.arxiv_2403_00516.exists_transcendental_doubleBurau_ne_paper`,
  `Papers.arxiv_2403_00516.exists_transcendental_paperDoubleBurau_not_braid`: repaired six-case
  formulas (`u_{i, i+1} ↦ -q u_{i, i+1}`) and transcendental counterexamples to `1 - q`.
- `Papers.arxiv_2403_00516.braidAdditiveDefect`,
  `Papers.arxiv_2403_00516.braidMultiplicativeDefect`,
  `Papers.arxiv_2403_00516.exists_transcendental_braidAdditiveDefect_disjoint_zero`,
  `Papers.arxiv_2403_00516.exists_transcendental_braidMultiplicativeDefect_offDiag`,
  `Papers.arxiv_2403_00516.exists_transcendental_defect_adjPair_ne_paper`: braid representation
  defects, repaired generator formulas, and complex transcendental counterexamples.
- `Papers.arxiv_2403_00516.doubleBurauMatrixThree`,
  `Papers.arxiv_2403_00516.doubleBurauRepThree`,
  `Papers.arxiv_2403_00516.braidAdditiveDefectThree`,
  `Papers.arxiv_2403_00516.braidMultiplicativeDefectThree`,
  `Papers.arxiv_2403_00516.doubleBurauMatrixFour`, `Papers.arxiv_2403_00516.doubleBurauRepFour`,
  `Papers.arxiv_2403_00516.braidAdditiveDefectFour`,
  `Papers.arxiv_2403_00516.braidMultiplicativeDefectFour`: `3 × 3` and `6 × 6` matrices.

## Source correspondence

- `LBKR17.tex` (`arXiv:2403.00516v1`), Section 5:
  - Definition 5.1 (lines 663–666): `additiveDefect`, `multiplicativeDefect`.
  - Subsection 5.1 (lines 671–686): `wedgeStrandBasis`, `exteriorSquareMatrix`, `doubleBurauRep`.
  - Proposition 5.2 (lines 690–697): `doubleBurau_wedgeStrandBasis_*`, `row_doubleBurauMatrix_*`.
  - Definition 5.3 (lines 701–710): `braidAdditiveDefect`, `braidMultiplicativeDefect`.
  - Proposition 5.4 (lines 719–738): `row_doubleBurauRep_sigma_inv_*`,
    `row_braidAdditiveDefect_sigma_*`, `row_braidMultiplicativeDefect_sigma_*`.
  - Examples 5.5 & 5.6 (lines 746–979): `doubleBurauMatrixThree_*`, `doubleBurauMatrixFour_*`,
    `coe_doubleBurauRepThree_sigma_*_inv`, `coe_doubleBurauRepFour_sigma_*_inv`,
    `coe_braidMultiplicativeDefectThree_sigma_*`, `coe_braidMultiplicativeDefectFour_sigma_*`,
    `braidAdditiveDefectThree_sigma_*`, `braidAdditiveDefectFour_sigma_*`.

## Formalization Notes

In `arXiv:2403.00516v1`, Section 5 contains formula discrepancies repaired here
and accompanied by counterexamples over `ℂ` with `ℚ`-algebraically independent `t, q`:

1. **Proposition 5.2 (line 693)**: On `u_{i, i+1} = e_i ∧ e_{i+1}`, the Burau action gives
   `((1 - q) e_i + q e_{i+1}) ∧ e_i = -q u_{i, i+1}`, whereas line 693 prints `(1 - q) u_{i, i+1}`,
   breaking the braid relation on `B_3` (`exists_transcendental_doubleBurau_ne_paper`,
   `exists_transcendental_paperDoubleBurau_not_braid`).
2. **Proposition 5.4 (lines 712–736) and Examples 5.5–5.6 (lines 746–979)**:
   - Propagating `1 - q` on `u_{i, i+1}` yields `-1 / (q - 1)` instead of `-q⁻¹`,
     `-t q^2 / (q - 1)` instead of `-t q`, and `t q^2 + q - 1` instead of `t q^2 + q`
     (`exists_transcendental_defect_adjPair_ne_paper`).
   - Line 712 swaps `g_i` and `h_i` relative to Definition 5.3 and Examples 5.5–5.6, displaying
     `φ_{LKB}(σ_i) - φ_{DB}(σ_i) = -d_{σ_i}`.
   - Line 728 prints `v_{k, l} ↦ v_{k, l}` instead of `0` on disjoint pairs `{k, l} ∩ {i, i+1} = ∅`
     (`exists_transcendental_braidAdditiveDefect_disjoint_zero`).
   - Line 734 prints `w_{k, i+1} + (q - 1) w_{k+1, i+1}` instead of
     `w_{k, i+1} + (q - 1) w_{i, i+1}` for `k < i, l = i + 1`
     (`exists_transcendental_braidMultiplicativeDefect_offDiag`).
-/

@[expose] public section

open Matrix TauCeti.BraidGroup

namespace Papers.arxiv_2403_00516

/-! ### 1. Additive and Multiplicative Defects of Linear Group Representations -/

section RepresentationDefects

variable {G l R : Type*} [Group G] [Fintype l] [DecidableEq l] [CommRing R]

/-- The additive defect `d_g = φ(g) - ψ(g)` of `g : G` for `φ, ψ : G →* GL l R`. -/
def additiveDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) : Matrix l l R :=
  (φ g : Matrix l l R) - (ψ g : Matrix l l R)
/-- Definitional unfolding of `additiveDefect`. -/
theorem additiveDefect_def (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    additiveDefect φ ψ g = (φ g : Matrix l l R) - (ψ g : Matrix l l R) := (rfl)
/-- Entrywise evaluation of `additiveDefect`. -/
@[simp, grind =] theorem additiveDefect_apply (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G)
    (a b : l) : additiveDefect φ ψ g a b = (φ g : Matrix l l R) a b - (ψ g : Matrix l l R) a b :=
  (rfl)
/-- The additive defect at `1` is `0`. -/
@[simp, grind =] theorem additiveDefect_one (φ ψ : G →* Matrix.GeneralLinearGroup l R) :
    additiveDefect φ ψ 1 = 0 := by simp [additiveDefect_def]
/-- The additive defect of a representation with respect to itself is `0`. -/
@[simp, grind =] theorem additiveDefect_self (φ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    additiveDefect φ φ g = 0 := sub_self _
/-- Swapping the two representations negates `additiveDefect`. -/
theorem additiveDefect_swap (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    additiveDefect φ ψ g = -additiveDefect ψ φ g := (neg_sub _ _).symm
/-- Decomposition `φ(g) - d_g = ψ(g)` for `additiveDefect`. -/
@[simp, grind =] theorem sub_additiveDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    (φ g : Matrix l l R) - additiveDefect φ ψ g = (ψ g : Matrix l l R) := sub_sub_cancel _ _
/-- Product identity `d_{g h} = d_g φ(h) + ψ(g) d_h` for `additiveDefect`. -/
theorem additiveDefect_mul (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g h : G) :
    additiveDefect φ ψ (g * h) =
      additiveDefect φ ψ g * (φ h : Matrix l l R) +
        (ψ g : Matrix l l R) * additiveDefect φ ψ h := by
  simp only [additiveDefect_def, map_mul, Units.val_mul, sub_mul, mul_sub]; abel

/-- The multiplicative defect `k_g = φ(g)⁻¹ * ψ(g)` of `g : G` for `φ, ψ : G →* GL l R`. -/
def multiplicativeDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    Matrix.GeneralLinearGroup l R := (φ g)⁻¹ * ψ g
/-- Definitional unfolding of `multiplicativeDefect`. -/
theorem multiplicativeDefect_def (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g : G) :
    multiplicativeDefect φ ψ g = (φ g)⁻¹ * ψ g := (rfl)
/-- The multiplicative defect at `1` is `1`. -/
@[simp, grind =] theorem multiplicativeDefect_one (φ ψ : G →* Matrix.GeneralLinearGroup l R) :
    multiplicativeDefect φ ψ 1 = 1 := by simp [multiplicativeDefect_def]
/-- The multiplicative defect of a representation with respect to itself is `1`. -/
@[simp, grind =] theorem multiplicativeDefect_self (φ : G →* Matrix.GeneralLinearGroup l R)
    (g : G) : multiplicativeDefect φ φ g = 1 := inv_mul_cancel (φ g)
/-- Underlying matrix of `multiplicativeDefect φ ψ g`. -/
@[simp, grind =] theorem coe_multiplicativeDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R)
    (g : G) : (multiplicativeDefect φ ψ g : Matrix l l R) =
      (((φ g)⁻¹ : Matrix.GeneralLinearGroup l R) : Matrix l l R) * (ψ g : Matrix l l R) := (rfl)
/-- Reconstruction identity `φ(g) * k_g = ψ(g)` in `Matrix.GeneralLinearGroup l R`. -/
@[simp, grind =] theorem mul_multiplicativeDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R)
    (g : G) : φ g * multiplicativeDefect φ ψ g = ψ g := mul_inv_cancel_left (φ g) (ψ g)
/-- Matrix-level reconstruction identity `φ(g) * k_g = ψ(g)`. -/
@[grind =] theorem coe_mul_multiplicativeDefect (φ ψ : G →* Matrix.GeneralLinearGroup l R)
    (g : G) : (φ g : Matrix l l R) * (multiplicativeDefect φ ψ g : Matrix l l R) =
      (ψ g : Matrix l l R) := by exact_mod_cast mul_multiplicativeDefect φ ψ g
/-- Inverting `multiplicativeDefect φ ψ g` swaps the two representations. -/
@[simp, grind =] theorem multiplicativeDefect_inv (φ ψ : G →* Matrix.GeneralLinearGroup l R)
    (g : G) : (multiplicativeDefect φ ψ g)⁻¹ = multiplicativeDefect ψ φ g := by
  simp [multiplicativeDefect_def]
/-- Twisted cocycle identity `k_{g h} = φ(h)⁻¹ k_g φ(h) k_h` for `multiplicativeDefect`. -/
theorem multiplicativeDefect_mul (φ ψ : G →* Matrix.GeneralLinearGroup l R) (g h : G) :
    multiplicativeDefect φ ψ (g * h) =
      (φ h)⁻¹ * multiplicativeDefect φ ψ g * φ h * multiplicativeDefect φ ψ h := by
  simp [multiplicativeDefect_def, mul_assoc]

end RepresentationDefects

/-! ### 2. Second Exterior Power of the Burau Representation -/

section ExteriorSquareBurau

/-- Equivalence `StrandPair n ≃ Set.powersetCard (Fin n) 2` transporting
`TauCeti.BraidGroup.strandPairEquivPowersetCardTwo n` along `Set.powersetCard.coe_finset`. -/
def strandPairEquivSetPowersetCardTwo (n : ℕ) : StrandPair n ≃ Set.powersetCard (Fin n) 2 :=
  (strandPairEquivPowersetCardTwo n).trans
    (Set.equivOfEq (Set.powersetCard.coe_finset (Fin n) 2)).symm
/-- Underlying `2`-element finset of `strandPairEquivSetPowersetCardTwo n p`. -/
@[simp, grind =] theorem val_strandPairEquivSetPowersetCardTwo {n : ℕ} (p : StrandPair n) :
    (strandPairEquivSetPowersetCardTwo n p : Finset (Fin n)) = {p.1.1, p.1.2} := (rfl)

private theorem ofFinEmbEquiv_symm_strandPair {n : ℕ} (p : StrandPair n) :
    (Set.powersetCard.ofFinEmbEquiv.symm (strandPairEquivSetPowersetCardTwo n p) :
      Fin 2 → Fin n) = ![p.1.1, p.1.2] := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; symm
  refine Finset.orderEmbOfFin_unique
    (strandPairEquivSetPowersetCardTwo n p).prop (fun k ↦ ?_) (fun a b hab ↦ ?_)
  · fin_cases k <;> simp
  · fin_cases a <;> fin_cases b <;> simp_all [p.2]
private theorem ofFinEmbEquiv_symm_strandPair_zero {n : ℕ} (p : StrandPair n) :
    Set.powersetCard.ofFinEmbEquiv.symm (strandPairEquivSetPowersetCardTwo n p) 0 = p.1.1 :=
  congrFun (ofFinEmbEquiv_symm_strandPair p) 0
private theorem ofFinEmbEquiv_symm_strandPair_one {n : ℕ} (p : StrandPair n) :
    Set.powersetCard.ofFinEmbEquiv.symm (strandPairEquivSetPowersetCardTwo n p) 1 = p.1.2 :=
  congrFun (ofFinEmbEquiv_symm_strandPair p) 1

/-- Ordered wedge basis `u_{k, l} = e_k ∧ e_l` (`k < l`) of `⋀[R]^2 (Fin n → R)`, obtained by
reindexing `((Pi.basisFun R (Fin n)).exteriorPower 2)` along `strandPairEquivSetPowersetCardTwo`. -/
noncomputable def wedgeStrandBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (StrandPair n) R (⋀[R]^2 (Fin n → R)) :=
  ((Pi.basisFun R (Fin n)).exteriorPower 2).reindex (strandPairEquivSetPowersetCardTwo n).symm
/-- Definitional unfolding of `wedgeStrandBasis`. -/
theorem wedgeStrandBasis_def (R : Type*) [CommRing R] (n : ℕ) :
    wedgeStrandBasis R n =
      ((Pi.basisFun R (Fin n)).exteriorPower 2).reindex
        (strandPairEquivSetPowersetCardTwo n).symm := (rfl)
/-- Evaluation of `wedgeStrandBasis R n` at `p = (k, l)`: `wedgeStrandBasis R n p = e_k ∧ e_l`. -/
@[simp, grind =] theorem wedgeStrandBasis_apply (R : Type*) [CommRing R] {n : ℕ}
    (p : StrandPair n) : wedgeStrandBasis R n p =
      exteriorPower.ιMulti R 2 ![Pi.single p.1.1 1, Pi.single p.1.2 1] := by
  rw [wedgeStrandBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; ext k; fin_cases k
  · simp [Function.comp_apply, ofFinEmbEquiv_symm_strandPair_zero]
  · simp [Function.comp_apply, ofFinEmbEquiv_symm_strandPair_one]
/-- Coordinates of `u ∧ v` in `wedgeStrandBasis R n` are the `2 × 2` minors. -/
@[simp, grind =] theorem wedgeStrandBasis_repr_ιMulti (R : Type*) [CommRing R] {n : ℕ}
    (u v : Fin n → R) (r : StrandPair n) :
    (wedgeStrandBasis R n).repr (exteriorPower.ιMulti R 2 ![u, v]) r =
      u r.1.1 * v r.1.2 - u r.1.2 * v r.1.1 := by
  rw [wedgeStrandBasis_def, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  have hmat :
      (Matrix.of fun a b : Fin 2 ↦
        (Pi.basisFun R (Fin n)).coord
          (Set.powersetCard.ofFinEmbEquiv.symm (strandPairEquivSetPowersetCardTwo n r) b)
          (![u, v] a)) = Matrix.of ![![u r.1.1, u r.1.2], ![v r.1.1, v r.1.2]] := by
    ext a b; fin_cases b
    · fin_cases a <;> simp [ofFinEmbEquiv_symm_strandPair_zero]
    · fin_cases a <;> simp [ofFinEmbEquiv_symm_strandPair_one]
  rw [hmat, Matrix.det_fin_two_of]

/-- Induced row-action matrix on `⋀[R]^2 (Fin n → R)` in `wedgeStrandBasis R n` for
`M : Matrix (Fin n) (Fin n) R` acting on row vectors via `Matrix.vecMulLinear M`. -/
noncomputable def exteriorSquareMatrix {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (StrandPair n) (StrandPair n) R :=
  (LinearMap.toMatrix (wedgeStrandBasis R n) (wedgeStrandBasis R n)
    (exteriorPower.map 2 (Matrix.vecMulLinear M)))ᵀ
/-- Definitional unfolding of `exteriorSquareMatrix`. -/
theorem exteriorSquareMatrix_def {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    exteriorSquareMatrix M =
      (LinearMap.toMatrix (wedgeStrandBasis R n) (wedgeStrandBasis R n)
        (exteriorPower.map 2 (Matrix.vecMulLinear M)))ᵀ := (rfl)
/-- Module-level wedge action of `Matrix.vecMulLinear M` on `wedgeStrandBasis R n p`. -/
theorem exteriorPower_map_vecMulLinear_wedgeStrandBasis {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p : StrandPair n) :
    exteriorPower.map 2 (Matrix.vecMulLinear M) (wedgeStrandBasis R n p) =
      exteriorPower.ιMulti R 2 ![Pi.single p.1.1 1 ᵥ* M, Pi.single p.1.2 1 ᵥ* M] := by
  rw [wedgeStrandBasis_apply, exteriorPower.map_apply_ιMulti]; congr 1; ext k; fin_cases k <;> rfl
/-- Explicit `2 × 2` minor formula for the entries of `exteriorSquareMatrix M`. -/
@[simp, grind =] theorem exteriorSquareMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p r : StrandPair n) :
    exteriorSquareMatrix M p r =
      M p.1.1 r.1.1 * M p.1.2 r.1.2 - M p.1.1 r.1.2 * M p.1.2 r.1.1 := by
  rw [exteriorSquareMatrix_def, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis, wedgeStrandBasis_repr_ιMulti]
  simp [Matrix.row_apply]
/-- `exteriorSquareMatrix` preserves the identity matrix. -/
@[simp, grind =] theorem exteriorSquareMatrix_one {R : Type*} [CommRing R] {n : ℕ} :
    exteriorSquareMatrix (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  have hid : Matrix.vecMulLinear (1 : Matrix (Fin n) (Fin n) R) = LinearMap.id :=
    LinearMap.ext fun v ↦ Matrix.vecMul_one v
  rw [exteriorSquareMatrix_def, hid, exteriorPower.map_id, LinearMap.toMatrix_id,
    Matrix.transpose_one]
/-- `exteriorSquareMatrix` is covariantly multiplicative. -/
@[simp, grind =] theorem exteriorSquareMatrix_mul {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) :
    exteriorSquareMatrix (M * N) = exteriorSquareMatrix M * exteriorSquareMatrix N := by
  have hcomp : Matrix.vecMulLinear (M * N) =
      (Matrix.vecMulLinear N).comp (Matrix.vecMulLinear M) :=
    LinearMap.ext fun v ↦ (Matrix.vecMul_vecMul v M N).symm
  rw [exteriorSquareMatrix_def, hcomp, exteriorPower.map_comp,
    LinearMap.toMatrix_comp (wedgeStrandBasis R n) (wedgeStrandBasis R n) (wedgeStrandBasis R n),
    Matrix.transpose_mul, ← exteriorSquareMatrix_def, ← exteriorSquareMatrix_def]

/-- Monoid homomorphism `M ↦ exteriorSquareMatrix M`. -/
noncomputable def exteriorSquareMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (StrandPair n) (StrandPair n) R where
  toFun := exteriorSquareMatrix
  map_one' := exteriorSquareMatrix_one
  map_mul' := exteriorSquareMatrix_mul
/-- Application of `exteriorSquareMonoidHom`. -/
@[simp, grind =] theorem exteriorSquareMonoidHom_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : exteriorSquareMonoidHom R n M = exteriorSquareMatrix M := (rfl)

/-- Group homomorphism `GL (Fin n) R →* GL (StrandPair n) R` induced by `⋀[R]^2 (Fin n → R)`. -/
noncomputable def exteriorSquareGL (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (StrandPair n) R :=
  Units.map (exteriorSquareMonoidHom R n)
/-- Definitional unfolding of `exteriorSquareGL`. -/
theorem exteriorSquareGL_def (R : Type*) [CommRing R] (n : ℕ) :
    exteriorSquareGL R n = Units.map (exteriorSquareMonoidHom R n) := (rfl)
/-- Underlying matrix of `exteriorSquareGL R n g` is `exteriorSquareMatrix g.val`. -/
@[simp, grind =] theorem coe_exteriorSquareGL {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (exteriorSquareGL R n g : Matrix (StrandPair n) (StrandPair n) R) =
      exteriorSquareMatrix (g : Matrix (Fin n) (Fin n) R) := (rfl)

/-- Elementary exterior-square Burau matrix `φ_{DB}(σ_i)` at parameter `q : R`. -/
noncomputable def doubleBurauMatrix {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1)) :
    Matrix (StrandPair n) (StrandPair n) R :=
  exteriorSquareMatrix (TauCeti.KnotTheory.burauMatrix q i)
/-- Definitional unfolding of `doubleBurauMatrix`. -/
theorem doubleBurauMatrix_def {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1)) :
    doubleBurauMatrix q i = exteriorSquareMatrix (TauCeti.KnotTheory.burauMatrix q i) := (rfl)

/-- Second exterior power `φ_{DB} : BraidGroup n →* GL (StrandPair n) R` of `burau n q`. -/
noncomputable def doubleBurauRep {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (StrandPair n) R :=
  (exteriorSquareGL R n).comp (TauCeti.KnotTheory.burau n q)
/-- Definitional unfolding of `doubleBurauRep`. -/
theorem doubleBurauRep_def {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} :
    doubleBurauRep q (n := n) = (exteriorSquareGL R n).comp (TauCeti.KnotTheory.burau n q) := (rfl)
/-- Evaluation of `doubleBurauRep q` on `sigma i`. -/
@[simp, grind =] theorem doubleBurauRep_sigma {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) :
    doubleBurauRep q (sigma i) = exteriorSquareGL R n (TauCeti.KnotTheory.burauGL q i) := by
  simp [doubleBurauRep_def]
/-- Underlying matrix of `doubleBurauRep q (sigma i)` is `doubleBurauMatrix (q : R) i`. -/
@[grind =] theorem coe_doubleBurauRep_sigma {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) : (doubleBurauRep q (sigma i) : Matrix (StrandPair n) (StrandPair n) R) =
      doubleBurauMatrix (q : R) i := by
  rw [doubleBurauRep_sigma, coe_exteriorSquareGL, TauCeti.KnotTheory.coe_burauGL,
    doubleBurauMatrix_def]

end ExteriorSquareBurau

/-! ### 3. Repaired Six-Case Formula for `doubleBurauMatrix` and Counterexamples -/

section DoubleBurauSixCases

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem ιMulti_two_add_left {M : Type*} [AddCommGroup M] [Module R M] (u₁ u₂ v : M) :
    exteriorPower.ιMulti R 2 ![u₁ + u₂, v] =
      exteriorPower.ιMulti R 2 ![u₁, v] + exteriorPower.ιMulti R 2 ![u₂, v] := by
  have h0 : ![u₁ + u₂, v] = Function.update ![u₁, v] 0 (u₁ + u₂) := by ext k; fin_cases k <;> rfl
  have h1 : ![u₁, v] = Function.update ![u₁, v] 0 u₁ := by ext k; fin_cases k <;> rfl
  have h2 : ![u₂, v] = Function.update ![u₁, v] 0 u₂ := by ext k; fin_cases k <;> rfl
  rw [h0, (exteriorPower.ιMulti R 2).map_update_add, ← h1, ← h2]
private theorem ιMulti_two_smul_left {M : Type*} [AddCommGroup M] [Module R M] (c : R) (u v : M) :
    exteriorPower.ιMulti R 2 ![c • u, v] = c • exteriorPower.ιMulti R 2 ![u, v] := by
  have h0 : ![c • u, v] = Function.update ![u, v] 0 (c • u) := by ext k; fin_cases k <;> rfl
  have h1 : ![u, v] = Function.update ![u, v] 0 u := by ext k; fin_cases k <;> rfl
  rw [h0, (exteriorPower.ιMulti R 2).map_update_smul, ← h1]
private theorem ιMulti_two_add_right {M : Type*} [AddCommGroup M] [Module R M] (u v₁ v₂ : M) :
    exteriorPower.ιMulti R 2 ![u, v₁ + v₂] =
      exteriorPower.ιMulti R 2 ![u, v₁] + exteriorPower.ιMulti R 2 ![u, v₂] := by
  have h0 : ![u, v₁ + v₂] = Function.update ![u, v₁] 1 (v₁ + v₂) := by ext k; fin_cases k <;> rfl
  have h1 : ![u, v₁] = Function.update ![u, v₁] 1 v₁ := by ext k; fin_cases k <;> rfl
  have h2 : ![u, v₂] = Function.update ![u, v₁] 1 v₂ := by ext k; fin_cases k <;> rfl
  rw [h0, (exteriorPower.ιMulti R 2).map_update_add, ← h1, ← h2]
private theorem ιMulti_two_smul_right {M : Type*} [AddCommGroup M] [Module R M] (c : R) (u v : M) :
    exteriorPower.ιMulti R 2 ![u, c • v] = c • exteriorPower.ιMulti R 2 ![u, v] := by
  have h0 : ![u, c • v] = Function.update ![u, v] 1 (c • v) := by ext k; fin_cases k <;> rfl
  have h1 : ![u, v] = Function.update ![u, v] 1 v := by ext k; fin_cases k <;> rfl
  rw [h0, (exteriorPower.ιMulti R 2).map_update_smul, ← h1]
private theorem ιMulti_two_self {M : Type*} [AddCommGroup M] [Module R M] (u : M) :
    exteriorPower.ιMulti R 2 ![u, u] = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
private theorem ιMulti_two_swap {M : Type*} [AddCommGroup M] [Module R M] (u v : M) :
    exteriorPower.ιMulti R 2 ![v, u] = -exteriorPower.ιMulti R 2 ![u, v] := by
  have hswap : (![v, u] : Fin 2 → M) = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext k; fin_cases k <;> rfl
  rw [hswap, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide)]; simp

private theorem burauRow_eq_sub_single (i : Fin (n - 1)) :
    TauCeti.KnotTheory.burauRow R i =
      (Pi.single (strand i) 1 : Fin n → R) - (Pi.single (strandSucc i) 1 : Fin n → R) := by
  ext m; simp [TauCeti.KnotTheory.burauRow_apply, Pi.single_apply]
private theorem single_vecMul_burauMatrix_strand (q : R) (i : Fin (n - 1)) :
    (Pi.single (strand i) 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      (1 - q) • Pi.single (strand i) 1 + q • Pi.single (strandSucc i) 1 := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol,
    burauRow_eq_sub_single]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (strand_ne_strandSucc i).symm, one_mul, sub_zero]
  ext m; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private theorem single_vecMul_burauMatrix_strandSucc (q : R) (i : Fin (n - 1)) :
    (Pi.single (strandSucc i) 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      Pi.single (strand i) 1 := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol,
    burauRow_eq_sub_single]
  simp only [Pi.single_eq_of_ne (strand_ne_strandSucc i), Pi.single_eq_same, zero_mul, zero_sub,
    neg_smul, one_smul, sub_neg_eq_add]; abel
private theorem single_vecMul_burauMatrix_of_ne (q : R) (i : Fin (n - 1)) {k : Fin n}
    (hk0 : k ≠ strand i) (hk1 : k ≠ strandSucc i) :
    (Pi.single k 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i = Pi.single k 1 := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol]
  simp only [Pi.single_eq_of_ne hk0.symm, Pi.single_eq_of_ne hk1.symm, zero_mul, sub_self,
    zero_smul, sub_zero]

/-- Module-level exterior-square Burau action when `p.1.2 = strand i` (`k < i`). -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_of_snd_eq_strand (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.2 = strand i) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n p) =
      (1 - q) • wedgeStrandBasis R n p +
        q • wedgeStrandBasis R n
          (StrandPair.mk' p.1.1 (strandSucc i) ((h ▸ p.2).trans (strand_lt_strandSucc i))) := by
  have hv2 : (Pi.single p.1.2 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      (1 - q) • Pi.single (strand i) 1 + q • Pi.single (strandSucc i) 1 :=
    h ▸ single_vecMul_burauMatrix_strand q i
  have hp0 : exteriorPower.ιMulti R 2 ![Pi.single p.1.1 1, Pi.single (strand i) 1] =
      wedgeStrandBasis R n p := by rw [wedgeStrandBasis_apply, h]
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis,
    single_vecMul_burauMatrix_of_ne q i (h ▸ p.2).ne ((h ▸ p.2).trans (strand_lt_strandSucc i)).ne,
    hv2, ιMulti_two_add_right, ιMulti_two_smul_right, ιMulti_two_smul_right, hp0,
    wedgeStrandBasis_apply R
      (StrandPair.mk' p.1.1 (strandSucc i) ((h ▸ p.2).trans (strand_lt_strandSucc i)))]; rfl

/-- Module-level exterior-square Burau action when `p.1.1 < strand i` and `p.1.2 = strandSucc i`. -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_of_lt_snd_eq_strandSucc (q : R)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n p) = wedgeStrandBasis R n (StrandPair.mk' p.1.1 (strand i) h₁) := by
  have hv2 : (Pi.single p.1.2 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      Pi.single (strand i) 1 := h₂ ▸ single_vecMul_burauMatrix_strandSucc q i
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis,
    single_vecMul_burauMatrix_of_ne q i h₁.ne (h₁.trans (strand_lt_strandSucc i)).ne, hv2,
    wedgeStrandBasis_apply]; rfl

/-- Module-level exterior-square Burau action on `adjPair i`: `u_{i, i+1} ↦ (-q) u_{i, i+1}`. -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_adjPair (q : R) (i : Fin (n - 1)) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n (adjPair i)) = (-q) • wedgeStrandBasis R n (adjPair i) := by
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis, adjPair_fst, adjPair_snd,
    single_vecMul_burauMatrix_strand, single_vecMul_burauMatrix_strandSucc,
    ιMulti_two_add_left, ιMulti_two_smul_left, ιMulti_two_smul_left,
    ιMulti_two_self, smul_zero, zero_add, ιMulti_two_swap, smul_neg, ← neg_smul,
    wedgeStrandBasis_apply, adjPair_fst, adjPair_snd]

/-- Module-level exterior-square Burau action when `p.1.1 = strand i` and `strandSucc i < p.1.2`. -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_of_fst_eq_strand_lt (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n p) =
      (1 - q) • wedgeStrandBasis R n p +
        q • wedgeStrandBasis R n (StrandPair.mk' (strandSucc i) p.1.2 h₂) := by
  have hv1 : (Pi.single p.1.1 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      (1 - q) • Pi.single (strand i) 1 + q • Pi.single (strandSucc i) 1 :=
    h₁ ▸ single_vecMul_burauMatrix_strand q i
  have hp0 : exteriorPower.ιMulti R 2 ![Pi.single (strand i) 1, Pi.single p.1.2 1] =
      wedgeStrandBasis R n p := by rw [wedgeStrandBasis_apply, h₁]
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis, hv1,
    single_vecMul_burauMatrix_of_ne q i ((strand_lt_strandSucc i).trans h₂).ne' h₂.ne',
    ιMulti_two_add_left, ιMulti_two_smul_left, ιMulti_two_smul_left, hp0,
    wedgeStrandBasis_apply R (StrandPair.mk' (strandSucc i) p.1.2 h₂)]; rfl

/-- Module-level exterior-square Burau action when `p.1.1 = strandSucc i` (`i + 1 < l`). -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_of_fst_eq_strandSucc (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n p) =
      wedgeStrandBasis R n
        (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (h ▸ p.2))) := by
  have hl1 : strandSucc i < p.1.2 := h ▸ p.2
  have hv1 : (Pi.single p.1.1 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix q i =
      Pi.single (strand i) 1 := h ▸ single_vecMul_burauMatrix_strandSucc q i
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis, hv1,
    single_vecMul_burauMatrix_of_ne q i ((strand_lt_strandSucc i).trans hl1).ne' hl1.ne',
    wedgeStrandBasis_apply]; rfl

/-- Module-level exterior-square Burau action on disjoint pairs. -/
@[grind =] theorem doubleBurau_wedgeStrandBasis_of_disjoint (q : R) (i : Fin (n - 1))
    {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    exteriorPower.map 2 (Matrix.vecMulLinear (TauCeti.KnotTheory.burauMatrix q i))
        (wedgeStrandBasis R n p) = wedgeStrandBasis R n p := by
  rcases h with ⟨hk0, hk1, hl0, hl1⟩
  rw [exteriorPower_map_vecMulLinear_wedgeStrandBasis, single_vecMul_burauMatrix_of_ne q i hk0 hk1,
    single_vecMul_burauMatrix_of_ne q i hl0 hl1, wedgeStrandBasis_apply]

private noncomputable def wedgeReprFun (x : ⋀[R]^2 (Fin n → R)) : StrandPair n → R :=
  fun r ↦ (wedgeStrandBasis R n).repr x r
private theorem wedgeReprFun_add (x y : ⋀[R]^2 (Fin n → R)) :
    wedgeReprFun (x + y) = wedgeReprFun x + wedgeReprFun y := by ext r; simp [wedgeReprFun]
private theorem wedgeReprFun_smul (c : R) (x : ⋀[R]^2 (Fin n → R)) :
    wedgeReprFun (c • x) = c • wedgeReprFun x := by ext r; simp [wedgeReprFun]
private theorem wedgeReprFun_basis (p : StrandPair n) :
    wedgeReprFun (wedgeStrandBasis R n p) = Pi.single p 1 := by
  ext r; rw [wedgeReprFun, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
private theorem row_exteriorSquareMatrix_eq_wedgeReprFun (M : Matrix (Fin n) (Fin n) R)
    (p : StrandPair n) :
    (exteriorSquareMatrix M).row p =
      wedgeReprFun (exteriorPower.map 2 (Matrix.vecMulLinear M) (wedgeStrandBasis R n p)) := by
  ext r; rw [Matrix.row_apply, exteriorSquareMatrix_def, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, wedgeReprFun]

/-- Row `p` of `doubleBurauMatrix q i` when `p.1.2 = strand i` (`k < i`). -/
@[simp, grind =] theorem row_doubleBurauMatrix_of_snd_eq_strand (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.2 = strand i) :
    (doubleBurauMatrix q i).row p =
      (1 - q) • Pi.single p 1 +
        q • Pi.single
          (StrandPair.mk' p.1.1 (strandSucc i) ((h ▸ p.2).trans (strand_lt_strandSucc i))) 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_of_snd_eq_strand q i h, wedgeReprFun_add, wedgeReprFun_smul,
    wedgeReprFun_smul, wedgeReprFun_basis, wedgeReprFun_basis]
/-- Row `p` of `doubleBurauMatrix q i` when `p.1.1 < strand i` and `p.1.2 = strandSucc i`. -/
@[simp, grind =] theorem row_doubleBurauMatrix_of_lt_snd_eq_strandSucc (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    (doubleBurauMatrix q i).row p = Pi.single (StrandPair.mk' p.1.1 (strand i) h₁) 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_of_lt_snd_eq_strandSucc q i h₁ h₂, wedgeReprFun_basis]
/-- Row `adjPair i` of `doubleBurauMatrix q i`: `(-q) • e_{i, i+1}`. -/
@[simp, grind =] theorem row_doubleBurauMatrix_adjPair (q : R) (i : Fin (n - 1)) :
    (doubleBurauMatrix q i).row (adjPair i) = (-q) • Pi.single (adjPair i) 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_adjPair, wedgeReprFun_smul, wedgeReprFun_basis]
/-- Row `p` of `doubleBurauMatrix q i` when `p.1.1 = strand i` and `strandSucc i < p.1.2`. -/
@[simp, grind =] theorem row_doubleBurauMatrix_of_fst_eq_strand_lt (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    (doubleBurauMatrix q i).row p =
      (1 - q) • Pi.single p 1 + q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2 h₂) 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_of_fst_eq_strand_lt q i h₁ h₂, wedgeReprFun_add, wedgeReprFun_smul,
    wedgeReprFun_smul, wedgeReprFun_basis, wedgeReprFun_basis]
/-- Row `p` of `doubleBurauMatrix q i` when `p.1.1 = strandSucc i` (`i + 1 < l`). -/
@[simp, grind =] theorem row_doubleBurauMatrix_of_fst_eq_strandSucc (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    (doubleBurauMatrix q i).row p =
      Pi.single
        (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (h ▸ p.2))) 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_of_fst_eq_strandSucc q i h, wedgeReprFun_basis]
/-- Row `p` of `doubleBurauMatrix q i` on disjoint pairs. -/
@[simp, grind =] theorem row_doubleBurauMatrix_of_disjoint (q : R) (i : Fin (n - 1))
    {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    (doubleBurauMatrix q i).row p = Pi.single p 1 := by
  rw [doubleBurauMatrix_def, row_exteriorSquareMatrix_eq_wedgeReprFun,
    doubleBurau_wedgeStrandBasis_of_disjoint q i h, wedgeReprFun_basis]
/-- Finset-disjointness form of `row_doubleBurauMatrix_of_disjoint`. -/
theorem row_doubleBurauMatrix_of_inter_eq_empty (q : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h : ({p.1.1, p.1.2} : Finset (Fin n)) ∩ {strand i, strandSucc i} = ∅) :
    (doubleBurauMatrix q i).row p = Pi.single p 1 := by
  rw [Finset.eq_empty_iff_forall_notMem] at h
  exact row_doubleBurauMatrix_of_disjoint q i
    ⟨fun heq ↦ h p.1.1 (by simp [heq]), fun heq ↦ h p.1.1 (by simp [heq]),
      fun heq ↦ h p.1.2 (by simp [heq]), fun heq ↦ h p.1.2 (by simp [heq])⟩
/-- Row-vector action of `doubleBurauMatrix q i` on `Pi.single p 1`. -/
@[grind =] theorem vecMul_single_doubleBurauMatrix (q : R) (i : Fin (n - 1))
    (p : StrandPair n) :
    Pi.single p 1 ᵥ* doubleBurauMatrix q i = (doubleBurauMatrix q i).row p :=
  Matrix.single_one_vecMul _ _
/-- Diagonal entry of `doubleBurauMatrix q i` at `(adjPair i, adjPair i)` is `-q`. -/
@[simp, grind =] theorem doubleBurauMatrix_adjPair_self (q : R) (i : Fin (n - 1)) :
    doubleBurauMatrix q i (adjPair i) (adjPair i) = -q := by
  change (doubleBurauMatrix q i).row (adjPair i) (adjPair i) = -q
  rw [row_doubleBurauMatrix_adjPair]; simp

/-- Six-case matrix printed in the source paper for `φ_{DB}(σ_i)`, placing `1 - q` instead of `-q`
at `(adjPair i, adjPair i)`. -/
def paperDoubleBurauMatrix (q : R) {n : ℕ} (i : Fin (n - 1)) :
    Matrix (StrandPair n) (StrandPair n) R :=
  Matrix.of fun p ↦
    if hk1 : p.1.1 = strandSucc i then
      Pi.single (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (hk1 ▸ p.2))) 1
    else if hk0 : p.1.1 = strand i then
      if hl1 : p.1.2 = strandSucc i then (1 - q) • Pi.single (adjPair i) 1
      else
        (1 - q) • Pi.single p 1 +
          q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2
            (strandSucc_lt_snd_of_fst_eq hk0 hl1)) 1
    else if hl0 : p.1.2 = strand i then
      (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' p.1.1 (strandSucc i)
          ((hl0 ▸ p.2).trans (strand_lt_strandSucc i))) 1
    else if hl1 : p.1.2 = strandSucc i then
      Pi.single (StrandPair.mk' p.1.1 (strand i) (fst_lt_strand_of_snd_eq_strandSucc hk0 hl1)) 1
    else Pi.single p 1

omit [CommRing R] in
private theorem row_of {m : Type*} (f : m → m → R) (p : m) : (Matrix.of f).row p = f p := (rfl)

/-- On every non-adjacent pair `p ≠ adjPair i`, `doubleBurauMatrix q i` and
`paperDoubleBurauMatrix q i` have identical `p`-th rows. -/
theorem row_doubleBurauMatrix_eq_paper_of_ne_adjPair (q : R) (i : Fin (n - 1))
    {p : StrandPair n} (hp : p ≠ adjPair i) :
    (doubleBurauMatrix q i).row p = (paperDoubleBurauMatrix q i).row p := by
  unfold paperDoubleBurauMatrix; rw [row_of]
  by_cases hk1 : p.1.1 = strandSucc i
  · rw [row_doubleBurauMatrix_of_fst_eq_strandSucc q i hk1, dite_eq_left hk1]
  by_cases hk0 : p.1.1 = strand i
  · have hl1 : p.1.2 ≠ strandSucc i := fun h ↦ hp (StrandPair.ext hk0 h)
    rw [row_doubleBurauMatrix_of_fst_eq_strand_lt q i hk0 (strandSucc_lt_snd_of_fst_eq hk0 hl1),
      dite_eq_right hk1, dite_eq_left hk0, dite_eq_right hl1]
  by_cases hl0 : p.1.2 = strand i
  · rw [row_doubleBurauMatrix_of_snd_eq_strand q i hl0,
      dite_eq_right hk1, dite_eq_right hk0, dite_eq_left hl0]
  by_cases hl1 : p.1.2 = strandSucc i
  · rw [row_doubleBurauMatrix_of_lt_snd_eq_strandSucc q i
        (fst_lt_strand_of_snd_eq_strandSucc hk0 hl1) hl1,
      dite_eq_right hk1, dite_eq_right hk0, dite_eq_right hl0, dite_eq_left hl1]
  · rw [row_doubleBurauMatrix_of_disjoint q i ⟨hk0, hk1, hl0, hl1⟩,
      dite_eq_right hk1, dite_eq_right hk0, dite_eq_right hl0, dite_eq_right hl1]

private theorem row_paperDoubleBurauMatrix_adjPair (q : R) (i : Fin (n - 1)) :
    (paperDoubleBurauMatrix q i).row (adjPair i) = (1 - q) • Pi.single (adjPair i) 1 := by
  unfold paperDoubleBurauMatrix; rw [row_of,
    dite_eq_right (by rw [adjPair_fst]; exact strand_ne_strandSucc i),
    dite_eq_left (adjPair_fst i), dite_eq_left (adjPair_snd i)]

/-- Diagonal entry of `paperDoubleBurauMatrix q i` at `(adjPair i, adjPair i)` is `1 - q`. -/
@[simp, grind =] theorem paperDoubleBurauMatrix_adjPair_self (q : R) (i : Fin (n - 1)) :
    paperDoubleBurauMatrix q i (adjPair i) (adjPair i) = 1 - q := by
  change (paperDoubleBurauMatrix q i).row (adjPair i) (adjPair i) = 1 - q
  rw [row_paperDoubleBurauMatrix_adjPair]; simp

private theorem paperDoubleBurauMatrix_apply_eq_ite (q : R) (i : Fin (n - 1))
    (p r : StrandPair n) :
    paperDoubleBurauMatrix q i p r =
      if p = adjPair i then (if r = adjPair i then 1 - q else 0)
      else doubleBurauMatrix q i p r := by
  by_cases hp : p = adjPair i
  · subst hp; change (paperDoubleBurauMatrix q i).row (adjPair i) r = _
    rw [row_paperDoubleBurauMatrix_adjPair]; simp [Pi.single_apply]
  · simp only [hp, ↓reduceIte]
    exact (congrFun (row_doubleBurauMatrix_eq_paper_of_ne_adjPair q i hp) r).symm

private theorem burauMatrix_val_apply (q : R) {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) :
    TauCeti.KnotTheory.burauMatrix q i a b =
      (if a.1 = b.1 then 1 else 0) -
        ((if a.1 = i.1 then q else 0) - (if a.1 = i.1 + 1 then 1 else 0)) *
          ((if b.1 = i.1 then 1 else 0) - (if b.1 = i.1 + 1 then 1 else 0)) := by
  have hst : ∀ x : Fin n, x = strand i ↔ x.1 = i.1 :=
    fun x ↦ Fin.ext_iff.trans (by simp [val_strand])
  have hstS : ∀ x : Fin n, x = strandSucc i ↔ x.1 = i.1 + 1 :=
    fun x ↦ Fin.ext_iff.trans (by simp [val_strandSucc])
  rw [TauCeti.KnotTheory.burauMatrix_apply, TauCeti.KnotTheory.burauCol_apply,
    TauCeti.KnotTheory.burauRow_apply]; simp [Fin.ext_iff, hst, hstS]

private theorem exists_algebraicIndependent_pair_complex :
    ∃ t q : ℂ, AlgebraicIndependent ℚ ![t, q] := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hnotAlg : ¬ Algebra.IsAlgebraic ℚ ℂ := by
    intro hAlg
    have hle := @Algebra.IsAlgebraic.cardinalMk_le_max ℚ _ _ ℂ _ _ _ _ hAlg
    rw [Cardinal.mk_complex, Cardinal.mk_eq_aleph0 ℚ, max_self] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hne : Nonempty s :=
    hs.nonempty_iff_transcendental.mpr (Algebra.transcendental_iff_not_isAlgebraic.mpr hnotAlg)
  have hcard : Cardinal.continuum = Cardinal.aleph0 ⊔ Cardinal.mk s ⊔ Cardinal.aleph0 := by
    simpa [Cardinal.mk_complex, Cardinal.mk_eq_aleph0 ℚ] using hs.lift_cardinalMk_eq_max_lift
  have hlt : Cardinal.aleph0 < Cardinal.mk s := by
    by_contra! hle
    have heq : Cardinal.aleph0 ⊔ Cardinal.mk s ⊔ Cardinal.aleph0 = Cardinal.aleph0 := by simp [hle]
    exact Cardinal.aleph0_lt_continuum.ne (hcard.trans heq).symm
  have : Infinite s := Cardinal.infinite_iff.mpr hlt.le
  let x₀ : s := Infinite.natEmbedding s 0; let x₁ : s := Infinite.natEmbedding s 1
  have hx01 : x₀ ≠ x₁ := (Infinite.natEmbedding s).injective.ne (by decide : (0 : ℕ) ≠ 1)
  have hinj : Function.Injective ![x₀, x₁] := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨(x₀ : ℂ), (x₁ : ℂ), ?_⟩
  have hcomp := hs.1.comp ![x₀, x₁] hinj
  have hfn : (((↑) : s → ℂ) ∘ ![x₀, x₁]) = ![(x₀ : ℂ), (x₁ : ℂ)] := by ext k; fin_cases k <;> rfl
  rwa [hfn] at hcomp

private theorem transcendental_rat_ne_ratCast {z : ℂ} (hz : Transcendental ℚ z) (r : ℚ) :
    z ≠ (r : ℂ) := fun heq ↦ hz (heq ▸ isAlgebraic_algebraMap r)

/-- Complex transcendental counterexample for the exterior-square Burau generator formula: for
transcendental `q : ℂ` (`q ≠ 0`), `doubleBurauMatrix q 0` (and `doubleBurauRep`) on `B_3` differs
from `paperDoubleBurauMatrix q 0` at `(adjPair 0, adjPair 0)`. -/
theorem exists_transcendental_doubleBurau_ne_paper :
    ∃ (q : ℂ) (hq : q ≠ 0), Transcendental ℚ q ∧
      doubleBurauMatrix (n := 3) q 0 ≠ paperDoubleBurauMatrix (n := 3) q 0 ∧
      (doubleBurauRep (n := 3) (Units.mk0 q hq) (sigma (n := 3) 0) :
          Matrix (StrandPair 3) (StrandPair 3) ℂ) ≠ paperDoubleBurauMatrix (n := 3) q 0 := by
  obtain ⟨_, q, hai⟩ := exists_algebraicIndependent_pair_complex
  have hq_tr : Transcendental ℚ q := by simpa using hai.transcendental 1
  have hq0 : q ≠ 0 := by simpa using transcendental_rat_ne_ratCast hq_tr 0
  have hne : doubleBurauMatrix (n := 3) q 0 ≠ paperDoubleBurauMatrix (n := 3) q 0 := by
    intro heq
    have hentry := congrArg
      (fun M : Matrix (StrandPair 3) (StrandPair 3) ℂ ↦ M (adjPair 0) (adjPair 0)) heq
    rw [doubleBurauMatrix_adjPair_self, paperDoubleBurauMatrix_adjPair_self] at hentry
    exact one_ne_zero (by linear_combination -hentry : (1 : ℂ) = 0)
  refine ⟨q, hq0, hq_tr, hne, ?_⟩
  rwa [coe_doubleBurauRep_sigma, Units.val_mk0]

/-- Complex transcendental counterexample showing that `paperDoubleBurauMatrix` fails the Artin
braid relation `P_0 P_1 P_0 = P_1 P_0 P_1` on `B_3`. -/
theorem exists_transcendental_paperDoubleBurau_not_braid :
    ∃ q : ℂ, Transcendental ℚ q ∧ q ≠ 0 ∧
      paperDoubleBurauMatrix (n := 3) q 0 * paperDoubleBurauMatrix (n := 3) q 1 *
          paperDoubleBurauMatrix (n := 3) q 0 ≠
        paperDoubleBurauMatrix (n := 3) q 1 * paperDoubleBurauMatrix (n := 3) q 0 *
          paperDoubleBurauMatrix (n := 3) q 1 := by
  obtain ⟨_, q, hai⟩ := exists_algebraicIndependent_pair_complex
  have hq_tr : Transcendental ℚ q := by simpa using hai.transcendental 1
  have hq0 : q ≠ 0 := by simpa using transcendental_rat_ne_ratCast hq_tr 0
  have hq1 : q ≠ 1 := by simpa using transcendental_rat_ne_ratCast hq_tr 1
  refine ⟨q, hq_tr, hq0, fun hbraid ↦ ?_⟩
  let e := strandPairThreeEquiv
  have hadj0 : ∀ a : Fin 3, (e a = adjPair (0 : Fin 2)) ↔ a = 0 := by
    intro a; fin_cases a <;> simp [e, StrandPair.ext_iff, Fin.ext_iff, val_strand, val_strandSucc]
  have hadj1 : ∀ a : Fin 3, (e a = adjPair (1 : Fin 2)) ↔ a = 2 := by
    intro a; fin_cases a <;> simp [e, StrandPair.ext_iff, Fin.ext_iff, val_strand, val_strandSucc]
  have hp0 : Matrix.reindex e.symm e.symm (paperDoubleBurauMatrix (n := 3) q 0) =
      Matrix.of ![![1 - q, 0, 0], ![0, 1 - q, q], ![0, 1, 0]] := by
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      paperDoubleBurauMatrix_apply_eq_ite, hadj0, doubleBurauMatrix_def]
    fin_cases a <;> fin_cases b <;> simp [e, burauMatrix_val_apply]
  have hp1 : Matrix.reindex e.symm e.symm (paperDoubleBurauMatrix (n := 3) q 1) =
      Matrix.of ![![1 - q, q, 0], ![1, 0, 0], ![0, 0, 1 - q]] := by
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      paperDoubleBurauMatrix_apply_eq_ite, hadj1, doubleBurauMatrix_def]
    fin_cases a <;> fin_cases b <;> simp [e, burauMatrix_val_apply]
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hφ : ∀ M, φ M = Matrix.reindex e.symm e.symm M :=
    congrFun (Matrix.coe_reindexAlgEquiv ℂ ℂ e.symm)
  have hmat := congrArg φ hbraid
  rw [map_mul, map_mul, map_mul, map_mul, hφ, hφ, hp0, hp1] at hmat
  have hbraid' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hmat
  have hor : q = 0 ∨ 1 - q = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using hbraid'
  rcases hor with h0 | h1
  · exact hq0 h0
  · exact hq1 (sub_eq_zero.mp h1).symm

end DoubleBurauSixCases

/-! ### 4. Braid Defects Between `doubleBurauRep` and `lkbRep` (Repaired Formulas & Errata) -/

section BraidDefects

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Additive defect `d_w = φ_{DB}(w) - φ_{LKB}(w)` on `TauCeti.BraidGroup n`. -/
noncomputable def braidAdditiveDefect (q t : Rˣ) {n : ℕ} (w : TauCeti.BraidGroup n) :
    Matrix (StrandPair n) (StrandPair n) R :=
  additiveDefect (doubleBurauRep q) (lkbRep q t) w
/-- Definitional unfolding of `braidAdditiveDefect`. -/
theorem braidAdditiveDefect_def (q t : Rˣ) {n : ℕ} (w : TauCeti.BraidGroup n) :
    braidAdditiveDefect q t w = additiveDefect (doubleBurauRep q) (lkbRep q t) w := (rfl)
/-- `braidAdditiveDefect` at `1` is `0`. -/
@[simp, grind =] theorem braidAdditiveDefect_one (q t : Rˣ) :
    braidAdditiveDefect q t (1 : TauCeti.BraidGroup n) = 0 := additiveDefect_one _ _
/-- Evaluation of `braidAdditiveDefect` on `sigma i`: `doubleBurauMatrix q i - lkbMatrix q t i`. -/
theorem braidAdditiveDefect_sigma (q t : Rˣ) (i : Fin (n - 1)) :
    braidAdditiveDefect q t (sigma i) =
      doubleBurauMatrix (q : R) i - lkbMatrix (q : R) (t : R) i := by
  rw [braidAdditiveDefect_def, additiveDefect_def, coe_doubleBurauRep_sigma, coe_lkbRep_sigma]

/-- Multiplicative defect `k_w = φ_{DB}(w)⁻¹ * φ_{LKB}(w)` on `TauCeti.BraidGroup n`. -/
noncomputable def braidMultiplicativeDefect (q t : Rˣ) {n : ℕ} (w : TauCeti.BraidGroup n) :
    Matrix.GeneralLinearGroup (StrandPair n) R :=
  multiplicativeDefect (doubleBurauRep q) (lkbRep q t) w
/-- Definitional unfolding of `braidMultiplicativeDefect`. -/
theorem braidMultiplicativeDefect_def (q t : Rˣ) {n : ℕ} (w : TauCeti.BraidGroup n) :
    braidMultiplicativeDefect q t w =
      multiplicativeDefect (doubleBurauRep q) (lkbRep q t) w := (rfl)
/-- `braidMultiplicativeDefect` at `1` is `1`. -/
@[simp, grind =] theorem braidMultiplicativeDefect_one (q t : Rˣ) :
    braidMultiplicativeDefect q t (1 : TauCeti.BraidGroup n) = 1 := multiplicativeDefect_one _ _
/-- Underlying matrix of `braidMultiplicativeDefect q t w`. -/
@[simp, grind =] theorem coe_braidMultiplicativeDefect (q t : Rˣ) (w : TauCeti.BraidGroup n) :
    (braidMultiplicativeDefect q t w : Matrix (StrandPair n) (StrandPair n) R) =
      (((doubleBurauRep q w)⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R) *
        (lkbRep q t w : Matrix (StrandPair n) (StrandPair n) R) := (rfl)
/-- Matrix evaluation of `braidMultiplicativeDefect` on `sigma i`. -/
theorem coe_braidMultiplicativeDefect_sigma (q t : Rˣ) (i : Fin (n - 1)) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R) =
      (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R) * lkbMatrix (q : R) (t : R) i := by
  rw [coe_braidMultiplicativeDefect, coe_lkbRep_sigma]

private abbrev burauInvMat (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  (((TauCeti.KnotTheory.burauGL q i)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R)
private theorem burauMatrix_mul_burauInvMat (q : Rˣ) (i : Fin (n - 1)) :
    TauCeti.KnotTheory.burauMatrix (q : R) i * burauInvMat q i = 1 := by
  rw [← TauCeti.KnotTheory.coe_burauGL, burauInvMat, ← Units.val_mul, mul_inv_cancel, Units.val_one]
private theorem coe_doubleBurauRep_sigma_inv_eq_extSq (q : Rˣ) (i : Fin (n - 1)) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R) = exteriorSquareMatrix (burauInvMat q i) := by
  rw [doubleBurauRep_sigma, ← map_inv, coe_exteriorSquareGL]
private theorem single_vecMul_burauInvMat_of_ne (q : Rˣ) (i : Fin (n - 1)) {k : Fin n}
    (hk0 : k ≠ strand i) (hk1 : k ≠ strandSucc i) :
    (Pi.single k 1 : Fin n → R) ᵥ* burauInvMat q i = Pi.single k 1 := by
  calc (Pi.single k 1 : Fin n → R) ᵥ* burauInvMat q i
    _ = ((Pi.single k 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix (q : R) i) ᵥ*
          burauInvMat q i := by rw [single_vecMul_burauMatrix_of_ne (q : R) i hk0 hk1]
    _ = (Pi.single k 1 : Fin n → R) ᵥ*
          (TauCeti.KnotTheory.burauMatrix (q : R) i * burauInvMat q i) := Matrix.vecMul_vecMul _ _ _
    _ = Pi.single k 1 := by rw [burauMatrix_mul_burauInvMat, Matrix.vecMul_one]
private theorem single_vecMul_burauInvMat_strand (q : Rˣ) (i : Fin (n - 1)) :
    (Pi.single (strand i) 1 : Fin n → R) ᵥ* burauInvMat q i = Pi.single (strandSucc i) 1 := by
  calc (Pi.single (strand i) 1 : Fin n → R) ᵥ* burauInvMat q i
    _ = ((Pi.single (strandSucc i) 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix (q : R) i) ᵥ*
          burauInvMat q i := by rw [single_vecMul_burauMatrix_strandSucc (q : R) i]
    _ = (Pi.single (strandSucc i) 1 : Fin n → R) ᵥ*
          (TauCeti.KnotTheory.burauMatrix (q : R) i * burauInvMat q i) := Matrix.vecMul_vecMul _ _ _
    _ = Pi.single (strandSucc i) 1 := by rw [burauMatrix_mul_burauInvMat, Matrix.vecMul_one]
private theorem single_vecMul_burauInvMat_strandSucc (q : Rˣ) (i : Fin (n - 1)) :
    (Pi.single (strandSucc i) 1 : Fin n → R) ᵥ* burauInvMat q i =
      (((q⁻¹ : Rˣ) : R)) • Pi.single (strand i) 1 +
        (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) • Pi.single (strandSucc i) 1 := by
  have hsum : (Pi.single (strand i) 1 : Fin n → R) =
      (1 - (q : R)) • Pi.single (strandSucc i) 1 +
        (q : R) • ((Pi.single (strandSucc i) 1 : Fin n → R) ᵥ* burauInvMat q i) := by
    calc (Pi.single (strand i) 1 : Fin n → R)
      _ = (Pi.single (strand i) 1 : Fin n → R) ᵥ*
            (TauCeti.KnotTheory.burauMatrix (q : R) i * burauInvMat q i) := by
          rw [burauMatrix_mul_burauInvMat, Matrix.vecMul_one]
      _ = ((Pi.single (strand i) 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix (q : R) i) ᵥ*
            burauInvMat q i := (Matrix.vecMul_vecMul _ _ _).symm
      _ = _ := by
          rw [single_vecMul_burauMatrix_strand, Matrix.add_vecMul, Matrix.smul_vecMul,
            Matrix.smul_vecMul, single_vecMul_burauInvMat_strand]
  have hq : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := Units.inv_mul q
  ext m; have hm := congrFun hsum m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
  linear_combination -((q⁻¹ : Rˣ) : R) * hm -
    hq * (((Pi.single (strandSucc i) 1 : Fin n → R) ᵥ* burauInvMat q i) m)
private theorem ιMulti_eq_wedgeStrandBasis_mk' (a b : Fin n) (hab : a < b) :
    exteriorPower.ιMulti R 2 ![Pi.single a 1, Pi.single b 1] =
      wedgeStrandBasis R n (StrandPair.mk' a b hab) := by
  rw [wedgeStrandBasis_apply, StrandPair.mk'_fst, StrandPair.mk'_snd]
private theorem ιMulti_eq_wedgeStrandBasis_adjPair (i : Fin (n - 1)) :
    exteriorPower.ιMulti R 2 ![Pi.single (strand i) 1, Pi.single (strandSucc i) 1] =
      wedgeStrandBasis R n (adjPair i) := by
  rw [wedgeStrandBasis_apply, adjPair_fst, adjPair_snd]

/-- Row `p` of `(doubleBurauRep q (sigma i))⁻¹` when `p.1.2 = strand i` (`k < i`). -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_of_snd_eq_strand (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.2 = strand i) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single
        (StrandPair.mk' p.1.1 (strandSucc i) ((h ▸ p.2).trans (strand_lt_strandSucc i))) 1 := by
  have hv2 : (Pi.single p.1.2 1 : Fin n → R) ᵥ* burauInvMat q i = Pi.single (strandSucc i) 1 :=
    h ▸ single_vecMul_burauInvMat_strand q i
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis,
    single_vecMul_burauInvMat_of_ne q i (h ▸ p.2).ne ((h ▸ p.2).trans (strand_lt_strandSucc i)).ne,
    hv2, ιMulti_eq_wedgeStrandBasis_mk' p.1.1 (strandSucc i)
      ((h ▸ p.2).trans (strand_lt_strandSucc i)), wedgeReprFun_basis]
/-- Row `p` of `(doubleBurauRep q (sigma i))⁻¹` for `p.1.1 < strand i, p.1.2 = strandSucc i`. -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_of_lt_snd_eq_strandSucc (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row p =
      (((q⁻¹ : Rˣ) : R)) • Pi.single (StrandPair.mk' p.1.1 (strand i) h₁) 1 +
        (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) • Pi.single p 1 := by
  have hv2 : (Pi.single p.1.2 1 : Fin n → R) ᵥ* burauInvMat q i =
      (((q⁻¹ : Rˣ) : R)) • Pi.single (strand i) 1 +
        (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) • Pi.single (strandSucc i) 1 :=
    h₂ ▸ single_vecMul_burauInvMat_strandSucc q i
  have hp0 : exteriorPower.ιMulti R 2 ![Pi.single p.1.1 1, Pi.single (strandSucc i) 1] =
      wedgeStrandBasis R n p := by rw [wedgeStrandBasis_apply, h₂]
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis,
    single_vecMul_burauInvMat_of_ne q i h₁.ne (h₁.trans (strand_lt_strandSucc i)).ne, hv2,
    ιMulti_two_add_right, ιMulti_two_smul_right, ιMulti_two_smul_right, hp0,
    ιMulti_eq_wedgeStrandBasis_mk' p.1.1 (strand i) h₁, wedgeReprFun_add,
    wedgeReprFun_smul, wedgeReprFun_smul, wedgeReprFun_basis, wedgeReprFun_basis]
/-- Row `adjPair i` of `(doubleBurauRep q (sigma i))⁻¹`: `(-q⁻¹) u_{i, i+1}`. -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_adjPair (q : Rˣ) (i : Fin (n - 1)) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row (adjPair i) =
      (-((q⁻¹ : Rˣ) : R)) • Pi.single (adjPair i) 1 := by
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis, adjPair_fst, adjPair_snd,
    single_vecMul_burauInvMat_strand, single_vecMul_burauInvMat_strandSucc,
    ιMulti_two_add_right, ιMulti_two_smul_right, ιMulti_two_smul_right, ιMulti_two_self,
    smul_zero, add_zero, ιMulti_two_swap, smul_neg, ← neg_smul,
    ιMulti_eq_wedgeStrandBasis_adjPair i, wedgeReprFun_smul, wedgeReprFun_basis]
/-- Row `p` of `(doubleBurauRep q (sigma i))⁻¹` for `p.1.1 = strand i, strandSucc i < p.1.2`. -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_of_fst_eq_strand_lt (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single (StrandPair.mk' (strandSucc i) p.1.2 h₂) 1 := by
  have hv1 : (Pi.single p.1.1 1 : Fin n → R) ᵥ* burauInvMat q i = Pi.single (strandSucc i) 1 :=
    h₁ ▸ single_vecMul_burauInvMat_strand q i
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis, hv1,
    single_vecMul_burauInvMat_of_ne q i ((strand_lt_strandSucc i).trans h₂).ne' h₂.ne',
    ιMulti_eq_wedgeStrandBasis_mk' (strandSucc i) p.1.2 h₂, wedgeReprFun_basis]
/-- Row `p` of `(doubleBurauRep q (sigma i))⁻¹` when `p.1.1 = strandSucc i` (`i + 1 < l`). -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_of_fst_eq_strandSucc (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row p =
      (((q⁻¹ : Rˣ) : R)) •
          Pi.single
            (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (h ▸ p.2))) 1 +
        (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) • Pi.single p 1 := by
  have hl1 : strandSucc i < p.1.2 := h ▸ p.2
  have hv1 : (Pi.single p.1.1 1 : Fin n → R) ᵥ* burauInvMat q i =
      (((q⁻¹ : Rˣ) : R)) • Pi.single (strand i) 1 +
        (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) • Pi.single (strandSucc i) 1 :=
    h ▸ single_vecMul_burauInvMat_strandSucc q i
  have hp0 : exteriorPower.ιMulti R 2 ![Pi.single (strandSucc i) 1, Pi.single p.1.2 1] =
      wedgeStrandBasis R n p := by rw [wedgeStrandBasis_apply, h]
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis, hv1,
    single_vecMul_burauInvMat_of_ne q i ((strand_lt_strandSucc i).trans hl1).ne' hl1.ne',
    ιMulti_two_add_left, ιMulti_two_smul_left, ιMulti_two_smul_left, hp0,
    ιMulti_eq_wedgeStrandBasis_mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans hl1),
    wedgeReprFun_add, wedgeReprFun_smul, wedgeReprFun_smul, wedgeReprFun_basis, wedgeReprFun_basis]
/-- Row `p` of `(doubleBurauRep q (sigma i))⁻¹` on disjoint pairs. -/
@[grind =] theorem row_doubleBurauRep_sigma_inv_of_disjoint (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    (((doubleBurauRep q (sigma i))⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R) :
        Matrix (StrandPair n) (StrandPair n) R).row p = Pi.single p 1 := by
  rcases h with ⟨hk0, hk1, hl0, hl1⟩
  rw [coe_doubleBurauRep_sigma_inv_eq_extSq, row_exteriorSquareMatrix_eq_wedgeReprFun,
    exteriorPower_map_vecMulLinear_wedgeStrandBasis, single_vecMul_burauInvMat_of_ne q i hk0 hk1,
    single_vecMul_burauInvMat_of_ne q i hl0 hl1, ← wedgeStrandBasis_apply, wedgeReprFun_basis]

private theorem sub_row {m : Type*} (A B : Matrix m m R) (p : m) :
    (A - B).row p = A.row p - B.row p := (rfl)
private theorem neg_row {m : Type*} (A : Matrix m m R) (p : m) : (-A).row p = -A.row p := (rfl)

/-- Row `p` of `braidAdditiveDefect q t (sigma i)` when `p.1.2 = strand i` (`k < i`). -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_of_snd_eq_strand (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h : p.1.2 = strand i) :
    (braidAdditiveDefect q t (sigma i)).row p =
      (-((q : R) * ((q : R) - 1))) • Pi.single (adjPair i) 1 := by
  rw [braidAdditiveDefect_sigma, sub_row, row_doubleBurauMatrix_of_snd_eq_strand (q : R) i h,
    row_lkbMatrix, lkbRowVec_of_snd_eq_strand (q : R) (t : R) i h]; module
/-- Row `p` of `braidAdditiveDefect q t (sigma i)` for `p.1.1 < strand i, p.1.2 = strandSucc i`. -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_of_lt_snd_eq_strandSucc (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    (braidAdditiveDefect q t (sigma i)).row p = 0 := by
  rw [braidAdditiveDefect_sigma, sub_row,
    row_doubleBurauMatrix_of_lt_snd_eq_strandSucc (q : R) i h₁ h₂, row_lkbMatrix,
    lkbRowVec_of_lt_snd_eq_strandSucc (q : R) (t : R) i h₁ h₂, sub_self]
/-- Row `adjPair i` of `braidAdditiveDefect q t (sigma i)`: `-(t q^2 + q) v_{i, i+1}`. -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_adjPair (q t : Rˣ) (i : Fin (n - 1)) :
    (braidAdditiveDefect q t (sigma i)).row (adjPair i) =
      (-((t : R) * (q : R) ^ 2 + (q : R))) • Pi.single (adjPair i) 1 := by
  rw [braidAdditiveDefect_sigma, sub_row, row_doubleBurauMatrix_adjPair, row_lkbMatrix,
    lkbRowVec_adjPair]; module
/-- Row `p` of `braidAdditiveDefect q t (sigma i)` for `p.1.1 = strand i, strandSucc i < p.1.2`. -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_of_fst_eq_strand_lt (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    (braidAdditiveDefect q t (sigma i)).row p =
      (-((t : R) * (q : R) * ((q : R) - 1))) • Pi.single (adjPair i) 1 := by
  rw [braidAdditiveDefect_sigma, sub_row,
    row_doubleBurauMatrix_of_fst_eq_strand_lt (q : R) i h₁ h₂, row_lkbMatrix,
    lkbRowVec_of_fst_eq_strand_lt (q : R) (t : R) i h₁ h₂]; module
/-- Row `p` of `braidAdditiveDefect q t (sigma i)` when `p.1.1 = strandSucc i`. -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_of_fst_eq_strandSucc (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    (braidAdditiveDefect q t (sigma i)).row p = 0 := by
  rw [braidAdditiveDefect_sigma, sub_row,
    row_doubleBurauMatrix_of_fst_eq_strandSucc (q : R) i h, row_lkbMatrix,
    lkbRowVec_of_fst_eq_strandSucc (q : R) (t : R) i h, sub_self]
/-- Row `p` of `braidAdditiveDefect q t (sigma i)` on disjoint pairs: `0`. -/
@[simp, grind =] theorem row_braidAdditiveDefect_sigma_of_disjoint (q t : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    (braidAdditiveDefect q t (sigma i)).row p = 0 := by
  rw [braidAdditiveDefect_sigma, sub_row, row_doubleBurauMatrix_of_disjoint (q : R) i h,
    row_lkbMatrix, lkbRowVec_of_disjoint (q : R) (t : R) i h, sub_self]

private theorem row_mul_eq_row_vecMul {m : Type*} [Fintype m]
    (A B : Matrix m m R) (p : m) : (A * B).row p = A.row p ᵥ* B := by
  classical rw [← Matrix.single_one_vecMul, ← Matrix.vecMul_vecMul, Matrix.single_one_vecMul]

/-- Row `p` of `braidMultiplicativeDefect q t (sigma i)` when `p.1.2 = strand i` (`k < i`). -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_of_snd_eq_strand (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h : p.1.2 = strand i) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single p 1 := by
  have hk_lt : p.1.1 < strand i := h ▸ p.2
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_of_snd_eq_strand q i h, vecMul_single_lkbMatrix,
    lkbRowVec_of_lt_snd_eq_strandSucc (q : R) (t : R) i
      (p := StrandPair.mk' p.1.1 (strandSucc i) (hk_lt.trans (strand_lt_strandSucc i))) hk_lt rfl]
  congr 1; exact StrandPair.ext rfl h.symm
/-- Row `p` of `braidMultiplicativeDefect q t (sigma i)` for `p.1.1 < strand i`,
`p.1.2 = strandSucc i` (`k < i`): `w_{k, i+1} + (q - 1) w_{i, i+1}`. -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_of_lt_snd_eq_strandSucc (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single p 1 + ((q : R) - 1) • Pi.single (adjPair i) 1 := by
  have hq1 : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := Units.inv_mul q
  let p₀ := StrandPair.mk' p.1.1 (strand i) h₁
  have hmk : StrandPair.mk' p₀.1.1 (strandSucc i) (h₁.trans (strand_lt_strandSucc i)) = p :=
    StrandPair.ext rfl h₂.symm
  have hrow1 : lkbRowVec (q : R) (t : R) i p₀ =
      (1 - (q : R)) • Pi.single p₀ 1 + (q : R) • Pi.single p 1 +
        ((q : R) * ((q : R) - 1)) • Pi.single (adjPair i) 1 := by
    rw [lkbRowVec_of_snd_eq_strand (q : R) (t : R) i (p := p₀) rfl, hmk]
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_of_lt_snd_eq_strandSucc q i h₁ h₂,
    Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    vecMul_single_lkbMatrix, vecMul_single_lkbMatrix, hrow1,
    lkbRowVec_of_lt_snd_eq_strandSucc (q : R) (t : R) i h₁ h₂]
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    hq1 * ((Pi.single p 1 : StrandPair n → R) s) +
      ((q : R) - 1) * hq1 * ((Pi.single (adjPair i) 1 : StrandPair n → R) s)
/-- Row `adjPair i` of `braidMultiplicativeDefect q t (sigma i)`: `-(t q) w_{i, i+1}`. -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_adjPair (q t : Rˣ)
    (i : Fin (n - 1)) : (braidMultiplicativeDefect q t (sigma i) :
        Matrix (StrandPair n) (StrandPair n) R).row (adjPair i) =
      (-((t : R) * (q : R))) • Pi.single (adjPair i) 1 := by
  have hq1 : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := Units.inv_mul q
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_adjPair, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
    lkbRowVec_adjPair, smul_smul]; congr 1; linear_combination -(t : R) * (q : R) * hq1
/-- Row `p` of `braidMultiplicativeDefect q t (sigma i)` for `p.1.1 = strand i`,
`strandSucc i < p.1.2`. -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_of_fst_eq_strand_lt (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single p 1 := by
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_of_fst_eq_strand_lt q i h₁ h₂, vecMul_single_lkbMatrix,
    lkbRowVec_of_fst_eq_strandSucc (q : R) (t : R) i (p := StrandPair.mk' (strandSucc i) p.1.2 h₂)
      rfl]; congr 1; exact StrandPair.ext h₁.symm rfl
/-- Row `p` of `braidMultiplicativeDefect q t (sigma i)` when `p.1.1 = strandSucc i`
(`i + 1 < l`): `t (q - 1) w_{i, i+1} + w_{i+1, l}`. -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_of_fst_eq_strandSucc (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R).row p =
      ((t : R) * ((q : R) - 1)) • Pi.single (adjPair i) 1 + Pi.single p 1 := by
  have hq1 : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := Units.inv_mul q
  have hl_gt : strandSucc i < p.1.2 := h ▸ p.2
  let p₀ := StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans hl_gt)
  have hmk : StrandPair.mk' (strandSucc i) p₀.1.2 hl_gt = p := StrandPair.ext h.symm rfl
  have hrow1 : lkbRowVec (q : R) (t : R) i p₀ =
      ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single (adjPair i) 1 +
        (1 - (q : R)) • Pi.single p₀ 1 + (q : R) • Pi.single p 1 := by
    rw [lkbRowVec_of_fst_eq_strand_lt (q : R) (t : R) i (p := p₀) rfl hl_gt, hmk]
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_of_fst_eq_strandSucc q i h,
    Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    vecMul_single_lkbMatrix, vecMul_single_lkbMatrix, hrow1,
    lkbRowVec_of_fst_eq_strandSucc (q : R) (t : R) i h]
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (t : R) * ((q : R) - 1) * hq1 * ((Pi.single (adjPair i) 1 : StrandPair n → R) s) +
      hq1 * ((Pi.single p 1 : StrandPair n → R) s)
/-- Row `p` of `braidMultiplicativeDefect q t (sigma i)` on disjoint pairs. -/
@[grind =] theorem row_braidMultiplicativeDefect_sigma_of_disjoint (q t : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    (braidMultiplicativeDefect q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R).row p =
      Pi.single p 1 := by
  rw [coe_braidMultiplicativeDefect_sigma, row_mul_eq_row_vecMul,
    row_doubleBurauRep_sigma_inv_of_disjoint q i h, vecMul_single_lkbMatrix,
    lkbRowVec_of_disjoint (q : R) (t : R) i h]

/-- Complex transcendental counterexample on `B_4` refuting `v_{k, l} ↦ v_{k, l}` on disjoint
pairs in the additive defect formula: for `i = 0` and `(2, 3) = strandPairFourEquiv 5`, both
`braidAdditiveDefect` and `-braidAdditiveDefect` vanish on row `5`. -/
theorem exists_transcendental_braidAdditiveDefect_disjoint_zero :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0), AlgebraicIndependent ℚ ![t, q] ∧
      (braidAdditiveDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht) (sigma (n := 4) 0)).row
          (strandPairFourEquiv 5) = 0 ∧
      (-braidAdditiveDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht) (sigma (n := 4) 0)).row
          (strandPairFourEquiv 5) = 0 ∧
      (braidAdditiveDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht) (sigma (n := 4) 0)).row
          (strandPairFourEquiv 5) ≠ Pi.single (strandPairFourEquiv 5) 1 ∧
      (-braidAdditiveDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht) (sigma (n := 4) 0)).row
          (strandPairFourEquiv 5) ≠ Pi.single (strandPairFourEquiv 5) 1 := by
  obtain ⟨t, q, hai⟩ := exists_algebraicIndependent_pair_complex
  have ht0 : t ≠ 0 := hai.ne_zero 0; have hq0 : q ≠ 0 := hai.ne_zero 1
  have hdisj :
      (strandPairFourEquiv 5).1.1 ≠ strand (0 : Fin 3) ∧
      (strandPairFourEquiv 5).1.1 ≠ strandSucc (0 : Fin 3) ∧
      (strandPairFourEquiv 5).1.2 ≠ strand (0 : Fin 3) ∧
      (strandPairFourEquiv 5).1.2 ≠ strandSucc (0 : Fin 3) := by
    simp [Fin.ext_iff, val_strand, val_strandSucc]
  have hrow0 :
      (braidAdditiveDefect (n := 4) (Units.mk0 q hq0) (Units.mk0 t ht0) (sigma (n := 4) 0)).row
        (strandPairFourEquiv 5) = 0 := row_braidAdditiveDefect_sigma_of_disjoint _ _ _ hdisj
  have hrow_neg0 :
      (-braidAdditiveDefect (n := 4) (Units.mk0 q hq0) (Units.mk0 t ht0) (sigma (n := 4) 0)).row
        (strandPairFourEquiv 5) = 0 := by rw [neg_row, hrow0, neg_zero]
  have hsingle_ne : (0 : StrandPair 4 → ℂ) ≠ Pi.single (strandPairFourEquiv 5) 1 := by
    intro heq; have hval := congrFun heq (strandPairFourEquiv 5); simp at hval
  exact ⟨t, q, ht0, hq0, hai, hrow0, hrow_neg0, hrow0 ▸ hsingle_ne, hrow_neg0 ▸ hsingle_ne⟩

/-- Complex transcendental counterexample on `B_4` refuting `(q - 1) w_{k+1, i+1}` in the
multiplicative defect formula: for `i = 2` and `(0, 3) = strandPairFourEquiv 2`, row `2` of
`braidMultiplicativeDefect` has entry `q - 1 ≠ 0` at `adjPair 2 = strandPairFourEquiv 5` and
`0 ≠ q - 1` at `(1, 3) = strandPairFourEquiv 4`. -/
theorem exists_transcendental_braidMultiplicativeDefect_offDiag :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0), AlgebraicIndependent ℚ ![t, q] ∧
      (braidMultiplicativeDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht)
          (sigma (n := 4) 2) : Matrix (StrandPair 4) (StrandPair 4) ℂ)
        (strandPairFourEquiv 2) (strandPairFourEquiv 5) = q - 1 ∧
      (braidMultiplicativeDefect (n := 4) (Units.mk0 q hq) (Units.mk0 t ht)
          (sigma (n := 4) 2) : Matrix (StrandPair 4) (StrandPair 4) ℂ)
        (strandPairFourEquiv 2) (strandPairFourEquiv 4) = 0 ∧ q - 1 ≠ 0 := by
  obtain ⟨t, q, hai⟩ := exists_algebraicIndependent_pair_complex
  have ht0 : t ≠ 0 := hai.ne_zero 0; have hq0 : q ≠ 0 := hai.ne_zero 1
  have hq_tr : Transcendental ℚ q := by simpa using hai.transcendental 1
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using transcendental_rat_ne_ratCast hq_tr 1)
  have hlt : (strandPairFourEquiv 2).1.1 < strand (2 : Fin 3) := by simp [Fin.lt_def, val_strand]
  have hsnd : (strandPairFourEquiv 2).1.2 = strandSucc (2 : Fin 3) := by
    simp [Fin.ext_iff, val_strandSucc]
  have hrow := row_braidMultiplicativeDefect_sigma_of_lt_snd_eq_strandSucc
    (Units.mk0 q hq0) (Units.mk0 t ht0) (2 : Fin 3) (p := strandPairFourEquiv 2) hlt hsnd
  have hadj : strandPairFourEquiv 5 = adjPair (2 : Fin 3) :=
    StrandPair.ext (by simp [Fin.ext_iff, val_strand]) (by simp [Fin.ext_iff, val_strandSucc])
  have h25 : strandPairFourEquiv 5 ≠ strandPairFourEquiv 2 := by decide
  have h24 : strandPairFourEquiv 4 ≠ strandPairFourEquiv 2 := by decide
  have h4adj : strandPairFourEquiv 4 ≠ adjPair (2 : Fin 3) := by rw [← hadj]; decide
  refine ⟨t, q, ht0, hq0, hai, ?_, ?_, hq1⟩
  · change (braidMultiplicativeDefect (n := 4) (Units.mk0 q hq0) (Units.mk0 t ht0)
        (sigma (n := 4) 2) : Matrix (StrandPair 4) (StrandPair 4) ℂ).row (strandPairFourEquiv 2)
        (strandPairFourEquiv 5) = q - 1
    rw [hrow, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h25, hadj, Pi.single_eq_same]; simp
  · change (braidMultiplicativeDefect (n := 4) (Units.mk0 q hq0) (Units.mk0 t ht0)
        (sigma (n := 4) 2) : Matrix (StrandPair 4) (StrandPair 4) ℂ).row (strandPairFourEquiv 2)
        (strandPairFourEquiv 4) = 0
    rw [hrow, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h24, Pi.single_eq_of_ne h4adj]; simp

/-- Complex transcendental counterexample at `(adjPair 0, adjPair 0)` on `B_3` showing that
`(doubleBurauRep q (sigma 0))⁻¹` has entry `-q⁻¹ ≠ -1 / (q - 1)` and `braidMultiplicativeDefect`
has entry `-(t * q) ≠ -(t * q ^ 2) / (q - 1)`. -/
theorem exists_transcendental_defect_adjPair_ne_paper :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0), AlgebraicIndependent ℚ ![t, q] ∧
      (((doubleBurauRep (n := 3) (Units.mk0 q hq) (sigma (n := 3) 0))⁻¹ :
            Matrix.GeneralLinearGroup (StrandPair 3) ℂ) :
          Matrix (StrandPair 3) (StrandPair 3) ℂ) (adjPair 0) (adjPair 0) = -q⁻¹ ∧
      -q⁻¹ ≠ -1 / (q - 1) ∧
      (braidMultiplicativeDefect (n := 3) (Units.mk0 q hq) (Units.mk0 t ht)
          (sigma (n := 3) 0) : Matrix (StrandPair 3) (StrandPair 3) ℂ)
        (adjPair 0) (adjPair 0) = -(t * q) ∧
      -(t * q) ≠ -(t * q ^ 2) / (q - 1) := by
  obtain ⟨t, q, hai⟩ := exists_algebraicIndependent_pair_complex
  have ht0 : t ≠ 0 := hai.ne_zero 0; have hq0 : q ≠ 0 := hai.ne_zero 1
  have hq_tr : Transcendental ℚ q := by simpa using hai.transcendental 1
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using transcendental_rat_ne_ratCast hq_tr 1)
  refine ⟨t, q, ht0, hq0, hai, ?_, ?_, ?_, ?_⟩
  · change (((doubleBurauRep (n := 3) (Units.mk0 q hq0) (sigma (n := 3) 0))⁻¹ :
        Matrix.GeneralLinearGroup (StrandPair 3) ℂ) :
          Matrix (StrandPair 3) (StrandPair 3) ℂ).row (adjPair 0) (adjPair 0) = -q⁻¹
    rw [row_doubleBurauRep_sigma_inv_adjPair]; simp
  · intro heq
    have hclear : -(q - 1) = -q := by field_simp [hq0, hq1] at heq; linear_combination heq
    exact one_ne_zero (by linear_combination hclear : (1 : ℂ) = 0)
  · change (braidMultiplicativeDefect (n := 3) (Units.mk0 q hq0) (Units.mk0 t ht0)
        (sigma (n := 3) 0) : Matrix (StrandPair 3) (StrandPair 3) ℂ).row
        (adjPair 0) (adjPair 0) = -(t * q)
    rw [row_braidMultiplicativeDefect_sigma_adjPair]; simp
  · intro heq
    have hclear : -(t * q) * (q - 1) = -(t * q ^ 2) := (eq_div_iff hq1).mp heq
    exact mul_ne_zero ht0 hq0 (by linear_combination hclear : t * q = 0)

end BraidDefects

/-! ### 5. Explicit `3 × 3` (`n = 3`) and `6 × 6` (`n = 4`) Matrices -/

section ExplicitLowStrands

variable {R : Type*} [CommRing R]

private theorem val_inv_eq_of_mul_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    (u : Matrix.GeneralLinearGroup m R) (B : Matrix m m R) (h : u.val * B = 1) :
    (u⁻¹).val = B := by
  calc
    (u⁻¹).val = (u⁻¹).val * (u.val * B) := by rw [h, mul_one]
    _ = (u⁻¹ * u).val * B := by rw [Units.val_mul, mul_assoc]
    _ = B := by simp

/-- The `3 × 3` elementary exterior-square Burau matrix on `3` strands in `Fin 3` coordinates. -/
noncomputable def doubleBurauMatrixThree (q : R) (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm (doubleBurauMatrix q i)
/-- Definitional unfolding of `doubleBurauMatrixThree`. -/
theorem doubleBurauMatrixThree_def (q : R) (i : Fin 2) : doubleBurauMatrixThree q i =
    Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm (doubleBurauMatrix q i) :=
  (rfl)
/-- Entrywise evaluation of `doubleBurauMatrixThree`. -/
@[simp, grind =] theorem doubleBurauMatrixThree_apply (q : R) (i : Fin 2) (a b : Fin 3) :
    doubleBurauMatrixThree q i a b =
      doubleBurauMatrix q i (strandPairThreeEquiv a) (strandPairThreeEquiv b) := (rfl)

/-- The `3 × 3` exterior-square Burau representation of `TauCeti.BraidGroup 3` in `Fin 3`. -/
noncomputable def doubleBurauRepThree (q : Rˣ) :
    TauCeti.BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 3) R :=
  (Matrix.GeneralLinearGroup.reindex R strandPairThreeEquiv.symm).toMonoidHom.comp
    (doubleBurauRep q)
/-- Definitional unfolding of `doubleBurauRepThree`. -/
theorem doubleBurauRepThree_def (q : Rˣ) : doubleBurauRepThree q =
    (Matrix.GeneralLinearGroup.reindex R strandPairThreeEquiv.symm).toMonoidHom.comp
      (doubleBurauRep q) := (rfl)
/-- Underlying matrix of `doubleBurauRepThree q w`. -/
@[simp, grind =] theorem coe_doubleBurauRepThree (q : Rˣ) (w : TauCeti.BraidGroup 3) :
    (doubleBurauRepThree q w : Matrix (Fin 3) (Fin 3) R) =
      Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm
        (doubleBurauRep q w : Matrix (StrandPair 3) (StrandPair 3) R) := (rfl)
/-- Underlying matrix of `doubleBurauRepThree q (sigma i)` is `doubleBurauMatrixThree (q : R) i`. -/
@[grind =] theorem coe_doubleBurauRepThree_sigma (q : Rˣ) (i : Fin 2) :
    (doubleBurauRepThree q (sigma i) : Matrix (Fin 3) (Fin 3) R) =
      doubleBurauMatrixThree (q : R) i := by
  rw [coe_doubleBurauRepThree, coe_doubleBurauRep_sigma, doubleBurauMatrixThree_def]

/-- The `3 × 3` additive defect `d_w = φ_{DB}(w) - φ_{LKB}(w)` on `TauCeti.BraidGroup 3`. -/
noncomputable def braidAdditiveDefectThree (q t : Rˣ) (w : TauCeti.BraidGroup 3) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm (braidAdditiveDefect q t w)
/-- `braidAdditiveDefectThree` equals `additiveDefect (doubleBurauRepThree q) (lkbRepThree q t)`. -/
@[simp, grind =] theorem braidAdditiveDefectThree_eq_additiveDefect (q t : Rˣ)
    (w : TauCeti.BraidGroup 3) : braidAdditiveDefectThree q t w =
      additiveDefect (doubleBurauRepThree q) (lkbRepThree q t) w := (rfl)

/-- The `3 × 3` multiplicative defect `k_w = φ_{DB}(w)⁻¹ φ_{LKB}(w)` on `TauCeti.BraidGroup 3`. -/
noncomputable def braidMultiplicativeDefectThree (q t : Rˣ) (w : TauCeti.BraidGroup 3) :
    Matrix.GeneralLinearGroup (Fin 3) R :=
  Matrix.GeneralLinearGroup.reindex R strandPairThreeEquiv.symm (braidMultiplicativeDefect q t w)
/-- `braidMultiplicativeDefectThree` equals `multiplicativeDefect` on `Fin 3`. -/
@[simp, grind =] theorem braidMultiplicativeDefectThree_eq_multiplicativeDefect (q t : Rˣ)
    (w : TauCeti.BraidGroup 3) : braidMultiplicativeDefectThree q t w =
      multiplicativeDefect (doubleBurauRepThree q) (lkbRepThree q t) w := by
  simp [braidMultiplicativeDefectThree, braidMultiplicativeDefect_def, multiplicativeDefect_def,
    doubleBurauRepThree_def, lkbRepThree_def]

/-- The `6 × 6` elementary exterior-square Burau matrix on `4` strands in `Fin 6` coordinates. -/
noncomputable def doubleBurauMatrixFour (q : R) (i : Fin 3) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm (doubleBurauMatrix q i)
/-- Definitional unfolding of `doubleBurauMatrixFour`. -/
theorem doubleBurauMatrixFour_def (q : R) (i : Fin 3) : doubleBurauMatrixFour q i =
    Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm (doubleBurauMatrix q i) :=
  (rfl)
/-- Entrywise evaluation of `doubleBurauMatrixFour`. -/
@[simp, grind =] theorem doubleBurauMatrixFour_apply (q : R) (i : Fin 3) (a b : Fin 6) :
    doubleBurauMatrixFour q i a b =
      doubleBurauMatrix q i (strandPairFourEquiv a) (strandPairFourEquiv b) := (rfl)

/-- The `6 × 6` exterior-square Burau representation of `TauCeti.BraidGroup 4` in `Fin 6`. -/
noncomputable def doubleBurauRepFour (q : Rˣ) :
    TauCeti.BraidGroup 4 →* Matrix.GeneralLinearGroup (Fin 6) R :=
  (Matrix.GeneralLinearGroup.reindex R strandPairFourEquiv.symm).toMonoidHom.comp
    (doubleBurauRep q)
/-- Definitional unfolding of `doubleBurauRepFour`. -/
theorem doubleBurauRepFour_def (q : Rˣ) : doubleBurauRepFour q =
    (Matrix.GeneralLinearGroup.reindex R strandPairFourEquiv.symm).toMonoidHom.comp
      (doubleBurauRep q) := (rfl)
/-- Underlying matrix of `doubleBurauRepFour q w`. -/
@[simp, grind =] theorem coe_doubleBurauRepFour (q : Rˣ) (w : TauCeti.BraidGroup 4) :
    (doubleBurauRepFour q w : Matrix (Fin 6) (Fin 6) R) =
      Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm
        (doubleBurauRep q w : Matrix (StrandPair 4) (StrandPair 4) R) := (rfl)
/-- Underlying matrix of `doubleBurauRepFour q (sigma i)` is `doubleBurauMatrixFour (q : R) i`. -/
@[grind =] theorem coe_doubleBurauRepFour_sigma (q : Rˣ) (i : Fin 3) :
    (doubleBurauRepFour q (sigma i) : Matrix (Fin 6) (Fin 6) R) =
      doubleBurauMatrixFour (q : R) i := by
  rw [coe_doubleBurauRepFour, coe_doubleBurauRep_sigma, doubleBurauMatrixFour_def]

/-- The `6 × 6` additive defect `d_w = φ_{DB}(w) - φ_{LKB}(w)` on `TauCeti.BraidGroup 4`. -/
noncomputable def braidAdditiveDefectFour (q t : Rˣ) (w : TauCeti.BraidGroup 4) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm (braidAdditiveDefect q t w)
/-- `braidAdditiveDefectFour` equals `additiveDefect (doubleBurauRepFour q) (lkbRepFour q t)`. -/
@[simp, grind =] theorem braidAdditiveDefectFour_eq_additiveDefect (q t : Rˣ)
    (w : TauCeti.BraidGroup 4) : braidAdditiveDefectFour q t w =
      additiveDefect (doubleBurauRepFour q) (lkbRepFour q t) w := (rfl)

/-- The `6 × 6` multiplicative defect `k_w = φ_{DB}(w)⁻¹ φ_{LKB}(w)` on `TauCeti.BraidGroup 4`. -/
noncomputable def braidMultiplicativeDefectFour (q t : Rˣ) (w : TauCeti.BraidGroup 4) :
    Matrix.GeneralLinearGroup (Fin 6) R :=
  Matrix.GeneralLinearGroup.reindex R strandPairFourEquiv.symm (braidMultiplicativeDefect q t w)
/-- `braidMultiplicativeDefectFour` equals `multiplicativeDefect` on `Fin 6`. -/
@[simp, grind =] theorem braidMultiplicativeDefectFour_eq_multiplicativeDefect (q t : Rˣ)
    (w : TauCeti.BraidGroup 4) : braidMultiplicativeDefectFour q t w =
      multiplicativeDefect (doubleBurauRepFour q) (lkbRepFour q t) w := by
  simp [braidMultiplicativeDefectFour, braidMultiplicativeDefect_def, multiplicativeDefect_def,
    doubleBurauRepFour_def, lkbRepFour_def]

/-- Explicit `3 × 3` matrix of `doubleBurauMatrixThree q 0` (`φ_{DB}(σ_1)` on `B_3`). -/
theorem doubleBurauMatrixThree_zero (q : R) :
    doubleBurauMatrixThree q 0 = Matrix.of ![![-q, 0, 0], ![0, 1 - q, q], ![0, 1, 0]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [doubleBurauMatrix_def, burauMatrix_val_apply]
/-- Explicit `3 × 3` matrix of `doubleBurauMatrixThree q 1` (`φ_{DB}(σ_2)` on `B_3`). -/
theorem doubleBurauMatrixThree_one (q : R) :
    doubleBurauMatrixThree q 1 = Matrix.of ![![1 - q, q, 0], ![1, 0, 0], ![0, 0, -q]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [doubleBurauMatrix_def, burauMatrix_val_apply]

private theorem mult_defect_identities (q t : Rˣ) :
    ((q⁻¹ : Rˣ) : R) * (q : R) = 1 ∧ (-(q : R)) * -((q⁻¹ : Rˣ) : R) = 1 ∧
      (1 - (q : R)) + (q : R) * (((q : R) - 1) * ((q⁻¹ : Rˣ) : R)) = 0 ∧
      ((q⁻¹ : Rˣ) : R) * (1 - (q : R)) + ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) = 0 ∧
      -((q⁻¹ : Rˣ) : R) * ((t : R) * (q : R) ^ 2) = -((t : R) * (q : R)) ∧
      ((q⁻¹ : Rˣ) : R) * ((q : R) * ((q : R) - 1)) = (q : R) - 1 ∧
      ((q⁻¹ : Rˣ) : R) * ((t : R) * (q : R) * ((q : R) - 1)) = (t : R) * ((q : R) - 1) := by
  have hq : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := Units.inv_mul q
  have hq' : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  refine ⟨hq, by linear_combination hq', by linear_combination ((q : R) - 1) * hq', by ring,
    by linear_combination -(t : R) * (q : R) * hq, by linear_combination ((q : R) - 1) * hq,
    by linear_combination (t : R) * ((q : R) - 1) * hq⟩

/-- Explicit `3 × 3` inverse matrix of `(doubleBurauRepThree q (sigma 0))⁻¹` on `B_3`. -/
theorem coe_doubleBurauRepThree_sigma_zero_inv (q : Rˣ) :
    (((doubleBurauRepThree q (sigma 0))⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![-((q⁻¹ : Rˣ) : R), 0, 0], ![0, 0, 1],
                  ![0, ((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R)]] := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := mult_defect_identities q 1; apply val_inv_eq_of_mul_eq_one
  change (doubleBurauRepThree q (sigma 0) : Matrix (Fin 3) (Fin 3) R) * _ = 1
  rw [coe_doubleBurauRepThree_sigma, doubleBurauMatrixThree_zero]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2]
/-- Explicit `3 × 3` inverse matrix of `(doubleBurauRepThree q (sigma 1))⁻¹` on `B_3`. -/
theorem coe_doubleBurauRepThree_sigma_one_inv (q : Rˣ) :
    (((doubleBurauRepThree q (sigma 1))⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![0, 1, 0], ![((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0],
                  ![0, 0, -((q⁻¹ : Rˣ) : R)]] := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := mult_defect_identities q 1; apply val_inv_eq_of_mul_eq_one
  change (doubleBurauRepThree q (sigma 1) : Matrix (Fin 3) (Fin 3) R) * _ = 1
  rw [coe_doubleBurauRepThree_sigma, doubleBurauMatrixThree_one]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2]

/-- Explicit `3 × 3` multiplicative defect `k_{σ_1}` on `B_3`. -/
theorem coe_braidMultiplicativeDefectThree_sigma_zero (q t : Rˣ) :
    (braidMultiplicativeDefectThree q t (sigma 0) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![-((t : R) * (q : R)), 0, 0], ![0, 1, 0],
                  ![(t : R) * ((q : R) - 1), 0, 1]] := by
  obtain ⟨hq, _, _, h3, h4, _, h6⟩ := mult_defect_identities q t
  rw [braidMultiplicativeDefectThree_eq_multiplicativeDefect, coe_multiplicativeDefect,
    coe_doubleBurauRepThree_sigma_zero_inv, coe_lkbRepThree_sigma, lkbMatrixThree_zero]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hq, h3, h4, h6]
/-- Explicit `3 × 3` multiplicative defect `k_{σ_2}` on `B_3`. -/
theorem coe_braidMultiplicativeDefectThree_sigma_one (q t : Rˣ) :
    (braidMultiplicativeDefectThree q t (sigma 1) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![1, 0, 0], ![0, 1, (q : R) - 1], ![0, 0, -((t : R) * (q : R))]] := by
  obtain ⟨hq, _, _, h3, h4, h5, _⟩ := mult_defect_identities q t
  rw [braidMultiplicativeDefectThree_eq_multiplicativeDefect, coe_multiplicativeDefect,
    coe_doubleBurauRepThree_sigma_one_inv, coe_lkbRepThree_sigma, lkbMatrixThree_one]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hq, h3, h4, h5]

/-- Explicit `3 × 3` additive defect `d_{σ_1} = φ_{DB}(σ_1) - φ_{LKB}(σ_1)` on `B_3`. -/
theorem braidAdditiveDefectThree_sigma_zero (q t : Rˣ) :
    braidAdditiveDefectThree q t (sigma 0) =
      Matrix.of ![![-((t : R) * (q : R) ^ 2 + (q : R)), 0, 0],
                  ![-((t : R) * (q : R) * ((q : R) - 1)), 0, 0], ![0, 0, 0]] := by
  rw [braidAdditiveDefectThree_eq_additiveDefect, additiveDefect_def,
    coe_doubleBurauRepThree_sigma, coe_lkbRepThree_sigma,
    doubleBurauMatrixThree_zero, lkbMatrixThree_zero]
  ext a b; (fin_cases a <;> fin_cases b <;> simp); ring
/-- Explicit `3 × 3` additive defect `d_{σ_2} = φ_{DB}(σ_2) - φ_{LKB}(σ_2)` on `B_3`. -/
theorem braidAdditiveDefectThree_sigma_one (q t : Rˣ) :
    braidAdditiveDefectThree q t (sigma 1) =
      Matrix.of ![![0, 0, -((q : R) * ((q : R) - 1))], ![0, 0, 0],
                  ![0, 0, -((t : R) * (q : R) ^ 2 + (q : R))]] := by
  rw [braidAdditiveDefectThree_eq_additiveDefect, additiveDefect_def,
    coe_doubleBurauRepThree_sigma, coe_lkbRepThree_sigma,
    doubleBurauMatrixThree_one, lkbMatrixThree_one]
  ext a b; (fin_cases a <;> fin_cases b <;> simp); ring

/-- Explicit `6 × 6` matrix of `doubleBurauMatrixFour q 0` (`φ_{DB}(σ_1)` on `B_4`). -/
theorem doubleBurauMatrixFour_zero (q : R) : doubleBurauMatrixFour q 0 =
    Matrix.of ![![-q, 0, 0, 0, 0, 0], ![0, 1 - q, 0, q, 0, 0], ![0, 0, 1 - q, 0, q, 0],
                ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [doubleBurauMatrix_def, burauMatrix_val_apply]
/-- Explicit `6 × 6` matrix of `doubleBurauMatrixFour q 1` (`φ_{DB}(σ_2)` on `B_4`). -/
theorem doubleBurauMatrixFour_one (q : R) : doubleBurauMatrixFour q 1 =
    Matrix.of ![![1 - q, q, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
                ![0, 0, 0, -q, 0, 0], ![0, 0, 0, 0, 1 - q, q], ![0, 0, 0, 0, 1, 0]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [doubleBurauMatrix_def, burauMatrix_val_apply]
/-- Explicit `6 × 6` matrix of `doubleBurauMatrixFour q 2` (`φ_{DB}(σ_3)` on `B_4`). -/
theorem doubleBurauMatrixFour_two (q : R) : doubleBurauMatrixFour q 2 =
    Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1 - q, q, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
                ![0, 0, 0, 1 - q, q, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, -q]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [doubleBurauMatrix_def, burauMatrix_val_apply]

/-- Explicit `6 × 6` inverse matrix of `(doubleBurauRepFour q (sigma 0))⁻¹` on `B_4`. -/
theorem coe_doubleBurauRepFour_sigma_zero_inv (q : Rˣ) :
    (((doubleBurauRepFour q (sigma 0))⁻¹ : Matrix.GeneralLinearGroup (Fin 6) R) :
        Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![-((q⁻¹ : Rˣ) : R), 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
                  ![0, ((q⁻¹ : Rˣ) : R), 0, ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0, 0],
                  ![0, 0, ((q⁻¹ : Rˣ) : R), 0, ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0],
                  ![0, 0, 0, 0, 0, 1]] := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := mult_defect_identities q 1; apply val_inv_eq_of_mul_eq_one
  change (doubleBurauRepFour q (sigma 0) : Matrix (Fin 6) (Fin 6) R) * _ = 1
  rw [coe_doubleBurauRepFour_sigma, doubleBurauMatrixFour_zero]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, h1, h2]
/-- Explicit `6 × 6` inverse matrix of `(doubleBurauRepFour q (sigma 1))⁻¹` on `B_4`. -/
theorem coe_doubleBurauRepFour_sigma_one_inv (q : Rˣ) :
    (((doubleBurauRepFour q (sigma 1))⁻¹ : Matrix.GeneralLinearGroup (Fin 6) R) :
        Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![0, 1, 0, 0, 0, 0],
                  ![((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0, 0, 0, 0],
                  ![0, 0, 1, 0, 0, 0], ![0, 0, 0, -((q⁻¹ : Rˣ) : R), 0, 0], ![0, 0, 0, 0, 0, 1],
                  ![0, 0, 0, 0, ((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R)]] := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := mult_defect_identities q 1; apply val_inv_eq_of_mul_eq_one
  change (doubleBurauRepFour q (sigma 1) : Matrix (Fin 6) (Fin 6) R) * _ = 1
  rw [coe_doubleBurauRepFour_sigma, doubleBurauMatrixFour_one]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, h1, h2]
/-- Explicit `6 × 6` inverse matrix of `(doubleBurauRepFour q (sigma 2))⁻¹` on `B_4`. -/
theorem coe_doubleBurauRepFour_sigma_two_inv (q : Rˣ) :
    (((doubleBurauRepFour q (sigma 2))⁻¹ : Matrix.GeneralLinearGroup (Fin 6) R) :
        Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
                  ![0, ((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0, 0, 0],
                  ![0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, ((q⁻¹ : Rˣ) : R), ((q : R) - 1) * ((q⁻¹ : Rˣ) : R), 0],
                  ![0, 0, 0, 0, 0, -((q⁻¹ : Rˣ) : R)]] := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := mult_defect_identities q 1; apply val_inv_eq_of_mul_eq_one
  change (doubleBurauRepFour q (sigma 2) : Matrix (Fin 6) (Fin 6) R) * _ = 1
  rw [coe_doubleBurauRepFour_sigma, doubleBurauMatrixFour_two]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, h1, h2]

/-- Explicit `6 × 6` multiplicative defect `k_{σ_1}` on `B_4`. -/
theorem coe_braidMultiplicativeDefectFour_sigma_zero (q t : Rˣ) :
    (braidMultiplicativeDefectFour q t (sigma 0) : Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![-((t : R) * (q : R)), 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
                  ![(t : R) * ((q : R) - 1), 0, 0, 1, 0, 0],
                  ![(t : R) * ((q : R) - 1), 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := by
  obtain ⟨hq, _, _, h3, h4, _, h6⟩ := mult_defect_identities q t
  rw [braidMultiplicativeDefectFour_eq_multiplicativeDefect, coe_multiplicativeDefect,
    coe_doubleBurauRepFour_sigma_zero_inv, coe_lkbRepFour_sigma, lkbMatrixFour_zero]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, hq, h3, h4, h6]
/-- Explicit `6 × 6` multiplicative defect `k_{σ_2}` on `B_4`. -/
theorem coe_braidMultiplicativeDefectFour_sigma_one (q t : Rˣ) :
    (braidMultiplicativeDefectFour q t (sigma 1) : Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, (q : R) - 1, 0, 0], ![0, 0, 1, 0, 0, 0],
                  ![0, 0, 0, -((t : R) * (q : R)), 0, 0], ![0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, (t : R) * ((q : R) - 1), 0, 1]] := by
  obtain ⟨hq, _, _, h3, h4, h5, h6⟩ := mult_defect_identities q t
  rw [braidMultiplicativeDefectFour_eq_multiplicativeDefect, coe_multiplicativeDefect,
    coe_doubleBurauRepFour_sigma_one_inv, coe_lkbRepFour_sigma, lkbMatrixFour_one]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, hq, h3, h4, h5, h6]
/-- Explicit `6 × 6` multiplicative defect `k_{σ_3}` on `B_4`. -/
theorem coe_braidMultiplicativeDefectFour_sigma_two (q t : Rˣ) :
    (braidMultiplicativeDefectFour q t (sigma 2) : Matrix (Fin 6) (Fin 6) R) =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
                  ![0, 0, 1, 0, 0, (q : R) - 1], ![0, 0, 0, 1, 0, 0],
                  ![0, 0, 0, 0, 1, (q : R) - 1], ![0, 0, 0, 0, 0, -((t : R) * (q : R))]] := by
  obtain ⟨hq, _, _, h3, h4, h5, _⟩ := mult_defect_identities q t
  rw [braidMultiplicativeDefectFour_eq_multiplicativeDefect, coe_multiplicativeDefect,
    coe_doubleBurauRepFour_sigma_two_inv, coe_lkbRepFour_sigma, lkbMatrixFour_two]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_six, hq, h3, h4, h5]

/-- Explicit `6 × 6` additive defect `d_{σ_1} = φ_{DB}(σ_1) - φ_{LKB}(σ_1)` on `B_4`. -/
theorem braidAdditiveDefectFour_sigma_zero (q t : Rˣ) : braidAdditiveDefectFour q t (sigma 0) =
    Matrix.of ![![-((t : R) * (q : R) ^ 2 + (q : R)), 0, 0, 0, 0, 0],
                ![-((t : R) * (q : R) * ((q : R) - 1)), 0, 0, 0, 0, 0],
                ![-((t : R) * (q : R) * ((q : R) - 1)), 0, 0, 0, 0, 0],
                ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  rw [braidAdditiveDefectFour_eq_additiveDefect, additiveDefect_def,
    coe_doubleBurauRepFour_sigma, coe_lkbRepFour_sigma,
    doubleBurauMatrixFour_zero, lkbMatrixFour_zero]
  ext a b; (fin_cases a <;> fin_cases b <;> simp); ring
/-- Explicit `6 × 6` additive defect `d_{σ_2} = φ_{DB}(σ_2) - φ_{LKB}(σ_2)` on `B_4`. -/
theorem braidAdditiveDefectFour_sigma_one (q t : Rˣ) : braidAdditiveDefectFour q t (sigma 1) =
    Matrix.of ![![0, 0, 0, -((q : R) * ((q : R) - 1)), 0, 0],
                ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
                ![0, 0, 0, -((t : R) * (q : R) ^ 2 + (q : R)), 0, 0],
                ![0, 0, 0, -((t : R) * (q : R) * ((q : R) - 1)), 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  rw [braidAdditiveDefectFour_eq_additiveDefect, additiveDefect_def,
    coe_doubleBurauRepFour_sigma, coe_lkbRepFour_sigma,
    doubleBurauMatrixFour_one, lkbMatrixFour_one]
  ext a b; (fin_cases a <;> fin_cases b <;> simp); ring
/-- Explicit `6 × 6` additive defect `d_{σ_3} = φ_{DB}(σ_3) - φ_{LKB}(σ_3)` on `B_4`. -/
theorem braidAdditiveDefectFour_sigma_two (q t : Rˣ) : braidAdditiveDefectFour q t (sigma 2) =
    Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -((q : R) * ((q : R) - 1))],
                ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -((q : R) * ((q : R) - 1))],
                ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -((t : R) * (q : R) ^ 2 + (q : R))]] := by
  rw [braidAdditiveDefectFour_eq_additiveDefect, additiveDefect_def,
    coe_doubleBurauRepFour_sigma, coe_lkbRepFour_sigma,
    doubleBurauMatrixFour_two, lkbMatrixFour_two]
  ext a b; (fin_cases a <;> fin_cases b <;> simp); ring

end ExplicitLowStrands

end Papers.arxiv_2403_00516
