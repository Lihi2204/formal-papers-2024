module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.Basic
public import PaperLib.GroupTheory.Growth.Nilpotent
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.GroupTheory.Growth.SphericalNilpotent
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Twisted Conjugacy Growth of Free Abelian Groups

Formalization of Section 2 of Dekimpe and Lathouwers,
*The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in Lean with
standard axioms.

## Main declarations

- **Free abelian endomorphisms, matrices, and rank**: `matrixMulHom`, `homToMatrix`,
  `matrixMulHom_homToMatrix`, `homToMatrix_matrixMulHom`, `matrixMulHom_one_sub`, `endRank`,
  `endRank_conj_mulEquiv`, `endRank_matrixMulHom`, `endRank_commLangHom`, `endRank_le_finrank`.
- **Word growth of free abelian groups**: `wordGrowthFn_freeAbelianStdGenFinset_bigTheta`,
  `wordGrowthFn_freeAbelian_bigTheta`, `wordGrowthFn_mulEquiv_bigTheta`,
  `wordGrowthFn_commGroup_torsionFree_bigTheta`.
- **Coset growth of matrix images**: `matrixCosetSet`, `matrixCosetCard`,
  `matrixCosetCard_eq_card_closedBall`, `matrixCosetCard_nonneg`, `monotoneOn_matrixCosetCard`,
  `matrixCosetCard_bigTheta`.
- **Twisted conjugacy growth of $\mathbb{Z}^n$**:
  `twistedConjGrowthFn_freeAbelian_eq_matrixCosetCard`,
  `twistedConjGrowthFn_freeAbelian_bigTheta`, `endRank_twistedConjGrowthFn_freeAbelian_bigTheta`,
  `hasTwistedConjGrowth_freeAbelian`, `endRank_hasTwistedConjGrowth_freeAbelian`.

## Source correspondence

- `main.tex` (Section 2, lines 299–360):
  - `\label{lem:V_Id^S(r)}`: `matrixCosetSet`, `matrixCosetCard`, `matrixCosetCard_bigTheta`.
  - `\label{thm:twisted conjugacy growth Z^n}`:
    `twistedConjGrowthFn_freeAbelian_eq_matrixCosetCard`,
    `twistedConjGrowthFn_freeAbelian_bigTheta`, `endRank_twistedConjGrowthFn_freeAbelian_bigTheta`,
    `hasTwistedConjGrowth_freeAbelian`, `endRank_hasTwistedConjGrowth_freeAbelian`.

## Formalization Notes

None (the positive-rank side condition `0 < n` is made explicit in the limit theorem
`hasTwistedConjGrowth_freeAbelian` so that $\log \beta_{\mathbb{Z}^n}^S(r)$ does not vanish
identically).
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Papers.arxiv_2401_05046

/-! ### Free Abelian Endomorphisms, Matrices, and Rank -/

section MatrixHomAndRank

/-- Group endomorphism on `(Fin n → Multiplicative ℤ)` induced by left multiplication by an
integer matrix `B : Matrix (Fin n) (Fin n) ℤ`. -/
def matrixMulHom {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ) where
  toFun x i := Multiplicative.ofAdd ((B.mulVec (fun j ↦ (x j).toAdd)) i)
  map_one' := by
    ext i
    have hzero : (fun j : Fin n ↦ ((1 : Fin n → Multiplicative ℤ) j).toAdd) = 0 :=
      funext fun _ ↦ by simp
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, ofAdd_zero, Pi.one_apply]
  map_mul' x y := by
    ext i
    have hadd : (fun j ↦ Multiplicative.toAdd ((x * y) j)) =
        (fun j ↦ (x j).toAdd) + (fun j ↦ (y j).toAdd) := by
      ext j
      simp
    rw [hadd, Matrix.mulVec_add, Pi.add_apply, ofAdd_add, Pi.mul_apply]

/-- Definitional unfolding of `matrixMulHom`. -/
theorem matrixMulHom_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    matrixMulHom B =
      { toFun := fun x i ↦ Multiplicative.ofAdd ((B.mulVec (fun j ↦ (x j).toAdd)) i)
        map_one' := by
          ext i
          have hzero : (fun j : Fin n ↦ ((1 : Fin n → Multiplicative ℤ) j).toAdd) = 0 :=
            funext fun _ ↦ by simp
          rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, ofAdd_zero, Pi.one_apply]
        map_mul' := fun x y ↦ by
          ext i
          have hadd : (fun j ↦ Multiplicative.toAdd ((x * y) j)) =
              (fun j ↦ (x j).toAdd) + (fun j ↦ (y j).toAdd) := by
            ext j
            simp
          rw [hadd, Matrix.mulVec_add, Pi.add_apply, ofAdd_add, Pi.mul_apply] } := rfl

/-- Coordinatewise evaluation of `matrixMulHom`. -/
@[simp, grind =] theorem matrixMulHom_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → Multiplicative ℤ) (i : Fin n) :
    matrixMulHom B x i = Multiplicative.ofAdd ((B.mulVec (fun j ↦ (x j).toAdd)) i) := rfl

/-- `matrixMulHom` sends the identity matrix to the identity endomorphism. -/
@[simp] theorem matrixMulHom_one {n : ℕ} :
    matrixMulHom (1 : Matrix (Fin n) (Fin n) ℤ) =
      MonoidHom.id (Fin n → Multiplicative ℤ) := by
  refine MonoidHom.ext fun x ↦ funext fun i ↦ ?_
  simp [matrixMulHom_apply]

/-- `matrixMulHom` is multiplicative on matrices. -/
@[simp] theorem matrixMulHom_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixMulHom (A * B) = (matrixMulHom A).comp (matrixMulHom B) := by
  refine MonoidHom.ext fun x ↦ funext fun i ↦ ?_
  simp only [matrixMulHom_apply, MonoidHom.comp_apply, toAdd_ofAdd, Matrix.mulVec_mulVec]

/-- `matrixMulHom` sends matrix difference `A - B` to pointwise division. -/
theorem matrixMulHom_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → Multiplicative ℤ) :
    matrixMulHom (A - B) x = matrixMulHom A x / matrixMulHom B x := by
  ext i
  simp [matrixMulHom_apply, Matrix.sub_mulVec, ofAdd_sub]

private def matrixMulEquiv {n : ℕ} (U : GL (Fin n) ℤ) :
    (Fin n → Multiplicative ℤ) ≃* (Fin n → Multiplicative ℤ) where
  toFun := matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)
  invFun := matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  left_inv x := by
    change ((matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)).comp
      (matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ))) x = x
    rw [← matrixMulHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixMulHom_one,
      MonoidHom.id_apply]
  right_inv x := by
    change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp
      (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))) x = x
    rw [← matrixMulHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixMulHom_one,
      MonoidHom.id_apply]
  map_mul' := (matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).map_mul

/-- The integer matrix representing an endomorphism `φ` of `(Fin n → Multiplicative ℤ)` in the
standard basis. -/
def homToMatrix {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) i).toAdd

/-- Definitional unfolding of `homToMatrix`. -/
theorem homToMatrix_def {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    homToMatrix φ =
      Matrix.of fun i j ↦ (φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) i).toAdd := rfl

/-- Entrywise evaluation of `homToMatrix`. -/
@[simp, grind =] theorem homToMatrix_apply {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) (i j : Fin n) :
    homToMatrix φ i j = (φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) i).toAdd := rfl

/-- Every endomorphism `φ` of `(Fin n → Multiplicative ℤ)` is realized by `homToMatrix φ`. -/
@[simp] theorem matrixMulHom_homToMatrix {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    matrixMulHom (homToMatrix φ) = φ := by
  refine MonoidHom.ext fun x ↦ ?_
  have hx : x = ∏ j : Fin n, Pi.mulSingle j (Multiplicative.ofAdd 1) ^ (x j).toAdd := by
    ext k
    rw [Finset.prod_apply, Finset.prod_eq_single k]
    · simp [← ofAdd_zsmul]
    · intro j _ hjk
      simp [Pi.mulSingle_eq_of_ne hjk.symm]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  have hgen : ∀ j : Fin n,
      matrixMulHom (homToMatrix φ) (Pi.mulSingle j (Multiplicative.ofAdd 1)) =
        φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) := fun j ↦ by
    ext i
    rw [matrixMulHom_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [homToMatrix_apply]
    · intro k _ hkj
      simp [Pi.mulSingle_eq_of_ne hkj]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_zpow, map_zpow, hgen j]

/-- `homToMatrix` is a left inverse to `matrixMulHom`. -/
@[simp] theorem homToMatrix_matrixMulHom {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    homToMatrix (matrixMulHom B) = B := by
  ext i j
  rw [homToMatrix_apply, matrixMulHom_apply, toAdd_ofAdd, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.mulSingle_eq_of_ne hkj]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- `matrixMulHom (1 - homToMatrix φ)` equals the commutative Lang homomorphism
`MonoidHom.commLangHom φ`. -/
theorem matrixMulHom_one_sub {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    matrixMulHom (1 - homToMatrix φ) = MonoidHom.commLangHom φ := by
  refine MonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [matrixMulHom_sub, Pi.div_apply, matrixMulHom_one, MonoidHom.id_apply,
    matrixMulHom_homToMatrix, MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply]
  rfl

/-- The rank $\mathrm{rank}(\mathrm{Im}(\psi))$ of an endomorphism `ψ` of a commutative group
`N`, defined as the `ℤ`-module `finrank` of the range of `ψ.toAdditive.toIntLinearMap`. -/
noncomputable def endRank {N : Type*} [CommGroup N] (ψ : N →* N) : ℕ :=
  Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive))

/-- Definitional unfolding of `endRank`. -/
theorem endRank_def {N : Type*} [CommGroup N] (ψ : N →* N) :
    endRank ψ =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive)) := rfl

/-- Conjugation by a group isomorphism `e : N ≃* N'` preserves `endRank`. -/
theorem endRank_conj_mulEquiv {N N' : Type*} [CommGroup N] [CommGroup N']
    {ψ : N →* N} {ψ' : N' →* N'} (e : N ≃* N')
    (he : e.toMonoidHom.comp ψ = ψ'.comp e.toMonoidHom) :
    endRank ψ = endRank ψ' := by
  let L : Additive N ≃ₗ[ℤ] Additive N' := e.toAdditive.toIntLinearEquiv
  let f : Additive N →ₗ[ℤ] Additive N := AddMonoidHom.toIntLinearMap ψ.toAdditive
  let f' : Additive N' →ₗ[ℤ] Additive N' := AddMonoidHom.toIntLinearMap ψ'.toAdditive
  have hcomp : L.toLinearMap.comp f = f'.comp L.toLinearMap := by
    ext x
    have hx := DFunLike.congr_fun he (Additive.toMul x)
    exact congrArg Additive.ofMul hx
  have hmap : (LinearMap.range f).map L.toLinearMap = LinearMap.range f' := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top f' L.range]
  rw [endRank_def, endRank_def, ← LinearEquiv.finrank_map_eq L (LinearMap.range f), hmap]

/-- `endRank (matrixMulHom B)` coincides with `B.rank`. -/
theorem endRank_matrixMulHom {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    endRank (matrixMulHom B) = B.rank := by
  let eAdd : Additive (Fin n → Multiplicative ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := fun x i ↦ (Additive.toMul x i).toAdd
      invFun := fun v ↦ Additive.ofMul fun i ↦ Multiplicative.ofAdd (v i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  let L : Additive (Fin n → Multiplicative ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := eAdd.toIntLinearEquiv
  let f : Additive (Fin n → Multiplicative ℤ) →ₗ[ℤ] Additive (Fin n → Multiplicative ℤ) :=
    AddMonoidHom.toIntLinearMap (matrixMulHom B).toAdditive
  have hcomp : L.toLinearMap.comp f = B.mulVecLin.comp L.toLinearMap := by
    ext x i
    rfl
  have hmap : (LinearMap.range f).map L.toLinearMap = LinearMap.range B.mulVecLin := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top B.mulVecLin L.range]
  rw [endRank_def, Matrix.rank, ← LinearEquiv.finrank_map_eq L (LinearMap.range f), hmap]

/-- `endRank (MonoidHom.commLangHom φ)` coincides with `(1 - homToMatrix φ).rank`. -/
theorem endRank_commLangHom {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    endRank (MonoidHom.commLangHom φ) = (1 - homToMatrix φ).rank := by
  rw [← matrixMulHom_one_sub, endRank_matrixMulHom]

/-- For a finitely generated commutative group `N`, `endRank ψ ≤ Module.finrank ℤ (Additive N)`.
-/
theorem endRank_le_finrank {N : Type*} [CommGroup N] [Group.FG N] (ψ : N →* N) :
    endRank ψ ≤ Module.finrank ℤ (Additive N) := by
  have hadd : AddGroup.FG (Additive N) := GroupFG.iff_add_fg.mp inferInstance
  have hfin : Module.Finite ℤ (Additive N) := Module.Finite.iff_addGroup_fg.mpr hadd
  rw [endRank_def]
  exact Submodule.finrank_le _

end MatrixHomAndRank

/-! ### Word Growth of Free Abelian and Finitely Generated Torsion-Free Abelian Groups -/

section FreeAbelianWordGrowth

private lemma bigThetaNat_wordGrowth_freeAbelianStdGenFinset (n : ℕ) :
    BigThetaNat (Group.wordGrowth (Group.freeAbelianStdGenFinset n)) (fun k ↦ k ^ n) := by
  rw [bigThetaNat_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun k _ ↦ ?_⟩
    have hle : Group.wordGrowth (Group.freeAbelianStdGenFinset 0) k ≤ 1 := by
      simpa using Group.wordGrowth_freeAbelianStdGenFinset_le 0 k
    have hge : 1 ≤ Group.wordGrowth (Group.freeAbelianStdGenFinset 0) k :=
      Group.one_le_wordGrowth _ k
    simp only [pow_zero, Nat.cast_one, one_mul]
    exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩
  · refine ⟨((n : ℝ) ^ n)⁻¹, inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) n), (3 : ℝ) ^ n,
        pow_pos (by norm_num) n, 1, zero_lt_one, fun k hk ↦ ?_⟩
    have hk_le : k ≤ n * (2 * (k / n) + 1) := by
      have hdiv : k < k / n * n + n := Nat.lt_div_mul_add hn
      have hdiv' : k ≤ (k / n + 1) * n := by
        rw [add_one_mul]
        exact hdiv.le
      have hle1 : k / n + 1 ≤ 2 * (k / n) + 1 := by omega
      calc
        k ≤ (k / n + 1) * n := hdiv'
        _ = n * (k / n + 1) := mul_comm _ _
        _ ≤ n * (2 * (k / n) + 1) := Nat.mul_le_mul_left n hle1
    have hlo_nat : k ^ n ≤ n ^ n * Group.wordGrowth (Group.freeAbelianStdGenFinset n) k := by
      calc
        k ^ n ≤ (n * (2 * (k / n) + 1)) ^ n := Nat.pow_le_pow_left hk_le n
        _ = n ^ n * (2 * (k / n) + 1) ^ n := mul_pow _ _ _
        _ ≤ n ^ n * Group.wordGrowth (Group.freeAbelianStdGenFinset n) k :=
          Nat.mul_le_mul_left _ (Group.pow_le_wordGrowth_freeAbelianStdGenFinset hn k)
    have hlo_real : (k : ℝ) ^ n ≤
        (n : ℝ) ^ n * (Group.wordGrowth (Group.freeAbelianStdGenFinset n) k : ℝ) := by
      exact_mod_cast hlo_nat
    have hlo : ((n : ℝ) ^ n)⁻¹ * ((k ^ n : ℕ) : ℝ) ≤
        (Group.wordGrowth (Group.freeAbelianStdGenFinset n) k : ℝ) := by
      rw [Nat.cast_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) n)]
      exact hlo_real
    have hhi_nat : Group.wordGrowth (Group.freeAbelianStdGenFinset n) k ≤ 3 ^ n * k ^ n := by
      calc
        Group.wordGrowth (Group.freeAbelianStdGenFinset n) k ≤ (2 * k + 1) ^ n :=
          Group.wordGrowth_freeAbelianStdGenFinset_le n k
        _ ≤ (3 * k) ^ n := Nat.pow_le_pow_left (by omega) n
        _ = 3 ^ n * k ^ n := mul_pow _ _ _
    have hhi : (Group.wordGrowth (Group.freeAbelianStdGenFinset n) k : ℝ) ≤
        (3 : ℝ) ^ n * ((k ^ n : ℕ) : ℝ) := by
      exact_mod_cast hhi_nat
    exact ⟨hlo, hhi⟩

/-- The word growth function of `(Fin n → Multiplicative ℤ)` over `Group.freeAbelianStdGenFinset n`
satisfies `BigTheta (wordGrowthFn (Group.freeAbelianStdGenFinset n)) (fun r ↦ r ^ n)`. -/
theorem wordGrowthFn_freeAbelianStdGenFinset_bigTheta (n : ℕ) :
    BigTheta (wordGrowthFn (Group.freeAbelianStdGenFinset n)) (fun r ↦ r ^ n) := by
  have hθ := bigTheta_floor_of_bigThetaNat_pow (bigThetaNat_wordGrowth_freeAbelianStdGenFinset n)
  rw [show wordGrowthFn (Group.freeAbelianStdGenFinset n) =
      fun r : ℝ ↦ (Group.wordGrowth (Group.freeAbelianStdGenFinset n) ⌊r⌋₊ : ℝ) from
    funext (wordGrowthFn_def _)]
  exact hθ

/-- For every finite generating set `S` of `(Fin n → Multiplicative ℤ)`,
`BigTheta (wordGrowthFn S) (fun r ↦ r ^ n)`. -/
theorem wordGrowthFn_freeAbelian_bigTheta {n : ℕ} {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (wordGrowthFn S) (fun r ↦ r ^ n) :=
  wordGrowthFn_bigTheta_pow_of_generating (Group.closure_freeAbelianStdGenFinset_eq_top n) hS n
    (wordGrowthFn_freeAbelianStdGenFinset_bigTheta n)

private lemma symmUnit_image_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A : Set G) : e '' Group.symmUnit A = Group.symmUnit (e '' A) := by
  ext y
  simp only [Set.mem_image, Group.mem_symmUnit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx | hx | rfl, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨x⁻¹, hx, by rw [map_inv]⟩)
    · exact Or.inr (Or.inr (map_one e))
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, hy⟩ | rfl)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x⁻¹, Or.inr (Or.inl (by simpa using hx)), by rw [map_inv, hy, inv_inv]⟩
    · exact ⟨1, Or.inr (Or.inr rfl), map_one e⟩

private lemma image_mul_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A B : Set G) : e '' (A * B) = (e '' A) * (e '' B) := by
  ext y
  simp only [Set.mem_image, Set.mem_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩

private lemma image_pow_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (A : Set G) :
    ∀ k : ℕ, e '' (A ^ k) = (e '' A) ^ k
  | 0 => by
    ext y
    simp [Set.mem_one]
  | k + 1 => by
    rw [pow_succ, pow_succ, image_mul_mulEquiv e, image_pow_mulEquiv e A k]

private lemma wordGrowthFn_image_mulEquiv {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (e : G ≃* H) (S : Finset G) :
    wordGrowthFn (S.image e) = wordGrowthFn S := by
  funext r
  rw [wordGrowthFn_def, wordGrowthFn_def, Group.wordGrowth_def, Group.wordGrowth_def,
    Finset.coe_image, ← symmUnit_image_mulEquiv e (S : Set G), ← image_pow_mulEquiv e,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ e.injective]

/-- Group isomorphisms transfer polynomial `BigTheta`-growth of `wordGrowthFn`. -/
theorem wordGrowthFn_mulEquiv_bigTheta {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {S : Finset G} {T : Finset H} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hT : Subgroup.closure (T : Set H) = ⊤) {d : ℕ}
    (hθ : BigTheta (wordGrowthFn S) (fun r ↦ r ^ d)) :
    BigTheta (wordGrowthFn T) (fun r ↦ r ^ d) := by
  classical
  have hSe : Subgroup.closure ((S.image e : Finset H) : Set H) = ⊤ := by
    have himg : (⇑e '' (S : Set G)) = (e.toMonoidHom '' (S : Set G)) := rfl
    rw [Finset.coe_image, himg, ← MonoidHom.map_closure e.toMonoidHom (S : Set G), hS,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hθe : BigTheta (wordGrowthFn (S.image e)) (fun r ↦ r ^ d) := by
    simpa only [wordGrowthFn_image_mulEquiv e S] using hθ
  exact wordGrowthFn_bigTheta_pow_of_generating hSe hT d hθe

/-- Any torsion-free commutative group `N` generated by a finite subset `T : Finset N` has
polynomial word growth of degree `Module.finrank ℤ (Additive N)`. -/
theorem wordGrowthFn_commGroup_torsionFree_bigTheta {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] {T : Finset N} (hT : Subgroup.closure (T : Set N) = ⊤) :
    BigTheta (wordGrowthFn T) (fun r ↦ r ^ Module.finrank ℤ (Additive N)) := by
  obtain ⟨k, _, ⟨e₀⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hT
  let ePi : Multiplicative (Fin k → ℤ) ≃* (Fin k → Multiplicative ℤ) :=
    { toFun := fun x i ↦ Multiplicative.ofAdd (Multiplicative.toAdd x i)
      invFun := fun y ↦ Multiplicative.ofAdd fun i ↦ (y i).toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext i; rfl
      map_mul' := fun _ _ ↦ by ext i; rfl }
  let e : N ≃* (Fin k → Multiplicative ℤ) := e₀.trans ePi
  let eAdd : Additive N ≃+ (Fin k → ℤ) :=
    { toFun := fun x i ↦ (e (Additive.toMul x) i).toAdd
      invFun := fun v ↦ Additive.ofMul (e.symm fun i ↦ Multiplicative.ofAdd (v i))
      left_inv := fun x ↦ by
        change Additive.ofMul
          (e.symm fun i ↦ Multiplicative.ofAdd (e (Additive.toMul x) i).toAdd) = x
        simp
      right_inv := fun v ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hrank : Module.finrank ℤ (Additive N) = k := by
    rw [LinearEquiv.finrank_eq eAdd.toIntLinearEquiv, Module.finrank_fin_fun]
  rw [hrank]
  exact wordGrowthFn_mulEquiv_bigTheta e.symm (Group.closure_freeAbelianStdGenFinset_eq_top k) hT
    (wordGrowthFn_freeAbelianStdGenFinset_bigTheta k)

end FreeAbelianWordGrowth

/-! ### Coset Growth of Matrix Images in $\mathbb{Z}^n$ -/

section MatrixCosetGrowth

/-- The set $V^S(r) \subseteq \mathbb{Z}^n / \mathrm{Im}(B)$ of cosets intersecting the closed
ball $B_{\mathbb{Z}^n}^S(r)$. -/
noncomputable def matrixCosetSet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    Set ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :=
  QuotientGroup.mk '' (Group.symmUnit (S : Set _) ^ ⌊r⌋₊)

/-- Definitional unfolding of `matrixCosetSet`. -/
theorem matrixCosetSet_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    matrixCosetSet B S r = QuotientGroup.mk '' (Group.symmUnit (S : Set _) ^ ⌊r⌋₊) := rfl

/-- Membership characterization for `matrixCosetSet`. -/
@[simp, grind =] theorem mem_matrixCosetSet_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ)
    (q : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :
    q ∈ matrixCosetSet B S r ↔
      ∃ x ∈ Group.symmUnit (S : Set _) ^ ⌊r⌋₊, QuotientGroup.mk x = q := Iff.rfl

/-- Real-valued cardinality $\#V^S(r)$ of `matrixCosetSet B S r`. -/
noncomputable def matrixCosetCard {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) : ℝ :=
  ((matrixCosetSet B S r).ncard : ℝ)

/-- Definitional unfolding of `matrixCosetCard`. -/
theorem matrixCosetCard_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    matrixCosetCard B S r = ((matrixCosetSet B S r).ncard : ℝ) := rfl

/-- Finset-image cardinality formula for `matrixCosetCard`. -/
theorem matrixCosetCard_eq_card_closedBall {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    [DecidableEq ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)]
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    matrixCosetCard B S r =
      (((closedBall S r).image
        (QuotientGroup.mk : (Fin n → Multiplicative ℤ) →
          (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)).card : ℝ) := by
  rw [matrixCosetCard_def, matrixCosetSet_def, closedBall_def, ← Group.coe_wordBall,
    ← Finset.coe_image, Set.ncard_coe_finset]

/-- Nonnegativity of `matrixCosetCard`. -/
theorem matrixCosetCard_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    0 ≤ matrixCosetCard B S r :=
  Nat.cast_nonneg _

/-- Monotonicity of `matrixCosetCard B S` on `[0, ∞)`. -/
theorem monotoneOn_matrixCosetCard {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) :
    MonotoneOn (matrixCosetCard B S) (Set.Ici 0) := by
  classical
  intro r₁ _ r₂ _ hr
  rw [matrixCosetCard_eq_card_closedBall, matrixCosetCard_eq_card_closedBall]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image (closedBall_mono S hr)))

private lemma rank_rectDiagonal {n l : ℕ} (hl : l ≤ n) (d : Fin l → ℤ) (hd : ∀ i, 0 < d i) :
    (Matrix.rectDiagonal n n d).rank = l := by
  let inc : (Fin l → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun z j ↦ if hj : (j : ℕ) < l then z ⟨j, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; by_cases hj : (j : ℕ) < l <;> simp [hj]
      map_smul' := fun c x ↦ by ext j; by_cases hj : (j : ℕ) < l <;> simp [hj] }
  let L : (Fin l → ℤ) →ₗ[ℤ] LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin :=
    LinearMap.codRestrict (LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin)
      ((Matrix.rectDiagonal n n d).mulVecLin.comp inc) fun z ↦ ⟨inc z, rfl⟩
  have hbij : Function.Bijective L := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, v, hv⟩ ↦ ?_⟩
    · ext i
      have hi := congrFun (congrArg Subtype.val hxy) (Fin.castLE hl i)
      change (Matrix.rectDiagonal n n d).mulVec (inc x) (Fin.castLE hl i) =
          (Matrix.rectDiagonal n n d).mulVec (inc y) (Fin.castLE hl i) at hi
      rw [Matrix.rectDiagonal_mulVec_apply, Matrix.rectDiagonal_mulVec_apply,
        dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hl⟩,
        dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hl⟩] at hi
      have hinc : ∀ z : Fin l → ℤ, inc z (Fin.castLE hl i) = z i := fun z ↦ by
        simp [inc, i.isLt]
      rw [hinc x, hinc y] at hi
      exact mul_left_cancel₀ (hd i).ne' hi
    · refine ⟨fun i ↦ v (Fin.castLE hl i), Subtype.ext (funext fun i ↦ ?_)⟩
      change (Matrix.rectDiagonal n n d).mulVec (inc fun j ↦ v (Fin.castLE hl j)) i = y i
      rw [← hv, Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply,
        Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < l
      · rw [dite_eq_left ⟨hi, i.isLt⟩, dite_eq_left ⟨hi, i.isLt⟩]
        simp [inc, hi, Fin.castLE]
      · rw [dite_eq_right (fun h ↦ hi h.1), dite_eq_right (fun h ↦ hi h.1)]
  rw [Matrix.rank, ← (LinearEquiv.ofBijective L hbij).finrank_eq, Module.finrank_fin_fun]

private lemma matrixCosetCard_snf_conj {n : ℕ} {B Λ : Matrix (Fin n) (Fin n) ℤ}
    (U V : GL (Fin n) ℤ)
    (hUV : (U : Matrix (Fin n) (Fin n) ℤ) * B * (V : Matrix (Fin n) (Fin n) ℤ) = Λ)
    (r : ℝ) :
    matrixCosetCard B
        ((Group.freeAbelianStdGenFinset n).image (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)))
        r =
      matrixCosetCard Λ (Group.freeAbelianStdGenFinset n) r := by
  let ε := Group.freeAbelianStdGenFinset n
  let S₀ := ε.image (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))
  let eU : (Fin n → Multiplicative ℤ) ≃* (Fin n → Multiplicative ℤ) := matrixMulEquiv U
  have heU_apply : ∀ x, eU x = matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ) x := fun _ ↦ rfl
  have hUB : (U : Matrix (Fin n) (Fin n) ℤ) * B =
      Λ * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
    calc
      (U : Matrix (Fin n) (Fin n) ℤ) * B =
          ((U : Matrix (Fin n) (Fin n) ℤ) * B * (V : Matrix (Fin n) (Fin n) ℤ)) *
            (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]
      _ = Λ * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by rw [hUV]
  have hrange : (matrixMulHom B).range.map eU.toMonoidHom = (matrixMulHom Λ).range := by
    ext y
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) x, ?_⟩
      change ((matrixMulHom Λ).comp (matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ))) x =
        eU (matrixMulHom B x)
      rw [← matrixMulHom_mul, ← hUB, matrixMulHom_mul, MonoidHom.comp_apply, heU_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨matrixMulHom B (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z), ⟨_, rfl⟩, ?_⟩
      rw [heU_apply]
      change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp (matrixMulHom B))
        (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z) = matrixMulHom Λ z
      rw [← matrixMulHom_mul, hUB, matrixMulHom_mul, MonoidHom.comp_apply]
      congr 1
      change ((matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)).comp
        (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ))) z = z
      rw [← matrixMulHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixMulHom_one,
        MonoidHom.id_apply]
  let qEquiv : ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) ≃*
      ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom Λ).range) :=
    QuotientGroup.congr (matrixMulHom B).range (matrixMulHom Λ).range eU hrange
  have heS₀ :
      eU '' (S₀ : Set (Fin n → Multiplicative ℤ)) = (ε : Set (Fin n → Multiplicative ℤ)) := by
    ext y
    simp only [S₀, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hid : eU (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) z) = z := by
        rw [heU_apply]
        change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp
          (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))) z = z
        rw [← matrixMulHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixMulHom_one,
          MonoidHom.id_apply]
      rwa [hid]
    · intro hy
      refine ⟨matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) y, ⟨y, hy, rfl⟩, ?_⟩
      rw [heU_apply]
      change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp
        (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))) y = y
      rw [← matrixMulHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixMulHom_one,
        MonoidHom.id_apply]
  have himg : qEquiv '' matrixCosetSet B S₀ r = matrixCosetSet Λ ε r := by
    rw [matrixCosetSet_def, matrixCosetSet_def, ← Set.image_comp,
      show (qEquiv ∘ QuotientGroup.mk) = (QuotientGroup.mk ∘ eU) from rfl,
      Set.image_comp, image_pow_mulEquiv eU, symmUnit_image_mulEquiv eU, heS₀]
  rw [matrixCosetCard_def, matrixCosetCard_def, ← himg,
    Set.ncard_image_of_injective _ qEquiv.injective]

private def minRep (m x : ℤ) : ℤ :=
  (x + (m - 1) / 2) % m - (m - 1) / 2

private lemma minRep_bounds {m : ℤ} (hm : 0 < m) (x : ℤ) :
    -((m - 1) / 2) ≤ minRep m x ∧ minRep m x ≤ m / 2 := by
  dsimp only [minRep]
  have hmod1 : 0 ≤ (x + (m - 1) / 2) % m := Int.emod_nonneg _ hm.ne'
  have hmod2 : (x + (m - 1) / 2) % m < m := Int.emod_lt_of_pos _ hm
  omega

private lemma minRep_dvd_sub (m x : ℤ) :
    m ∣ x - minRep m x := by
  dsimp only [minRep]
  refine ⟨(x + (m - 1) / 2) / m, ?_⟩
  have hdiv := Int.mul_ediv_add_emod (x + (m - 1) / 2) m
  omega

private lemma natAbs_minRep_le {m : ℤ} (hm : 0 < m) (x : ℤ) :
    (minRep m x).natAbs ≤ x.natAbs := by
  have hb := minRep_bounds hm x
  obtain ⟨q, hq⟩ := minRep_dvd_sub m x
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hmq : m * q ≤ -m := by nlinarith
    omega
  · omega
  · have hmq : m ≤ m * q := by nlinarith
    omega

private lemma eq_of_minRep_bounds_of_dvd_sub {m y z : ℤ} (hm : 0 < m)
    (hy1 : -((m - 1) / 2) ≤ y) (hy2 : y ≤ m / 2)
    (hz1 : -((m - 1) / 2) ≤ z) (hz2 : z ≤ m / 2) (hdvd : m ∣ y - z) : y = z := by
  obtain ⟨q, hq⟩ := hdvd
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have : m * q ≤ -m := by nlinarith
    omega
  · omega
  · have : m ≤ m * q := by nlinarith
    omega

private lemma mem_range_matrixMulHom_rectDiagonal_iff {n l : ℕ} (d : Fin l → ℤ)
    (y : Fin n → Multiplicative ℤ) :
    y ∈ (matrixMulHom (Matrix.rectDiagonal n n d)).range ↔
      (∀ (i : Fin n) (hi : (i : ℕ) < l), d ⟨i, hi⟩ ∣ (y i).toAdd) ∧
      (∀ i : Fin n, l ≤ (i : ℕ) → (y i).toAdd = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.rectDiagonal_mulVec_apply,
        dite_eq_left ⟨hi, i.isLt⟩]
      exact dvd_mul_right _ _
    · rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.rectDiagonal_mulVec_apply,
        dite_eq_right (fun h ↦ (Nat.not_lt.mpr hi) h.1)]
  · rintro ⟨hdvd, hzero⟩
    let z : Fin n → Multiplicative ℤ := fun i ↦
      if hi : (i : ℕ) < l then Multiplicative.ofAdd (Classical.choose (hdvd i hi)) else 1
    refine ⟨z, ?_⟩
    ext i
    apply Multiplicative.toAdd.injective
    rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.rectDiagonal_mulVec_apply]
    by_cases hi : (i : ℕ) < l
    · rw [dite_eq_left ⟨hi, i.isLt⟩]
      simp only [z, dite_eq_left hi, toAdd_ofAdd]
      exact (Classical.choose_spec (hdvd i hi)).symm
    · rw [dite_eq_right (fun h ↦ hi h.1), hzero i (Nat.le_of_not_lt hi)]

private lemma bigTheta_shift_sub_pow {f : ℝ → ℝ} {k : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (hf : BigTheta f (fun r ↦ r ^ k)) :
    BigTheta (fun r ↦ f (r - c)) (fun r ↦ r ^ k) := by
  rw [bigTheta_iff] at hf ⊢
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := hf
  let N : ℕ := max (n₀ + ⌈c⌉₊) (2 * ⌈c⌉₊)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.add_pos_left hn₀ _) (le_max_left _ _)
  refine ⟨c₁ / (2 : ℝ) ^ k, div_pos hc₁ (pow_pos zero_lt_two k), c₂, hc₂, N, hN_pos,
    fun r hr ↦ ?_⟩
  have hr_n0c : (n₀ : ℝ) + c ≤ r := by
    have h1 : ((n₀ + ⌈c⌉₊ : ℕ) : ℝ) ≤ r :=
      le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    rw [Nat.cast_add] at h1
    linarith [Nat.le_ceil c]
  have hr_2c : 2 * c ≤ r := by
    have h2 : ((2 * ⌈c⌉₊ : ℕ) : ℝ) ≤ r :=
      le_trans (Nat.cast_le.mpr (le_max_right _ _)) hr
    rw [Nat.cast_mul, Nat.cast_two] at h2
    linarith [Nat.le_ceil c]
  have hr_sub_ge : (n₀ : ℝ) ≤ r - c := by linarith
  have hr_half : r / 2 ≤ r - c := by linarith
  obtain ⟨hlo, hhi⟩ := hbd (r - c) hr_sub_ge
  refine ⟨?_, ?_⟩
  · calc
      c₁ / (2 : ℝ) ^ k * r ^ k = c₁ * (r / 2) ^ k := by rw [div_pow]; ring
      _ ≤ c₁ * (r - c) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr_half k) hc₁.le
      _ ≤ f (r - c) := hlo
  · calc
      f (r - c) ≤ c₂ * (r - c) ^ k := hhi
      _ ≤ c₂ * r ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hc₂.le

private lemma floor_sub_natCast_eq {r : ℝ} {s : ℕ} (hs : s ≤ ⌊r⌋₊) :
    ⌊r - (s : ℝ)⌋₊ = ⌊r⌋₊ - s := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Nat.floor_of_nonpos hr] at hs ⊢
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0
    simp [Nat.floor_of_nonpos hr]
  · have hs_le_r : (s : ℝ) ≤ r := (Nat.cast_le.mpr hs).trans (Nat.floor_le hr.le)
    have hnn : 0 ≤ r - (s : ℝ) := sub_nonneg.mpr hs_le_r
    apply le_antisymm
    · rw [Nat.le_sub_iff_add_le hs, Nat.le_floor_iff hr.le, Nat.cast_add]
      linarith [Nat.floor_le hnn]
    · rw [Nat.le_floor_iff hnn, Nat.cast_sub hs]
      linarith [Nat.floor_le hr.le]

private lemma matrixCosetCard_rectDiagonal_bigTheta {n l : ℕ} (hl : l ≤ n)
    (d : Fin l → ℤ) (hd : ∀ i, 0 < d i) :
    BigTheta (matrixCosetCard (Matrix.rectDiagonal n n d) (Group.freeAbelianStdGenFinset n))
      (fun r ↦ r ^ (n - l)) := by
  classical
  let ε := Group.freeAbelianStdGenFinset n
  let ε' := Group.freeAbelianStdGenFinset (n - l)
  let Λ := Matrix.rectDiagonal n n d
  let tildeVFinset : ℝ → Finset (Fin n → Multiplicative ℤ) := fun r ↦
    (closedBall ε r).filter fun x ↦
      ∀ i : Fin l, -((d i - 1) / 2) ≤ (x (Fin.castLE hl i)).toAdd ∧
        (x (Fin.castLE hl i)).toAdd ≤ d i / 2
  have hcard_eq : ∀ r : ℝ, matrixCosetCard Λ ε r = ((tildeVFinset r).card : ℝ) := fun r ↦ by
    rw [matrixCosetCard_def, matrixCosetSet_def]
    let mkQ : (Fin n → Multiplicative ℤ) →
        ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom Λ).range) := QuotientGroup.mk
    have himg : mkQ '' ((tildeVFinset r : Finset _) : Set (Fin n → Multiplicative ℤ)) =
        mkQ '' (Group.symmUnit (ε : Set (Fin n → Multiplicative ℤ)) ^ ⌊r⌋₊) := by
      ext q
      simp only [Set.mem_image, Finset.mem_coe, tildeVFinset, Finset.mem_filter,
        mem_closedBall_iff, wordLen_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨⟨hcl, hlen⟩, _⟩, rfl⟩
        exact ⟨x, Group.mem_symmUnit_pow_of_wordLength_le hcl hlen, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        let y : Fin n → Multiplicative ℤ := fun i ↦
          if hi : (i : ℕ) < l then Multiplicative.ofAdd (minRep (d ⟨i, hi⟩) (x i).toAdd) else x i
        refine ⟨y, ⟨⟨Group.closure_freeAbelianStdGenFinset_eq_top n ▸ Subgroup.mem_top _, ?_⟩, ?_⟩,
          ?_⟩
        · have hxlen : ∑ i : Fin n, (x i).toAdd.natAbs ≤ ⌊r⌋₊ := by
            simpa [ε, Group.wordLength_freeAbelianStdGenFinset] using
              Group.wordLength_le_of_mem_symmUnit_pow hx
          dsimp only [ε]
          rw [Group.wordLength_freeAbelianStdGenFinset]
          refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hxlen
          by_cases hi : (i : ℕ) < l
          · simp only [y, dite_eq_left hi, toAdd_ofAdd]
            exact natAbs_minRep_le (hd ⟨i, hi⟩) (x i).toAdd
          · simp only [y, dite_eq_right hi, le_rfl]
        · intro i
          have hlt : (Fin.castLE hl i : ℕ) < l := i.isLt
          simp only [y, dite_eq_left hlt, toAdd_ofAdd]
          exact minRep_bounds (hd i) _
        · change (QuotientGroup.mk y : _ ⧸ (matrixMulHom Λ).range) = QuotientGroup.mk x
          rw [QuotientGroup.eq]
          rw [mem_range_matrixMulHom_rectDiagonal_iff d]
          refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · simp only [Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, y, dite_eq_left hi,
              toAdd_ofAdd, neg_add_eq_sub]
            exact minRep_dvd_sub (d ⟨i, hi⟩) (x i).toAdd
          · have hnot : ¬ (i : ℕ) < l := Nat.not_lt.mpr hi
            simp [y, dite_eq_right hnot]
    have hinj : Set.InjOn mkQ ((tildeVFinset r : Finset _) : Set (Fin n → Multiplicative ℤ)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, tildeVFinset, Finset.mem_filter] at hx hy
      change (QuotientGroup.mk x : _ ⧸ (matrixMulHom Λ).range) = QuotientGroup.mk y at hxy
      rw [QuotientGroup.eq] at hxy
      have hdiff := (mem_range_matrixMulHom_rectDiagonal_iff d _).mp hxy
      ext i
      by_cases hi : (i : ℕ) < l
      · let i' : Fin l := ⟨i, hi⟩
        have hcast : Fin.castLE hl i' = i := Fin.ext rfl
        have hx' := hx.2 i'; have hy' := hy.2 i'
        rw [hcast] at hx' hy'
        have hdvd := hdiff.1 i hi
        simp only [Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, neg_add_eq_sub] at hdvd
        exact (eq_of_minRep_bounds_of_dvd_sub (hd i') hy'.1 hy'.2 hx'.1 hx'.2 hdvd).symm
      · have h0 := hdiff.2 i (Nat.le_of_not_lt hi)
        simp only [Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv] at h0
        exact neg_add_eq_zero.mp h0
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  let splitEquiv : (Fin n → Multiplicative ℤ) ≃
      (Fin l → ℤ) × (Fin (n - l) → Multiplicative ℤ) :=
    { toFun := fun x ↦ (fun i ↦ (x (Fin.castLE hl i)).toAdd, fun j ↦ x ⟨l + j, by omega⟩)
      invFun := fun p i ↦
        if hi : (i : ℕ) < l then Multiplicative.ofAdd (p.1 ⟨i, hi⟩)
        else p.2 ⟨(i : ℕ) - l, by omega⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : (i : ℕ) < l
        · simp only [dite_eq_left hi, Fin.castLE, ofAdd_toAdd]
        · simp only [dite_eq_right hi]
          exact congrArg x (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨z, w⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (l + (i : ℕ) < l) := by omega
          simp [hnot, show l + (i : ℕ) - l = (i : ℕ) by omega] }
  let eIdx : Fin l ⊕ Fin (n - l) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hl) (fun j ↦ ⟨l + j, by omega⟩)
      invFun := fun i ↦ if hi : (i : ℕ) < l then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨(i : ℕ) - l, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ (l + (j : ℕ) < l) := by omega
          simp [hnot, show l + (j : ℕ) - l = (j : ℕ) by omega]
      right_inv := fun i ↦ by
        by_cases hi : (i : ℕ) < l
        · simp [hi]
        · simp [hi, Fin.ext_iff]; omega }
  have hsum_split : ∀ x : Fin n → Multiplicative ℤ,
      ∑ i : Fin n, (x i).toAdd.natAbs =
        (∑ i : Fin l, ((splitEquiv x).1 i).natAbs) +
          (∑ j : Fin (n - l), ((splitEquiv x).2 j).toAdd.natAbs) := fun x ↦ by
    rw [← Fintype.sum_equiv eIdx (fun s ↦ (x (eIdx s)).toAdd.natAbs)
      (fun i ↦ (x i).toAdd.natAbs) (fun _ ↦ rfl), Fintype.sum_sum_type]
    rfl
  let V' : Finset (Fin l → ℤ) :=
    Fintype.piFinset fun i : Fin l ↦ Finset.Icc (-((d i - 1) / 2)) (d i / 2)
  have hV'_ne : V'.Nonempty := ⟨0, Fintype.mem_piFinset.mpr fun i ↦ by
    have := hd i
    rw [Finset.mem_Icc, Pi.zero_apply]
    omega⟩
  let D : ℕ := ∑ i : Fin l, (d i).natAbs
  have hV'_bd : ∀ z ∈ V', ∑ i : Fin l, (z i).natAbs ≤ D := fun z hz ↦
    Finset.sum_le_sum fun i _ ↦ by
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
      have := hd i
      omega
  have htilde_sum : ∀ r : ℝ, (D : ℝ) ≤ r →
      ((tildeVFinset r).card : ℝ) =
        ∑ z ∈ V', wordGrowthFn ε' (r - ∑ i : Fin l, ((z i).natAbs : ℝ)) := fun r hr ↦ by
    have hDr : D ≤ ⌊r⌋₊ := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg D) hr)).mpr hr
    let S_prod : Finset ((Fin l → ℤ) × (Fin (n - l) → Multiplicative ℤ)) :=
      (tildeVFinset r).map splitEquiv.toEmbedding
    let S_sig : Finset (Σ z : Fin l → ℤ, Fin (n - l) → Multiplicative ℤ) :=
      V'.sigma fun z ↦ Group.wordBall ε' (⌊r⌋₊ - ∑ i : Fin l, (z i).natAbs)
    have hcard_sig : S_prod.card = S_sig.card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ by
          have hfst : p₁.1 = p₂.1 := congrArg Sigma.fst h
          have hsnd : p₁.2 = p₂.2 := eq_of_heq (Sigma.ext_iff.mp h).2
          exact Prod.ext hfst hsnd)
        (fun ⟨z, w⟩ hz ↦ ?_)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
        simp only [Equiv.coe_toEmbedding]
        simp only [tildeVFinset, Finset.mem_filter, mem_closedBall_iff, wordLen_def] at hx
        have hlen := hx.1.2
        dsimp only [ε] at hlen
        rw [Group.wordLength_freeAbelianStdGenFinset, hsum_split x] at hlen
        have hz_mem : (splitEquiv x).1 ∈ V' :=
          Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hx.2 i)
        refine Finset.mem_sigma.mpr ⟨hz_mem, Group.mem_wordBall_iff.mpr
          ⟨Group.closure_freeAbelianStdGenFinset_eq_top (n - l) ▸ Subgroup.mem_top _, ?_⟩⟩
        dsimp only [ε']
        rw [Group.wordLength_freeAbelianStdGenFinset]
        omega
      · simp only [S_sig, Finset.mem_sigma, Group.mem_wordBall_iff] at hz
        refine ⟨(z, w), Finset.mem_map.mpr ⟨splitEquiv.symm (z, w), ?_, by simp⟩, rfl⟩
        have hw_len : ∑ j : Fin (n - l), (w j).toAdd.natAbs ≤ ⌊r⌋₊ - ∑ i : Fin l, (z i).natAbs := by
          simpa only [ε', Group.wordLength_freeAbelianStdGenFinset] using hz.2.2
        have hzs : ∑ i : Fin l, (z i).natAbs ≤ ⌊r⌋₊ := (hV'_bd z hz.1).trans hDr
        dsimp only [tildeVFinset]
        rw [Finset.mem_filter, mem_closedBall_iff, wordLen_def]
        refine ⟨⟨Group.closure_freeAbelianStdGenFinset_eq_top n ▸ Subgroup.mem_top _, ?_⟩,
          fun i ↦ ?_⟩
        · dsimp only [ε]
          rw [Group.wordLength_freeAbelianStdGenFinset, hsum_split, Equiv.apply_symm_apply]
          exact Nat.add_le_of_le_sub' hzs hw_len
        · have hi_mem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz.1 i)
          simpa [splitEquiv, i.isLt] using hi_mem
    rw [← Finset.card_map splitEquiv.toEmbedding, hcard_sig, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Group.card_wordBall, ← Nat.cast_sum Finset.univ (fun i : Fin l ↦ (z i).natAbs),
      ← floor_sub_natCast_eq ((hV'_bd z hz).trans hDr), ← wordGrowthFn_def]
  have hsum_θ : BigTheta
      (fun r ↦ ∑ z ∈ V', wordGrowthFn ε' (r - ∑ i : Fin l, ((z i).natAbs : ℝ)))
      (fun r ↦ r ^ (n - l)) := by
    have hsup : V'.sup' hV'_ne (fun _ ↦ n - l) = n - l := by
      apply le_antisymm
      · exact Finset.sup'_le hV'_ne _ fun _ _ ↦ le_rfl
      · obtain ⟨z₀, hz₀⟩ := hV'_ne
        exact Finset.le_sup' (fun _ ↦ n - l) hz₀
    conv_rhs => rw [← hsup]
    refine BigTheta.sum_finset_pow hV'_ne fun z _ ↦ ?_
    exact bigTheta_shift_sub_pow _ (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
      (wordGrowthFn_freeAbelianStdGenFinset_bigTheta (n - l))
  exact (BigTheta.congr_left ⟨D, fun r hr ↦ by rw [hcard_eq r, htilde_sum r hr]⟩).mpr hsum_θ

private noncomputable def cosetRep {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (q : G ⧸ H) : G :=
  Classical.choose (QuotientGroup.mk'_surjective H q)

private lemma mk_cosetRep {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (q : G ⧸ H) :
    (QuotientGroup.mk (cosetRep H q) : G ⧸ H) = q :=
  Classical.choose_spec (QuotientGroup.mk'_surjective H q)

private lemma cosetRep_injective {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    Function.Injective (cosetRep H) := fun q₁ q₂ h ↦ by
  simpa only [mk_cosetRep] using congrArg (QuotientGroup.mk : G → G ⧸ H) h

private lemma vCard_coset_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) :
    vCard S (Set.range (cosetRep (matrixMulHom B).range))
        (fun x ↦ {y : Fin n → Multiplicative ℤ |
          (QuotientGroup.mk y : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
            QuotientGroup.mk x}) =
      matrixCosetCard B S := by
  funext r
  have hvset : vSet S (Set.range (cosetRep (matrixMulHom B).range))
      (fun x ↦ {y : Fin n → Multiplicative ℤ |
        (QuotientGroup.mk y : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
          QuotientGroup.mk x}) r =
      cosetRep (matrixMulHom B).range '' matrixCosetSet B S r := by
    ext x
    simp only [mem_vSet_iff, Set.mem_range, Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, mem_matrixCosetSet_iff]
    refine ⟨fun ⟨⟨q, hq⟩, y, hyq, hyB⟩ ↦ ⟨q, ⟨y, hyB, ?_⟩, hq⟩,
      fun ⟨q, ⟨y, hyB, hyq⟩, hq⟩ ↦ ⟨⟨q, hq⟩, y, ?_, hyB⟩⟩
    · rw [← hq, mk_cosetRep] at hyq
      exact hyq
    · rw [← hq, mk_cosetRep]
      exact hyq
  rw [vCard_def, matrixCosetCard_def, hvset,
    Set.ncard_image_of_injective _ (cosetRep_injective _)]

/-- **Coset growth of matrix images**: for any matrix `B : Matrix (Fin n) (Fin n) ℤ` and any
finite generating set `S` of `(Fin n → Multiplicative ℤ)`,
`#V^S(r) = Θ(r ^ (n - B.rank))`. -/
theorem matrixCosetCard_bigTheta {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (matrixCosetCard B S) (fun r ↦ r ^ (n - B.rank)) := by
  obtain ⟨l, hl, _, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form B
  let lU : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap (U : Matrix (Fin n) (Fin n) ℤ).mulVecLin
      (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ).mulVecLin
      (by
        rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mulVecLin_one])
      (by
        rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.mulVecLin_one])
  let lV : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap (V : Matrix (Fin n) (Fin n) ℤ).mulVecLin
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).mulVecLin
      (by
        rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mulVecLin_one])
      (by
        rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.mulVecLin_one])
  have hrank : B.rank = l := by
    have hrange : (LinearMap.range B.mulVecLin).map lU.toLinearMap =
        LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin := by
      rw [← LinearMap.range_comp]
      change LinearMap.range ((U : Matrix (Fin n) (Fin n) ℤ).mulVecLin.comp B.mulVecLin) = _
      rw [← LinearMap.range_comp_of_range_eq_top _ lV.range, LinearMap.comp_assoc]
      change LinearMap.range
        (((U : Matrix (Fin n) (Fin n) ℤ).mulVecLin.comp B.mulVecLin).comp
          (V : Matrix (Fin n) (Fin n) ℤ).mulVecLin) = _
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hSNF]
    rw [Matrix.rank, ← LinearEquiv.finrank_map_eq lU (LinearMap.range B.mulVecLin), hrange,
      ← Matrix.rank, rank_rectDiagonal hl d hd_pos]
  let S₀ := (Group.freeAbelianStdGenFinset n).image
    (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))
  have hS₀ : Subgroup.closure (S₀ : Set (Fin n → Multiplicative ℤ)) = ⊤ := by
    let eUinv : (Fin n → Multiplicative ℤ) ≃* (Fin n → Multiplicative ℤ) := matrixMulEquiv U⁻¹
    have himg : (⇑(matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)) ''
        (Group.freeAbelianStdGenFinset n : Set (Fin n → Multiplicative ℤ))) =
        (eUinv.toMonoidHom ''
          (Group.freeAbelianStdGenFinset n : Set (Fin n → Multiplicative ℤ))) := rfl
    rw [Finset.coe_image, himg, ← MonoidHom.map_closure,
      Group.closure_freeAbelianStdGenFinset_eq_top n]
    exact Subgroup.map_top_of_surjective eUinv.toMonoidHom eUinv.surjective
  have hS₀_θ : BigTheta (matrixCosetCard B S₀) (fun r ↦ r ^ (n - B.rank)) := by
    rw [hrank]
    have hcongr : matrixCosetCard B S₀ =
        matrixCosetCard (Matrix.rectDiagonal n n d) (Group.freeAbelianStdGenFinset n) := by
      funext r
      exact matrixCosetCard_snf_conj U V hSNF r
    rw [hcongr]
    exact matrixCosetCard_rectDiagonal_bigTheta hl d hd_pos
  rw [← vCard_coset_eq B S₀] at hS₀_θ
  rw [← vCard_coset_eq B S]
  exact vCard_bigTheta_pow_of_generating hS₀ hS _ _ (n - B.rank) hS₀_θ

end MatrixCosetGrowth

/-! ### Twisted Conjugacy Growth of $\mathbb{Z}^n$ -/

section FreeAbelianTwistedConjGrowth

private def commGroupTwistedConjEquivQuotientRange {N : Type*} [CommGroup N] (φ : N →* N) :
    MonoidHom.TwistedConjClasses φ ≃ N ⧸ (MonoidHom.commLangHom φ).range where
  toFun := Quotient.lift (fun x ↦ (QuotientGroup.mk x : N ⧸ (MonoidHom.commLangHom φ).range))
    fun x y hxy ↦ by
      change MonoidHom.IsTwistedConj φ x y at hxy
      rw [MonoidHom.isTwistedConj_iff] at hxy
      obtain ⟨z, hz⟩ := hxy
      rw [QuotientGroup.eq]
      refine ⟨z, ?_⟩
      rw [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv]
      have hz' : z * x * (φ z)⁻¹ = y := hz
      calc
        z * (φ z)⁻¹ = z * x * (φ z)⁻¹ * x⁻¹ := by rw [mul_right_comm, mul_inv_cancel_right]
        _ = y * x⁻¹ := by rw [hz']
        _ = x⁻¹ * y := mul_comm y x⁻¹
  invFun := Quotient.lift (fun x ↦ MonoidHom.TwistedConjClasses.mk φ x) fun x y hxy ↦ by
    have hxy' : x⁻¹ * y ∈ (MonoidHom.commLangHom φ).range :=
      QuotientGroup.eq.mp (Quotient.sound hxy)
    obtain ⟨z, hz⟩ := hxy'
    rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff]
    refine ⟨z, ?_⟩
    rw [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv] at hz
    rw [MonoidHom.twistedConj_def]
    calc
      z * x * (φ z)⁻¹ = x * (z * (φ z)⁻¹) := by rw [mul_comm z x, mul_assoc]
      _ = x * (x⁻¹ * y) := by rw [hz]
      _ = y := mul_inv_cancel_left x y
  left_inv q := by
    induction q using MonoidHom.TwistedConjClasses.induction_on
    rfl
  right_inv q := by
    induction q using QuotientGroup.induction_on
    rfl

/-- On `(Fin n → Multiplicative ℤ)`, `twistedConjGrowthFn φ S r` coincides exactly with
`matrixCosetCard (1 - homToMatrix φ) S r`. -/
theorem twistedConjGrowthFn_freeAbelian_eq_matrixCosetCard {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ))
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    twistedConjGrowthFn φ S r = matrixCosetCard (1 - homToMatrix φ) S r := by
  have hrange : (matrixMulHom (1 - homToMatrix φ)).range = (MonoidHom.commLangHom φ).range := by
    rw [matrixMulHom_one_sub]
  let e : MonoidHom.TwistedConjClasses φ ≃
      ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom (1 - homToMatrix φ)).range) :=
    (commGroupTwistedConjEquivQuotientRange φ).trans
      (QuotientGroup.congr (MonoidHom.commLangHom φ).range
        (matrixMulHom (1 - homToMatrix φ)).range (MulEquiv.refl _) (by simpa using hrange.symm))
  have himg : e '' (MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set _) ^ ⌊r⌋₊)) =
      matrixCosetSet (1 - homToMatrix φ) S r := by
    rw [matrixCosetSet_def, ← Set.image_comp]
    have hcomp : (e ∘ MonoidHom.TwistedConjClasses.mk φ) = QuotientGroup.mk :=
      funext fun _ ↦ rfl
    rw [hcomp]
  rw [twistedConjGrowthFn_def, twistedConjGrowthNat_def, matrixCosetCard_def, ← himg,
    Set.ncard_image_of_injective _ e.injective]

/-- **Polynomial twisted conjugacy growth of $\mathbb{Z}^n$ (matrix form)**: for any
endomorphism `φ` and any finite generating set `S` of `(Fin n → Multiplicative ℤ)`,
`f_R^S(r) = Θ(r ^ (n - (1 - homToMatrix φ).rank))`. -/
theorem twistedConjGrowthFn_freeAbelian_bigTheta {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ))
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ (n - (1 - homToMatrix φ).rank)) := by
  rw [show twistedConjGrowthFn φ S = matrixCosetCard (1 - homToMatrix φ) S from
    funext (twistedConjGrowthFn_freeAbelian_eq_matrixCosetCard φ S)]
  exact matrixCosetCard_bigTheta (1 - homToMatrix φ) hS

/-- **Polynomial twisted conjugacy growth of $\mathbb{Z}^n$ (`endRank` form)**:
for any endomorphism `φ` and any finite generating set `S` of `(Fin n → Multiplicative ℤ)`,
`f_R^S(r) = Θ(r ^ (n - endRank (MonoidHom.commLangHom φ)))`. -/
theorem endRank_twistedConjGrowthFn_freeAbelian_bigTheta {n : ℕ}
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ))
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (twistedConjGrowthFn φ S)
      (fun r ↦ r ^ (n - endRank (MonoidHom.commLangHom φ))) := by
  rw [endRank_commLangHom]
  exact twistedConjGrowthFn_freeAbelian_bigTheta φ hS

/-- **Twisted conjugacy growth of $\mathbb{Z}^n$ (matrix form)**: for `0 < n`, any
endomorphism `φ`, and any finite generating set `S` of `(Fin n → Multiplicative ℤ)`, the twisted
conjugacy growth equals `1 - ((1 - homToMatrix φ).rank : ℝ) / (n : ℝ)`. -/
theorem hasTwistedConjGrowth_freeAbelian {n : ℕ} (hn : 0 < n)
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ))
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    HasTwistedConjGrowth φ S (1 - ((1 - homToMatrix φ).rank : ℝ) / (n : ℝ)) := by
  have hgrowth := hasTwistedConjGrowth_of_bigTheta φ S hn
    (twistedConjGrowthFn_freeAbelian_bigTheta φ hS) (wordGrowthFn_freeAbelian_bigTheta hS)
  have hle : (1 - homToMatrix φ).rank ≤ n := Matrix.rank_le_width _
  have hnat : ((n - (1 - homToMatrix φ).rank : ℕ) : ℝ) / (n : ℝ) =
      1 - ((1 - homToMatrix φ).rank : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hle, sub_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  rwa [hnat] at hgrowth

/-- **Twisted conjugacy growth of $\mathbb{Z}^n$ (`endRank` form)**: for `0 < n`, any
endomorphism `φ`, and any finite generating set `S` of `(Fin n → Multiplicative ℤ)`, the twisted
conjugacy growth equals `1 - (endRank (MonoidHom.commLangHom φ) : ℝ) / (n : ℝ)`. -/
theorem endRank_hasTwistedConjGrowth_freeAbelian {n : ℕ} (hn : 0 < n)
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ))
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    HasTwistedConjGrowth φ S (1 - (endRank (MonoidHom.commLangHom φ) : ℝ) / (n : ℝ)) := by
  rw [endRank_commLangHom]
  exact hasTwistedConjGrowth_freeAbelian hn φ hS

end FreeAbelianTwistedConjGrowth

end Papers.arxiv_2401_05046

end
