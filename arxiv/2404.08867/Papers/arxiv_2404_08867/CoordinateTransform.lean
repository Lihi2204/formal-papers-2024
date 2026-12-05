module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huicong Zhong, Xiaobing Feng, "An efficient
   implementation algorithm for quasi-Monte Carlo approximations of high-dimensional integrals",
   arXiv:2404.08867, https://arxiv.org/abs/2404.08867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RankOneLattice
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Nat.ModEq

/-!
# Affine Coordinate Transformations and Improved QMC Lattice Rules

This module formalizes the shared base quasi-Monte Carlo definitions and Section 3 of
Huicong Zhong and Xiaobing Feng, *An efficient implementation algorithm for quasi-Monte Carlo
approximations of high-dimensional integrals* (`arXiv:2404.08867v1`,
`paper3_v5b.tex`), under standard Lean axioms.

## Source correspondence

- Equations `\label{eq1.1}`, and Example `\label{ex2}`:
  `cubeIntegral`, `qmcCubature`, `rankOnePoint`, `rankOneRule`, `IsCoprimeGenerator`,
  `korobovVec`, and `korobovModVec`.
- Section 3.1: upper-triangular transformation matrix `coordTransformMatrix`, explicit
  inverse `coordTransformInvMatrix`, coordinate shift `coordShiftVec`, transformed lattice points
  `transformedPoint`, floor-difference and step formulas, axis counts `gridCount`, canonical
  grids `canonicalGrid1D`, and empirical projections `projGrid1D`.
- Lemma 3.2: sign-free nonnegativity, injectivity, exact 1D
  coordinate projections, and equal-count characterization for unreduced Korobov generators.
- Figures 3, 4, 5 and Section 3.2: concrete 2D and 3D lattice instances, improved tensor-grid
  QMC rules `improvedQmcRule` and `improvedKorobovRule`, and missing-node count
  `korobovMissingCount`.

## Formalization Notes

1. In Theorem 3.1, every transformed rank-one lattice point lies
   in the canonical Cartesian product grid `∏ᵢ canonicalGrid1D n z i` of axis counts `(n₁, …, n_d)`
   for all `0 < n` and `0 < z_i`. However, the `n` transformed points need not exhaust the full
   Cartesian grid (`n < ∏ᵢ n_i` in Figures 3–5, and collisions can occur for non-Korobov vectors
   such as `d = 2, n = 7, z = (2, 3)`), and for `1 ≤ i ≤ d - 1` the empirical 1D projection equals
   `canonicalGrid1D n z i` when `lcm(z_i, z_{i+1}) ≤ n` while it can be strictly smaller when
   `lcm(z_i, z_{i+1}) > n` (for example `d = 2, n = 7, z = (3, 5)` has `n_1 = 5` but projection
   cardinality `4`).
2. In Lemma 3.2, equal axis counts `n_1 = ⋯ = n_d = a` for
   `z = (1, a, …, a^{d-1})` hold if and only if `(a - 1) a^{d-1} < n ≤ a^d` (inhabited with
   `gcd(a, n) = 1` at `d = 2, a = 3, n = 8`). When `a = ⌊n^{1/d}⌋` with `d ≥ 2`, `a ≥ 2`, and
   `gcd(a, n) = 1`, one has `a^d < n` and therefore `n_d ≥ a + 1` (for example
   `d = 2, n = 101, a = 10` gives `n_2 = 11`).
-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set Finset

namespace Papers.arxiv_2404_08867

/-! ### Shared Base QMC, Rank-One Lattice, and Korobov Definitions -/

/-- Exact integral of `f` over the closed unit cube `[0, 1]^d`. -/
noncomputable def cubeIntegral (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in QMC.unitCube d, f x

/-- Definitional unfolding of `cubeIntegral`. -/
lemma cubeIntegral_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    cubeIntegral d f = ∫ x in QMC.unitCube d, f x := by rfl

/-- Integral of a constant function over the closed unit cube `[0, 1]^d`. -/
lemma cubeIntegral_const (d : ℕ) (c : ℝ) : cubeIntegral d (fun _ ↦ c) = c := by
  simp [cubeIntegral, Measure.real, QMC.volume_unitCube]

/-- Equal-weight `n`-point quasi-Monte Carlo cubature rule over `pts : Fin n → Fin d → ℝ`. -/
noncomputable def qmcCubature {n d : ℕ} (pts : Fin n → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (pts i)

/-- Definitional unfolding of `qmcCubature`. -/
lemma qmcCubature_def {n d : ℕ} (pts : Fin n → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    qmcCubature pts f = (n : ℝ)⁻¹ * ∑ i : Fin n, f (pts i) := by rfl

/-- Evaluation of `qmcCubature` on an integrand `f`. -/
@[simp, grind =]
lemma qmcCubature_apply {n d : ℕ} (pts : Fin n → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    qmcCubature pts f = (n : ℝ)⁻¹ * ∑ i : Fin n, f (pts i) := by rfl

/-- Exactness of `qmcCubature` on constant functions for `0 < n`. -/
lemma qmcCubature_const {n d : ℕ} (hn : 0 < n) (pts : Fin n → Fin d → ℝ) (c : ℝ) :
    qmcCubature pts (fun _ ↦ c) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [hn']

/-- The `j`-th rank-one lattice point `{j z / n} ∈ [0, 1)^d`. -/
noncomputable def rankOnePoint {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) : Fin d → ℝ :=
  fun i ↦ Int.fract ((j : ℝ) * (z i : ℝ) / (n : ℝ))

/-- Definitional unfolding of `rankOnePoint`. -/
lemma rankOnePoint_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) :
    rankOnePoint n z j = fun i ↦ Int.fract ((j : ℝ) * (z i : ℝ) / (n : ℝ)) := by rfl

/-- Coordinate evaluation of `rankOnePoint`. -/
@[simp, grind =]
lemma rankOnePoint_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) (i : Fin d) :
    rankOnePoint n z j i = Int.fract ((j : ℝ) * (z i : ℝ) / (n : ℝ)) := by rfl

/-- The `0`-th rank-one lattice point is the origin. -/
@[simp]
lemma rankOnePoint_zero {d : ℕ} (n : ℕ) (z : Fin d → ℤ) : rankOnePoint n z 0 = 0 := by
  ext i; simp [rankOnePoint]

/-- Every rank-one lattice point lies in the half-open unit cube `[0, 1)^d`. -/
lemma rankOnePoint_mem_halfOpenUnitCube {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) :
    rankOnePoint n z j ∈ QMC.halfOpenUnitCube d := by
  rw [QMC.halfOpenUnitCube_def]; intro i _; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Every rank-one lattice point lies in the closed unit cube `[0, 1]^d`. -/
lemma rankOnePoint_mem_unitCube {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) :
    rankOnePoint n z j ∈ QMC.unitCube d := by
  rw [QMC.unitCube_def]; intro i _; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Projection of `rankOnePoint` to the `d`-torus agrees with `QMC.rankOneLatticePoint`. -/
lemma coe_rankOnePoint_eq_rankOneLatticePoint {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) (i : Fin d) :
    ((rankOnePoint n z j i : ℝ) : UnitAddCircle) = QMC.rankOneLatticePoint n z j i := by
  rw [rankOnePoint_apply, QMC.rankOneLatticePoint_apply, AddCircle.coe_fract, div_mul_eq_mul_div]

/-- Equal-weight `n`-point rank-one lattice cubature rule generated by `z`. -/
noncomputable def rankOneRule {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  qmcCubature (fun j : Fin n ↦ rankOnePoint n z j.1) f

/-- Definitional unfolding of `rankOneRule`. -/
lemma rankOneRule_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) :
    rankOneRule n z f = (n : ℝ)⁻¹ * ∑ j : Fin n, f (rankOnePoint n z j.1) := by rfl

/-- Generating vector `z ∈ ℤ^d` has no common factor simultaneously dividing all `z_i` and `n`. -/
def IsCoprimeGenerator {d : ℕ} (n : ℕ) (z : Fin d → ℤ) : Prop :=
  Nat.Coprime (Finset.univ.gcd fun i : Fin d ↦ (z i).natAbs) n

/-- Definitional characterization of `IsCoprimeGenerator`. -/
lemma isCoprimeGenerator_iff {d : ℕ} (n : ℕ) (z : Fin d → ℤ) :
    IsCoprimeGenerator n z ↔ Nat.Coprime (Finset.univ.gcd fun i : Fin d ↦ (z i).natAbs) n :=
  Iff.rfl

/-- Any generating vector with at least one coordinate equal to `1` satisfies
`IsCoprimeGenerator n z`. -/
lemma isCoprimeGenerator_of_eq_one {d n : ℕ} {z : Fin d → ℤ} (i : Fin d) (hi : z i = 1) :
    IsCoprimeGenerator n z := by
  rw [isCoprimeGenerator_iff]
  have hdvd := Finset.gcd_dvd (f := fun j : Fin d ↦ (z j).natAbs) (Finset.mem_univ i)
  rw [hi, Int.natAbs_one, Nat.dvd_one] at hdvd
  rw [hdvd]
  exact Nat.coprime_one_left n

/-- Unreduced Korobov generating vector `(1, a, a^2, …, a^{d-1})`. -/
def korobovVec (d : ℕ) (a : ℤ) : Fin d → ℤ := fun i ↦ a ^ (i : ℕ)

/-- Coordinate evaluation of `korobovVec`. -/
@[simp, grind =]
lemma korobovVec_apply (d : ℕ) (a : ℤ) (i : Fin d) : korobovVec d a i = a ^ (i : ℕ) := by rfl

/-- Modulo-`n` reduced Korobov generating vector `((a^i) mod n)_{0 ≤ i < d}`. -/
def korobovModVec (d : ℕ) (n : ℕ) (a : ℤ) : Fin d → ℤ := fun i ↦ (a ^ (i : ℕ)) % (n : ℤ)

/-- Coordinate evaluation of `korobovModVec`. -/
@[simp, grind =]
lemma korobovModVec_apply (d : ℕ) (n : ℕ) (a : ℤ) (i : Fin d) :
    korobovModVec d n a i = (a ^ (i : ℕ)) % (n : ℤ) := by rfl

/-- Modulo-`n` reduction of the Korobov vector leaves every rank-one lattice point unchanged. -/
theorem rankOnePoint_korobovModVec_eq {d n : ℕ} (hn : 0 < n) (a : ℤ) (j : ℕ) :
    rankOnePoint n (korobovModVec d n a) j = rankOnePoint n (korobovVec d a) j := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i
  simp only [rankOnePoint_apply, korobovModVec_apply, korobovVec_apply]
  have hcast : (((a ^ (i : ℕ) : ℤ)) : ℝ) =
      (((a ^ (i : ℕ)) % (n : ℤ) : ℤ) : ℝ) + (n : ℝ) * (((a ^ (i : ℕ)) / (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (a ^ (i : ℕ)) (n : ℤ)).symm
  have hreal : (j : ℝ) * (((a ^ (i : ℕ) : ℤ)) : ℝ) / (n : ℝ) =
      (j : ℝ) * (((a ^ (i : ℕ)) % (n : ℤ) : ℤ) : ℝ) / (n : ℝ) +
        (((j : ℤ) * ((a ^ (i : ℕ)) / (n : ℤ)) : ℤ) : ℝ) := by
    rw [hcast]; push_cast; field_simp [hnR]
  rw [hreal, Int.fract_add_intCast]

/-- Every unreduced Korobov vector in positive dimension is coprime to any modulus `n`. -/
theorem isCoprimeGenerator_korobovVec {d n : ℕ} (hd : 0 < d) (a : ℤ) :
    IsCoprimeGenerator n (korobovVec d a) := by
  unfold IsCoprimeGenerator
  have hdvd := Finset.gcd_dvd (f := fun i : Fin d ↦ (korobovVec d a i).natAbs)
    (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  have h0 : (korobovVec d a ⟨0, hd⟩).natAbs = 1 := by simp [korobovVec_apply]
  rw [h0] at hdvd; rw [Nat.dvd_one.mp hdvd]; exact Nat.coprime_one_left n

/-! ### Affine Coordinate Transformation `(A, b)` and Explicit Inverse -/

/-- Upper-bidiagonal coordinate transformation matrix `A` associated with generator `z ∈ ℤ^d`. -/
noncomputable def coordTransformMatrix {d : ℕ} (z : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦
    if h : (i : ℕ) + 1 < d then
      if k = i then (z i : ℝ)⁻¹
      else if (k : ℕ) = (i : ℕ) + 1 then -(z ⟨(i : ℕ) + 1, h⟩ : ℝ)⁻¹
      else 0
    else if k = i then 1 else 0

/-- Entrywise formula for `coordTransformMatrix`. -/
lemma coordTransformMatrix_apply {d : ℕ} (z : Fin d → ℤ) (i k : Fin d) :
    coordTransformMatrix z i k =
      if h : (i : ℕ) + 1 < d then
        if k = i then (z i : ℝ)⁻¹
        else if (k : ℕ) = (i : ℕ) + 1 then -(z ⟨(i : ℕ) + 1, h⟩ : ℝ)⁻¹
        else 0
      else if k = i then 1 else 0 := by rfl

/-- The transformation matrix `coordTransformMatrix z` is upper triangular. -/
lemma isUpperTriangular_coordTransformMatrix {d : ℕ} (z : Fin d → ℤ) :
    (coordTransformMatrix z).IsUpperTriangular := by
  intro i k hik
  change (k : ℕ) < (i : ℕ) at hik
  have hne : k ≠ i := fun h ↦ by subst h; omega
  have hne1 : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
  simp [coordTransformMatrix_apply, hne, hne1]

/-- Determinant of `coordTransformMatrix z` as the product of the first `d - 1` reciprocals. -/
theorem det_coordTransformMatrix {d : ℕ} (z : Fin d → ℤ) :
    (coordTransformMatrix z).det = ∏ i : Fin (d - 1), (z ⟨i.1, by omega⟩ : ℝ)⁻¹ := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_coordTransformMatrix z)]
  rcases d with _ | m
  · simp
  · rw [Fin.prod_univ_castSucc]
    have hlast : coordTransformMatrix z (Fin.last m) (Fin.last m) = 1 := by
      simp [coordTransformMatrix_apply]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (i.castSucc : ℕ) + 1 < m + 1 := by rw [Fin.val_castSucc]; omega
    simp only [coordTransformMatrix_apply, hi, ↓reduceDIte, ↓reduceIte]
    rfl

private lemma sum_coordTransformMatrix_row {d : ℕ} (z : Fin d → ℤ) (i : Fin d) (v : Fin d → ℝ) :
    (∑ j : Fin d, coordTransformMatrix z i j * v j) =
      if h : (i : ℕ) + 1 < d then
        (z i : ℝ)⁻¹ * v i - (z ⟨(i : ℕ) + 1, h⟩ : ℝ)⁻¹ * v ⟨(i : ℕ) + 1, h⟩
      else v i := by
  split_ifs with hi
  · let i' : Fin d := ⟨(i : ℕ) + 1, hi⟩
    have hii' : i ≠ i' := fun h ↦ by have := congr_arg Fin.val h; dsimp [i'] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase i', coordTransformMatrix z i x * v x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxi' : x ≠ i' := (Finset.mem_erase.mp hx).1
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxval : (x : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hxi' (Fin.ext hv)
      simp [coordTransformMatrix_apply, hi, hxi, hxval]
    have h1 : coordTransformMatrix z i i = (z i : ℝ)⁻¹ := by simp [coordTransformMatrix_apply, hi]
    have h2 : coordTransformMatrix z i i' = -(z i' : ℝ)⁻¹ := by
      simp [coordTransformMatrix_apply, hi, hii'.symm, i']
    rw [hrest, add_zero, h1, h2]; ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ x ∈ Finset.univ.erase i, coordTransformMatrix z i x * v x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [coordTransformMatrix_apply, hi, (Finset.mem_erase.mp hx).1]
    rw [hrest, add_zero]; simp [coordTransformMatrix_apply, hi]

/-- Explicit upper-triangular inverse matrix `A⁻¹` for `coordTransformMatrix z`. -/
noncomputable def coordTransformInvMatrix {d : ℕ} (z : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦
    if (i : ℕ) + 1 < d then
      if k < i then 0
      else if (k : ℕ) + 1 < d then (z i : ℝ)
      else (z i : ℝ) * (z k : ℝ)⁻¹
    else if k = i then 1 else 0

/-- Entrywise formula for `coordTransformInvMatrix`. -/
lemma coordTransformInvMatrix_apply {d : ℕ} (z : Fin d → ℤ) (i k : Fin d) :
    coordTransformInvMatrix z i k =
      if (i : ℕ) + 1 < d then
        if k < i then 0
        else if (k : ℕ) + 1 < d then (z i : ℝ)
        else (z i : ℝ) * (z k : ℝ)⁻¹
      else if k = i then 1 else 0 := by rfl

/-- Right-inverse identity `coordTransformMatrix z * coordTransformInvMatrix z = 1`. -/
theorem coordTransformMatrix_mul_inv {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i : Fin d, z i ≠ 0) :
    coordTransformMatrix z * coordTransformInvMatrix z = 1 := by
  ext i k
  rw [Matrix.mul_apply, sum_coordTransformMatrix_row]
  split_ifs with hi
  · rw [Matrix.one_apply]
    set i' : Fin d := ⟨(i : ℕ) + 1, hi⟩
    have hzi : (z i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hz i)
    have hzi' : (z i' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hz i')
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · have hlt' : k < i' := lt_trans hlt (by change (i : ℕ) < (i : ℕ) + 1; omega)
      simp [coordTransformInvMatrix_apply, hi, hlt, hlt', hlt'.ne, hlt.ne']
    · have hlt' : k < i' := by change (k : ℕ) < (k : ℕ) + 1; omega
      simp [coordTransformInvMatrix_apply, hi, hlt', hlt'.ne, inv_mul_cancel₀ hzi]
    · have hnotlt : ¬ k < i := not_lt.mpr hgt.le
      have hnotlt' : ¬ k < i' := by
        change ¬ (k : ℕ) < (i : ℕ) + 1; have : (i : ℕ) < (k : ℕ) := hgt; omega
      by_cases hk : (k : ℕ) + 1 < d
      · have hi'd : (i' : ℕ) + 1 < d := by
          change (i : ℕ) + 1 + 1 < d; have : (i : ℕ) < (k : ℕ) := hgt; omega
        simp [coordTransformInvMatrix_apply, hi, hi'd, hk, hnotlt, hnotlt', hgt.ne,
          inv_mul_cancel₀ hzi, inv_mul_cancel₀ hzi']
      · by_cases hi'd : (i' : ℕ) + 1 < d
        · simp only [coordTransformInvMatrix_apply, hi, hi'd, hk, hnotlt, hnotlt', hgt.ne,
            ↓reduceIte]
          field_simp [hzi, hzi']; ring
        · have hki' : k = i' := Fin.ext (by
            have : (i : ℕ) < (k : ℕ) := hgt
            have : (k : ℕ) < d := k.2
            have : (i' : ℕ) = (i : ℕ) + 1 := rfl
            omega)
          rw [hki'] at hnotlt hgt ⊢
          simp only [coordTransformInvMatrix_apply, hi, hi'd, hnotlt, hgt.ne, ↓reduceIte]
          field_simp [hzi, hzi']; ring
  · rw [Matrix.one_apply]; simp [coordTransformInvMatrix_apply, hi, eq_comm]

/-- Left-inverse identity `coordTransformInvMatrix z * coordTransformMatrix z = 1`. -/
theorem coordTransformInvMatrix_mul {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i : Fin d, z i ≠ 0) :
    coordTransformInvMatrix z * coordTransformMatrix z = 1 :=
  mul_eq_one_comm.mp (coordTransformMatrix_mul_inv hz)

/-- Nonsingular matrix inverse of `coordTransformMatrix z` equals `coordTransformInvMatrix z`. -/
theorem inv_coordTransformMatrix {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i : Fin d, z i ≠ 0) :
    (coordTransformMatrix z)⁻¹ = coordTransformInvMatrix z :=
  Matrix.inv_eq_right_inv (coordTransformMatrix_mul_inv hz)

/-- Invertibility of `coordTransformMatrix z` when all generator entries are nonzero. -/
theorem isUnit_coordTransformMatrix {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i : Fin d, z i ≠ 0) :
    IsUnit (coordTransformMatrix z) :=
  IsUnit.of_mul_eq_one _ (coordTransformMatrix_mul_inv hz)

/-- Explicit action of `coordTransformInvMatrix z` on vectors `y ∈ ℝ^d`. -/
theorem coordTransformInvMatrix_mulVec {d : ℕ} (z : Fin d → ℤ) (y : Fin d → ℝ) (i : Fin d) :
    (coordTransformInvMatrix z *ᵥ y) i =
      if h : (i : ℕ) + 1 < d then
        (z i : ℝ) * (y ⟨d - 1, by omega⟩ / (z ⟨d - 1, by omega⟩ : ℝ) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i ≤ k ∧ (k : ℕ) + 1 < d), y k)
      else y i := by
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · let last : Fin d := ⟨d - 1, by omega⟩
    have hlast_not : ¬ (last : ℕ) + 1 < d := by dsimp [last]; omega
    have hilast : i ≤ last := by change (i : ℕ) ≤ d - 1; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have h1 : coordTransformInvMatrix z i last * y last =
        (z i : ℝ) * (y last / (z last : ℝ)) := by
      have hnl : ¬ last < i := not_lt.mpr hilast
      simp only [coordTransformInvMatrix_apply, hi, hnl, hlast_not, ↓reduceIte]; ring
    have h2 : ∑ x ∈ Finset.univ.erase last, coordTransformInvMatrix z i x * y x =
        (z i : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i ≤ k ∧ (k : ℕ) + 1 < d), y k := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase last)
        (fun k : Fin d ↦ i ≤ k)]
      have hzero : ∑ x ∈ (Finset.univ.erase last).filter (fun k : Fin d ↦ ¬ i ≤ k),
          coordTransformInvMatrix z i x * y x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hlt : x < i := lt_of_not_ge (Finset.mem_filter.mp hx).2
          simp [coordTransformInvMatrix_apply, hi, hlt]
      rw [hzero, add_zero]
      have hfilt : (Finset.univ.erase last).filter (fun k : Fin d ↦ i ≤ k) =
          Finset.univ.filter (fun k : Fin d ↦ i ≤ k ∧ (k : ℕ) + 1 < d) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun ⟨hkl, hik⟩ ↦ ⟨hik, by
          have : (k : ℕ) ≠ d - 1 := fun hv ↦ hkl (Fin.ext hv); omega⟩,
          fun ⟨hik, hkd⟩ ↦ ⟨fun hkl ↦ by rw [hkl] at hkd; exact hlast_not hkd, hik⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkd⟩
      simp [coordTransformInvMatrix_apply, hi, not_lt.mpr hik, hkd]
    rw [h1, h2]; ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ x ∈ Finset.univ.erase i, coordTransformInvMatrix z i x * y x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [coordTransformInvMatrix_apply, hi, (Finset.mem_erase.mp hx).1]
    rw [hrest, add_zero]; simp [coordTransformInvMatrix_apply, hi]

/-- Coordinate shift vector `b(x)` supported on the last coordinate. -/
noncomputable def coordShiftVec {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    if (i : ℕ) + 1 < d then 0
    else -Int.fract ((n : ℝ) * x i / (z i : ℝ)) * ((z i : ℝ) / (n : ℝ))

/-- Coordinate evaluation of `coordShiftVec`. -/
lemma coordShiftVec_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (x : Fin d → ℝ) (i : Fin d) :
    coordShiftVec n z x i =
      if (i : ℕ) + 1 < d then 0
      else -Int.fract ((n : ℝ) * x i / (z i : ℝ)) * ((z i : ℝ) / (n : ℝ)) := by rfl

/-- When `z_{d-1}` divides `n`, the coordinate shift vanishes on every rank-one lattice point. -/
theorem coordShiftVec_eq_zero_of_dvd {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {z : Fin d → ℤ}
    (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (hdvd : z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∣ (n : ℤ)) (j : ℕ) :
    coordShiftVec n z (rankOnePoint n z j) = 0 := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  ext i
  simp only [coordShiftVec_apply, Pi.zero_apply]
  split_ifs with hi
  · rfl
  · have hi_eq : i = last := Fin.ext (by dsimp [last]; omega)
    rw [hi_eq]
    rcases hdvd with ⟨q, hq⟩
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hzdR : (z last : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hzd.ne'
    have hqR : (n : ℝ) = (z last : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hqR_ne : (q : ℝ) ≠ 0 := fun h0 ↦ hnR (by rw [hqR, h0, mul_zero])
    have hint : (n : ℝ) * rankOnePoint n z j last / (z last : ℝ) =
        (((j : ℤ) - q * ⌊(j : ℝ) * (z last : ℝ) / (n : ℝ)⌋ : ℤ) : ℝ) := by
      rw [rankOnePoint_apply, Int.fract, hqR]; push_cast; field_simp [hzdR, hqR_ne]
    rw [hint, Int.fract_intCast]; ring

/-- Componentwise absolute value of a vector in `ℝ^d`. -/
def vecAbs {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ := fun i ↦ |y i|

/-- Coordinate evaluation of `vecAbs`. -/
@[simp, grind =]
lemma vecAbs_apply {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : vecAbs y i = |y i| := by rfl

/-- Transformed rank-one lattice point `y_j = |A x_j + b(x_j)|`. -/
noncomputable def transformedPoint {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) : Fin d → ℝ :=
  vecAbs (coordTransformMatrix z *ᵥ rankOnePoint n z j + coordShiftVec n z (rankOnePoint n z j))

/-- Definitional unfolding of `transformedPoint`. -/
lemma transformedPoint_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) :
    transformedPoint n z j =
      vecAbs (coordTransformMatrix z *ᵥ rankOnePoint n z j +
        coordShiftVec n z (rankOnePoint n z j)) := by rfl

/-! ### Floor-Difference Formulas and Theorem 3.1 -/

private lemma mul_add_div_left (x y : ℕ) {z : ℕ} (hz : 0 < z) :
    (x * z + y) / z = x + y / z := by
  rw [mul_comm x z, Nat.mul_add_div hz]

private lemma ceil_div_eq_succ {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    (n + b - 1) / b = (n - 1) / b + 1 := by
  have h : n + b - 1 = (n - 1) + b := by omega
  rw [h, Nat.add_div_right _ hb]

private lemma ceil_mul_div_spec {m L n : ℕ} (hL : 0 < L) (hLn : L ≤ n) (hm : m < L) :
    (m * n + L - 1) / L < n ∧ (((m * n + L - 1) / L) * L) / n = m := by
  have hn : 0 < n := lt_of_lt_of_le hL hLn
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0 : (L - 1) / L = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0, hn]
  · have hmn : 0 < m * n := Nat.mul_pos hm_pos hn
    set j := (m * n + L - 1) / L
    have hj_eq : j = (m * n - 1) / L + 1 := ceil_div_eq_succ hmn hL
    have hdm := Nat.div_add_mod (m * n - 1) L
    have hmod := Nat.mod_lt (m * n - 1) hL
    have hlo : m * n ≤ j * L := by
      have : j * L = ((m * n - 1) / L) * L + L := by rw [hj_eq, add_mul, one_mul]
      have : L * ((m * n - 1) / L) = ((m * n - 1) / L) * L := mul_comm _ _
      omega
    have hhi : j * L < (m + 1) * n := by
      have : j * L = ((m * n - 1) / L) * L + L := by rw [hj_eq, add_mul, one_mul]
      have : L * ((m * n - 1) / L) = ((m * n - 1) / L) * L := mul_comm _ _
      have : (m + 1) * n = m * n + n := by ring
      omega
    have hj_lt : j < n := by
      have hmn_le : (m + 1) * n ≤ L * n := Nat.mul_le_mul_right n hm
      have : j * L < n * L := by rw [mul_comm n L]; exact lt_of_lt_of_le hhi hmn_le
      exact (Nat.mul_lt_mul_right hL).mp this
    refine ⟨hj_lt, ?_⟩
    have h1 : m ≤ (j * L) / n := (Nat.le_div_iff_mul_le hn).mpr hlo
    have h2 : (j * L) / n < m + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hhi
    omega

private lemma intFloor_nat_div {m n : ℕ} (hn : 0 < n) :
    ⌊(m : ℝ) / (n : ℝ)⌋ = ((m / n : ℕ) : ℤ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hnR).mpr (by exact_mod_cast Nat.div_mul_le_self m n),
    (div_lt_iff₀ hnR).mpr ?_⟩
  have h1 := Nat.div_add_mod m n
  have h2 := Nat.mod_lt m hn
  have hlt : m < (m / n + 1) * n := by nlinarith
  exact_mod_cast hlt

private lemma rawCoord_of_lt {d n : ℕ} {z : Fin d → ℤ} (hz : ∀ k : Fin d, z k ≠ 0)
    (j : ℕ) {i : Fin d} (h : (i : ℕ) + 1 < d) :
    (coordTransformMatrix z *ᵥ rankOnePoint n z j + coordShiftVec n z (rankOnePoint n z j)) i =
      ((⌊(j : ℝ) * (z ⟨(i : ℕ) + 1, h⟩ : ℝ) / (n : ℝ)⌋ : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ)) -
        ((⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ) / (z i : ℝ)) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_coordTransformMatrix_row,
    coordShiftVec_apply, h, ↓reduceDIte, ↓reduceIte, add_zero, rankOnePoint_apply, Int.fract]
  have hzi : (z i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hz i)
  have hzi' : (z ⟨(i : ℕ) + 1, h⟩ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hz _)
  field_simp [hzi, hzi']; ring

private lemma rawCoord_last {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} {i : Fin d}
    (hi : ¬ (i : ℕ) + 1 < d) (hzi : 0 < z i) (j : ℕ) :
    (coordTransformMatrix z *ᵥ rankOnePoint n z j + coordShiftVec n z (rankOnePoint n z j)) i =
      ((z i : ℝ) / (n : ℝ)) *
        (⌊(j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ)⌋ : ℝ) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_coordTransformMatrix_row,
    coordShiftVec_apply, hi, ↓reduceDIte, ↓reduceIte]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hzR : (z i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hzi.ne'
  set x := rankOnePoint n z j i
  set w := (n : ℝ) * x / (z i : ℝ)
  have hw_eq : w = (j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ) := by
    dsimp [w, x]; rw [rankOnePoint_apply, Int.fract]; field_simp [hnR, hzR]
  have hx_eq : x = w * ((z i : ℝ) / (n : ℝ)) := by dsimp [w]; field_simp [hnR, hzR]
  calc
    x + -Int.fract w * ((z i : ℝ) / (n : ℝ))
      = (w - Int.fract w) * ((z i : ℝ) / (n : ℝ)) := by rw [hx_eq]; ring
    _ = ((z i : ℝ) / (n : ℝ)) * (⌊w⌋ : ℝ) := by rw [Int.self_sub_fract]; ring
    _ = _ := by rw [hw_eq]

/-- First `d - 1` coordinates of `transformedPoint` expressed as floor-quotient differences. -/
theorem transformedPoint_of_lt {d n : ℕ} {z : Fin d → ℤ} (hz : ∀ k : Fin d, 0 < z k)
    (j : ℕ) {i : Fin d} (h : (i : ℕ) + 1 < d) :
    transformedPoint n z j i =
      |((⌊(j : ℝ) * (z ⟨(i : ℕ) + 1, h⟩ : ℝ) / (n : ℝ)⌋ : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ)) -
        ((⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ) / (z i : ℝ))| := by
  rw [transformedPoint_def, vecAbs_apply, rawCoord_of_lt (fun k ↦ (hz k).ne') j h]

/-- Step-interval characterization of each floor term `⌊j z_k / n⌋` and their difference. -/
theorem coordTransform_step_of_lt {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) {j : ℕ} {i : Fin d} (h : (i : ℕ) + 1 < d) {q₁ q₂ : ℤ}
    (hq₁_lo : (q₁ : ℝ) * (n : ℝ) / (z i : ℝ) ≤ (j : ℝ))
    (hq₁_hi : (j : ℝ) < ((q₁ + 1 : ℤ) : ℝ) * (n : ℝ) / (z i : ℝ))
    (hq₂_lo : (q₂ : ℝ) * (n : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ) ≤ (j : ℝ))
    (hq₂_hi : (j : ℝ) < ((q₂ + 1 : ℤ) : ℝ) * (n : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ)) :
    ((⌊(j : ℝ) * (z ⟨(i : ℕ) + 1, h⟩ : ℝ) / (n : ℝ)⌋ : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ)) -
      ((⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ) / (z i : ℝ)) =
      (q₂ : ℝ) / (z ⟨(i : ℕ) + 1, h⟩ : ℝ) - (q₁ : ℝ) / (z i : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hzi : (0 : ℝ) < (z i : ℝ) := Int.cast_pos.mpr (hz i)
  have hzi' : (0 : ℝ) < (z ⟨(i : ℕ) + 1, h⟩ : ℝ) := Int.cast_pos.mpr (hz _)
  have hf1 : ⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ = q₁ := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hnR).mpr ((div_le_iff₀ hzi).mp hq₁_lo),
      (div_lt_iff₀ hnR).mpr (by have := (lt_div_iff₀ hzi).mp hq₁_hi; push_cast at this; linarith)⟩
  have hf2 : ⌊(j : ℝ) * (z ⟨(i : ℕ) + 1, h⟩ : ℝ) / (n : ℝ)⌋ = q₂ := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hnR).mpr ((div_le_iff₀ hzi').mp hq₂_lo),
      (div_lt_iff₀ hnR).mpr (by have := (lt_div_iff₀ hzi').mp hq₂_hi; push_cast at this; linarith)⟩
  rw [hf1, hf2]

/-- Last coordinate of `transformedPoint` expressed both via nested floors and via modulo-`n`
Euclidean division (requiring positivity only of `z_i`). -/
theorem transformedPoint_last_eq {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} {i : Fin d}
    (hi : (i : ℕ) + 1 = d) (hzi : 0 < z i) (j : ℕ) :
    transformedPoint n z j i =
        ((z i : ℝ) / (n : ℝ)) *
          (⌊(j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ)⌋ : ℝ) ∧
      transformedPoint n z j i =
        ((z i : ℝ) / (n : ℝ)) * (((j * (z i).toNat) % n / (z i).toNat : ℕ) : ℝ) := by
  have hnotlt : ¬ (i : ℕ) + 1 < d := by omega
  set b : ℕ := (z i).toNat
  have hb_pos : 0 < b := Int.pos_iff_toNat_pos.mp hzi
  have hbR : (b : ℝ) = (z i : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hzi.le : (b : ℤ) = z i)
  have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hf_inner : ⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ = (((j * b) / n : ℕ) : ℤ) := by
    rw [← hbR, ← Nat.cast_mul]; exact intFloor_nat_div hn
  have hw_nat : (j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ) =
      (((j * b) % n : ℕ) : ℝ) / (b : ℝ) := by
    rw [hf_inner, ← hbR, Int.cast_natCast]
    have hdm :
        (n : ℝ) * (((j * b) / n : ℕ) : ℝ) + (((j * b) % n : ℕ) : ℝ) = (j : ℝ) * (b : ℝ) := by
      exact_mod_cast Nat.div_add_mod (j * b) n
    have hsub : (((j * b) % n : ℕ) : ℝ) =
        (j : ℝ) * (b : ℝ) - (n : ℝ) * (((j * b) / n : ℕ) : ℝ) := by linarith
    rw [hsub]; field_simp [hbR_pos.ne']
  have hf_outer :
      ⌊(j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ)⌋ =
        ((((j * b) % n) / b : ℕ) : ℤ) := by rw [hw_nat]; exact intFloor_nat_div hb_pos
  have hraw := rawCoord_last hn hnotlt hzi j
  have hnonneg : 0 ≤ ((z i : ℝ) / (n : ℝ)) *
      (⌊(j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ)⌋ : ℝ) := by
    rw [hf_outer, Int.cast_natCast, ← hbR]; positivity
  have h1 : transformedPoint n z j i =
      ((z i : ℝ) / (n : ℝ)) *
        (⌊(j : ℝ) - ((n : ℝ) / (z i : ℝ)) * (⌊(j : ℝ) * (z i : ℝ) / (n : ℝ)⌋ : ℝ)⌋ : ℝ) := by
    rw [transformedPoint_def, vecAbs_apply, hraw, abs_of_nonneg hnonneg]
  exact ⟨h1, by rw [h1, hf_outer, Int.cast_natCast]⟩

/-- Canonical 1D grid point count `n_i` in transformed coordinate direction `i`. -/
def gridCount {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℕ :=
  if h : (i : ℕ) + 1 < d then
    Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs /
      min (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs
  else (n + (z i).natAbs - 1) / (z i).natAbs

/-- Definitional unfolding of `gridCount`. -/
lemma gridCount_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    gridCount n z i =
      if h : (i : ℕ) + 1 < d then
        Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs /
          min (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs
      else (n + (z i).natAbs - 1) / (z i).natAbs := by rfl

/-- On the last coordinate, `gridCount` equals the ceiling `⌈n / z_{d-1}⌉₊`. -/
theorem gridCount_last_eq_natCeil {d : ℕ} (n : ℕ) {z : Fin d → ℤ} {i : Fin d}
    (hi : (i : ℕ) + 1 = d) (hzi : 0 < z i) :
    gridCount n z i = ⌈(n : ℝ) / (z i : ℝ)⌉₊ := by
  have hnotlt : ¬ (i : ℕ) + 1 < d := by omega
  simp only [gridCount, hnotlt, ↓reduceDIte]
  set b : ℕ := (z i).natAbs
  have hb_pos : 0 < b := Int.natAbs_pos.mpr hzi.ne'
  have hbR : (b : ℝ) = (z i : ℝ) :=
    (Int.cast_natCast b).symm.trans (congrArg Int.cast (Int.natAbs_of_nonneg hzi.le))
  rw [← hbR]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · rw [ceil_div_eq_succ hn hb_pos]
    symm
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hdm := Nat.div_add_mod (n - 1) b
    have hmod := Nat.mod_lt (n - 1) hb_pos
    have hlo : ((n - 1) / b) * b < n := by
      have := Nat.div_mul_le_self (n - 1) b; omega
    have hhi : n ≤ ((n - 1) / b + 1) * b := by
      have : ((n - 1) / b + 1) * b = b * ((n - 1) / b) + b := by ring
      omega
    exact ⟨(lt_div_iff₀ hbR_pos).mpr (by simpa using (by exact_mod_cast hlo :
        (((n - 1) / b : ℕ) : ℝ) * (b : ℝ) < (n : ℝ))),
      (div_le_iff₀ hbR_pos).mpr (by exact_mod_cast hhi)⟩

/-- Canonical 1D equally spaced grid `Γ_{n_i}^1` of cardinality `gridCount n z i`. -/
noncomputable def canonicalGrid1D {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (i : Fin d) : Finset ℝ :=
  if h : (i : ℕ) + 1 < d then
    (Finset.range (gridCount n z i)).image fun s : ℕ ↦
      (s : ℝ) / (Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs : ℝ)
  else
    (Finset.range (gridCount n z i)).image fun s : ℕ ↦ (s : ℝ) * (z i : ℝ) / (n : ℝ)

/-- Definitional unfolding of `canonicalGrid1D`. -/
lemma canonicalGrid1D_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    canonicalGrid1D n z i =
      if h : (i : ℕ) + 1 < d then
        (Finset.range (gridCount n z i)).image fun s : ℕ ↦
          (s : ℝ) / (Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs : ℝ)
      else
        (Finset.range (gridCount n z i)).image fun s : ℕ ↦ (s : ℝ) * (z i : ℝ) / (n : ℝ) := by
  rfl

/-- Cardinality of `canonicalGrid1D n z i` equals `gridCount n z i`. -/
theorem card_canonicalGrid1D {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) (i : Fin d) :
    (canonicalGrid1D n z i).card = gridCount n z i := by
  unfold canonicalGrid1D
  split_ifs with h
  · have hL : (Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.lcm_pos (Int.natAbs_pos.mpr (hz i).ne')
        (Int.natAbs_pos.mpr (hz _).ne')).ne'
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
      Nat.cast_injective (div_left_inj₀ hL |>.mp hab)), Finset.card_range]
  · have hzn : (z i : ℝ) / (n : ℝ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (hz i).ne') (Nat.cast_ne_zero.mpr hn.ne')
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_range]
    exact Nat.cast_injective (mul_right_cancel₀ hzn (by simpa [mul_div_assoc] using hab))

/-- Empirical 1D coordinate projection `{y_j(i) | 0 ≤ j < n}` of the transformed lattice points. -/
noncomputable def projGrid1D {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (i : Fin d) : Finset ℝ :=
  (Finset.range n).image fun j : ℕ ↦ transformedPoint n z j i

private lemma lcm_div_min_eq_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.lcm a b / min a b = max (Nat.lcm a b / b) (Nat.lcm a b / a) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right (Nat.div_le_div_left hab ha)]
  · rw [min_eq_right hba, max_eq_left (Nat.div_le_div_left hba hb)]

private lemma transformedPoint_of_lt_eq_mod_diff {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) (j : ℕ) {i : Fin d} (h : (i : ℕ) + 1 < d) :
    let a := (z i).natAbs
    let b := (z ⟨(i : ℕ) + 1, h⟩).natAbs
    let L := Nat.lcm a b
    let m := (j * L) / n
    transformedPoint n z j i =
      ((((m % (L / a) : ℕ) : ℤ) - ((m % (L / b) : ℕ) : ℤ)).natAbs : ℝ) / (L : ℝ) := by
  intro a b L m
  have ha : 0 < a := Int.natAbs_pos.mpr (hz i).ne'
  have hb : 0 < b := Int.natAbs_pos.mpr (hz _).ne'
  have hL : 0 < L := Nat.lcm_pos ha hb
  set u := L / b; set v := L / a
  have hbu : b * u = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right a b)
  have hav : a * v = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)
  have hu : 0 < u := by nlinarith
  have hv : 0 < v := by nlinarith
  have haR : (z i : ℝ) = (a : ℝ) :=
    (congrArg Int.cast (Int.natAbs_of_nonneg (hz i).le)).symm.trans (Int.cast_natCast a)
  have hbR : (z ⟨(i : ℕ) + 1, h⟩ : ℝ) = (b : ℝ) :=
    (congrArg Int.cast (Int.natAbs_of_nonneg (hz _).le)).symm.trans (Int.cast_natCast b)
  rw [transformedPoint_of_lt hz j h, haR, hbR, ← Nat.cast_mul, ← Nat.cast_mul,
    intFloor_nat_div hn, intFloor_nat_div hn, Int.cast_natCast, Int.cast_natCast]
  have hja : (j * a) / n = m / v := by
    dsimp [m]; rw [Nat.div_div_eq_div_mul, ← hav, ← mul_assoc, Nat.mul_div_mul_right _ _ hv]
  have hjb : (j * b) / n = m / u := by
    dsimp [m]; rw [Nat.div_div_eq_div_mul, ← hbu, ← mul_assoc, Nat.mul_div_mul_right _ _ hu]
  rw [hja, hjb]
  have hbuR : (b : ℝ) * (u : ℝ) = (L : ℝ) := by exact_mod_cast hbu
  have havR : (a : ℝ) * (v : ℝ) = (L : ℝ) := by exact_mod_cast hav
  have hdiffZ : ((m / u * u : ℕ) : ℤ) - ((m / v * v : ℕ) : ℤ) =
      ((m % v : ℕ) : ℤ) - ((m % u : ℕ) : ℤ) := by
    have h1 : (m / u) * u + m % u = m := by rw [mul_comm]; exact Nat.div_add_mod m u
    have h2 : (m / v) * v + m % v = m := by rw [mul_comm]; exact Nat.div_add_mod m v
    omega
  have hdiffR : ((m / u : ℕ) : ℝ) / (b : ℝ) - ((m / v : ℕ) : ℝ) / (a : ℝ) =
      ((((m % v : ℕ) : ℤ) - ((m % u : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
    have hnum : ((m / u : ℕ) : ℝ) * (u : ℝ) - ((m / v : ℕ) : ℝ) * (v : ℝ) =
        ((((m % v : ℕ) : ℤ) - ((m % u : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiffZ
    rw [← mul_div_mul_right ((m / u : ℕ) : ℝ) (b : ℝ) (Nat.cast_ne_zero.mpr hu.ne'),
      ← mul_div_mul_right ((m / v : ℕ) : ℝ) (a : ℝ) (Nat.cast_ne_zero.mpr hv.ne'),
      hbuR, havR, ← sub_div, hnum]
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [hdiffR, abs_div, abs_of_pos hLR_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma transformedPoint_last_mem_canonicalGrid1D {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    {i : Fin d} (hi : (i : ℕ) + 1 = d) (hzi : 0 < z i) (j : ℕ) :
    transformedPoint n z j i ∈ canonicalGrid1D n z i := by
  have hnotlt : ¬ (i : ℕ) + 1 < d := by omega
  rw [(transformedPoint_last_eq hn hi hzi j).2]
  simp only [canonicalGrid1D, hnotlt, ↓reduceDIte, Finset.mem_image, Finset.mem_range]
  set b := (z i).toNat
  have hb_eq : b = (z i).natAbs := by
    have h1 : (b : ℤ) = z i := Int.toNat_of_nonneg hzi.le
    have h2 : ((z i).natAbs : ℤ) = z i := Int.natAbs_of_nonneg hzi.le
    omega
  have hb : 0 < b := Int.pos_iff_toNat_pos.mp hzi
  refine ⟨((j * b) % n) / b, ?_, by ring⟩
  simp only [gridCount, hnotlt, ↓reduceDIte, ← hb_eq, ceil_div_eq_succ hn hb]
  have hle : (j * b) % n ≤ n - 1 := by have := Nat.mod_lt (j * b) hn; omega
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)

/-- Every transformed rank-one lattice point lies in `canonicalGrid1D n z i` on each axis `i`. -/
theorem transformedPoint_mem_canonicalGrid1D {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) (j : ℕ) (i : Fin d) :
    transformedPoint n z j i ∈ canonicalGrid1D n z i := by
  by_cases h : (i : ℕ) + 1 < d
  · rw [transformedPoint_of_lt_eq_mod_diff hn hz j h]
    simp only [canonicalGrid1D, h, ↓reduceDIte, Finset.mem_image, Finset.mem_range]
    set a := (z i).natAbs; set b := (z ⟨(i : ℕ) + 1, h⟩).natAbs
    set L := Nat.lcm a b; set u := L / b; set v := L / a; set m := (j * L) / n
    have ha : 0 < a := Int.natAbs_pos.mpr (hz i).ne'
    have hb : 0 < b := Int.natAbs_pos.mpr (hz _).ne'
    have hL_pos : 0 < L := Nat.lcm_pos ha hb
    have hbu : b * u = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right a b)
    have hav : a * v = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)
    have hu : 0 < u := by nlinarith
    have hv : 0 < v := by nlinarith
    refine ⟨(((m % v : ℕ) : ℤ) - ((m % u : ℕ) : ℤ)).natAbs, ?_, rfl⟩
    have hgc : gridCount n z i = max u v := by
      simp only [gridCount, h, ↓reduceDIte]
      exact lcm_div_min_eq_max ha hb
    rw [hgc]
    have hmu : m % u < u := Nat.mod_lt m hu
    have hmv : m % v < v := Nat.mod_lt m hv
    omega
  · exact transformedPoint_last_mem_canonicalGrid1D hn (by omega) (hz i) j

/-- The empirical 1D projection `projGrid1D` is contained in `canonicalGrid1D`. -/
theorem projGrid1D_subset_canonicalGrid1D {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) (i : Fin d) :
    projGrid1D n z i ⊆ canonicalGrid1D n z i := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact transformedPoint_mem_canonicalGrid1D hn hz j i

/-- Universal Cartesian-grid inclusion `{y_j | 0 ≤ j < n} ⊆ ∏ᵢ canonicalGrid1D n z i`. -/
theorem transformedPoint_mem_piFinset_canonicalGrid1D {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) (j : ℕ) :
    transformedPoint n z j ∈ Fintype.piFinset (canonicalGrid1D n z) :=
  Fintype.mem_piFinset.mpr (transformedPoint_mem_canonicalGrid1D hn hz j)

private lemma exists_mul_mod_eq_of_coprime {n a r : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n)
    (hr : r < n) : ∃ j < n, (j * a) % n = r := by
  let φ : Fin n → Fin n := fun j ↦ ⟨(j.1 * a) % n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective φ := fun j₁ j₂ hφ ↦ by
    have hmod : j₁.1 * a ≡ j₂.1 * a [MOD n] := congr_arg Fin.val hφ
    have hmod' : j₁.1 ≡ j₂.1 [MOD n] := hmod.cancel_right_of_coprime hcop.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod'
    exact Fin.ext hmod'
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨j.1, j.2, congr_arg Fin.val hj⟩

/-- Exact 1D projection equality on the last coordinate for all `0 < n` and `0 < z_d` (requiring
neither coprimality nor positivity of earlier generator coordinates). -/
theorem projGrid1D_last_eq_canonicalGrid1D {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {z : Fin d → ℤ}
    (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    projGrid1D n z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
      canonicalGrid1D n z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hlast_eq : (last : ℕ) + 1 = d := by dsimp [last]; omega
  have hnotlt : ¬ (last : ℕ) + 1 < d := by omega
  refine Finset.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact transformedPoint_last_mem_canonicalGrid1D hn hlast_eq hzd j
  · simp only [canonicalGrid1D, hnotlt, ↓reduceDIte, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with ⟨s, hs, rfl⟩
    simp only [gridCount, hnotlt, ↓reduceDIte] at hs
    set b := (z last).natAbs
    have hb : 0 < b := Int.natAbs_pos.mpr hzd.ne'
    rw [ceil_div_eq_succ hn hb] at hs
    have hsb_lt : s * b < n := by
      have hs_le : s ≤ (n - 1) / b := by omega
      have hmul := le_trans (Nat.mul_le_mul_right b hs_le) (Nat.div_mul_le_self (n - 1) b)
      omega
    set g := Nat.gcd b n
    have hg : 0 < g := Nat.gcd_pos_of_pos_right b hn
    set b' := b / g; set n' := n / g
    have hbg : b' * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b n)
    have hng : n' * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right b n)
    have hn' : 0 < n' := by nlinarith
    obtain ⟨j, hj_lt, hj_mod⟩ := exists_mul_mod_eq_of_coprime hn'
      (Nat.coprime_div_gcd_div_gcd hg) (by nlinarith : s * b' < n')
    have hj_full : (j * b) % n = s * b := by
      calc (j * b) % n = ((j * b') * g) % (n' * g) := by rw [mul_assoc, hbg, hng]
        _ = ((j * b') % n') * g := Nat.mul_mod_mul_right g (j * b') n'
        _ = s * b := by rw [hj_mod, mul_assoc, hbg]
    rw [projGrid1D, Finset.mem_image]
    refine ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj_lt (Nat.div_le_self n g)), ?_⟩
    rw [(transformedPoint_last_eq hn hlast_eq hzd j).2]
    have htoNat : (z last).toNat = b := by
      have h1 : ((z last).toNat : ℤ) = z last := Int.toNat_of_nonneg hzd.le
      have h2 : (b : ℤ) = z last := Int.natAbs_of_nonneg hzd.le
      omega
    rw [htoNat, hj_full, Nat.mul_div_cancel _ hb]; ring

/-- Exact 1D projection equality on coordinate `i < d - 1` whenever `lcm(z_i, z_{i+1}) ≤ n`. -/
theorem projGrid1D_eq_canonicalGrid1D_of_lcm_le {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) {i : Fin d} (h : (i : ℕ) + 1 < d)
    (hL : Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs ≤ n) :
    projGrid1D n z i = canonicalGrid1D n z i := by
  refine Finset.Subset.antisymm (projGrid1D_subset_canonicalGrid1D hn hz i) fun y hy ↦ ?_
  simp only [canonicalGrid1D, h, ↓reduceDIte, Finset.mem_image, Finset.mem_range] at hy
  rcases hy with ⟨s, hs, rfl⟩
  set a := (z i).natAbs; set b := (z ⟨(i : ℕ) + 1, h⟩).natAbs; set L := Nat.lcm a b
  have ha : 0 < a := Int.natAbs_pos.mpr (hz i).ne'
  have hb : 0 < b := Int.natAbs_pos.mpr (hz _).ne'
  have hL_pos : 0 < L := Nat.lcm_pos ha hb
  set u := L / b; set v := L / a
  have hbu : b * u = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right a b)
  have hav : a * v = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)
  have hu : 0 < u := by nlinarith
  have hv : 0 < v := by nlinarith
  set g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu_eq : u = a / g := by
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have h2 := Nat.gcd_mul_lcm a b
    exact (Nat.eq_of_mul_eq_mul_left hb (Nat.eq_of_mul_eq_mul_right hg (by nlinarith))).symm
  have hv_eq : v = b / g := by
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    have h2 := Nat.gcd_mul_lcm a b
    exact (Nat.eq_of_mul_eq_mul_left ha (Nat.eq_of_mul_eq_mul_right hg (by nlinarith))).symm
  have hcop_uv : Nat.Coprime u v := hu_eq ▸ hv_eq ▸ Nat.coprime_div_gcd_div_gcd hg
  have huv_le : u * v ≤ L := by
    rw [hu_eq]; exact le_trans (Nat.mul_le_mul_right v (Nat.div_le_self a g)) (le_of_eq hav)
  have hs_max : s < max u v := by
    have hgc : gridCount n z i = max u v := by
      simp only [gridCount, h, ↓reduceDIte]; exact lcm_div_min_eq_max ha hb
    rwa [hgc] at hs
  have hex_m : ∃ m < L, (((m % v : ℕ) : ℤ) - ((m % u : ℕ) : ℤ)).natAbs = s := by
    rcases le_or_gt u v with huv | hvu
    · have hs_v : s < v := by rwa [max_eq_right huv] at hs_max
      let m := Nat.chineseRemainder hcop_uv 0 s
      have hm_lt : m.1 < u * v := Nat.chineseRemainder_lt_mul hcop_uv 0 s hu.ne' hv.ne'
      have hmu : m.1 % u = 0 := by have := m.2.1; rwa [Nat.ModEq, Nat.zero_mod] at this
      have hmv : m.1 % v = s := by have := m.2.2; rwa [Nat.ModEq, Nat.mod_eq_of_lt hs_v] at this
      exact ⟨m.1, lt_of_lt_of_le hm_lt huv_le, by rw [hmu, hmv]; simp⟩
    · have hs_u : s < u := by rwa [max_eq_left hvu.le] at hs_max
      let m := Nat.chineseRemainder hcop_uv s 0
      have hm_lt : m.1 < u * v := Nat.chineseRemainder_lt_mul hcop_uv s 0 hu.ne' hv.ne'
      have hmu : m.1 % u = s := by have := m.2.1; rwa [Nat.ModEq, Nat.mod_eq_of_lt hs_u] at this
      have hmv : m.1 % v = 0 := by have := m.2.2; rwa [Nat.ModEq, Nat.zero_mod] at this
      exact ⟨m.1, lt_of_lt_of_le hm_lt huv_le, by rw [hmu, hmv]; simp⟩
  obtain ⟨m, hm_lt, hm_abs⟩ := hex_m
  obtain ⟨hj_lt, hjL_div⟩ := ceil_mul_div_spec hL_pos hL hm_lt
  rw [projGrid1D, Finset.mem_image]
  refine ⟨(m * n + L - 1) / L, Finset.mem_range.mpr hj_lt, ?_⟩
  rw [transformedPoint_of_lt_eq_mod_diff hn hz _ h]
  change (((( _ * L / n % v : ℕ) : ℤ) - (( _ * L / n % u : ℕ) : ℤ)).natAbs : ℝ) / (L : ℝ) =
    (s : ℝ) / (L : ℝ)
  rw [hjL_div, hm_abs]

/-- When `lcm(z_i, z_{i+1}) ≤ n`, the empirical 1D projection has cardinality `gridCount n z i`. -/
theorem card_projGrid1D_of_lcm_le {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hz : ∀ k : Fin d, 0 < z k) {i : Fin d} (h : (i : ℕ) + 1 < d)
    (hL : Nat.lcm (z i).natAbs (z ⟨(i : ℕ) + 1, h⟩).natAbs ≤ n) :
    (projGrid1D n z i).card = gridCount n z i := by
  rw [projGrid1D_eq_canonicalGrid1D_of_lcm_le hn hz h hL, card_canonicalGrid1D hn hz i]

/-! ### Statement-Discrepancy Counterexamples -/

/-- When `lcm(z_1, z_2) > n`, the empirical 1D projection can have strictly fewer points than
`gridCount`: for `d = 2, n = 7, z = (3, 5)`, `gridCount = 5` while `projGrid1D` has card `4`. -/
theorem counterexample_projGrid1D_card_lt_gridCount :
    let z : Fin 2 → ℤ := ![3, 5]
    (∀ i : Fin 2, 1 ≤ z i ∧ z i ≤ 6) ∧
      IsCoprimeGenerator 7 z ∧ Nat.Coprime 3 7 ∧ Nat.Coprime 5 7 ∧
      gridCount 7 z 0 = 5 ∧ (projGrid1D 7 z 0).card = 4 := by
  intro z
  have hz_pos : ∀ k : Fin 2, 0 < z k := by decide
  have hcop : IsCoprimeGenerator 7 z := by
    unfold IsCoprimeGenerator
    have hdvd3 : (Finset.univ.gcd fun i : Fin 2 ↦ (z i).natAbs) ∣ 3 :=
      Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))
    have hdvd5 : (Finset.univ.gcd fun i : Fin 2 ↦ (z i).natAbs) ∣ 5 :=
      Finset.gcd_dvd (Finset.mem_univ (1 : Fin 2))
    rw [Nat.dvd_one.mp (Nat.dvd_gcd hdvd3 hdvd5)]; decide
  let num : ℕ → ℕ := fun j ↦ ((((j * 15 / 7) % 5 : ℕ) : ℤ) - (((j * 15 / 7) % 3 : ℕ) : ℤ)).natAbs
  have himg : projGrid1D 7 z 0 =
      ((Finset.range 7).image num).image (fun s : ℕ ↦ (s : ℝ) / 15) := by
    rw [projGrid1D, Finset.image_image]
    refine Finset.image_congr fun j _ ↦ ?_
    rw [transformedPoint_of_lt_eq_mod_diff (by decide : 0 < 7) hz_pos j (i := 0) (by decide)]
    have hidx : (⟨(0 : Fin 2).1 + 1, (by decide : (0 : Fin 2).1 + 1 < 2)⟩ : Fin 2) = 1 := rfl
    have h15 : Nat.lcm (z 0).natAbs (z 1).natAbs = 15 := by decide
    have h5 : 15 / (z 0).natAbs = 5 := by decide
    have h3 : 15 / (z 1).natAbs = 3 := by decide
    rw [hidx, h15, h5, h3]; norm_num [num]
  have hcard : (projGrid1D 7 z 0).card = 4 := by
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦
      Nat.cast_injective (div_left_inj₀ (by norm_num : (15 : ℝ) ≠ 0) |>.mp hab))]
    decide
  exact ⟨by decide, hcop, by decide, by decide, by decide, hcard⟩

/-! ### Korobov Specialization and Injectivity -/

private lemma korobovVec_pos {d : ℕ} {a : ℤ} (ha : 1 ≤ a) (k : Fin d) :
    0 < korobovVec d a k := by simp only [korobovVec_apply]; positivity

private lemma korobov_div_step {n a j i : ℕ} (hn : 0 < n) :
    (j * a ^ (i + 1)) / n = ((j * a ^ i) / n) * a + (((j * a ^ i) % n) * a) / n := by
  have hdm := Nat.div_add_mod (j * a ^ i) n
  have hmul : j * a ^ (i + 1) = (((j * a ^ i) / n) * a) * n + ((j * a ^ i) % n) * a := by
    rw [pow_succ]; calc
      j * (a ^ i * a) = (j * a ^ i) * a := by ring
      _ = (n * ((j * a ^ i) / n) + (j * a ^ i) % n) * a := by rw [hdm]
      _ = _ := by ring
  rw [hmul, mul_add_div_left _ _ hn]

/-- For unreduced Korobov generators `z = (1, a, …, a^{d-1})` with `1 ≤ a` and `0 < n`, every
coordinate before `vecAbs` is already nonnegative, so `vecAbs` acts as the identity. -/
theorem transformedPoint_korobov_eq_no_abs {d n : ℕ} (hn : 0 < n) {a : ℤ} (ha : 1 ≤ a) (j : ℕ) :
    (∀ i : Fin d, 0 ≤ (coordTransformMatrix (korobovVec d a) *ᵥ rankOnePoint n (korobovVec d a) j +
        coordShiftVec n (korobovVec d a) (rankOnePoint n (korobovVec d a) j)) i) ∧
      transformedPoint n (korobovVec d a) j =
        coordTransformMatrix (korobovVec d a) *ᵥ rankOnePoint n (korobovVec d a) j +
          coordShiftVec n (korobovVec d a) (rankOnePoint n (korobovVec d a) j) := by
  have hz_pos := korobovVec_pos (d := d) ha
  set A : ℕ := a.toNat
  have hA_pos : 0 < A := Int.pos_iff_toNat_pos.mp (by omega : 0 < a)
  have hAR : (A : ℝ) = (a : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega) : (A : ℤ) = a)
  have hnonneg : ∀ i : Fin d,
      0 ≤ (coordTransformMatrix (korobovVec d a) *ᵥ rankOnePoint n (korobovVec d a) j +
        coordShiftVec n (korobovVec d a) (rankOnePoint n (korobovVec d a) j)) i := fun i ↦ by
    by_cases h : (i : ℕ) + 1 < d
    · rw [rawCoord_of_lt (fun k ↦ (hz_pos k).ne') j h]
      simp only [korobovVec_apply, Int.cast_pow, ← hAR, sub_nonneg]
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
        intFloor_nat_div hn, intFloor_nat_div hn, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_pow, Nat.cast_pow]
      have hle : ((j * A ^ (i : ℕ)) / n) * A ≤ (j * A ^ ((i : ℕ) + 1)) / n := by
        rw [korobov_div_step hn]; exact Nat.le_add_right _ _
      have hAR_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
      rw [← mul_div_mul_right (((j * A ^ (i : ℕ)) / n : ℕ) : ℝ) ((A : ℝ) ^ (i : ℕ)) hAR_ne,
        ← pow_succ, ← Nat.cast_mul]
      gcongr
    · rw [rawCoord_last hn h (hz_pos i) j]
      have hlast := (transformedPoint_last_eq hn (by omega : (i : ℕ) + 1 = d) (hz_pos i) j).1
      have habs : 0 ≤ transformedPoint n (korobovVec d a) j i := by
        rw [transformedPoint_def, vecAbs_apply]; exact abs_nonneg _
      linarith
  exact ⟨hnonneg, funext fun i ↦ by
    rw [transformedPoint_def, vecAbs_apply, abs_of_nonneg (hnonneg i)]⟩

/-- Explicit Korobov coordinate formula without outer absolute values. -/
theorem transformedPoint_korobov_of_lt {d n : ℕ} (hn : 0 < n) {a : ℤ} (ha : 1 ≤ a) (j : ℕ)
    {i : Fin d} (h : (i : ℕ) + 1 < d) :
    transformedPoint n (korobovVec d a) j i =
      ((⌊(j : ℝ) * (a : ℝ) ^ ((i : ℕ) + 1) / (n : ℝ)⌋ : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)) -
        ((⌊(j : ℝ) * (a : ℝ) ^ (i : ℕ) / (n : ℝ)⌋ : ℝ) / (a : ℝ) ^ (i : ℕ)) := by
  have heq := congr_fun (transformedPoint_korobov_eq_no_abs hn ha j).2 i
  rw [heq, rawCoord_of_lt (fun k ↦ (korobovVec_pos ha k).ne') j h]
  simp [korobovVec_apply]

/-- Injectivity of `j ↦ transformedPoint n (korobovVec d a) j` on `Fin n` for all `0 < d`,
`1 ≤ a`, and `0 < n`. -/
theorem injective_transformedPoint_korobov {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {a : ℤ}
    (ha : 1 ≤ a) :
    Function.Injective (fun j : Fin n ↦ transformedPoint n (korobovVec d a) j.1) := by
  intro j₁ j₂ heq
  dsimp only at heq
  have hz_pos := korobovVec_pos (d := d) ha
  set A : ℕ := a.toNat
  have hA_pos : 0 < A := Int.pos_iff_toNat_pos.mp (by omega : 0 < a)
  have hAZ : (A : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hAR : (A : ℝ) = (a : ℝ) := by exact_mod_cast hAZ
  set P : ℕ := A ^ (d - 1)
  have hP_pos : 0 < P := pow_pos hA_pos _
  have htel : ∀ j : Fin n,
      (∑ k ∈ Finset.range (d - 1),
          if hk : k + 1 < d then transformedPoint n (korobovVec d a) j.1 ⟨k, by omega⟩ else 0) =
        (((j.1 * P) / n : ℕ) : ℝ) / (P : ℝ) := fun j ↦ by
    let F : ℕ → ℝ := fun m ↦ (((j.1 * A ^ m) / n : ℕ) : ℝ) / (A : ℝ) ^ m
    have hcongr : (∑ k ∈ Finset.range (d - 1),
        if hk : k + 1 < d then transformedPoint n (korobovVec d a) j.1 ⟨k, by omega⟩ else 0) =
        ∑ k ∈ Finset.range (d - 1), (F (k + 1) - F k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k + 1 < d := by rw [Finset.mem_range] at hk; omega
        simp only [hk_lt, ↓reduceDIte]
        rw [transformedPoint_korobov_of_lt hn ha j.1 hk_lt]
        simp only [F, ← hAR, ← Nat.cast_pow, ← Nat.cast_mul, intFloor_nat_div hn, Int.cast_natCast]
    rw [hcongr, Finset.sum_range_sub]
    simp [F, P, Nat.div_eq_of_lt j.2]
  have hq_eq : (j₁.1 * P) / n = (j₂.1 * P) / n := by
    have hsum_eq := htel j₁
    rw [heq, htel j₂, div_left_inj₀ (Nat.cast_ne_zero.mpr hP_pos.ne')] at hsum_eq
    exact Nat.cast_injective hsum_eq.symm
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hlast_eq : (last : ℕ) + 1 = d := by dsimp [last]; omega
  have hlast_toNat : (korobovVec d a last).toNat = P := by
    have h1 : ((korobovVec d a last).toNat : ℤ) = a ^ (d - 1) :=
      Int.toNat_of_nonneg (hz_pos last).le
    have h2 : (P : ℤ) = a ^ (d - 1) := by simp [P, hAZ]
    omega
  have hm_eq : ((j₁.1 * P) % n) / P = ((j₂.1 * P) % n) / P := by
    have h := congr_fun heq last
    rw [(transformedPoint_last_eq hn hlast_eq (hz_pos last) j₁.1).2,
      (transformedPoint_last_eq hn hlast_eq (hz_pos last) j₂.1).2, hlast_toNat] at h
    exact Nat.cast_injective (mul_left_cancel₀
      (div_ne_zero (Int.cast_ne_zero.mpr (hz_pos last).ne') (Nat.cast_ne_zero.mpr hn.ne')) h)
  set u₁ := ((j₁.1 * P) % n) % P; set u₂ := ((j₂.1 * P) % n) % P
  have hu₁ : u₁ < P := Nat.mod_lt _ hP_pos
  have hu₂ : u₂ < P := Nat.mod_lt _ hP_pos
  have h_decomp : ∀ j : Fin n,
      j.1 * P = n * ((j.1 * P) / n) + P * (((j.1 * P) % n) / P) + ((j.1 * P) % n) % P :=
    fun j ↦ by
      have h1 := Nat.div_add_mod (j.1 * P) n
      have h2 := Nat.div_add_mod ((j.1 * P) % n) P
      omega
  have hZ : ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * (P : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by
    have hd1 := h_decomp j₁; have hd2 := h_decomp j₂; rw [hq_eq, hm_eq] at hd1
    have hd1Z : (j₁.1 : ℤ) * (P : ℤ) = (n : ℤ) * (((j₂.1 * P) / n : ℕ) : ℤ) +
      (P : ℤ) * ((((j₂.1 * P) % n) / P : ℕ) : ℤ) + (u₁ : ℤ) := by exact_mod_cast hd1
    have hd2Z : (j₂.1 : ℤ) * (P : ℤ) = (n : ℤ) * (((j₂.1 * P) / n : ℕ) : ℤ) +
      (P : ℤ) * ((((j₂.1 * P) % n) / P : ℕ) : ℤ) + (u₂ : ℤ) := by exact_mod_cast hd2
    linarith
  apply Fin.ext
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | h_eq | hgt
  · exfalso
    have : (P : ℤ) ≤ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) * (P : ℤ) := by
      have : (1 : ℤ) ≤ (j₂.1 : ℤ) - (j₁.1 : ℤ) := by omega
      nlinarith
    have : (u₂ : ℤ) - (u₁ : ℤ) < (P : ℤ) := by omega
    linarith
  · exact h_eq
  · exfalso
    have : (P : ℤ) ≤ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * (P : ℤ) := by
      have : (1 : ℤ) ≤ (j₁.1 : ℤ) - (j₂.1 : ℤ) := by omega
      nlinarith
    have : (u₁ : ℤ) - (u₂ : ℤ) < (P : ℤ) := by omega
    linarith

/-- The `n` transformed Korobov points have cardinality `n` for `0 < d`, `0 < n`, `1 ≤ a`. -/
theorem card_image_transformedPoint_korobov {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {a : ℤ}
    (ha : 1 ≤ a) :
    ((Finset.range n).image (transformedPoint n (korobovVec d a))).card = n := by
  have hinj := injective_transformedPoint_korobov (d := d) hd hn ha
  rw [Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ congr_arg Fin.val
    (hinj (a₁ := ⟨j₁, Finset.mem_range.mp hj₁⟩) (a₂ := ⟨j₂, Finset.mem_range.mp hj₂⟩) heq),
    Finset.card_range]

/-- The `n` transformed points can be a strict subset of the Cartesian product grid (as in
`d = 2, n = 81, z = (1, 4)` where `81 < 84`), and coprime non-Korobov generators can even suffer
collisions (`d = 2, n = 7, z = (2, 3)` produces `6 < 7` distinct transformed points). -/
theorem counterexample_transformedPoints_proper_subset_grid :
    ((Finset.range 81).image (transformedPoint 81 ![1, 4])).card = 81 ∧
      gridCount 81 ![1, 4] 0 * gridCount 81 ![1, 4] 1 = 84 ∧
      IsCoprimeGenerator 7 ![2, 3] ∧
      ((Finset.range 7).image (transformedPoint 7 ![2, 3])).card = 6 := by
  have hkor : (![1, 4] : Fin 2 → ℤ) = korobovVec 2 4 := by decide
  have h81 : ((Finset.range 81).image (transformedPoint 81 ![1, 4])).card = 81 := by
    rw [hkor]; exact card_image_transformedPoint_korobov (by decide) (by decide) (by decide)
  let z23 : Fin 2 → ℤ := ![2, 3]
  have hz23_pos : ∀ k : Fin 2, 0 < z23 k := by decide
  have hcop23 : IsCoprimeGenerator 7 z23 := by
    unfold IsCoprimeGenerator
    have hdvd2 : (Finset.univ.gcd fun i : Fin 2 ↦ (z23 i).natAbs) ∣ 2 :=
      Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))
    have hdvd3 : (Finset.univ.gcd fun i : Fin 2 ↦ (z23 i).natAbs) ∣ 3 :=
      Finset.gcd_dvd (Finset.mem_univ (1 : Fin 2))
    rw [Nat.dvd_one.mp (Nat.dvd_gcd hdvd2 hdvd3)]; decide
  let pairNum : ℕ → ℕ × ℕ := fun j ↦
    (((((j * 6 / 7) % 3 : ℕ) : ℤ) - (((j * 6 / 7) % 2 : ℕ) : ℤ)).natAbs, ((j * 3) % 7) / 3)
  let embed : ℕ × ℕ → Fin 2 → ℝ := fun p ↦ ![(p.1 : ℝ) / 6, (3 / 7 : ℝ) * (p.2 : ℝ)]
  have hembed_inj : Function.Injective embed := fun p₁ p₂ hp ↦ by
    have h0 := congr_fun hp 0; have h1 := congr_fun hp 1
    simp only [embed, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext
    · exact Nat.cast_injective (div_left_inj₀ (by norm_num : (6 : ℝ) ≠ 0) |>.mp h0)
    · exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (3 / 7 : ℝ) ≠ 0) h1)
  have himg : (Finset.range 7).image (transformedPoint 7 z23) =
      ((Finset.range 7).image pairNum).image embed := by
    rw [Finset.image_image]
    refine Finset.image_congr fun j _ ↦ ?_
    ext i; fin_cases i
    · change transformedPoint 7 z23 j 0 = embed (pairNum j) 0
      rw [transformedPoint_of_lt_eq_mod_diff (by decide : 0 < 7) hz23_pos j (i := 0) (by decide)]
      have hidx : (⟨(0 : Fin 2).1 + 1, (by decide : (0 : Fin 2).1 + 1 < 2)⟩ : Fin 2) = 1 := rfl
      have h6_lcm : Nat.lcm (z23 0).natAbs (z23 1).natAbs = 6 := by decide
      have h3 : 6 / (z23 0).natAbs = 3 := by decide
      have h2 : 6 / (z23 1).natAbs = 2 := by decide
      rw [hidx, h6_lcm, h3, h2]; norm_num [pairNum, embed]
    · have h1 := (transformedPoint_last_eq (by decide : 0 < 7) (i := 1) rfl (hz23_pos 1) j).2
      have hb : (z23 1).toNat = 3 := by decide
      change transformedPoint 7 z23 j 1 = embed (pairNum j) 1
      rw [h1, hb]; norm_num [z23, pairNum, embed]
  have h6 : ((Finset.range 7).image (transformedPoint 7 z23)).card = 6 := by
    rw [himg, Finset.card_image_of_injective _ hembed_inj]; decide
  exact ⟨h81, by decide, hcop23, h6⟩

/-- On each of the first `d - 1` axes, the Korobov `gridCount` equals `|a|`. -/
theorem gridCount_korobov_of_lt {d : ℕ} (n : ℕ) {a : ℤ} (ha : 1 ≤ a) {i : Fin d}
    (h : (i : ℕ) + 1 < d) :
    gridCount n (korobovVec d a) i = a.natAbs := by
  simp only [gridCount, h, ↓reduceDIte, korobovVec_apply, Int.natAbs_pow]
  set A := a.natAbs
  have hdvd : A ^ (i : ℕ) ∣ A ^ ((i : ℕ) + 1) := ⟨A, pow_succ A (i : ℕ)⟩
  have hle : A ^ (i : ℕ) ≤ A ^ ((i : ℕ) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.lcm_eq_right hdvd, min_eq_left hle, pow_succ,
    Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]

/-- Exact 1D projection on direction `i < d - 1` for unreduced Korobov generators with
`1 ≤ a ≤ n - 1` and `gcd(a, n) = 1`, even when `a^{i+1} > n`. -/
theorem projGrid1D_korobov_of_lt {d n : ℕ} {a : ℤ} (ha_lo : 1 ≤ a) (ha_hi : a ≤ (n : ℤ) - 1)
    (hcop : Nat.Coprime a.natAbs n) {i : Fin d} (h : (i : ℕ) + 1 < d) :
    projGrid1D n (korobovVec d a) i =
        (Finset.range a.natAbs).image (fun s : ℕ ↦ (s : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)) ∧
      (projGrid1D n (korobovVec d a) i).card = a.natAbs := by
  have hn : 0 < n := by omega
  have hz_pos := korobovVec_pos (d := d) ha_lo
  set A := a.natAbs
  have hA_pos : 0 < A := by omega
  have hA_le : A ≤ n := by omega
  have hAR : (A : ℝ) = (a : ℝ) :=
    (Int.cast_natCast A).symm.trans (congrArg Int.cast (Int.natAbs_of_nonneg (by omega : 0 ≤ a)))
  have hcan : canonicalGrid1D n (korobovVec d a) i =
      (Finset.range A).image (fun s : ℕ ↦ (s : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)) := by
    simp only [canonicalGrid1D, h, ↓reduceDIte, korobovVec_apply, Int.natAbs_pow]
    rw [gridCount_korobov_of_lt n ha_lo h, Nat.lcm_eq_right ⟨A, pow_succ A (i : ℕ)⟩]
    simp [hAR, A]
  have heq : projGrid1D n (korobovVec d a) i = canonicalGrid1D n (korobovVec d a) i := by
    refine Finset.Subset.antisymm (projGrid1D_subset_canonicalGrid1D hn hz_pos i) ?_
    rw [hcan]; intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    obtain ⟨hr_lt, hrA_div⟩ := ceil_mul_div_spec hA_pos hA_le (Finset.mem_range.mp hs)
    obtain ⟨j, hj_lt, hj_mod⟩ := exists_mul_mod_eq_of_coprime hn (hcop.pow_left (i : ℕ)) hr_lt
    rw [projGrid1D, Finset.mem_image]
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [transformedPoint_korobov_of_lt hn ha_lo j h, ← hAR, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_mul, ← Nat.cast_mul, intFloor_nat_div hn, intFloor_nat_div hn, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_pow, Nat.cast_pow, korobov_div_step hn, hj_mod, hrA_div,
      Nat.cast_add, Nat.cast_mul, pow_succ]
    have hAR_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
    have hpow_ne : (A : ℝ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hAR_ne
    field_simp [hAR_ne, hpow_ne]; ring
  exact ⟨heq.trans hcan, by
    rw [heq, card_canonicalGrid1D hn hz_pos i, gridCount_korobov_of_lt n ha_lo h]⟩

/-- Exact 1D projection on the last coordinate for unreduced Korobov generators. -/
theorem projGrid1D_korobov_last {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {a : ℤ} (ha : 1 ≤ a) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    projGrid1D n (korobovVec d a) last =
        (Finset.range (gridCount n (korobovVec d a) last)).image
          (fun s : ℕ ↦ (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ)) ∧
      (projGrid1D n (korobovVec d a) last).card = ⌈(n : ℝ) / (a : ℝ) ^ (d - 1)⌉₊ := by
  intro last
  have hz_pos := korobovVec_pos (d := d) ha
  have hlast_eq : (last : ℕ) + 1 = d := by dsimp [last]; omega
  have hnotlt : ¬ (last : ℕ) + 1 < d := by omega
  have heq := projGrid1D_last_eq_canonicalGrid1D hd hn (hz_pos last)
  have hcan : canonicalGrid1D n (korobovVec d a) last =
      (Finset.range (gridCount n (korobovVec d a) last)).image
        (fun s : ℕ ↦ (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ)) := by
    simp [canonicalGrid1D, hnotlt, korobovVec_apply, last]
  refine ⟨heq.trans hcan, ?_⟩
  rw [heq, card_canonicalGrid1D hn hz_pos last,
    gridCount_last_eq_natCeil n hlast_eq (hz_pos last)]
  simp [korobovVec_apply, last]

/-- Characterization of when all `d` Korobov axis counts equal `a`. -/
theorem korobov_gridCount_all_eq_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {a : ℤ} (ha : 1 ≤ a) :
    (∀ i : Fin d, gridCount n (korobovVec d a) i = a.natAbs) ↔
      (a.natAbs - 1) * a.natAbs ^ (d - 1) < n ∧ n ≤ a.natAbs ^ d := by
  set A := a.natAbs
  have hA : 1 ≤ A := by omega
  set P := A ^ (d - 1)
  have hP : 0 < P := pow_pos hA _
  have hAP : A * P = A ^ d := by
    dsimp [P]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  let last : Fin d := ⟨d - 1, by omega⟩
  have hnotlt : ¬ (last : ℕ) + 1 < d := by dsimp [last]; omega
  have hlast_gc : gridCount n (korobovVec d a) last = (n - 1) / P + 1 := by
    simp only [gridCount, hnotlt, ↓reduceDIte, korobovVec_apply, Int.natAbs_pow]
    exact ceil_div_eq_succ hn hP
  have hdm := Nat.div_add_mod (n - 1) P
  have hmod := Nat.mod_lt (n - 1) hP
  constructor
  · intro hall
    have hq : (n - 1) / P = A - 1 := by have := hall last; omega
    rw [hq] at hdm
    have hcomm : (A - 1) * P = P * (A - 1) := mul_comm _ _
    have hAP' : A ^ d = P * (A - 1) + P := by
      rw [← hAP, ← hcomm]
      have hA1 : A = (A - 1) + 1 := by omega
      conv_lhs => rw [hA1]
      ring
    omega
  · rintro ⟨hlo, hhi⟩ i
    by_cases hi : (i : ℕ) + 1 < d
    · exact gridCount_korobov_of_lt n ha hi
    · have hi_last : i = last := Fin.ext (by dsimp [last]; omega)
      rw [hi_last, hlast_gc]; rw [← hAP] at hhi
      have h1 : A - 1 ≤ (n - 1) / P := (Nat.le_div_iff_mul_le hP).mpr (by omega)
      have h2 : (n - 1) / P < A := (Nat.div_lt_iff_lt_mul hP).mpr (by omega)
      omega

/-- Concrete coprime witness (`d = 2, a = 3, n = 8`) where all Korobov axis counts equal `a`. -/
theorem witness_korobov_gridCount_all_eq :
    Nat.Coprime 3 8 ∧ ∀ i : Fin 2, gridCount 8 (korobovVec 2 3) i = 3 :=
  ⟨by decide, (korobov_gridCount_all_eq_iff (by decide) (by decide) (by decide)).mpr (by decide)⟩

/-- Whenever `2 ≤ d`, `2 ≤ a`, `a^d ≤ n`, and `gcd(a, n) = 1`, one has `a^d < n` and therefore
`a + 1 ≤ gridCount n (korobovVec d a) (d - 1)`. -/
theorem korobov_gridCount_last_gt_of_pow_le_coprime {d a n : ℕ} (hd : 2 ≤ d) (ha : 2 ≤ a)
    (hpow : a ^ d ≤ n) (hcop : Nat.Coprime a n) :
    a ^ d < n ∧ a + 1 ≤ gridCount n (korobovVec d (a : ℤ)) ⟨d - 1, by omega⟩ := by
  have hlt : a ^ d < n := by
    rcases eq_or_lt_of_le hpow with rfl | hlt
    · exfalso
      have h1 : a ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self a (by omega))
      have := Nat.le_of_dvd one_pos h1; omega
    · exact hlt
  refine ⟨hlt, ?_⟩
  let last : Fin d := ⟨d - 1, by omega⟩
  have hnotlt : ¬ (last : ℕ) + 1 < d := by dsimp [last]; omega
  set P := a ^ (d - 1)
  have hP : 0 < P := pow_pos (by omega) _
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
  change a + 1 ≤ gridCount n (korobovVec d (a : ℤ)) last
  simp only [gridCount, hnotlt, ↓reduceDIte, korobovVec_apply, Int.natAbs_pow, Int.natAbs_natCast]
  change a + 1 ≤ (n + P - 1) / P
  rw [ceil_div_eq_succ hn hP]
  have hAP : a * P = a ^ d := by
    dsimp [P]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have ha_le : a ≤ (n - 1) / P := (Nat.le_div_iff_mul_le hP).mpr (by omega)
  omega

/-- Specializing to `a = ⌊n^{1/d}⌋₊` when `2 ≤ d`, `2 ≤ a`, and `gcd(a, n) = 1` forces
`gridCount ≥ a + 1` on the last coordinate, as witnessed by `d = 2, n = 101, a = 10`. -/
theorem korobov_gridCount_last_gt_of_natFloor_rpow {d n : ℕ} (hd : 2 ≤ d)
    (ha : 2 ≤ ⌊(n : ℝ) ^ (1 / (d : ℝ))⌋₊)
    (hcop : Nat.Coprime ⌊(n : ℝ) ^ (1 / (d : ℝ))⌋₊ n) :
    ⌊(n : ℝ) ^ (1 / (d : ℝ))⌋₊ + 1 ≤
        gridCount n (korobovVec d (⌊(n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℤ)) ⟨d - 1, by omega⟩ ∧
      gridCount 101 (korobovVec 2 10) 0 = 10 ∧ gridCount 101 (korobovVec 2 10) 1 = 11 := by
  set a := ⌊(n : ℝ) ^ (1 / (d : ℝ))⌋₊
  have hpow : a ^ d ≤ n := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg a)
      (Nat.floor_le (Real.rpow_nonneg hn_nonneg _)) d
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (d : ℝ))) d,
      ← Real.rpow_mul hn_nonneg, one_div_mul_cancel hd_ne, Real.rpow_one, ← Nat.cast_pow] at hp
    exact Nat.cast_le.mp hp
  exact ⟨(korobov_gridCount_last_gt_of_pow_le_coprime hd ha hpow hcop).2, by decide, by decide⟩

/-- At benchmark parameters `d = 2, n = 101, a = 10`, `10` is coprime to `101` and equals both
`⌊(101 : ℝ) ^ (1 / (2 : ℝ))⌋₊` and nearest-integer `⌊(101 : ℝ) ^ (1 / (2 : ℝ)) + 1 / 2⌋₊`, while
the Korobov axis counts are `10` and `11`. -/
theorem korobov_gridCount_101_discrepancy :
    Nat.Coprime 10 101 ∧
      ⌊(101 : ℝ) ^ (1 / (2 : ℝ))⌋₊ = 10 ∧
      ⌊(101 : ℝ) ^ (1 / (2 : ℝ)) + 1 / 2⌋₊ = 10 ∧
      gridCount 101 (korobovVec 2 10) 0 = 10 ∧
      gridCount 101 (korobovVec 2 10) 1 = 11 := by
  have hsqrt : (101 : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt 101 := (Real.sqrt_eq_rpow 101).symm
  have hlo : (10 : ℝ) ≤ (101 : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [hsqrt, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : (101 : ℝ) ^ (1 / (2 : ℝ)) < 21 / 2 := by
    rw [hsqrt, Real.sqrt_lt' (by norm_num)]; norm_num
  have hf1 : ⌊(101 : ℝ) ^ (1 / (2 : ℝ))⌋₊ = 10 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num [hlo], by norm_num; linarith⟩
  have hf2 : ⌊(101 : ℝ) ^ (1 / (2 : ℝ)) + 1 / 2⌋₊ = 10 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  exact ⟨by decide, hf1, hf2, by decide, by decide⟩

/-! ### Figures 3, 4, 5 and Improved QMC Lattice Rules -/

/-- Concrete 2D instance (`d = 2, n = 81, z = (1, 4)`): transformation matrix, axis counts
`(4, 21)`, `81` distinct transformed points, and `3` missing grid nodes. -/
theorem fig3_lattice_properties :
    coordTransformMatrix (![1, 4] : Fin 2 → ℤ) = Matrix.of ![![1, -(1 / 4 : ℝ)], ![0, 1]] ∧
      gridCount 81 ![1, 4] 0 = 4 ∧ gridCount 81 ![1, 4] 1 = 21 ∧
      ((Finset.range 81).image (transformedPoint 81 ![1, 4])).card = 81 ∧
      gridCount 81 ![1, 4] 0 * gridCount 81 ![1, 4] 1 - 81 = 3 := by
  refine ⟨?_, by decide, by decide, counterexample_transformedPoints_proper_subset_grid.1,
    by decide⟩
  ext i k; fin_cases i <;> fin_cases k <;> norm_num [coordTransformMatrix_apply]

/-- Concrete 3D instance (`d = 3, n = 161, z = (1, 4, 16)`): transformation matrix, determinant
`1 / 4`, axis counts `(4, 4, 11)`, `161` distinct transformed points, and `15` missing nodes. -/
theorem fig4_lattice_properties :
    coordTransformMatrix (![1, 4, 16] : Fin 3 → ℤ) =
        Matrix.of ![![1, -(1 / 4 : ℝ), 0], ![0, (1 / 4 : ℝ), -(1 / 16 : ℝ)], ![0, 0, 1]] ∧
      (coordTransformMatrix (![1, 4, 16] : Fin 3 → ℤ)).det = 1 / 4 ∧
      gridCount 161 ![1, 4, 16] 0 = 4 ∧ gridCount 161 ![1, 4, 16] 1 = 4 ∧
      gridCount 161 ![1, 4, 16] 2 = 11 ∧
      ((Finset.range 161).image (transformedPoint 161 ![1, 4, 16])).card = 161 ∧
      (∏ i : Fin 3, gridCount 161 ![1, 4, 16] i) - 161 = 15 := by
  have hmat : coordTransformMatrix (![1, 4, 16] : Fin 3 → ℤ) =
      Matrix.of ![![1, -(1 / 4 : ℝ), 0], ![0, (1 / 4 : ℝ), -(1 / 16 : ℝ)], ![0, 0, 1]] := by
    ext i k; fin_cases i <;> fin_cases k <;> norm_num [coordTransformMatrix_apply]
  have hdet : (coordTransformMatrix (![1, 4, 16] : Fin 3 → ℤ)).det = 1 / 4 := by
    rw [det_coordTransformMatrix, Fin.prod_univ_two]; norm_num
  have hkor : (![1, 4, 16] : Fin 3 → ℤ) = korobovVec 3 4 := by decide
  have hcard : ((Finset.range 161).image (transformedPoint 161 ![1, 4, 16])).card = 161 := by
    rw [hkor]; exact card_image_transformedPoint_korobov (by decide) (by decide) (by decide)
  exact ⟨hmat, hdet, by decide, by decide, by decide, hcard, by rw [Fin.prod_univ_three]; decide⟩

end Papers.arxiv_2404_08867

