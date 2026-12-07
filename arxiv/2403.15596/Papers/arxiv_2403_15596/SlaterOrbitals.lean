module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Spin-Orbitals, Slater Determinants, and Configuration Interaction Bases

This module formalizes Section 3.1 (Definitions 1–3) and the $L^2$-orthonormality of Slater
determinants and CI basis functions from Appendix B (`\label{constanttrace}`) of
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v4`), proved under standard Lean axioms.

Working over general measurable spatial and spin spaces `{R S : Type*}` equipped with
$\sigma$-finite measures `μR : Measure R` and `μS : Measure S`, we establish:

1. **$L^2$-orthonormality and Definition 1 (`defn:spinorbitals`, `eqn:MO`, `eqn:spinorbital`)**:
   molecular orbitals `molecularOrbital` as linear combinations of atomic orbitals, the
   spin-orbital index decomposition `spinOrbitalSpatialIdx` and `spinOrbitalSpinParity` (with
   1-indexed ceiling equivalence), spin-orbitals `spinOrbital` on `R × S`, and $L^2(\mu_R \otimes
   \mu_S)$-orthonormality (`spinOrbital_isOrthonormalL2`).
2. **Definition 2 (`eqn:slater`) and Slater determinant orthonormality (Appendix B)**:
   antisymmetric $N$-electron Slater determinants `slaterDet` indexed by embeddings
   `Fin N ↪ Fin (2 * K)`, `MemLp` regularity on the $N$-electron product measure
   `elecProdMeasure`, vanishing inner products for distinct spin-orbital combinations, signed
   inner products under permutations, and `slaterDet_isOrthonormalL2`.
3. **Definition 3 (`eqn:CIbasis`) and CI basis unitarity equivalence (Appendix B)**:
   combinatorial bound `card_le_choose_of_pairwise_range_ne`, CI basis functions `ciBasisFn`,
   exact Gram matrix formula `ciBasisFn_integral_eq`, and the equivalence
   `ciBasisFn_isOrthonormalL2_iff_unitary`.

## Main declarations

- `Papers.arxiv_2403_15596.IsOrthonormalL2`, `Papers.arxiv_2403_15596.IsSpinBasis`
- `Papers.arxiv_2403_15596.molecularOrbital`,
  `Papers.arxiv_2403_15596.molecularOrbital_isOrthonormalL2`
- `Papers.arxiv_2403_15596.spinOrbitalSpatialIdx`,
  `Papers.arxiv_2403_15596.spinOrbitalSpinParity`,
  `Papers.arxiv_2403_15596.spinOrbital`,
  `Papers.arxiv_2403_15596.spinOrbital_isOrthonormalL2`
- `Papers.arxiv_2403_15596.slaterDet`, `Papers.arxiv_2403_15596.elecProdMeasure`,
  `Papers.arxiv_2403_15596.slaterDet_antisymmetric`,
  `Papers.arxiv_2403_15596.slaterDet_memLp`,
  `Papers.arxiv_2403_15596.slaterDet_integral_eq_zero_of_range_ne`,
  `Papers.arxiv_2403_15596.slaterDet_integral_eq_perm_sign`,
  `Papers.arxiv_2403_15596.slaterDet_integral_self`,
  `Papers.arxiv_2403_15596.slaterDet_isOrthonormalL2`
- `Papers.arxiv_2403_15596.card_le_choose_of_pairwise_range_ne`,
  `Papers.arxiv_2403_15596.ciBasisFn`,
  `Papers.arxiv_2403_15596.ciBasisFn_integral_eq`,
  `Papers.arxiv_2403_15596.ciBasisFn_isOrthonormalL2_iff_unitary`,
  `Papers.arxiv_2403_15596.ciBasisFn_spinOrbital_molecularOrbital_isOrthonormalL2`

## Source correspondence

- `\label{defn:spinorbitals}`, `\label{eqn:MO}`, `\label{eqn:spinorbital}`:
  `Papers.arxiv_2403_15596.IsOrthonormalL2`,
  `Papers.arxiv_2403_15596.IsSpinBasis`,
  `Papers.arxiv_2403_15596.molecularOrbital`,
  `Papers.arxiv_2403_15596.molecularOrbital_isOrthonormalL2`,
  `Papers.arxiv_2403_15596.spinOrbitalSpatialIdx`,
  `Papers.arxiv_2403_15596.spinOrbitalSpinParity`,
  `Papers.arxiv_2403_15596.spinOrbitalSpatialIdx_and_spinParity_inj`,
  `Papers.arxiv_2403_15596.spinOrbitalSpatialIdx_val_eq_ceil`,
  `Papers.arxiv_2403_15596.spinOrbital`,
  `Papers.arxiv_2403_15596.spinOrbital_isOrthonormalL2`.
- `\label{eqn:slater}` and Appendix B (lines 1052–1053):
  `Papers.arxiv_2403_15596.slaterDet`,
  `Papers.arxiv_2403_15596.slaterDet_antisymmetric`,
  `Papers.arxiv_2403_15596.elecProdMeasure`,
  `Papers.arxiv_2403_15596.slaterDet_memLp`,
  `Papers.arxiv_2403_15596.slaterDet_integral_eq_zero_of_range_ne`,
  `Papers.arxiv_2403_15596.slaterDet_integral_eq_perm_sign`,
  `Papers.arxiv_2403_15596.slaterDet_integral_self`,
  `Papers.arxiv_2403_15596.slaterDet_isOrthonormalL2`.
- `\label{eqn:CIbasis}` and Appendix B (lines 1053–1056):
  `Papers.arxiv_2403_15596.card_le_choose_of_pairwise_range_ne`,
  `Papers.arxiv_2403_15596.ciBasisFn`,
  `Papers.arxiv_2403_15596.ciBasisFn_memLp`,
  `Papers.arxiv_2403_15596.ciBasisFn_integral_eq`,
  `Papers.arxiv_2403_15596.ciBasisFn_isOrthonormalL2_iff_unitary`,
  `Papers.arxiv_2403_15596.ciBasisFn_spinOrbital_molecularOrbital_isOrthonormalL2`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2403_15596

/-! ### L²-orthonormality and spin basis predicates -/

section Orthonormality

/-- A family `ψ : ι → X → ℂ` is $L^2(\mu)$-orthonormal if every member lies in `MemLp · 2 μ` and
`∫ x, star (ψ i x) * ψ j x ∂μ = if i = j then 1 else 0`. -/
def IsOrthonormalL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [DecidableEq ι] (ψ : ι → X → ℂ) : Prop :=
  (∀ i, MemLp (ψ i) 2 μ) ∧ ∀ i j, ∫ x, star (ψ i x) * ψ j x ∂μ = if i = j then 1 else 0

theorem isOrthonormalL2_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [DecidableEq ι] (ψ : ι → X → ℂ) :
    IsOrthonormalL2 μ ψ =
      ((∀ i, MemLp (ψ i) 2 μ) ∧
        ∀ i j, ∫ x, star (ψ i x) * ψ j x ∂μ = if i = j then 1 else 0) := by
  rfl

@[simp, grind =] theorem isOrthonormalL2_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [DecidableEq ι] (ψ : ι → X → ℂ) :
    IsOrthonormalL2 μ ψ ↔
      (∀ i, MemLp (ψ i) 2 μ) ∧
        ∀ i j, ∫ x, star (ψ i x) * ψ j x ∂μ = if i = j then 1 else 0 := by
  exact Iff.rfl

/-- Product `x ↦ star (f x) * g x` of two `MemLp · 2 μ` functions is integrable. -/
theorem memLp_two_integrable_star_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (f x) * g x) μ :=
  hf.star.integrable_mul hg

theorem IsOrthonormalL2.memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] {ψ : ι → X → ℂ} (hψ : IsOrthonormalL2 μ ψ) (i : ι) :
    MemLp (ψ i) 2 μ := by
  exact hψ.1 i

theorem IsOrthonormalL2.integral_star_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] {ψ : ι → X → ℂ} (hψ : IsOrthonormalL2 μ ψ) (i j : ι) :
    ∫ x, star (ψ i x) * ψ j x ∂μ = if i = j then 1 else 0 := by
  exact hψ.2 i j

theorem IsOrthonormalL2.integral_star_mul_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] {ψ : ι → X → ℂ} (hψ : IsOrthonormalL2 μ ψ) (i : ι) :
    ∫ x, star (ψ i x) * ψ i x ∂μ = 1 := by
  simpa using hψ.integral_star_mul i i

theorem IsOrthonormalL2.integral_star_mul_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] {ψ : ι → X → ℂ} (hψ : IsOrthonormalL2 μ ψ)
    {i j : ι} (hij : i ≠ j) : ∫ x, star (ψ i x) * ψ j x ∂μ = 0 := by
  simpa [hij] using hψ.integral_star_mul i j

theorem IsOrthonormalL2.integrable_conj_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [DecidableEq ι] {ψ : ι → X → ℂ} (hψ : IsOrthonormalL2 μ ψ) (i j : ι) :
    Integrable (fun x ↦ star (ψ i x) * ψ j x) μ :=
  memLp_two_integrable_star_mul (hψ.memLp i) (hψ.memLp j)

/-- A pair of spin functions `(α, β)` on `S` is an orthonormal spin basis with respect to `μS`. -/
def IsSpinBasis {S : Type*} [MeasurableSpace S] (μS : Measure S) (α β : S → ℂ) : Prop :=
  IsOrthonormalL2 μS (fun s : Fin 2 ↦ if s = 0 then α else β)

theorem isSpinBasis_def {S : Type*} [MeasurableSpace S] (μS : Measure S) (α β : S → ℂ) :
    IsSpinBasis μS α β = IsOrthonormalL2 μS (fun s : Fin 2 ↦ if s = 0 then α else β) := by
  rfl

@[simp, grind =] theorem isSpinBasis_iff {S : Type*} [MeasurableSpace S] (μS : Measure S)
    (α β : S → ℂ) :
    IsSpinBasis μS α β ↔
      MemLp α 2 μS ∧ MemLp β 2 μS ∧
        (∫ s, star (α s) * α s ∂μS = 1) ∧ (∫ s, star (β s) * β s ∂μS = 1) ∧
        (∫ s, star (α s) * β s ∂μS = 0) ∧ (∫ s, star (β s) * α s ∂μS = 0) := by
  rw [isSpinBasis_def, isOrthonormalL2_iff]
  constructor
  · intro ⟨hmem, hint⟩
    refine ⟨by simpa using hmem 0, by simpa using hmem 1,
      by simpa using hint 0 0, by simpa using hint 1 1,
      by simpa using hint 0 1, by simpa using hint 1 0⟩
  · intro ⟨hα, hβ, haa, hbb, hab, hba⟩
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · rcases i with ⟨_ | _ | i, hi⟩
      · simpa using hα
      · simpa using hβ
      · omega
    · rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · simpa using haa
      · simpa using hab
      · omega
      · simpa using hba
      · simpa using hbb
      · omega
      · omega
      · omega
      · omega

theorem isSpinBasis_of_orth {S : Type*} [MeasurableSpace S] {μS : Measure S} {α β : S → ℂ}
    (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (haa : ∫ s, star (α s) * α s ∂μS = 1) (hbb : ∫ s, star (β s) * β s ∂μS = 1)
    (hab : ∫ s, star (α s) * β s ∂μS = 0) : IsSpinBasis μS α β := by
  rw [isSpinBasis_iff]
  refine ⟨hα, hβ, haa, hbb, hab, ?_⟩
  have hconj : (fun s ↦ star (β s) * α s) =
      fun s ↦ starRingEnd ℂ (star (α s) * β s) := by
    ext s
    rw [← RCLike.star_def]
    simp [mul_comm]
  rw [hconj, integral_conj, hab, map_zero]

end Orthonormality

/-! ### Definition 1: Molecular orbitals and spin-orbitals -/

section SpinOrbitals

/-- Spatial molecular orbital `φ_j(r) = ∑_k Y_{jk} f_k(r)` built from atomic orbitals `f` and
coefficient matrix `Y` (`eqn:MO`). -/
def molecularOrbital {R : Type*} {K : ℕ} (K₀ : ℕ) (Y : Matrix (Fin K) (Fin K₀) ℂ)
    (f : Fin K₀ → R → ℂ) (j : Fin K) (r : R) : ℂ :=
  ∑ k : Fin K₀, Y j k * f k r

theorem molecularOrbital_def {R : Type*} {K : ℕ} (K₀ : ℕ) (Y : Matrix (Fin K) (Fin K₀) ℂ)
    (f : Fin K₀ → R → ℂ) (j : Fin K) :
    molecularOrbital K₀ Y f j = fun r ↦ ∑ k : Fin K₀, Y j k * f k r := by
  rfl

@[simp, grind =] theorem molecularOrbital_apply {R : Type*} {K : ℕ} (K₀ : ℕ)
    (Y : Matrix (Fin K) (Fin K₀) ℂ) (f : Fin K₀ → R → ℂ) (j : Fin K) (r : R) :
    molecularOrbital K₀ Y f j r = ∑ k : Fin K₀, Y j k * f k r := by
  rfl

private lemma memLp_finset_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℂ} (hg : ∀ k ∈ s, MemLp (g k) 2 μ) :
    MemLp (fun x ↦ ∑ k ∈ s, g k x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [MemLp.zero']
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, g k x) =
        (fun x ↦ g a x) + (fun x ↦ ∑ k ∈ s, g k x) := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Every molecular orbital formed from $L^2(\mu_R)$ atomic orbitals belongs to $L^2(\mu_R)$. -/
theorem molecularOrbital_memLp {R : Type*} [MeasurableSpace R] {μR : Measure R}
    {K : ℕ} (K₀ : ℕ) (Y : Matrix (Fin K) (Fin K₀) ℂ) {f : Fin K₀ → R → ℂ}
    (hf : ∀ k, MemLp (f k) 2 μR) (j : Fin K) :
    MemLp (molecularOrbital K₀ Y f j) 2 μR := by
  rw [molecularOrbital_def]
  exact memLp_finset_sum Finset.univ fun k _ ↦ (hf k).const_mul (Y j k)

/-- Gram matrix of molecular orbitals over an $L^2(\mu_R)$-orthonormal atomic orbital basis. -/
theorem molecularOrbital_integral_eq {R : Type*} [MeasurableSpace R] {μR : Measure R}
    {K : ℕ} (K₀ : ℕ) (Y : Matrix (Fin K) (Fin K₀) ℂ) {f : Fin K₀ → R → ℂ}
    (hf : IsOrthonormalL2 μR f) (i j : Fin K) :
    ∫ r, star (molecularOrbital K₀ Y f i r) * molecularOrbital K₀ Y f j r ∂μR = (Y * Yᴴ) j i := by
  have hterm : ∀ k l : Fin K₀,
      Integrable (fun r ↦ (star (Y i k) * Y j l) * (star (f k r) * f l r)) μR := fun k l ↦
    (hf.integrable_conj_mul k l).const_mul _
  have hexpr : (fun r ↦ star (molecularOrbital K₀ Y f i r) * molecularOrbital K₀ Y f j r) =
      fun r ↦ ∑ k : Fin K₀, ∑ l : Fin K₀,
        (star (Y i k) * Y j l) * (star (f k r) * f l r) := by
    ext r
    simp only [molecularOrbital_apply, star_sum, star_mul']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexpr, integral_finsetSum Finset.univ (fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hterm k l)]
  simp_rw [integral_finsetSum Finset.univ (fun l _ ↦ hterm _ l), integral_const_mul,
    hf.integral_star_mul]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- Molecular orbitals built from an orthonormal atomic basis via a row-orthonormal matrix
`Y * Yᴴ = 1` are $L^2(\mu_R)$-orthonormal. -/
theorem molecularOrbital_isOrthonormalL2 {R : Type*} [MeasurableSpace R] {μR : Measure R}
    {K : ℕ} (K₀ : ℕ) (Y : Matrix (Fin K) (Fin K₀) ℂ) {f : Fin K₀ → R → ℂ}
    (hf : IsOrthonormalL2 μR f) (hY : Y * Yᴴ = 1) :
    IsOrthonormalL2 μR (molecularOrbital K₀ Y f) := by
  refine ⟨molecularOrbital_memLp K₀ Y hf.memLp, fun i j ↦ ?_⟩
  rw [molecularOrbital_integral_eq K₀ Y hf i j, hY, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Molecular orbitals built from an orthonormal atomic basis via a unitary matrix `Y` are
$L^2(\mu_R)$-orthonormal. -/
theorem molecularOrbital_isOrthonormalL2_of_unitary {R : Type*} [MeasurableSpace R]
    {μR : Measure R} {K : ℕ} (Y : Matrix (Fin K) (Fin K) ℂ) {f : Fin K → R → ℂ}
    (hf : IsOrthonormalL2 μR f) (hY : Y ∈ Matrix.unitaryGroup (Fin K) ℂ) :
    IsOrthonormalL2 μR (molecularOrbital K Y f) := by
  refine molecularOrbital_isOrthonormalL2 K Y hf ?_
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hY

/-- Spatial orbital index `k / 2` associated with a 0-indexed spin-orbital `k : Fin (2 * K)`. -/
def spinOrbitalSpatialIdx {K : ℕ} (k : Fin (2 * K)) : Fin K :=
  ⟨k.val / 2, by omega⟩

theorem spinOrbitalSpatialIdx_def {K : ℕ} (k : Fin (2 * K)) :
    spinOrbitalSpatialIdx k = ⟨k.val / 2, by omega⟩ := by
  rfl

@[simp, grind =] theorem spinOrbitalSpatialIdx_val {K : ℕ} (k : Fin (2 * K)) :
    (spinOrbitalSpatialIdx k).val = k.val / 2 := by
  rfl

/-- Spin parity `k % 2` (`0` for spin-up `α`, `1` for spin-down `β`) associated with a 0-indexed
spin-orbital `k : Fin (2 * K)`. -/
def spinOrbitalSpinParity {K : ℕ} (k : Fin (2 * K)) : Fin 2 :=
  ⟨k.val % 2, by omega⟩

theorem spinOrbitalSpinParity_def {K : ℕ} (k : Fin (2 * K)) :
    spinOrbitalSpinParity k = ⟨k.val % 2, by omega⟩ := by
  rfl

@[simp, grind =] theorem spinOrbitalSpinParity_val {K : ℕ} (k : Fin (2 * K)) :
    (spinOrbitalSpinParity k).val = k.val % 2 := by
  rfl

/-- Spin-up orbital index `2 * j` corresponding to 1-indexed `2j - 1` (`eqn:spinorbital`). -/
def spinUpIdx {K : ℕ} (j : Fin K) : Fin (2 * K) :=
  ⟨2 * j.val, by omega⟩

/-- Spin-down orbital index `2 * j + 1` corresponding to 1-indexed `2j` (`eqn:spinorbital`). -/
def spinDownIdx {K : ℕ} (j : Fin K) : Fin (2 * K) :=
  ⟨2 * j.val + 1, by omega⟩

@[simp, grind =] theorem spinOrbitalSpatialIdx_spinUpIdx {K : ℕ} (j : Fin K) :
    spinOrbitalSpatialIdx (spinUpIdx j) = j := by
  ext; simp [spinUpIdx]

@[simp, grind =] theorem spinOrbitalSpinParity_spinUpIdx {K : ℕ} (j : Fin K) :
    spinOrbitalSpinParity (spinUpIdx j) = 0 := by
  ext; simp [spinUpIdx]

@[simp, grind =] theorem spinOrbitalSpatialIdx_spinDownIdx {K : ℕ} (j : Fin K) :
    spinOrbitalSpatialIdx (spinDownIdx j) = j := by
  ext; simp [spinDownIdx]; omega

@[simp, grind =] theorem spinOrbitalSpinParity_spinDownIdx {K : ℕ} (j : Fin K) :
    spinOrbitalSpinParity (spinDownIdx j) = 1 := by
  ext; simp [spinDownIdx]

/-- The pair `(spinOrbitalSpatialIdx, spinOrbitalSpinParity)` uniquely identifies a spin-orbital
index in `Fin (2 * K)`. -/
theorem spinOrbitalSpatialIdx_and_spinParity_inj {K : ℕ} :
    Function.Injective
      (fun k : Fin (2 * K) ↦ (spinOrbitalSpatialIdx k, spinOrbitalSpinParity k)) := by
  intro k l hkl
  have hdiv : k.val / 2 = l.val / 2 := congrArg (fun p ↦ p.1.val) hkl
  have hmod : k.val % 2 = l.val % 2 := congrArg (fun p ↦ p.2.val) hkl
  ext
  omega

/-- Equivalence between 1-indexed ceiling `⌈(k + 1) / 2⌉ - 1` (`eqn:radred`, `eqn:Btrace`)
and 0-indexed `spinOrbitalSpatialIdx k` (`k.val / 2`). -/
theorem spinOrbitalSpatialIdx_val_eq_ceil {K : ℕ} (k : Fin (2 * K)) :
    ((k.val + 1) + 1) / 2 - 1 = (spinOrbitalSpatialIdx k).val := by
  rw [spinOrbitalSpatialIdx_val]
  omega

/-- Spin-orbital `χ_k(r, σ)` on `R × S` constructed from spatial molecular orbitals `φ` and spin
functions `α, β` (`eqn:spinorbital`). -/
def spinOrbital {R S : Type*} {K : ℕ} (φ : Fin K → R → ℂ) (α β : S → ℂ)
    (k : Fin (2 * K)) (x : R × S) : ℂ :=
  φ (spinOrbitalSpatialIdx k) x.1 * if spinOrbitalSpinParity k = 0 then α x.2 else β x.2

theorem spinOrbital_def {R S : Type*} {K : ℕ} (φ : Fin K → R → ℂ) (α β : S → ℂ)
    (k : Fin (2 * K)) :
    spinOrbital φ α β k =
      fun x ↦ φ (spinOrbitalSpatialIdx k) x.1 *
        if spinOrbitalSpinParity k = 0 then α x.2 else β x.2 := by
  rfl

@[simp, grind =] theorem spinOrbital_apply {R S : Type*} {K : ℕ} (φ : Fin K → R → ℂ)
    (α β : S → ℂ) (k : Fin (2 * K)) (x : R × S) :
    spinOrbital φ α β k x =
      φ (spinOrbitalSpatialIdx k) x.1 * if spinOrbitalSpinParity k = 0 then α x.2 else β x.2 := by
  rfl

@[grind =] theorem spinOrbital_spinUpIdx {R S : Type*} {K : ℕ} (φ : Fin K → R → ℂ)
    (α β : S → ℂ) (j : Fin K) (x : R × S) :
    spinOrbital φ α β (spinUpIdx j) x = φ j x.1 * α x.2 := by
  simp

@[grind =] theorem spinOrbital_spinDownIdx {R S : Type*} {K : ℕ} (φ : Fin K → R → ℂ)
    (α β : S → ℂ) (j : Fin K) (x : R × S) :
    spinOrbital φ α β (spinDownIdx j) x = φ j x.1 * β x.2 := by
  simp

/-- Every spin-orbital formed from $L^2(\mu_R)$ spatial orbitals and $L^2(\mu_S)$ spin
functions lies in $L^2(\mu_R \otimes \mu_S)$. -/
theorem spinOrbital_memLp {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : ∀ j, MemLp (φ j) 2 μR) (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (k : Fin (2 * K)) : MemLp (spinOrbital φ α β k) 2 (μR.prod μS) := by
  let spinFn : Fin 2 → S → ℂ := fun p ↦ if p = 0 then α else β
  have hspin : MemLp (spinFn (spinOrbitalSpinParity k)) 2 μS := by
    by_cases hp : spinOrbitalSpinParity k = 0 <;> simp [spinFn, hp, hα, hβ]
  have heq : spinOrbital φ α β k =
      fun x : R × S ↦ φ (spinOrbitalSpatialIdx k) x.1 * spinFn (spinOrbitalSpinParity k) x.2 := by
    ext x
    by_cases hp : spinOrbitalSpinParity k = 0 <;> simp [spinFn, hp]
  rw [heq]
  exact (hφ (spinOrbitalSpatialIdx k)).mul_prod hspin

/-- Spin-orbitals built from $L^2(\mu_R)$-orthonormal spatial molecular orbitals `φ` and
$L^2(\mu_S)$-orthonormal spin functions `α, β` are $L^2(\mu_R \otimes \mu_S)$-orthonormal
(`defn:spinorbitals`). -/
theorem spinOrbital_isOrthonormalL2 {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ)
    (hS : IsOrthonormalL2 μS (fun s : Fin 2 ↦ if s = 0 then α else β)) :
    IsOrthonormalL2 (μR.prod μS) (spinOrbital φ α β) := by
  let spinFn : Fin 2 → S → ℂ := fun p ↦ if p = 0 then α else β
  have hα : MemLp α 2 μS := by simpa using hS.memLp 0
  have hβ : MemLp β 2 μS := by simpa using hS.memLp 1
  refine ⟨spinOrbital_memLp hφ.memLp hα hβ, fun k l ↦ ?_⟩
  have heq : (fun x : R × S ↦ star (spinOrbital φ α β k x) * spinOrbital φ α β l x) =
      fun x : R × S ↦
        (star (φ (spinOrbitalSpatialIdx k) x.1) * φ (spinOrbitalSpatialIdx l) x.1) *
          (star (spinFn (spinOrbitalSpinParity k) x.2) *
            spinFn (spinOrbitalSpinParity l) x.2) := by
    ext x
    have hk : (if spinOrbitalSpinParity k = 0 then α x.2 else β x.2) =
        spinFn (spinOrbitalSpinParity k) x.2 := by
      by_cases hp : spinOrbitalSpinParity k = 0 <;> simp [spinFn, hp]
    have hl : (if spinOrbitalSpinParity l = 0 then α x.2 else β x.2) =
        spinFn (spinOrbitalSpinParity l) x.2 := by
      by_cases hp : spinOrbitalSpinParity l = 0 <;> simp [spinFn, hp]
    rw [spinOrbital_apply, spinOrbital_apply, hk, hl, star_mul']
    ring
  rw [heq, integral_prod_mul
    (fun r ↦ star (φ (spinOrbitalSpatialIdx k) r) * φ (spinOrbitalSpatialIdx l) r)
    (fun s ↦ star (spinFn (spinOrbitalSpinParity k) s) * spinFn (spinOrbitalSpinParity l) s),
    hφ.integral_star_mul, hS.integral_star_mul]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hpair : ¬ (spinOrbitalSpatialIdx k = spinOrbitalSpatialIdx l ∧
        spinOrbitalSpinParity k = spinOrbitalSpinParity l) := by
      intro ⟨hi, hp⟩
      exact hkl (spinOrbitalSpatialIdx_and_spinParity_inj (Prod.ext hi hp))
    by_cases hi : spinOrbitalSpatialIdx k = spinOrbitalSpatialIdx l
    · have hp : spinOrbitalSpinParity k ≠ spinOrbitalSpinParity l := fun hp ↦ hpair ⟨hi, hp⟩
      simp [hkl, hi, hp]
    · simp [hkl, hi]

/-- Spin-orbitals built from an $L^2(\mu_R)$-orthonormal spatial basis and an `IsSpinBasis`
pair `(α, β)` are $L^2(\mu_R \otimes \mu_S)$-orthonormal. -/
theorem spinOrbital_isOrthonormalL2_of_isSpinBasis {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β) :
    IsOrthonormalL2 (μR.prod μS) (spinOrbital φ α β) := by
  rw [isSpinBasis_def] at hS
  exact spinOrbital_isOrthonormalL2 hφ hS

end SpinOrbitals

/-! ### Definition 2: Slater determinants and $N$-electron product orthonormality -/

section SlaterDeterminants

/-- Antisymmetric $N$-electron Slater determinant built from spin-orbitals `χ` and spin-orbital
combination `i : Fin N ↪ Fin (2 * K)` (`eqn:slater`). -/
noncomputable def slaterDet {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K))
    (X : Fin N → R × S) : ℂ :=
  ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
    Matrix.det (Matrix.of fun e₁ e₂ ↦ χ (i e₂) (X e₁))

theorem slaterDet_def {R S : Type*} {N K : ℕ} (χ : Fin (2 * K) → (R × S) → ℂ)
    (i : Fin N ↪ Fin (2 * K)) :
    slaterDet χ i = fun X ↦
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
        Matrix.det (Matrix.of fun e₁ e₂ ↦ χ (i e₂) (X e₁)) := by
  rfl

@[simp, grind =] theorem slaterDet_apply {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K)) (X : Fin N → R × S) :
    slaterDet χ i X =
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
        Matrix.det (Matrix.of fun e₁ e₂ ↦ χ (i e₂) (X e₁)) := by
  rfl

/-- Leibniz expansion of a Slater determinant grouped by electron coordinate `X e`. -/
theorem slaterDet_eq_sum {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K)) (X : Fin N → R × S) :
    slaterDet χ i X =
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e) := by
  rw [slaterDet_apply]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Units.smul_def]

/-- Permuting electron coordinates multiplies a Slater determinant by the permutation sign. -/
theorem slaterDet_permute {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K))
    (σ : Equiv.Perm (Fin N)) (X : Fin N → R × S) :
    slaterDet χ i (X ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * slaterDet χ i X := by
  rw [slaterDet_apply, slaterDet_apply]
  have hsub : (Matrix.of fun e₁ e₂ ↦ χ (i e₂) ((X ∘ σ) e₁)) =
      (Matrix.of fun e₁ e₂ ↦ χ (i e₂) (X e₁)).submatrix σ id := by rfl
  rw [hsub, Matrix.det_permute]
  ring

/-- Permuting the spin-orbital labels multiplies a Slater determinant by the permutation sign. -/
theorem slaterDet_comp_perm {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K))
    (σ : Equiv.Perm (Fin N)) (X : Fin N → R × S) :
    slaterDet χ (σ.toEmbedding.trans i) X = ((Equiv.Perm.sign σ : ℤ) : ℂ) * slaterDet χ i X := by
  rw [slaterDet_apply, slaterDet_apply]
  have hsub : (Matrix.of fun e₁ e₂ ↦ χ ((σ.toEmbedding.trans i) e₂) (X e₁)) =
      (Matrix.of fun e₁ e₂ ↦ χ (i e₂) (X e₁)).submatrix id σ := by rfl
  rw [hsub, Matrix.det_permute']
  ring

/-- Antisymmetry of Slater determinants under swapping two distinct electrons (`eqn:slater`). -/
theorem slaterDet_antisymmetric {R S : Type*} {N K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i : Fin N ↪ Fin (2 * K))
    {e₁ e₂ : Fin N} (he : e₁ ≠ e₂) (X : Fin N → R × S) :
    slaterDet χ i (X ∘ Equiv.swap e₁ e₂) = -slaterDet χ i X := by
  rw [slaterDet_permute, Equiv.Perm.sign_swap he]
  simp

/-- $N$-electron product measure `Measure.pi (fun _ ↦ μR.prod μS)` on `Fin N → R × S`. -/
noncomputable def elecProdMeasure {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) (N : ℕ) : Measure (Fin N → R × S) :=
  Measure.pi (fun _ : Fin N ↦ μR.prod μS)

theorem elecProdMeasure_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) (N : ℕ) :
    elecProdMeasure μR μS N = Measure.pi (fun _ : Fin N ↦ μR.prod μS) := by
  rfl

theorem sigmaFinite_elecProdMeasure {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) [SigmaFinite μR] [SigmaFinite μS] (N : ℕ) :
    SigmaFinite (elecProdMeasure μR μS N) := by
  rw [elecProdMeasure_def]
  infer_instance

private lemma memLp_two_fintype_prod_eval {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SigmaFinite ν] {N : ℕ} {f : Fin N → X → ℂ} (hf : ∀ e, MemLp (f e) 2 ν) :
    MemLp (fun Y : Fin N → X ↦ ∏ e : Fin N, f e (Y e)) 2 (Measure.pi (fun _ ↦ ν)) := by
  have hae : ∀ e : Fin N, AEStronglyMeasurable (fun Y : Fin N → X ↦ f e (Y e))
      (Measure.pi (fun _ ↦ ν)) := fun e ↦
    (hf e).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ ν) e)
  have hprod_ae' : AEStronglyMeasurable
      (∏ e : Fin N, fun Y : Fin N → X ↦ f e (Y e)) (Measure.pi (fun _ ↦ ν)) :=
    Finset.aestronglyMeasurable_prod Finset.univ fun e _ ↦ hae e
  have hprod_ae : AEStronglyMeasurable (fun Y : Fin N → X ↦ ∏ e : Fin N, f e (Y e))
      (Measure.pi (fun _ ↦ ν)) := by
    convert hprod_ae' using 1
    ext Y
    simp
  rw [memLp_two_iff_integrable_sq_norm hprod_ae]
  have hnorm_sq : (fun Y : Fin N → X ↦ ‖∏ e : Fin N, f e (Y e)‖ ^ 2) =
      fun Y : Fin N → X ↦ ∏ e : Fin N, ‖f e (Y e)‖ ^ 2 := by
    ext Y
    rw [norm_prod, ← Finset.prod_pow]
  rw [hnorm_sq]
  exact Integrable.fintype_prod (f := fun e x ↦ ‖f e x‖ ^ 2) fun e ↦
    (memLp_two_iff_integrable_sq_norm (hf e).aestronglyMeasurable).mp (hf e)

/-- Every Slater determinant formed from $L^2(\mu_R \otimes \mu_S)$ spin-orbitals belongs to
$L^2$ of the $N$-electron product measure `elecProdMeasure μR μS N`. -/
theorem slaterDet_memLp {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : ∀ k, MemLp (χ k) 2 (μR.prod μS))
    (i : Fin N ↪ Fin (2 * K)) :
    MemLp (slaterDet χ i) 2 (elecProdMeasure μR μS N) := by
  have hsum : slaterDet χ i = fun X ↦
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e) := by
    ext X
    exact slaterDet_eq_sum χ i X
  rw [elecProdMeasure_def, hsum]
  refine MemLp.const_mul ?_ _
  refine memLp_finset_sum Finset.univ fun σ _ ↦ MemLp.const_mul ?_ _
  exact memLp_two_fintype_prod_eval fun e ↦ hχ (i (σ e))

private lemma slaterDet_integral_eq_sum {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    (i i' : Fin N ↪ Fin (2 * K)) :
    ∫ X, star (slaterDet χ i X) * slaterDet χ i' X ∂elecProdMeasure μR μS N =
      ((Nat.factorial N : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ e : Fin N, (if i (σ e) = i' (τ e) then (1 : ℂ) else 0) := by
  have hnorm : ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) = ((Nat.factorial N : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := by
    intro r
    exact Complex.ext (by simp) (by simp)
  have hstar : star ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) := by
    rw [star_inv₀, hstar_real]
  have hexpand : (fun X ↦ star (slaterDet χ i X) * slaterDet χ i' X) = fun X ↦
      ((Nat.factorial N : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ e : Fin N, (star (χ (i (σ e)) (X e)) * χ (i' (τ e)) (X e)) := by
    ext X
    rw [slaterDet_eq_sum, slaterDet_eq_sum, star_mul', hstar, star_sum]
    have hcoeff : ∀ σ τ : Equiv.Perm (Fin N),
        star (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e)) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ e : Fin N, χ (i' (τ e)) (X e)) =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ e : Fin N, (star (χ (i (σ e)) (X e)) * χ (i' (τ e)) (X e)) := by
      intro σ τ
      have hs : star ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
        hstar_real ((Equiv.Perm.sign σ : ℤ) : ℝ)
      calc star (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ e : Fin N, χ (i' (τ e)) (X e))
          = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ((∏ e : Fin N, star (χ (i (σ e)) (X e))) *
                (∏ e : Fin N, χ (i' (τ e)) (X e))) := by
              rw [star_mul', hs, star_prod]; ring
        _ = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ e : Fin N, (star (χ (i (σ e)) (X e)) * χ (i' (τ e)) (X e)) := by
              rw [← Finset.prod_mul_distrib]
    calc (((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
            ∑ σ : Equiv.Perm (Fin N),
              star (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e))) *
          (((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
            ∑ τ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ e : Fin N, χ (i' (τ e)) (X e))
        = ((Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹ *
            (Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹) *
            ((∑ σ : Equiv.Perm (Fin N),
                star (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ e : Fin N, χ (i (σ e)) (X e))) *
              (∑ τ : Equiv.Perm (Fin N),
                ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ e : Fin N, χ (i' (τ e)) (X e))) := by ring
      _ = ((Nat.factorial N : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ e : Fin N, (star (χ (i (σ e)) (X e)) * χ (i' (τ e)) (X e)) := by
            rw [hnorm, Finset.sum_mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ hcoeff σ τ
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin N),
      Integrable (fun X : Fin N → R × S ↦
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ e : Fin N, (star (χ (i (σ e)) (X e)) * χ (i' (τ e)) (X e)))
        (elecProdMeasure μR μS N) := by
    intro σ τ
    rw [elecProdMeasure_def]
    refine Integrable.const_mul ?_ _
    exact Integrable.fintype_prod fun e ↦ hχ.integrable_conj_mul (i (σ e)) (i' (τ e))
  rw [hexpand, integral_const_mul,
    integral_finsetSum Finset.univ (fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
      hint_prod σ τ)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun τ _ ↦ hint_prod σ τ)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_const_mul, elecProdMeasure_def,
    integral_fintype_prod_eq_prod (fun e x ↦ star (χ (i (σ e)) x) * χ (i' (τ e)) x)]
  congr 1
  exact Finset.prod_congr rfl fun e _ ↦ hχ.integral_star_mul _ _

/-- Two Slater determinants indexed by combinations with distinct spin-orbital sets are orthogonal
in $L^2(\text{elecProdMeasure})$ (Appendix B). -/
theorem slaterDet_integral_eq_zero_of_range_ne {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    {i i' : Fin N ↪ Fin (2 * K)} (hne : Set.range i ≠ Set.range i') :
    ∫ X, star (slaterDet χ i X) * slaterDet χ i' X ∂elecProdMeasure μR μS N = 0 := by
  rw [slaterDet_integral_eq_sum hχ i i']
  suffices hzero : ∀ σ τ : Equiv.Perm (Fin N),
      ∏ e : Fin N, (if i (σ e) = i' (τ e) then (1 : ℂ) else 0) = 0 by
    simp [hzero]
  intro σ τ
  by_contra hprod
  have hall : ∀ e : Fin N, i (σ e) = i' (τ e) := by
    intro e
    by_contra he
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]))
  apply hne
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨τ (σ.symm e), ?_⟩
    simpa using (hall (σ.symm e)).symm
  · rintro ⟨e, rfl⟩
    refine ⟨σ (τ.symm e), ?_⟩
    simpa using hall (τ.symm e)

/-- Inner product of two Slater determinants whose spin-orbital tuples differ by a permutation `σ`
equals the sign of `σ` (Appendix B). -/
theorem slaterDet_integral_eq_perm_sign {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    {i i' : Fin N ↪ Fin (2 * K)} {ρ : Equiv.Perm (Fin N)} (hρ : ⇑i' = i ∘ ρ) :
    ∫ X, star (slaterDet χ i X) * slaterDet χ i' X ∂elecProdMeasure μR μS N =
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  rw [slaterDet_integral_eq_sum hχ i i']
  have hprod_ite : ∀ σ τ : Equiv.Perm (Fin N),
      (∏ e : Fin N, if i (σ e) = i' (τ e) then (1 : ℂ) else 0) =
        if σ = ρ * τ then 1 else 0 := by
    intro σ τ
    by_cases hst : σ = ρ * τ
    · subst hst
      simp [hρ, Equiv.Perm.mul_apply]
    · simp only [hst, ↓reduceIte]
      have hex : ∃ e : Fin N, σ e ≠ (ρ * τ) e := by
        by_contra h
        push Not at h
        exact hst (Equiv.Perm.ext h)
      obtain ⟨e, he⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      have hine : i (σ e) ≠ i' (τ e) := by
        rw [hρ, Function.comp_apply]
        exact fun h ↦ he (i.injective h)
      simp [hine]
  have hsum : (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ e : Fin N, (if i (σ e) = i' (τ e) then (1 : ℂ) else 0)) =
      (Nat.factorial N : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
    calc (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ e : Fin N, (if i (σ e) = i' (τ e) then (1 : ℂ) else 0))
        = ∑ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
            if σ = ρ * τ then
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hprod_ite]
          split_ifs <;> simp
      _ = ∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
          simp
      _ = ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc, hsq, mul_one]
      _ = (Nat.factorial N : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
          simp [Fintype.card_perm]
  rw [hsum]
  have hfac : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Every Slater determinant built from $L^2$-orthonormal spin-orbitals has unit $L^2$-norm
(Appendix B). -/
theorem slaterDet_integral_self {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    (i : Fin N ↪ Fin (2 * K)) :
    ∫ X, star (slaterDet χ i X) * slaterDet χ i X ∂elecProdMeasure μR μS N = 1 := by
  simpa using slaterDet_integral_eq_perm_sign hχ (i' := i) (ρ := 1) rfl

/-- Any family of Slater determinants with pairwise distinct spin-orbital combinations forms an
$L^2(\text{elecProdMeasure})$-orthonormal set (Appendix B). -/
theorem slaterDet_isOrthonormalL2 {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q')) :
    IsOrthonormalL2 (elecProdMeasure μR μS N) (fun q ↦ slaterDet χ (ι q)) := by
  refine ⟨fun q ↦ slaterDet_memLp hχ.memLp (ι q), fun q q' ↦ ?_⟩
  by_cases hqq' : q = q'
  · subst hqq'
    simp only [↓reduceIte]
    exact slaterDet_integral_self hχ (ι q)
  · simp only [hqq', ↓reduceIte]
    exact slaterDet_integral_eq_zero_of_range_ne hχ (hι q q' hqq')

end SlaterDeterminants

/-! ### Definition 3: CI basis functions and unitary equivalence -/

section CIBasis

/-- Combinatorial upper bound `N_C ≤ (2 * K).choose N` for any family of `N`-electron
spin-orbital combinations with pairwise distinct ranges (`eqn:CIbasis`). -/
theorem card_le_choose_of_pairwise_range_ne {N K N_C : ℕ}
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q')) :
    N_C ≤ (2 * K).choose N := by
  let f : Fin N_C → (Finset.univ : Finset (Fin (2 * K))).powersetCard N := fun q ↦
    ⟨Finset.univ.map (ι q), Finset.mem_powersetCard_univ.mpr (by simp)⟩
  have hinj : Function.Injective f := by
    intro q q' hqq'
    by_contra hne
    apply hι q q' hne
    have hset : Finset.univ.map (ι q) = Finset.univ.map (ι q') := congrArg Subtype.val hqq'
    have hcoe := congrArg (fun s : Finset (Fin (2 * K)) ↦ (s : Set (Fin (2 * K)))) hset
    simpa [Finset.coe_map, Finset.coe_univ, Set.image_univ] using hcoe
  calc N_C = Fintype.card (Fin N_C) := (Fintype.card_fin N_C).symm
    _ ≤ Fintype.card ((Finset.univ : Finset (Fin (2 * K))).powersetCard N) :=
        Fintype.card_le_of_injective f hinj
    _ = (2 * K).choose N := by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Configuration interaction (CI) basis wave function `Ψ_a^CI = ∑_q C_{aq} ψ^{SL}_{i(q)}`
(`eqn:CIbasis`). -/
noncomputable def ciBasisFn {R S : Type*} {N K N_C : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (ι : Fin N_C → (Fin N ↪ Fin (2 * K)))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (a : Fin N_C) (X : Fin N → R × S) : ℂ :=
  ∑ q : Fin N_C, C a q * slaterDet χ (ι q) X

theorem ciBasisFn_def {R S : Type*} {N K N_C : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (ι : Fin N_C → (Fin N ↪ Fin (2 * K)))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (a : Fin N_C) :
    ciBasisFn χ ι C a = fun X ↦ ∑ q : Fin N_C, C a q * slaterDet χ (ι q) X := by
  rfl

@[simp, grind =] theorem ciBasisFn_apply {R S : Type*} {N K N_C : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (ι : Fin N_C → (Fin N ↪ Fin (2 * K)))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (a : Fin N_C) (X : Fin N → R × S) :
    ciBasisFn χ ι C a X = ∑ q : Fin N_C, C a q * slaterDet χ (ι q) X := by
  rfl

/-- Every CI basis function built from $L^2(\mu_R \otimes \mu_S)$ spin-orbitals belongs to
$L^2(\text{elecProdMeasure})$. -/
theorem ciBasisFn_memLp {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : ∀ k, MemLp (χ k) 2 (μR.prod μS))
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ) (a : Fin N_C) :
    MemLp (ciBasisFn χ ι C a) 2 (elecProdMeasure μR μS N) := by
  rw [ciBasisFn_def]
  exact memLp_finset_sum Finset.univ fun q _ ↦ (slaterDet_memLp hχ (ι q)).const_mul (C a q)

/-- Exact $L^2$ inner product of CI basis functions: `⟨Ψ_a^CI, Ψ_b^CI⟩ = (C * Cᴴ)_{b,a}`
(Appendix B, line 1054). -/
theorem ciBasisFn_integral_eq {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (a b : Fin N_C) :
    ∫ X, star (ciBasisFn χ ι C a X) * ciBasisFn χ ι C b X ∂elecProdMeasure μR μS N =
      (C * Cᴴ) b a := by
  have hSL : IsOrthonormalL2 (elecProdMeasure μR μS N) (fun q ↦ slaterDet χ (ι q)) :=
    slaterDet_isOrthonormalL2 hχ hι
  have hterm : ∀ q q' : Fin N_C,
      Integrable (fun X ↦ (star (C a q) * C b q') *
        (star (slaterDet χ (ι q) X) * slaterDet χ (ι q') X))
        (elecProdMeasure μR μS N) := fun q q' ↦
    (hSL.integrable_conj_mul q q').const_mul _
  have hexpr : (fun X ↦ star (ciBasisFn χ ι C a X) * ciBasisFn χ ι C b X) =
      fun X ↦ ∑ q : Fin N_C, ∑ q' : Fin N_C,
        (star (C a q) * C b q') * (star (slaterDet χ (ι q) X) * slaterDet χ (ι q') X) := by
    ext X
    simp only [ciBasisFn_apply, star_sum, star_mul']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    ring
  rw [hexpr, integral_finsetSum Finset.univ (fun q _ ↦
    integrable_finsetSum Finset.univ fun q' _ ↦ hterm q q')]
  simp_rw [integral_finsetSum Finset.univ (fun q' _ ↦ hterm _ q'), integral_const_mul,
    hSL.integral_star_mul]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- The CI basis functions `{Ψ_a^CI}_{a=0}^{N_C - 1}` are
$L^2(\text{elecProdMeasure})$-orthonormal if and only if the CI coefficient matrix `C` is
unitary (Appendix B, lines 1053–1056). -/
theorem ciBasisFn_isOrthonormalL2_iff_unitary {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ} (hχ : IsOrthonormalL2 (μR.prod μS) χ)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) :
    IsOrthonormalL2 (elecProdMeasure μR μS N) (ciBasisFn χ ι C) ↔
      C ∈ Matrix.unitaryGroup (Fin N_C) ℂ := by
  rw [isOrthonormalL2_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  constructor
  · intro ⟨_, hint⟩
    ext b a
    rw [← ciBasisFn_integral_eq hχ hι C a b, hint a b, Matrix.one_apply]
    by_cases hba : b = a <;> simp [hba, eq_comm]
  · intro hC
    refine ⟨ciBasisFn_memLp hχ.memLp ι C, fun a b ↦ ?_⟩
    rw [ciBasisFn_integral_eq hχ hι C a b, hC, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]

/-- End-to-end CI basis orthonormality combining Definitions 1–3 (`eqn:MO`, `eqn:spinorbital`,
`eqn:slater`, `eqn:CIbasis`) and Appendix B: orthonormal atomic orbitals `f`, row-orthonormal
molecular orbital coefficients `Y`, orthonormal spin basis `(α, β)`, distinct Slater
combinations `ι`, and a unitary CI coefficient matrix `C` yield an $L^2$-orthonormal CI basis. -/
theorem ciBasisFn_spinOrbital_molecularOrbital_isOrthonormalL2 {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K K₀ N_C : ℕ} {f : Fin K₀ → R → ℂ} (hf : IsOrthonormalL2 μR f)
    {Y : Matrix (Fin K) (Fin K₀) ℂ} (hY : Y * Yᴴ = 1) {α β : S → ℂ}
    (hS : IsSpinBasis μS α β) {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ) :
    IsOrthonormalL2 (elecProdMeasure μR μS N)
      (ciBasisFn (spinOrbital (molecularOrbital K₀ Y f) α β) ι C) := by
  have hφ : IsOrthonormalL2 μR (molecularOrbital K₀ Y f) :=
    molecularOrbital_isOrthonormalL2 K₀ Y hf hY
  have hχ : IsOrthonormalL2 (μR.prod μS) (spinOrbital (molecularOrbital K₀ Y f) α β) :=
    spinOrbital_isOrthonormalL2_of_isSpinBasis hφ hS
  exact (ciBasisFn_isOrthonormalL2_iff_unitary hχ hι C).mpr hC

end CIBasis

end Papers.arxiv_2403_15596
