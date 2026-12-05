module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Papers.arxiv_2408_16108.CenteredMod
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Volume, Gram–Schmidt Duality, LLL Bounds, and Deterministic Lemma 4.3

This module formalizes Section 2.1–2.3 and the deterministic core of Lemma 4.3 (`lem:main-bound`)
of Joux and Węgrzycki (`arXiv:2408.16108`), building directly on Mathlib's `gramSchmidt` and
`LinearMap.BilinForm.dualSubmodule`, and `CslibFrontier`'s `Cslib.Algorithms.LatticeReduction`.

## Main definitions

* `Papers.arxiv_2408_16108.basisMatrix` and `Papers.arxiv_2408_16108.basisVol`: the row
  matrix and Gram–Schmidt volume `∏ᵢ ‖bᵢ*‖` of a full-rank basis `b : Fin n → ℝⁿ`.
* `Papers.arxiv_2408_16108.dualBasis` and `Papers.arxiv_2408_16108.revDualBasis`: the dual
  basis `(B⁻¹)ᵀ` and reversed dual basis `Rev((B⁻¹)ᵀ)` (`main.tex:582-596`).
* `Papers.arxiv_2408_16108.IsLLLReduced` and `Papers.arxiv_2408_16108.impliedGamma`:
  `(δ, μ)`-LLL reduction and implied parameter `γ_LLL = 1 / √(δ - μ²)` (`main.tex:612-629`).

## Main results

* `Papers.arxiv_2408_16108.basisVol_eq_abs_det` and
  `Papers.arxiv_2408_16108.basisVol_eq_of_span_eq`: volume equals `|det B|` and is basis
  invariant.
* `Papers.arxiv_2408_16108.span_revDualBasis_eq_dualSubmodule`: the reversed dual basis spans
  the inner-product dual lattice `L†`.
* `Papers.arxiv_2408_16108.norm_gramSchmidt_mul_norm_gramSchmidt_revDualBasis`: Gram–Schmidt
  duality `‖bᵢ*‖ · ‖d*_{n-1-i}‖ = 1` (`main.tex:589`) and `Vol(L) · Vol(L†) = 1`
  (`main.tex:584`).
* `Papers.arxiv_2408_16108.IsLLLReduced.gso_step`: Lovász chain inequality `ineq:LLL3`
  (`main.tex:627`), plus direct bridge from `Cslib.Algorithms.LatticeReduction.IsReduced`.
* `Papers.arxiv_2408_16108.lem_main_bound_det`: deterministic Lemma 4.3 (`main.tex:1038-1069`).
-/

public section

namespace Papers.arxiv_2408_16108

open InnerProductSpace Matrix Cslib.Algorithms.LatticeReduction

/-! ### Basis matrix and Gram–Schmidt volume -/

/-- The `n × n` matrix whose `i`-th row is `b i`. -/
noncomputable def basisMatrix {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ b i j

/-- Entrywise evaluation of `basisMatrix`. -/
@[simp]
theorem basisMatrix_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    basisMatrix b i j = b i j := by
  simp [basisMatrix]

/-- Gram–Schmidt volume `∏ᵢ ‖bᵢ*‖` of a family `b : Fin n → E` (`main.tex:534`). -/
noncomputable def basisVol {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin n → E) : ℝ :=
  ∏ i : Fin n, ‖gramSchmidt ℝ b i‖

/-- `basisVol` is nonnegative. -/
theorem basisVol_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin n → E) : 0 ≤ basisVol b :=
  Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- `basisVol` is strictly positive whenever every Gram–Schmidt vector has positive norm. -/
theorem basisVol_pos_of_pos {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin n → E} (hpos : ∀ i : Fin n, 0 < ‖gramSchmidt ℝ b i‖) : 0 < basisVol b :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- Splitting `basisVol b` at any index `k : Fin n` into the prefix `i < k` and suffix `i ≥ k`. -/
theorem basisVol_eq_prod_Iio_mul_Ici {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (k : Fin n) :
    basisVol b =
      (∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖) *
        (∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖) := by
  unfold basisVol
  have hunion : Finset.Iio k ∪ Finset.Ici k = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge i k
  have hdisj : Disjoint (Finset.Iio k) (Finset.Ici k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact not_lt_of_ge (Finset.mem_Ici.mp hi2) (Finset.mem_Iio.mp hi1)
  rw [← Finset.prod_union hdisj, hunion]

/-- `basisVol` is strictly positive for a linearly independent family. -/
theorem basisVol_pos {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin n → E} (hb : LinearIndependent ℝ b) : 0 < basisVol b :=
  basisVol_pos_of_pos fun i ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero i hb)

/-- The Gram matrix of `b : Fin n → ℝⁿ` equals `B * Bᵀ`. -/
theorem gram_eq_basisMatrix_mul_transpose {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix.gram ℝ b = basisMatrix b * (basisMatrix b)ᵀ := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, basisMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `Vol(b) = |det(B)|` for any family `b : Fin n → ℝⁿ` (`main.tex:534-537`). -/
theorem basisVol_eq_abs_det {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    basisVol b = |(basisMatrix b).det| := by
  have hdet := InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ) b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hsq : (basisVol b) ^ 2 = ((basisMatrix b).det) ^ 2 := by
    rw [basisVol, ← Finset.prod_pow, ← hdet,
      gram_eq_basisMatrix_mul_transpose, Matrix.det_mul, Matrix.det_transpose, sq]
  have h1 : Real.sqrt ((basisVol b) ^ 2) = Real.sqrt (((basisMatrix b).det) ^ 2) :=
    congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (basisVol_nonneg b), Real.sqrt_sq_eq_abs] at h1

/-- Linear independence of `b : Fin n → ℝⁿ` is equivalent to `(basisMatrix b).det ≠ 0`. -/
theorem linearIndependent_iff_det_basisMatrix_ne_zero {n : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ b ↔ (basisMatrix b).det ≠ 0 := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
    gram_eq_basisMatrix_mul_transpose, Matrix.det_mul, Matrix.det_transpose]
  simp

/-- Volume invariance (`main.tex:536-537`): any two linearly independent bases spanning the same
`ℤ`-lattice in `ℝⁿ` have the same volume. -/
theorem basisVol_eq_of_span_eq {n : ℕ} {b c : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (_hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range c)) :
    basisVol b = basisVol c := by
  have hex_c : ∀ i : Fin n, ∃ u : Fin n → ℤ, ∑ k : Fin n, u k • b k = c i := by
    intro i
    have hmem : c i ∈ Submodule.span ℤ (Set.range b) := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  have hex_b : ∀ i : Fin n, ∃ v : Fin n → ℤ, ∑ k : Fin n, v k • c k = b i := by
    intro i
    have hmem : b i ∈ Submodule.span ℤ (Set.range c) := hspan.symm ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  choose U hU using hex_c
  choose V hV using hex_b
  let Umat : Matrix (Fin n) (Fin n) ℤ := Matrix.of U
  let Vmat : Matrix (Fin n) (Fin n) ℤ := Matrix.of V
  have hUc : Umat.map (Int.castRingHom ℝ) * basisMatrix b = basisMatrix c := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast, Umat, Matrix.of_apply,
      basisMatrix_apply]
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (hU i)
    simpa [zsmul_eq_mul] using hi
  have hVb : Vmat.map (Int.castRingHom ℝ) * basisMatrix c = basisMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast, Vmat, Matrix.of_apply,
      basisMatrix_apply]
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (hV i)
    simpa [zsmul_eq_mul] using hi
  have hdet_b : (basisMatrix b).det ≠ 0 :=
    (linearIndependent_iff_det_basisMatrix_ne_zero b).mp hb
  have hdet_c : (basisMatrix c).det = (Umat.det : ℝ) * (basisMatrix b).det := by
    rw [← hUc, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
  have hdet_prod : ((Vmat.det * Umat.det : ℤ) : ℝ) = 1 := by
    have h1 : (basisMatrix b).det = (Vmat.det : ℝ) * (basisMatrix c).det := by
      rw [← hVb, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
    rw [hdet_c] at h1
    have h2 : ((Vmat.det : ℝ) * (Umat.det : ℝ)) * (basisMatrix b).det =
        1 * (basisMatrix b).det := by linarith
    have h3 := mul_right_cancel₀ hdet_b h2
    simpa [Int.cast_mul] using h3
  have hint_prod : Vmat.det * Umat.det = 1 := Int.cast_injective (α := ℝ) (by simpa using hdet_prod)
  have hUabs : |Umat.det| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hint_prod with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [basisVol_eq_abs_det, basisVol_eq_abs_det, hdet_c, abs_mul]
  have hUabsR : |(Umat.det : ℝ)| = 1 := by exact_mod_cast hUabs
  rw [hUabsR, one_mul]

/-! ### Dual basis and reversed dual basis (`main.tex:546-597`) -/

/-- The dual basis `B† = (B⁻¹)ᵀ` of a full-rank basis `b : Fin n → ℝⁿ`, whose rows satisfy
`⟨bᵢ, dⱼ⟩ = δᵢⱼ` (`main.tex:582`). -/
noncomputable def dualBasis {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ WithLp.toLp 2 fun j ↦ ((basisMatrix b)⁻¹)ᵀ i j

/-- The reversed dual basis `D† = Rev((B⁻¹)ᵀ)` of `b` (`main.tex:595`). -/
noncomputable def revDualBasis {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ dualBasis b (Fin.rev i)

/-- Coordinate evaluation of `dualBasis`. -/
@[simp]
theorem dualBasis_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    dualBasis b i j = (basisMatrix b)⁻¹ j i := by
  simp [dualBasis]

/-- Biorthogonality `⟨bᵢ, (dualBasis b)ⱼ⟩ = δᵢⱼ` for linearly independent `b`. -/
theorem inner_dualBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (i j : Fin n) :
    inner ℝ (b i) (dualBasis b j) = if i = j then 1 else 0 := by
  have hunit : IsUnit (basisMatrix b).det :=
    isUnit_iff_ne_zero.mpr ((linearIndependent_iff_det_basisMatrix_ne_zero b).mp hb)
  have hmul : basisMatrix b * (basisMatrix b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hmul
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ← hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Biorthogonality for the reversed dual basis: `⟨bᵢ, (revDualBasis b)ₖ⟩ = δ_{i, rev k}`. -/
theorem inner_revDualBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (i k : Fin n) :
    inner ℝ (b i) (revDualBasis b k) = if i = Fin.rev k then 1 else 0 :=
  inner_dualBasis hb i (Fin.rev k)

/-- `dualBasis b` is linearly independent over `ℝ`. -/
theorem linearIndependent_dualBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) : LinearIndependent ℝ (dualBasis b) := by
  rw [linearIndependent_iff_det_basisMatrix_ne_zero]
  have hmat : basisMatrix (dualBasis b) = ((basisMatrix b)⁻¹)ᵀ := by
    ext i j; simp
  rw [hmat, Matrix.det_transpose]
  have hunit : IsUnit (basisMatrix b).det :=
    isUnit_iff_ne_zero.mpr ((linearIndependent_iff_det_basisMatrix_ne_zero b).mp hb)
  have hmul : (basisMatrix b).det * ((basisMatrix b)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]
  intro h0
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

/-- `revDualBasis b` is linearly independent over `ℝ`. -/
theorem linearIndependent_revDualBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) : LinearIndependent ℝ (revDualBasis b) :=
  (linearIndependent_dualBasis hb).comp Fin.rev Fin.rev_injective

/-- `dualBasis b` spans the inner-product dual lattice `L†` (`main.tex:580-583`). -/
theorem span_dualBasis_eq_dualSubmodule {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) :
    Submodule.span ℤ (Set.range (dualBasis b)) =
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (Submodule.span ℤ (Set.range b)) := by
  ext y
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro hy x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hy hx
    rcases hy with ⟨c, rfl⟩
    rcases hx with ⟨a, rfl⟩
    refine ⟨∑ i : Fin n, a i * c i, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one, innerₗ_apply_apply,
      sum_inner, inner_sum]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_comm, inner_dualBasis hb i i]
      simp only [↓reduceIte, mul_one, mul_comm]
    · intro j _ hji
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_comm, inner_dualBasis hb j i]
      simp only [hji, ↓reduceIte, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro hy
    have hcoeff : ∀ i : Fin n, ∃ c : ℤ, inner ℝ (b i) y = (c : ℝ) := by
      intro i
      obtain ⟨c, hc⟩ := hy (b i) (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one,
        innerₗ_apply_apply] at hc
      exact ⟨c, by rw [real_inner_comm, ← hc]⟩
    choose c hc using hcoeff
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb]; simp)
    have horth : ∀ i : Fin n, inner ℝ (b i) (∑ j : Fin n, c j • dualBasis b j - y) = 0 := by
      intro i
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ j : Fin n, inner ℝ (b i) (c j • dualBasis b j) = (c i : ℝ) := by
        rw [Finset.sum_eq_single i]
        · rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_dualBasis hb i i]
          simp only [↓reduceIte, mul_one]
        · intro j _ hji
          rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_dualBasis hb i j]
          simp only [hji.symm, ↓reduceIte, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hc i, sub_self]
    have hzero : ∀ v : EuclideanSpace ℝ (Fin n),
        inner ℝ v (∑ j : Fin n, c j • dualBasis b j - y) = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range b) := by rw [hspan]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨t, rfl⟩
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, horth i, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero _))

/-- `revDualBasis b` spans the inner-product dual lattice `L†` (`main.tex:585`). -/
theorem span_revDualBasis_eq_dualSubmodule {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) :
    Submodule.span ℤ (Set.range (revDualBasis b)) =
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (Submodule.span ℤ (Set.range b)) := by
  have hrange : Set.range (revDualBasis b) = Set.range (dualBasis b) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.rev i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.rev i, by simp [revDualBasis]⟩
  rw [hrange, span_dualBasis_eq_dualSubmodule hb]

/-! ### Gram–Schmidt duality (`main.tex:584-591`) -/

/-- Exact GSO duality vector identity: the `rev i`-th GSO vector of `revDualBasis b` is
`(1 / ‖bᵢ*‖²) • bᵢ*`. -/
theorem gramSchmidt_revDualBasis_eq {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (i : Fin n) :
    gramSchmidt ℝ (revDualBasis b) (Fin.rev i) =
      (1 / ‖gramSchmidt ℝ b i‖ ^ 2) • gramSchmidt ℝ b i := by
  let d := revDualBasis b
  let k := Fin.rev i
  let u := gramSchmidt ℝ b i
  let v := gramSchmidt ℝ d k
  have hu0 : u ≠ 0 := gramSchmidt_ne_zero i hb
  have hunorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have horth_bd : ∀ (j m : Fin n), j ≤ i → m < k → inner ℝ (b j) (d m) = 0 := by
    intro j m hji hmk
    have hne : j ≠ Fin.rev m := by
      intro heq
      have hrev : i < Fin.rev m := by
        have := Fin.rev_lt_rev.mpr hmk
        simpa [k] using this
      exact not_lt_of_ge hji (heq ▸ hrev)
    rw [inner_revDualBasis hb j m]
    simp only [hne, ↓reduceIte]
  -- `u` lies in `span ℝ (b '' Iic i)` and `v` lies in `span ℝ (d '' Iic k)`.
  have hu_mem : u ∈ Submodule.span ℝ (b '' Set.Iic i) := gramSchmidt_mem_span ℝ b (le_refl i)
  have hv_mem : v ∈ Submodule.span ℝ (d '' Set.Iic k) := gramSchmidt_mem_span ℝ d (le_refl k)
  have hbi_sub : b i - u ∈ Submodule.span ℝ (b '' Set.Iio i) := by
    simpa [u] using neg_mem (gramSchmidt_sub_mem_span_Iio ℝ b i)
  have hdk_sub : d k - v ∈ Submodule.span ℝ (d '' Set.Iio k) := by
    simpa [v] using neg_mem (gramSchmidt_sub_mem_span_Iio ℝ d k)
  -- Check `inner (b j) v = 0` for `j < i`.
  have hbj_v : ∀ j : Fin n, j < i → inner ℝ (b j) v = 0 := by
    intro j hji
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv_mem
    rintro _ ⟨m, hm, rfl⟩
    have hne : j ≠ Fin.rev m := by
      intro heq
      have hge : i ≤ Fin.rev m := by
        have := Fin.rev_le_rev.mpr hm
        simpa [k] using this
      exact not_lt_of_ge hge (heq ▸ hji)
    rw [inner_revDualBasis hb j m]
    simp only [hne, ↓reduceIte]
  -- Check `inner (d m) u = 0` for `m < k`.
  have hdm_u : ∀ m : Fin n, m < k → inner ℝ (d m) u = 0 := by
    intro m hmk
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu_mem
    rintro _ ⟨j, hj, rfl⟩
    rw [real_inner_comm, horth_bd j m hj hmk]
  -- Check `inner (b i) v = 1`.
  have hbi_v : inner ℝ (b i) v = 1 := by
    have hdk_bi : inner ℝ (b i) (d k - v) = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hdk_sub
      rintro _ ⟨m, hm, rfl⟩
      exact horth_bd i m le_rfl hm
    rw [inner_sub_right] at hdk_bi
    have h1 : inner ℝ (b i) (d k) = 1 := by
      rw [inner_revDualBasis hb i k, Fin.rev_rev]
      simp only [↓reduceIte]
    linarith
  -- Check `inner (b i) u = ‖u‖ ^ 2`.
  have hbi_u : inner ℝ (b i) u = ‖u‖ ^ 2 := by
    have hsub0 : inner ℝ (b i - u) u = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hbi_sub
      rintro _ ⟨j, hj, rfl⟩
      rw [real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ b hj
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsub0
    linarith
  -- Let `w = v - (1 / ‖u‖²) • u`. Show `w` is orthogonal to `span(b_{≤ i}) ⊔ span(d_{< k}) = ⊤`.
  let w := v - (1 / ‖u‖ ^ 2) • u
  have hw_bj : ∀ j : Fin n, j ≤ i → inner ℝ (b j) w = 0 := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [inner_sub_right, inner_smul_right, hbj_v j hlt, real_inner_comm u (b j),
        gramSchmidt_inv_triangular ℝ b hlt, mul_zero, sub_zero]
    · rw [inner_sub_right, inner_smul_right, hbi_v, hbi_u]
      field_simp [hunorm]
      ring
  have hw_dm : ∀ m : Fin n, m < k → inner ℝ (d m) w = 0 := by
    intro m hmk
    rw [inner_sub_right, inner_smul_right, hdm_u m hmk, mul_zero, sub_zero, real_inner_comm]
    exact gramSchmidt_inv_triangular ℝ d hmk
  -- Show `span(b_{≤ i}) ⊔ span(d_{< k}) = ⊤` by dimension count.
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' Set.Iic i)
  let Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (d '' Set.Iio k)
  have hPQ_orth : ∀ p ∈ P, ∀ q ∈ Q, inner ℝ p q = 0 := by
    intro p hp q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hp
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc ↦ by rw [inner_add_right, ha, hc, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hq
    rintro _ ⟨m, hm, rfl⟩
    exact horth_bd j m hj hm
  have hPQ_disj : Disjoint P Q := by
    rw [Submodule.disjoint_def]
    intro x hxP hxQ
    exact inner_self_eq_zero.mp (hPQ_orth x hxP x hxQ)
  have hdimP : Module.finrank ℝ P = i.val + 1 := by
    have hli : LinearIndependent ℝ (fun j : {j : Fin n // j ≤ i} ↦ b j.1) :=
      hb.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : {j : Fin n // j ≤ i} ↦ b j.1) = b '' Set.Iic i := by
      ext x; simp
    rw [show P = Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≤ i} ↦ b j.1) by
      rw [hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {j : Fin n // j ≤ i} = (Finset.Iic i).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [hcard, Fin.card_Iic]
  have hdimQ : Module.finrank ℝ Q = k.val := by
    have hli : LinearIndependent ℝ (fun m : {m : Fin n // m < k} ↦ d m.1) :=
      (linearIndependent_revDualBasis hb).comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun m : {m : Fin n // m < k} ↦ d m.1) = d '' Set.Iio k := by
      ext x; simp
    rw [show Q = Submodule.span ℝ (Set.range fun m : {m : Fin n // m < k} ↦ d m.1) by
      rw [hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {m : Fin n // m < k} = (Finset.Iio k).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [hcard, Fin.card_Iio]
  have hPQ_top : P ⊔ Q = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have hinf : P ⊓ Q = ⊥ := hPQ_disj.eq_bot
    rw [hinf, finrank_bot, add_zero, hdimP, hdimQ] at hadd
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfin]
    have hkval : k.val = n - 1 - i.val := by simp only [k, Fin.val_rev]; omega
    omega
  have hw_all : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x w = 0 := by
    intro x
    have hx : x ∈ P ⊔ Q := by rw [hPQ_top]; trivial
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨p, hp, q, hq, rfl⟩
    rw [inner_add_left]
    have hp0 : inner ℝ p w = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hp
      rintro _ ⟨j, hj, rfl⟩
      exact hw_bj j hj
    have hq0 : inner ℝ q w = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hq
      rintro _ ⟨m, hm, rfl⟩
      exact hw_dm m hm
    rw [hp0, hq0, add_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hw_all w))

/-- Gram–Schmidt duality (`main.tex:589`): `‖bᵢ*‖ · ‖(D†)_{n-1-i}*‖ = 1` for every `i : Fin n`. -/
theorem norm_gramSchmidt_mul_norm_gramSchmidt_revDualBasis {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) (i : Fin n) :
    ‖gramSchmidt ℝ b i‖ * ‖gramSchmidt ℝ (revDualBasis b) (Fin.rev i)‖ = 1 := by
  have hpos : 0 < ‖gramSchmidt ℝ b i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hb)
  rw [gramSchmidt_revDualBasis_eq hb i, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ‖gramSchmidt ℝ b i‖ ^ 2)]
  field_simp [hpos.ne']

/-- First vector of the reversed dual basis satisfies `‖d₀‖ = ‖b*_{n-1}‖⁻¹` (`main.tex:1120`). -/
theorem norm_revDualBasis_zero_eq_inv_last {n : ℕ} (hn : 0 < n)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) :
    ‖revDualBasis b ⟨0, hn⟩‖ = ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖⁻¹ := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hrev : Fin.rev (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) = ⟨0, hn⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have hprod := norm_gramSchmidt_mul_norm_gramSchmidt_revDualBasis hb ⟨n - 1, Nat.sub_lt hn one_pos⟩
  rw [hrev] at hprod
  have hgs0 : gramSchmidt ℝ (revDualBasis b) ⟨0, hn⟩ = revDualBasis b ⟨0, hn⟩ := by
    rw [gramSchmidt_def]
    have hempty : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by
      ext j
      simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.zero_le j
    rw [hempty, Finset.sum_empty, sub_zero]
  rw [hgs0] at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- Volume duality (`main.tex:584`): `Vol(L) · Vol(L†) = 1`. -/
theorem basisVol_mul_revDualBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) : basisVol b * basisVol (revDualBasis b) = 1 := by
  unfold basisVol
  have hrev : ∏ i : Fin n, ‖gramSchmidt ℝ (revDualBasis b) i‖ =
      ∏ i : Fin n, ‖gramSchmidt ℝ (revDualBasis b) (Fin.rev i)‖ := by
    refine (Fintype.prod_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
      (fun i ↦ ‖gramSchmidt ℝ (revDualBasis b) (Fin.rev i)‖)
      (fun i ↦ ‖gramSchmidt ℝ (revDualBasis b) i‖) (fun _ ↦ rfl)).symm
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ norm_gramSchmidt_mul_norm_gramSchmidt_revDualBasis hb i

/-! ### `(δ, μ)`-LLL reduction and Lovász chain inequality (`main.tex:601-636`) -/

/-- `(δ, μ)`-LLL reduced basis (`main.tex:612-619`). -/
structure IsLLLReduced {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ μ : ℝ) (b : Fin n → E) : Prop where
  /-- Size reduction: `|μᵢₖ| ≤ μ` for all `k < i`. -/
  sizeReduced : ∀ i k : Fin n, k < i → |gramSchmidtCoeff ℝ b i k| ≤ μ
  /-- Lovász condition: `δ ‖bᵢ*‖² ≤ ‖bᵢ₊₁*‖² + μ_{i+1,i}² ‖bᵢ*‖²`. -/
  lovasz : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    δ * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
      ‖gramSchmidt ℝ b j‖ ^ 2 + gramSchmidtCoeff ℝ b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2

/-- Implied LLL parameter `γ_LLL = 1 / √(δ - μ²)` (`main.tex:623-624`). -/
noncomputable def impliedGamma (δ μ : ℝ) : ℝ :=
  1 / Real.sqrt (δ - μ ^ 2)

/-- Formula for `impliedGamma δ μ`. -/
theorem impliedGamma_eq (δ μ : ℝ) : impliedGamma δ μ = 1 / Real.sqrt (δ - μ ^ 2) := by rfl

/-- For `μ² < δ ≤ 1` and `0 ≤ μ`, `impliedGamma δ μ ≥ 1`. -/
theorem one_le_impliedGamma {δ μ : ℝ} (hpos : μ ^ 2 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ impliedGamma δ μ := by
  unfold impliedGamma
  have hsub_pos : 0 < δ - μ ^ 2 := by linarith
  have hsub_le : δ - μ ^ 2 ≤ 1 := by nlinarith [sq_nonneg μ]
  have hsqrt_le : Real.sqrt (δ - μ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hsub_le
  rw [one_le_div (Real.sqrt_pos.mpr hsub_pos)]
  exact hsqrt_le

/-- Direct bridge from `Cslib.Algorithms.LatticeReduction.IsReduced δ b` to
`IsLLLReduced δ (1 / 2) b`. -/
theorem isLLLReduced_of_isReduced {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} {b : Fin n → E} (h : IsReduced δ b) :
    IsLLLReduced δ (1 / 2) b where
  sizeReduced := h.sizeReduced
  lovasz i j hij := by
    have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
    have hex := h.exchange i j hij
    unfold ExchangeCondAt at hex
    rwa [norm_sq_gramSchmidt_add_smul b hlt] at hex

/-- Inequality (2.1) (`ineq:LLL3`, `main.tex:627`): in a `(δ, μ)`-LLL reduced basis with
`μ² < δ`, `‖bᵢ*‖ ≤ γ_LLL · ‖bᵢ₊₁*‖`. -/
theorem IsLLLReduced.gso_step {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ μ : ℝ} {b : Fin n → E} (hb : IsLLLReduced δ μ b) (hpos : μ ^ 2 < δ)
    {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) :
    ‖gramSchmidt ℝ b i‖ ≤ impliedGamma δ μ * ‖gramSchmidt ℝ b j‖ := by
  have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
  have hsize : |gramSchmidtCoeff ℝ b j i| ≤ μ := hb.sizeReduced j i hlt
  have hμsq : gramSchmidtCoeff ℝ b j i ^ 2 ≤ μ ^ 2 := by
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hsize
    nlinarith [sq_abs (gramSchmidtCoeff ℝ b j i), abs_nonneg (gramSchmidtCoeff ℝ b j i)]
  have hlov := hb.lovasz i j hij
  have hsq : (δ - μ ^ 2) * ‖gramSchmidt ℝ b i‖ ^ 2 ≤ ‖gramSchmidt ℝ b j‖ ^ 2 := by
    nlinarith [sq_nonneg ‖gramSchmidt ℝ b i‖, mul_le_mul_of_nonneg_right hμsq
      (sq_nonneg ‖gramSchmidt ℝ b i‖)]
  have hsub_pos : 0 < δ - μ ^ 2 := by linarith
  have hsq' : ‖gramSchmidt ℝ b i‖ ^ 2 ≤ (impliedGamma δ μ * ‖gramSchmidt ℝ b j‖) ^ 2 := by
    rw [mul_pow, impliedGamma, div_pow, one_pow, Real.sq_sqrt hsub_pos.le, one_div_mul_eq_div,
      le_div_iff₀ hsub_pos]
    linarith
  have hγ0 : 0 ≤ impliedGamma δ μ := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have := Real.sqrt_le_sqrt hsq'
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hγ0 (norm_nonneg _))] at this

/-- Iterated GSO chain bound: if `‖bᵢ*‖ ≤ γ ‖bᵢ₊₁*‖` for consecutive indices (`0 ≤ γ`), then
`‖bⱼ*‖ ≤ γ^(i - j) ‖bᵢ*‖` for all `j ≤ i`. -/
theorem gso_chain_of_step {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 ≤ γ) {b : Fin n → E}
    (hstep : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
      ‖gramSchmidt ℝ b i‖ ≤ γ * ‖gramSchmidt ℝ b j‖) :
    ∀ {j i : Fin n}, j ≤ i →
      ‖gramSchmidt ℝ b j‖ ≤ γ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ := by
  intro j i hji
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (i : ℕ) = (j : ℕ) + d := ⟨(i : ℕ) - (j : ℕ), by omega⟩
  have hsub : (i : ℕ) - (j : ℕ) = d := by omega
  rw [hsub]
  induction d generalizing i with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij; simp
  | succ d ih =>
    have hlt : (j : ℕ) + d < n := by omega
    let prev : Fin n := ⟨(j : ℕ) + d, hlt⟩
    have h1 := ih (i := prev) (Fin.mk_le_mk.mpr (by omega)) (by simp [prev]) (by simp [prev])
    have h2 := hstep prev i (by simp [prev]; omega)
    calc
      ‖gramSchmidt ℝ b j‖ ≤ γ ^ d * ‖gramSchmidt ℝ b prev‖ := h1
      _ ≤ γ ^ d * (γ * ‖gramSchmidt ℝ b i‖) := by gcongr
      _ = γ ^ (d + 1) * ‖gramSchmidt ℝ b i‖ := by rw [pow_succ]; ring

private theorem norm_sum_sq_of_pairwise_orth {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Finset ι} {v : ι → E}
    (hv : (s : Set ι).Pairwise fun j k ↦ inner ℝ (v j) (v k) = 0) :
    ‖∑ j ∈ s, v j‖ ^ 2 = ∑ j ∈ s, ‖v j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have horth : inner ℝ (v a) (∑ j ∈ t, v j) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hv (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hj) (fun h ↦ hat (h ▸ hj))
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v a) (∑ j ∈ t, v j) horth
    rw [sq, hsq, ← sq, ← sq]
    congr 1
    exact ih (hv.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))

/-- Size-reduced basis vector length bound (`main.tex:1184-1193`): if `|μᵢⱼ| ≤ μ ≤ 1` and
`‖bₖ*‖ ≤ M` for all `k`, then `‖bᵢ‖ ≤ √n · M` (and hence `‖bᵢ‖ ≤ n · M`). -/
theorem norm_le_sqrt_mul_of_sizeReduced {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ M : ℝ} (hμ1 : μ ≤ 1) (hM : 0 ≤ M) {b : Fin n → E}
    (hsize : ∀ i j : Fin n, j < i → |gramSchmidtCoeff ℝ b i j| ≤ μ)
    (hbound : ∀ k : Fin n, ‖gramSchmidt ℝ b k‖ ≤ M) (i : Fin n) :
    ‖b i‖ ≤ Real.sqrt (n : ℝ) * M := by
  have htri : b i = gramSchmidt ℝ b i +
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j :=
    gramSchmidt_add_sum_coeff (𝕜 := ℝ) b i
  have hsq : ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [htri]
    have horth_sum : inner ℝ (gramSchmidt ℝ b i)
        (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (Finset.mem_Iio.mp hj)),
          mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_sum
    rw [sq, hadd, ← sq, ← sq]
    congr 1
    have hpair : (Finset.Iio i : Set (Fin n)).Pairwise fun j k ↦
        inner ℝ (gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j)
          (gramSchmidtCoeff ℝ b i k • gramSchmidt ℝ b k) = 0 := by
      intro j _ k _ hjk
      rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hjk, mul_zero, mul_zero]
    rw [norm_sum_sq_of_pairwise_orth hpair]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hle_sq : ‖b i‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    rw [hsq]
    have hsum_le :
        ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
          ∑ _j ∈ Finset.Iio i, M ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlt : j < i := Finset.mem_Iio.mp hj
      have hc1 : |gramSchmidtCoeff ℝ b i j| ≤ 1 := (hsize i j hlt).trans hμ1
      have hcsq : gramSchmidtCoeff ℝ b i j ^ 2 ≤ 1 := by
        nlinarith [sq_abs (gramSchmidtCoeff ℝ b i j), abs_nonneg (gramSchmidtCoeff ℝ b i j)]
      have hnsq : ‖gramSchmidt ℝ b j‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2
      calc
        gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
          ≤ 1 * M ^ 2 := mul_le_mul hcsq hnsq (sq_nonneg _) zero_le_one
        _ = M ^ 2 := one_mul _
    have hi_sq : ‖gramSchmidt ℝ b i‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2
    have hcard : ((Finset.Iio i).card : ℝ) + 1 ≤ (n : ℝ) := by
      rw [Fin.card_Iio]
      exact_mod_cast i.isLt
    calc
      ‖gramSchmidt ℝ b i‖ ^ 2 +
          ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
        ≤ M ^ 2 + ∑ _j ∈ Finset.Iio i, M ^ 2 := add_le_add hi_sq hsum_le
      _ = (((Finset.Iio i).card : ℝ) + 1) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (n : ℝ) * M ^ 2 := by gcongr
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM] at hsqrt

/-- Cauchy–Schwarz bound between `ℓ₁` and Euclidean `ℓ₂` norms on `ℤⁿ` (`main.tex:922, 1194`):
`‖v‖₁ ≤ √n · ‖v‖₂`. -/
theorem rowL1Norm_le_sqrt_mul_norm {n : ℕ} (v : Fin n → ℤ) :
    (rowL1Norm v : ℝ) ≤ Real.sqrt (n : ℝ) * ‖intToEuclidean v‖ := by
  have hcs : (∑ j : Fin n, |(v j : ℝ)| * 1) ^ 2 ≤
      (∑ j : Fin n, |(v j : ℝ)| ^ 2) * (∑ _j : Fin n, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |(v j : ℝ)|) (fun _ ↦ (1 : ℝ))
  have hlhs : (∑ j : Fin n, |(v j : ℝ)| * 1) = (rowL1Norm v : ℝ) := by
    rw [rowL1Norm_eq]
    simp
  have hrhs1 : ∑ j : Fin n, |(v j : ℝ)| ^ 2 = ‖intToEuclidean v‖ ^ 2 := by
    rw [norm_sq_intToEuclidean, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, sq]
  have hrhs2 : ∑ _j : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq : (rowL1Norm v : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) * ‖intToEuclidean v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hnonneg1 : (0 : ℝ) ≤ (rowL1Norm v : ℝ) := by exact_mod_cast rowL1Norm_nonneg v
  have hnonneg2 : 0 ≤ Real.sqrt (n : ℝ) * ‖intToEuclidean v‖ := by positivity
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnonneg1, Real.sqrt_sq hnonneg2] at this

/-! ### Deterministic Lemma 4.3 (`lem:main-bound`, `main.tex:1038-1069`) -/

/-- Deterministic core of Lemma 4.3 (`lem:main-bound`, `main.tex:1038-1069`): if `b : Fin n → E`
satisfies the LLL GSO step `‖bᵢ*‖ ≤ γ ‖bᵢ₊₁*‖` (`1 ≤ γ`) and the primal–dual endpoint event
`‖b*_{n-1}‖ ≤ Vol(b)^{1/n} ≤ ‖b*₀‖`, then every GSO vector satisfies
`‖bₖ*‖ ≤ γ^{(n-1)/2} · Vol(b)^{1/n}`. -/
theorem lem_main_bound_det {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 ≤ γ) {b : Fin n → E}
    (hpos : ∀ i : Fin n, 0 < ‖gramSchmidt ℝ b i‖)
    (hstep : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
      ‖gramSchmidt ℝ b i‖ ≤ γ * ‖gramSchmidt ℝ b j‖)
    (hlow : basisVol b ^ ((1 : ℝ) / n) ≤ ‖gramSchmidt ℝ b ⟨0, hn⟩‖)
    (hhigh : ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ ≤ basisVol b ^ ((1 : ℝ) / n))
    (k : Fin n) :
    ‖gramSchmidt ℝ b k‖ ≤ γ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n) := by
  have hγpos : 0 < γ := by linarith
  have hVpos : 0 < basisVol b := Finset.prod_pos fun i _ ↦ hpos i
  have hchain : ∀ {j i : Fin n}, j ≤ i →
      ‖gramSchmidt ℝ b j‖ ≤ γ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ :=
    fun hji ↦ gso_chain_of_step (by linarith) hstep hji
  by_cases hhalf : n - 1 ≤ 2 * (k : ℕ)
  · -- Case 1: `k ≥ (n - 1) / 2` (in 1-based indexing `k ≥ (n + 1) / 2`).
    have hkle : k ≤ ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.mk_le_mk.mpr (by omega)
    have h1 := hchain hkle
    have hexp : ((n - 1 - (k : ℕ) : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hk1 : (k : ℕ) ≤ n - 1 := by omega
      have hcast : ((n - 1 - (k : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_sub hn]
        simp
      have hhalf' : (n : ℝ) - 1 ≤ 2 * (k : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn]
        exact_mod_cast hhalf
      linarith
    calc
      ‖gramSchmidt ℝ b k‖
        ≤ γ ^ (n - 1 - (k : ℕ)) * ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ := h1
      _ ≤ γ ^ (n - 1 - (k : ℕ)) * basisVol b ^ ((1 : ℝ) / n) := by gcongr
      _ = γ ^ ((n - 1 - (k : ℕ) : ℕ) : ℝ) * basisVol b ^ ((1 : ℝ) / n) := by
          rw [Real.rpow_natCast]
      _ ≤ γ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n) := by
          gcongr
  · -- Case 2: `2 * k < n - 1` (in 1-based indexing `k < (n + 1) / 2`).
    push Not at hhalf
    let m : ℕ := n - (k : ℕ)
    have hm_pos : 0 < m := by omega
    -- Product over `i < k` bounded below via `‖b*₀‖ ≤ γ^i ‖b*ᵢ‖`.
    have hprod1 :
        γ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
            (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) ≤
          ∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖ := by
      have hterm : ∀ i ∈ Finset.Iio k,
          γ ^ (-((i : ℕ) : ℝ)) * basisVol b ^ ((1 : ℝ) / n) ≤ ‖gramSchmidt ℝ b i‖ := by
        intro i _
        have h0i : (⟨0, hn⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hci := hchain h0i
        simp only [Nat.sub_zero] at hci
        rw [Real.rpow_neg hγpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hγpos _)]
        exact hlow.trans hci
      have hsum_idx : ∑ i ∈ Finset.Iio k, (i : ℕ) = (k : ℕ) * ((k : ℕ) - 1) / 2 := by
        have hbij : ∑ i ∈ Finset.Iio k, (i : ℕ) = ∑ j ∈ Finset.range (k : ℕ), j := by
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi))
          · intro a _ b _ hab; exact Fin.ext hab
          · intro j hj
            exact ⟨⟨j, (Finset.mem_range.mp hj).trans k.isLt⟩,
              Finset.mem_Iio.mpr (Finset.mem_range.mp hj), rfl⟩
          · intro _ _; rfl
        rw [hbij, Finset.sum_range_id]
      have hprod_le :
          ∏ i ∈ Finset.Iio k, (γ ^ (-((i : ℕ) : ℝ)) * basisVol b ^ ((1 : ℝ) / n)) ≤
            ∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖ := by
        gcongr with i hi
        exact hterm i hi
      rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio,
        ← Real.rpow_sum_of_pos hγpos] at hprod_le
      have hexp_eq :
          (∑ i ∈ Finset.Iio k, -((i : ℕ) : ℝ)) = -(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hsum_idx]
        have heven : 2 ∣ (k : ℕ) * ((k : ℕ) - 1) := Nat.even_mul_pred_self (k : ℕ) |>.two_dvd
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_div_cancel_left q two_pos]
        push_cast
        ring
      rwa [hexp_eq] at hprod_le
    -- Product over `i ≥ k` bounded below via `‖b*ₖ‖ ≤ γ^(i - k) ‖b*ᵢ‖`.
    have hprod2 :
        γ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2) * ‖gramSchmidt ℝ b k‖ ^ m ≤
          ∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖ := by
      have hterm : ∀ i ∈ Finset.Ici k,
          γ ^ (-(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) * ‖gramSchmidt ℝ b k‖ ≤ ‖gramSchmidt ℝ b i‖ := by
        intro i hi
        have hki : k ≤ i := Finset.mem_Ici.mp hi
        have hci := hchain hki
        rw [Real.rpow_neg hγpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hγpos _)]
        exact hci
      have hcard_ici : (Finset.Ici k).card = m := by
        rw [Fin.card_Ici]
      have hsum_idx : ∑ i ∈ Finset.Ici k, ((i : ℕ) - (k : ℕ)) = m * (m - 1) / 2 := by
        have hbij : ∑ i ∈ Finset.Ici k, ((i : ℕ) - (k : ℕ)) = ∑ j ∈ Finset.range m, j := by
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ) - (k : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi
            have := Finset.mem_Ici.mp hi
            rw [Finset.mem_range]; omega
          · intro a ha b hb hab
            have := Finset.mem_Ici.mp ha
            have := Finset.mem_Ici.mp hb
            exact Fin.ext (by omega)
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨⟨(k : ℕ) + j, by omega⟩, Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega)),
              by dsimp only; omega⟩
          · intro _ _; rfl
        rw [hbij, Finset.sum_range_id]
      have hprod_le :
          ∏ i ∈ Finset.Ici k, (γ ^ (-(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) * ‖gramSchmidt ℝ b k‖) ≤
            ∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖ := by
        gcongr with i hi
        exact hterm i hi
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_ici,
        ← Real.rpow_sum_of_pos hγpos] at hprod_le
      have hexp_eq :
          (∑ i ∈ Finset.Ici k, -(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) =
            -(((m - 1) * m : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hsum_idx, mul_comm (m - 1) m]
        have heven : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_div_cancel_left q two_pos]
        push_cast
        ring
      rwa [hexp_eq] at hprod_le
    -- Combine both halves into `Vol(b)`.
    have hsplit : basisVol b =
        (∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖) * (∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖) := by
      unfold basisVol
      have hunion : Finset.Iio k ∪ Finset.Ici k = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ,
          iff_true]; exact lt_or_ge i k
      have hdisj : Disjoint (Finset.Iio k) (Finset.Ici k) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact not_lt_of_ge (Finset.mem_Ici.mp hi2) (Finset.mem_Iio.mp hi1)
      rw [← Finset.prod_union hdisj, hunion]
    have hmul :
        γ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 - (((m - 1) * m : ℕ) : ℝ) / 2) *
          ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m) ≤ basisVol b := by
      have h1 := mul_le_mul hprod1 hprod2 (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc
        γ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 - (((m - 1) * m : ℕ) : ℝ) / 2) *
            ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m)
          = (γ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
              (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ)) *
            (γ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2) * ‖gramSchmidt ℝ b k‖ ^ m) := by
              rw [sub_eq_add_neg, Real.rpow_add hγpos, ← neg_div]
              ring
        _ ≤ (∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖) *
              (∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖) := h1
        _ = basisVol b := hsplit.symm
    -- Key exponent inequality: `k (k - 1) + (m - 1) m ≤ (n - 1) m`.
    have hquad :
        (((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) + (((m - 1) * m : ℕ) : ℝ) ≤
          ((n : ℝ) - 1) * (m : ℝ) := by
      have hnat : (k : ℕ) * ((k : ℕ) - 1) + (m - 1) * m ≤ (n - 1) * m := by
        have hk_le : (k : ℕ) ≤ n - 1 := by omega
        have hm_add : m + (k : ℕ) = n := by omega
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
        · have : m = n := by omega
          simp [hk0, this]
        · have hk1 : 1 ≤ (k : ℕ) := hkpos
          zify [hn, hm_pos, hk_le, hk1] at hhalf hm_add ⊢
          nlinarith
      have hcast : (((k : ℕ) * ((k : ℕ) - 1) + (m - 1) * m : ℕ) : ℝ) ≤ (((n - 1) * m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hrhs : (((n - 1) * m : ℕ) : ℝ) = ((n : ℝ) - 1) * (m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      rw [Nat.cast_add, hrhs] at hcast
      exact hcast
    have hexp_ge :
        -(((n : ℝ) - 1) * (m : ℝ)) / 2 ≤
          -(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 - (((m - 1) * m : ℕ) : ℝ) / 2 := by
      linarith
    have hpow_le :
        γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) *
          ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m) ≤ basisVol b := by
      calc
        γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) *
            ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m)
          ≤ γ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 - (((m - 1) * m : ℕ) : ℝ) / 2) *
              ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m) := by
            gcongr
        _ ≤ basisVol b := hmul
    -- Rewrite `Vol(b) = (Vol(b)^{1/n})^k * (Vol(b)^{1/n})^m` and cancel.
    have hVsplit :
        basisVol b = (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * (basisVol b ^ ((1 : ℝ) / n)) ^ m := by
      rw [← pow_add, show (k : ℕ) + m = n by omega, ← Real.rpow_natCast,
        ← Real.rpow_mul hVpos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    have hstep_m : ‖gramSchmidt ℝ b k‖ ^ m ≤
        (γ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n)) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast (γ ^ _), ← Real.rpow_mul hγpos.le]
      have hpos_k : 0 < (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) := by positivity
      have hpos_g : 0 < γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) := Real.rpow_pos_of_pos hγpos _
      have hmul_g :
          γ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) * γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) = 1 := by
        rw [← Real.rpow_add hγpos]
        have : ((n : ℝ) - 1) / 2 * (m : ℝ) + -(((n : ℝ) - 1) * (m : ℝ)) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have h1 : γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) * ‖gramSchmidt ℝ b k‖ ^ m ≤
          (basisVol b ^ ((1 : ℝ) / n)) ^ m := by
        conv_rhs at hpow_le => rw [hVsplit]
        have : (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) *
            (γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) * ‖gramSchmidt ℝ b k‖ ^ m) ≤
            (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * (basisVol b ^ ((1 : ℝ) / n)) ^ m := by
          linarith
        exact le_of_mul_le_mul_left this hpos_k
      calc
        ‖gramSchmidt ℝ b k‖ ^ m
          = (γ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) * γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
              ‖gramSchmidt ℝ b k‖ ^ m := by rw [hmul_g, one_mul]
        _ = γ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) *
              (γ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) * ‖gramSchmidt ℝ b k‖ ^ m) := by ring
        _ ≤ γ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) * (basisVol b ^ ((1 : ℝ) / n)) ^ m := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm_pos.ne').mp hstep_m

end Papers.arxiv_2408_16108
