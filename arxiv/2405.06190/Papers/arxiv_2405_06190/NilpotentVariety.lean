module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Topology.KrullDimension
public import Papers.arxiv_2405_06190.Defs

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Affine Zariski Variety Structure and Dimension of the Nilpotent Cone

This module formalizes the algebro-geometric structure of the complex nilpotent cone
$\mathcal{P}_d \subset \mathbb{C}^{d \times d}$ from §3.2 of Needham and Shonkwiler,
*Geometric Approaches to Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`),
under standard Lean axioms.

## Main declarations

* `matrixToFun`, `matrixToFun_apply`, `matrixToFun_symm_apply`: canonical linear equivalence
  identifying $d \times d$ matrices over $K$ with coordinate functions `(Fin d × Fin d) → K`.
* `nilpotentVariety`, `nilpotentVariety_def`, `mem_nilpotentVariety_iff`: the complex nilpotent
  cone $\mathcal{P}_d$ in affine coordinate space `(Fin d × Fin d) → ℂ`.
* `isClosed_nilpotentVariety`, `isIrreducible_nilpotentVariety`,
  `topologicalKrullDim_nilpotentVariety`: $\mathcal{P}_d$ is a Zariski-closed, Zariski-irreducible
  affine variety in $\mathbb{C}^{d \times d}$ of complex Krull dimension $d(d - 1)$.

## Source correspondence

* §3.2 (`lem:nilpotent_variety`, `main.tex:589-595`): `nilpotentVariety`,
  `isClosed_nilpotentVariety`, `isIrreducible_nilpotentVariety`,
  `topologicalKrullDim_nilpotentVariety`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped Topology

/-! ### Affine Zariski Variety Structure and Dimension of the Nilpotent Cone -/

section AffineZariskiVariety

/-- Canonical linear equivalence identifying $d \times d$ matrices with coordinate functions
`(Fin d × Fin d) → K`. -/
def matrixToFun (K : Type*) [Semiring K] (d : ℕ) :
    Matrix (Fin d) (Fin d) K ≃ₗ[K] ((Fin d × Fin d) → K) where
  toFun A p := A p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv A := by ext i j; rfl
  right_inv f := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `matrixToFun`. -/
@[simp]
theorem matrixToFun_apply (K : Type*) [Semiring K] (d : ℕ)
    (A : Matrix (Fin d) (Fin d) K) (p : Fin d × Fin d) :
    matrixToFun K d A p = A p.1 p.2 := by rfl

/-- Evaluation of the inverse of `matrixToFun`. -/
@[simp]
theorem matrixToFun_symm_apply (K : Type*) [Semiring K] (d : ℕ)
    (f : (Fin d × Fin d) → K) (i j : Fin d) :
    (matrixToFun K d).symm f i j = f (i, j) := by rfl

/-- The complex nilpotent cone $\mathcal{P}_d$ viewed in coordinate space
`(Fin d × Fin d) → ℂ`. -/
def nilpotentVariety (d : ℕ) : Set ((Fin d × Fin d) → ℂ) :=
  matrixToFun ℂ d '' nilpotentMatrices d

/-- Unfolded definition of `nilpotentVariety` as the coordinate image of `nilpotentMatrices`. -/
theorem nilpotentVariety_def (d : ℕ) :
    nilpotentVariety d = matrixToFun ℂ d '' nilpotentMatrices d := by rfl

/-- Membership characterization for `nilpotentVariety`. -/
@[simp]
theorem mem_nilpotentVariety_iff (d : ℕ) (y : (Fin d × Fin d) → ℂ) :
    y ∈ nilpotentVariety d ↔ IsNilpotent ((matrixToFun ℂ d).symm y) := by
  simp only [nilpotentVariety, Set.mem_image, mem_nilpotentMatrices_iff]
  refine ⟨?_, fun hy ↦ ⟨(matrixToFun ℂ d).symm y, hy, (matrixToFun ℂ d).apply_symm_apply y⟩⟩
  rintro ⟨A, hA, rfl⟩
  simpa using hA

private lemma aeval_mapMatrix_det {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (u : σ → S) (M : Matrix (Fin d) (Fin d) (MvPolynomial σ R)) :
    MvPolynomial.aeval (R := R) u M.det = ((MvPolynomial.aeval u).mapMatrix M).det := by
  rw [AlgHom.mapMatrix_apply]
  exact RingHom.map_det (MvPolynomial.aeval (R := R) u : MvPolynomial σ R →+* S) M

private lemma aeval_mapMatrix_adjugate {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (u : σ → S) (M : Matrix (Fin d) (Fin d) (MvPolynomial σ R)) :
    (MvPolynomial.aeval (R := R) u).mapMatrix M.adjugate =
      ((MvPolynomial.aeval u).mapMatrix M).adjugate := by
  simp only [AlgHom.mapMatrix_apply]
  exact RingHom.map_adjugate (MvPolynomial.aeval (R := R) u : MvPolynomial σ R →+* S) M

private lemma matrix_conj_pow {R : Type*} [Ring R] {d : ℕ}
    (g n h : Matrix (Fin d) (Fin d) R) (hgh : g * h = 1) (hhg : h * g = 1) :
    ∀ k : ℕ, (g * n * h) ^ k = g * n ^ k * h
  | 0 => by rw [pow_zero, pow_zero, Matrix.mul_one, hgh]
  | k + 1 => by
    rw [pow_succ, matrix_conj_pow g n h hgh hhg k, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc h g, hhg, Matrix.one_mul]

private lemma pow_eq_zero_of_not_lt {R : Type*} [CommRing R] {d : ℕ}
    {N : Matrix (Fin d) (Fin d) R} (hN : ∀ i j : Fin d, ¬ i < j → N i j = 0) : N ^ d = 0 := by
  simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (fun i j hij ↦ hN i j (not_lt_of_gt hij)) (fun i ↦ hN i i (lt_irrefl i))

private lemma det_ne_zero_of_mul_star {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hmul : U * star U = 1) : U.det ≠ 0 := fun h0 ↦
  zero_ne_one (by have h1 := congrArg Matrix.det hmul; rwa [Matrix.det_mul, h0, zero_mul,
    Matrix.det_one] at h1)

private lemma exists_unitary_strictUpper {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsNilpotent A) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U ∈ unitaryGroup (Fin d) ℂ ∧
      ∀ i j : Fin d, ¬ i < j → (star U * A * U) i j = 0 := by
  rw [isNilpotent_iff_charpoly_eq_X_pow] at hA
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  refine ⟨U, hU, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le (not_lt.mp hij) with hij_eq | hji
  · have hmem : (star U * A * U) i i ∈ A.charpoly.roots := by
      rw [hroots, Multiset.mem_map]; exact ⟨i, Finset.mem_univ i, rfl⟩
    rw [hA, Polynomial.roots_X_pow, Multiset.nsmul_singleton] at hmem
    rw [hij_eq]; exact Multiset.eq_of_mem_replicate (by simpa [← hij_eq] using hmem)
  · exact hT hji

private abbrev StrictUpperIdx (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private abbrev StrictLowerIdx (d : ℕ) := {p : Fin d × Fin d // p.2 < p.1}

private lemma card_strictLower_sum_strictUpper (d : ℕ) :
    Fintype.card (StrictLowerIdx d ⊕ StrictUpperIdx d) = d * (d - 1) := by
  let f : StrictLowerIdx d ⊕ StrictUpperIdx d ⊕ Fin d ≃ Fin d × Fin d :=
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val fun i ↦ (i, i))
      invFun := fun p ↦ if h₁ : p.2 < p.1 then .inl ⟨p, h₁⟩
        else if h₂ : p.1 < p.2 then .inr (.inl ⟨p, h₂⟩) else .inr (.inr p.1)
      left_inv := by rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩ | i) <;> simp [*, not_lt_of_gt]
      right_inv := by
        rintro ⟨i, j⟩; dsimp; split_ifs with h₁ h₂ <;> simp only [Sum.elim_inl, Sum.elim_inr]
        exact Prod.ext rfl (le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)) }
  have hcard := Fintype.card_congr f
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [Fintype.card_sum]
  cases d with
  | zero => simp
  | succ n =>
    rw [show (n + 1) * (n + 1) = (n + 1) * n + (n + 1) by ring] at hcard
    simp only [Nat.succ_sub_one]; omega

/-- The complex nilpotent cone $\mathcal{P}_d$ is Zariski closed in $\mathbb{C}^{d \times d}$. -/
theorem isClosed_nilpotentVariety (d : ℕ) :
    @IsClosed ((Fin d × Fin d) → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d)) (nilpotentVariety d) := by
  let Xmat := Matrix.mvPolynomialX (Fin d) (Fin d) ℂ
  let I : Ideal (MvPolynomial (Fin d × Fin d) ℂ) :=
    Ideal.span (Set.range fun p : Fin d × Fin d ↦ (Xmat ^ d) p.1 p.2)
  have hzero : MvPolynomial.zeroLocus ℂ I = nilpotentVariety d := by
    ext y
    rw [MvPolynomial.mem_zeroLocus_iff, mem_nilpotentVariety_iff, isNilpotent_iff_pow_eq_zero]
    have hpow (i j : Fin d) :
        MvPolynomial.aeval y ((Xmat ^ d) i j) = (((matrixToFun ℂ d).symm y) ^ d) i j := by
      have hmap : (MvPolynomial.aeval y).mapMatrix Xmat = (matrixToFun ℂ d).symm y :=
        Matrix.mvPolynomialX_mapMatrix_aeval ℂ ((matrixToFun ℂ d).symm y)
      change ((MvPolynomial.aeval y).mapMatrix (Xmat ^ d)) i j = _
      rw [map_pow, hmap]
    refine ⟨fun hy ↦ ?_, fun hy p hp ↦ ?_⟩
    · ext i j; rw [← hpow i j]; exact hy ((Xmat ^ d) i j) (Ideal.subset_span ⟨(i, j), rfl⟩)
    · dsimp only [I] at hp; rw [Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, rfl⟩ := hp; simp only [map_sum, map_mul, hpow]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [hy, Matrix.zero_apply, mul_zero]
  rw [← hzero]; exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus I

/-- The complex nilpotent cone $\mathcal{P}_d$ is Zariski irreducible in
$\mathbb{C}^{d \times d}$. -/
theorem isIrreducible_nilpotentVariety (d : ℕ) :
    @IsIrreducible ((Fin d × Fin d) → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d)) (nilpotentVariety d) := by
  let τ := (Fin d × Fin d) ⊕ StrictUpperIdx d
  let G : Matrix (Fin d) (Fin d) (MvPolynomial τ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (.inl (i, j))
  let N : Matrix (Fin d) (Fin d) (MvPolynomial τ ℂ) :=
    Matrix.of fun i j ↦ if h : i < j then MvPolynomial.X (.inr ⟨(i, j), h⟩) else 0
  let P : (Fin d × Fin d) → MvPolynomial τ ℂ := fun p ↦ (G * N * G.adjugate) p.1 p.2
  let Q : (Fin d × Fin d) → MvPolynomial τ ℂ := fun _ ↦ G.det
  let U : Set (τ → ℂ) := {u | MvPolynomial.aeval u G.det ≠ 0}
  have hU_ne : U.Nonempty := by
    let x₀ : τ → ℂ := Sum.elim (fun p ↦ (1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2) 0
    have hmap : (MvPolynomial.aeval x₀).mapMatrix G = 1 := by ext i j; simp [G, x₀]
    exact ⟨x₀, by change MvPolynomial.aeval x₀ G.det ≠ 0; rw [aeval_mapMatrix_det, hmap,
      Matrix.det_one]; exact one_ne_zero⟩
  have hU_irr := AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty
    (AlgebraicGeometry.isOpen_affineZariski_basicOpen G.det) hU_ne
  let Φ : (τ → ℂ) → ((Fin d × Fin d) → ℂ) :=
    fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)
  have himg_irr := AlgebraicGeometry.isIrreducible_affineZariski_image_rat P Q hU_irr
    fun _ hu _ ↦ hu
  have himg_eq : Φ '' U = nilpotentVariety d := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_nilpotentVariety_iff, isNilpotent_iff_pow_eq_zero]
      let g : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ u (.inl (i, j))
      let n : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.of fun i j ↦ if h : i < j then u (.inr ⟨(i, j), h⟩) else 0
      have hg_map : (MvPolynomial.aeval u).mapMatrix G = g := by ext i j; simp [G, g]
      have hn_map : (MvPolynomial.aeval u).mapMatrix N = n := by
        ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, N, n, Matrix.of_apply]
        split_ifs <;> simp
      have hg_det : g.det ≠ 0 := by
        have hu' : MvPolynomial.aeval u G.det ≠ 0 := hu; rwa [aeval_mapMatrix_det, hg_map] at hu'
      let gu := ((Matrix.isUnit_iff_isUnit_det g).2 (Ne.isUnit hg_det)).unit
      have hinv : (gu⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ).1 = (g.det)⁻¹ • g.adjugate := by
        have h1 : gu.1 * ((g.det)⁻¹ • g.adjugate) = 1 := by
          change g * _ = 1
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hg_det, one_smul]
        rw [← Matrix.one_mul ((g.det)⁻¹ • g.adjugate), ← gu.inv_mul, Matrix.mul_assoc, h1,
          Matrix.mul_one]
      have hΦ_eq : (matrixToFun ℂ d).symm (Φ u) = gu.1 * n * (gu⁻¹).1 := by
        ext i j
        have hP : MvPolynomial.aeval u (P (i, j)) = (g * n * g.adjugate) i j := by
          change ((MvPolynomial.aeval u).mapMatrix (G * N * G.adjugate)) i j = _
          rw [map_mul, map_mul, aeval_mapMatrix_adjugate, hg_map, hn_map]
        have hQ' : MvPolynomial.aeval u (Q (i, j)) = g.det := by
          change MvPolynomial.aeval u G.det = g.det; rw [aeval_mapMatrix_det, hg_map]
        simp only [matrixToFun_symm_apply, Φ, hP, hQ']
        rw [div_eq_mul_inv, mul_comm, hinv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; rfl
      have hn_pow : n ^ d = 0 := pow_eq_zero_of_not_lt fun i j hij ↦ by simp [n, hij]
      rw [hΦ_eq, matrix_conj_pow gu.1 n (gu⁻¹).1 gu.mul_inv gu.inv_mul d, hn_pow,
        Matrix.mul_zero, Matrix.zero_mul]
    · intro y hy
      rw [mem_nilpotentVariety_iff] at hy
      let A := (matrixToFun ℂ d).symm y
      obtain ⟨U_mat, hU_mem, hT_strict⟩ := exists_unitary_strictUpper hy
      let T := star U_mat * A * U_mat
      let u : τ → ℂ := Sum.elim (fun p ↦ U_mat p.1 p.2) (fun idx ↦ T idx.1.1 idx.1.2)
      have hmul : U_mat * star U_mat = 1 := Matrix.mem_unitaryGroup_iff.1 hU_mem
      have hmul' : star U_mat * U_mat = 1 := Matrix.mem_unitaryGroup_iff'.1 hU_mem
      have hU_det : U_mat.det ≠ 0 := det_ne_zero_of_mul_star hmul
      have hU_map : (MvPolynomial.aeval u).mapMatrix G = U_mat := by ext i j; simp [G, u]
      have hT_map : (MvPolynomial.aeval u).mapMatrix N = T := by
        ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, N, Matrix.of_apply]
        split_ifs with h
        · simp [u]
        · exact (map_zero _).trans (hT_strict i j h).symm
      refine ⟨u, by change MvPolynomial.aeval u G.det ≠ 0; rwa [aeval_mapMatrix_det, hU_map], ?_⟩
      have hAT : U_mat * T * star U_mat = A := by
        dsimp only [T]
        rw [← Matrix.mul_assoc U_mat (star U_mat * A), ← Matrix.mul_assoc U_mat (star U_mat),
          hmul, Matrix.one_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
      have hadj : U_mat.adjugate = U_mat.det • star U_mat := by
        have h1 : U_mat * U_mat.adjugate = U_mat * (U_mat.det • star U_mat) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, hmul]
        simpa [← Matrix.mul_assoc, hmul'] using congrArg (star U_mat * ·) h1
      ext ⟨i, j⟩
      have hP : MvPolynomial.aeval u (P (i, j)) = (U_mat * T * U_mat.adjugate) i j := by
        change ((MvPolynomial.aeval u).mapMatrix (G * N * G.adjugate)) i j = _
        rw [map_mul, map_mul, aeval_mapMatrix_adjugate, hU_map, hT_map]
      have hQ' : MvPolynomial.aeval u (Q (i, j)) = U_mat.det := by
        change MvPolynomial.aeval u G.det = U_mat.det; rw [aeval_mapMatrix_det, hU_map]
      simp only [Φ, hP, hQ', hadj, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hAT]
      rw [mul_div_cancel_left₀ _ hU_det]; rfl
  rwa [← himg_eq]

private def strictLowerPoly (d : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (StrictLowerIdx d ⊕ StrictUpperIdx d) ℂ) :=
  Matrix.of fun i j ↦
    if h : j < i then MvPolynomial.X (.inl ⟨(i, j), h⟩) else if i = j then 1 else 0

private def strictUpperPoly (d : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (StrictLowerIdx d ⊕ StrictUpperIdx d) ℂ) :=
  Matrix.of fun i j ↦ if h : i < j then MvPolynomial.X (.inr ⟨(i, j), h⟩) else 0

private lemma strictLowerPoly_unitriangular (d : ℕ) :
    (strictLowerPoly d).BlockUnitriangular (OrderDual.toDual ∘ id) := by
  refine Matrix.blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_
  have hle : i ≤ j := not_lt.mp (by simpa [OrderDual.toDual_lt_toDual] using hij)
  dsimp [strictLowerPoly]
  split_ifs with h₁ h₂
  · omega
  · subst h₂; simp
  · rw [Matrix.one_apply_ne h₂]

private lemma upper_conj_strictlyUpper {K : Type*} [Field K] {d : ℕ}
    {B N : Matrix (Fin d) (Fin d) K} (hB : B.BlockTriangular id)
    (hB_unit : IsUnit B.det) (hN : ∀ i j : Fin d, ¬ i < j → N i j = 0) :
    ∀ i j : Fin d, ¬ i < j → (B * N * B⁻¹) i j = 0 := by
  let _ := B.invertibleOfIsUnitDet hB_unit
  have hBinv : B⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hB
  intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlj : j < l
  · rw [hBinv hlj, mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ ↦ ?_, zero_mul]
    by_cases hik : k < i
    · rw [hB hik, zero_mul]
    · exact (hN k l fun h ↦ hij (lt_of_le_of_lt (not_lt.mp hik)
        (lt_of_lt_of_le h (not_lt.mp hlj)))).symm ▸ mul_zero _

private lemma nilpotentVariety_krullDim_le (d : ℕ) :
    @topologicalKrullDim {y // y ∈ nilpotentVariety d}
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d))) ≤
      ((d * (d - 1) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((Fin d × Fin d) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d)
  let σ := StrictLowerIdx d ⊕ StrictUpperIdx d
  let L_poly := strictLowerPoly d
  let N_poly := strictUpperPoly d
  let P_mat (π : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ) :=
    (π⁻¹.permMatrix (MvPolynomial σ ℂ)) * (L_poly * N_poly * L_poly.adjugate) *
      (π.permMatrix (MvPolynomial σ ℂ))
  let P (π : Equiv.Perm (Fin d)) (p : Fin d × Fin d) : MvPolynomial σ ℂ := P_mat π p.1 p.2
  let Z (π : Equiv.Perm (Fin d)) : Set ((Fin d × Fin d) → ℂ) :=
    MvPolynomial.zariskiClosure ℂ (Set.range fun x j ↦ MvPolynomial.aeval x (P π j))
  have hZ_closed (π : Equiv.Perm (Fin d)) : IsClosed (Z π) := by
    dsimp only [Z]; rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
    exact isClosed_closure
  have hcov : nilpotentVariety d ⊆ ⋃ π : Equiv.Perm (Fin d), Z π := by
    intro y hy; rw [mem_nilpotentVariety_iff] at hy
    let A := (matrixToFun ℂ d).symm y
    obtain ⟨U_mat, hU_mem, hT_strict⟩ := exists_unitary_strictUpper hy
    let T := star U_mat * A * U_mat
    have hmul : U_mat * star U_mat = 1 := Matrix.mem_unitaryGroup_iff.1 hU_mem
    have hU_det : U_mat.det ≠ 0 := det_ne_zero_of_mul_star hmul
    obtain ⟨π, hπ⟩ := Matrix.exists_perm_forall_leading_det_ne_zero U_matᵀ (by simpa using hU_det)
    let M : Matrix (Fin d) (Fin d) ℂ := U_mat.submatrix π id
    have hM_lead (i : Fin d) : IsUnit (M.toSquareBlockProp fun j ↦ j < i).det := by
      let e : Fin i.1 ≃ {j : Fin d // j < i} :=
        ⟨fun k ↦ ⟨⟨k.1, by omega⟩, k.2⟩, fun j ↦ ⟨j.1.1, j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsub : ((M.toSquareBlockProp fun j ↦ j < i).submatrix e e) =
          ((U_matᵀ.submatrix id π).submatrix (Fin.castLE i.2.le) (Fin.castLE i.2.le))ᵀ := rfl
      rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_transpose]
      exact Ne.isUnit (hπ i.1 i.2.le)
    obtain ⟨L, D, U, hL, hD, _, hU, hM_eq⟩ := Matrix.exists_blockLDU M hM_lead
    have hL_det : L.det = 1 := hL.det_eq_one
    have hDU_det : IsUnit (D * U).det := by
      have hM_det : M.det ≠ 0 := by
        rw [Matrix.det_permute π U_mat]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, hU_det]
      have hprod : M.det = L.det * (D * U).det := by rw [hM_eq, Matrix.mul_assoc, Matrix.det_mul]
      rw [hL_det, one_mul] at hprod; exact Ne.isUnit (hprod ▸ hM_det)
    let N' : Matrix (Fin d) (Fin d) ℂ := (D * U) * T * (D * U)⁻¹
    have hN'_strict := upper_conj_strictlyUpper (hD.mul hU.blockTriangular) hDU_det hT_strict
    let x : σ → ℂ := Sum.elim (fun idx ↦ L idx.1.1 idx.1.2) (fun idx ↦ N' idx.1.1 idx.1.2)
    have hL_map : (MvPolynomial.aeval x).mapMatrix L_poly = L := by
      ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, L_poly, strictLowerPoly,
        Matrix.of_apply]
      split_ifs with hij heq
      · simp [x]
      · subst heq; simp [hL.apply_of_eq rfl]
      · exact (map_zero _).trans (hL.blockTriangular (OrderDual.toDual_lt_toDual.mpr
          (lt_of_le_of_ne (not_lt.mp hij) heq))).symm
    have hN_map : (MvPolynomial.aeval x).mapMatrix N_poly = N' := by
      ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, N_poly, strictUpperPoly,
        Matrix.of_apply]
      split_ifs with hij
      · simp [x]
      · exact (map_zero _).trans (hN'_strict i j hij).symm
    have hPU_eq : (π⁻¹.permMatrix ℂ) * M = U_mat := by
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_submatrix]; simp
    have hLadj : L⁻¹ = L.adjugate := by rw [Matrix.inv_def, hL_det, Ring.inverse_one, one_smul]
    have hpm : (π⁻¹.permMatrix ℂ) * (π.permMatrix ℂ) = 1 := by
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    have hDU_eq : U_mat = (π⁻¹.permMatrix ℂ) * L * (D * U) := by
      rw [← hPU_eq, hM_eq, Matrix.mul_assoc, Matrix.mul_assoc]
    have hU_inv : star U_mat = (D * U)⁻¹ * L⁻¹ * (π.permMatrix ℂ) := by
      have hLHS : ((π⁻¹.permMatrix ℂ) * L * (D * U)) *
          ((D * U)⁻¹ * L⁻¹ * (π.permMatrix ℂ)) = 1 := by
        calc ((π⁻¹.permMatrix ℂ) * L * (D * U)) * ((D * U)⁻¹ * L⁻¹ * (π.permMatrix ℂ))
            = (π⁻¹.permMatrix ℂ) * L * ((D * U) * (D * U)⁻¹) * L⁻¹ * (π.permMatrix ℂ) := by
                simp only [Matrix.mul_assoc]
          _ = (π⁻¹.permMatrix ℂ) * (L * L⁻¹) * (π.permMatrix ℂ) := by
                rw [Matrix.mul_nonsing_inv _ hDU_det, Matrix.mul_one,
                  Matrix.mul_assoc (π⁻¹.permMatrix ℂ) L L⁻¹]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ (hL_det ▸ isUnit_one), Matrix.mul_one, hpm]
      rw [(Matrix.inv_eq_right_inv hmul).symm, hDU_eq]; exact Matrix.inv_eq_right_inv hLHS
    have hA_eq : A = (π⁻¹.permMatrix ℂ) * (L * N' * L.adjugate) * (π.permMatrix ℂ) := by
      have hAT : A = U_mat * T * star U_mat := by
        dsimp only [T]
        rw [← Matrix.mul_assoc U_mat (star U_mat * A), ← Matrix.mul_assoc U_mat (star U_mat),
          hmul, Matrix.one_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
      rw [hAT, hU_inv, hDU_eq, ← hLadj]; simp only [N', Matrix.mul_assoc]
    have hP_eval : (fun p ↦ MvPolynomial.aeval x (P π p)) = y := by
      have hpm1 : (MvPolynomial.aeval x).mapMatrix (π⁻¹.permMatrix (MvPolynomial σ ℂ)) =
          π⁻¹.permMatrix ℂ := by ext a b; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      have hpm2 : (MvPolynomial.aeval x).mapMatrix (π.permMatrix (MvPolynomial σ ℂ)) =
          π.permMatrix ℂ := by ext a b; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      have hmat : (MvPolynomial.aeval x).mapMatrix (P_mat π) =
          (π⁻¹.permMatrix ℂ) * (L * N' * L.adjugate) * (π.permMatrix ℂ) := by
        simp only [P_mat, map_mul, aeval_mapMatrix_adjugate, hpm1, hpm2, hL_map, hN_map]
      ext ⟨i, j⟩
      change ((MvPolynomial.aeval x).mapMatrix (P_mat π)) i j = y (i, j)
      rw [hmat, ← hA_eq]; rfl
    exact Set.mem_iUnion.2 ⟨π, (MvPolynomial.zariskiClosure ℂ).le_closure _ ⟨x, hP_eval⟩⟩
  refine (AlgebraicGeometry.topologicalKrullDim_iUnion_le hZ_closed hcov).trans
    (iSup_le fun π ↦ ?_)
  refine (AlgebraicGeometry.topologicalKrullDim_zariskiClosure_range_poly_le (P π)).trans ?_
  rw [Nat.card_eq_fintype_card, card_strictLower_sum_strictUpper]

private lemma nilpotentVariety_krullDim_ge (d : ℕ) :
    ((d * (d - 1) : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {y // y ∈ nilpotentVariety d}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d))) := by
  let _ : TopologicalSpace ((Fin d × Fin d) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d)
  let σ := StrictLowerIdx d ⊕ StrictUpperIdx d
  let L_poly := strictLowerPoly d
  let N_poly := strictUpperPoly d
  have hL_det : L_poly.det = 1 := (strictLowerPoly_unitriangular d).det_eq_one
  have hL_mul_adj : L_poly * L_poly.adjugate = 1 := by rw [Matrix.mul_adjugate, hL_det, one_smul]
  let P_mat : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ) := L_poly * N_poly * L_poly.adjugate
  let P : (Fin d × Fin d) → MvPolynomial σ ℂ := fun p ↦ P_mat p.1 p.2
  let f : (σ → ℂ) → ((Fin d × Fin d) → ℂ) := fun x j ↦ MvPolynomial.aeval x (P j)
  have hf_sub : Set.range f ⊆ nilpotentVariety d := by
    rintro _ ⟨x, rfl⟩
    rw [mem_nilpotentVariety_iff, isNilpotent_iff_pow_eq_zero]
    let L : Matrix (Fin d) (Fin d) ℂ := (MvPolynomial.aeval x).mapMatrix L_poly
    let N : Matrix (Fin d) (Fin d) ℂ := (MvPolynomial.aeval x).mapMatrix N_poly
    have hL_mul : L * L.adjugate = 1 := by
      simpa only [map_mul, map_one, aeval_mapMatrix_adjugate] using
        congrArg (MvPolynomial.aeval x).mapMatrix hL_mul_adj
    have hL_adj_mul : L.adjugate * L = 1 := by
      rw [Matrix.adjugate_mul, ← aeval_mapMatrix_det, hL_det, map_one, one_smul]
    have hN_pow : N ^ d = 0 := pow_eq_zero_of_not_lt fun i j hij ↦ by
      simp [N, N_poly, strictUpperPoly, hij]
    have hf_mat : (matrixToFun ℂ d).symm (f x) = L * N * L.adjugate := by
      ext i j
      change ((MvPolynomial.aeval x).mapMatrix (L_poly * N_poly * L_poly.adjugate)) i j = _
      rw [map_mul, map_mul, aeval_mapMatrix_adjugate]
    rw [hf_mat, matrix_conj_pow L N L.adjugate hL_mul hL_adj_mul d, hN_pow,
      Matrix.mul_zero, Matrix.zero_mul]
  refine le_trans ?_ (AlgebraicGeometry.topologicalKrullDim_subspace_mono hf_sub)
  let N₀ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
  let v : σ → ℂ := Sum.elim (fun _ ↦ 0) (fun idx ↦ N₀ idx.1.1 idx.1.2)
  let idxType := StrictUpperIdx d ⊕ StrictLowerIdx d
  have hcard_idx : Fintype.card idxType = d * (d - 1) := by
    rw [Fintype.card_sum, Nat.add_comm, ← Fintype.card_sum, card_strictLower_sum_strictUpper]
  let eDim : Fin (d * (d - 1)) ≃ idxType :=
    (finCongr hcard_idx.symm).trans (Fintype.equivFin idxType).symm
  let sub1 (idx : StrictLowerIdx d) : Fin d := ⟨idx.1.1.1 - 1, by have := idx.2; omega⟩
  let rEmb : idxType ↪ (Fin d × Fin d) :=
    ⟨Sum.elim (fun idx ↦ idx.1) (fun idx ↦ (sub1 idx, idx.1.2)), by
      rintro (⟨⟨i₁, j₁⟩, h₁⟩ | ⟨⟨a₁, b₁⟩, h₁⟩) (⟨⟨i₂, j₂⟩, h₂⟩ | ⟨⟨a₂, b₂⟩, h₂⟩) heq
      · cases heq; rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, sub1] at heq
        have : (i₁ : ℕ) < j₁ := h₁; have : (b₂ : ℕ) < a₂ := h₂; omega
      · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, sub1] at heq
        have : (b₁ : ℕ) < a₁ := h₁; have : (i₂ : ℕ) < j₂ := h₂; omega
      · simp only [Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, sub1] at heq
        have : (b₁ : ℕ) < a₁ := h₁; have : (b₂ : ℕ) < a₂ := h₂
        have ha : a₁ = a₂ := Fin.ext (by omega); have hb : b₁ = b₂ := Fin.ext heq.2
        subst ha; subst hb; rfl⟩
  let swap : idxType ≃ σ := Equiv.sumComm (StrictUpperIdx d) (StrictLowerIdx d)
  let J_sub : Matrix idxType idxType ℂ := (TauCeti.jacobiMatrixAt P v).submatrix rEmb swap
  have hrEmb_inl (x : StrictUpperIdx d) : rEmb (.inl x) = x.1 := rfl
  have hrEmb_inr (x : StrictLowerIdx d) : rEmb (.inr x) = (sub1 x, x.1.2) := rfl
  have hswap_inl (x : StrictUpperIdx d) : swap (.inl x) = .inr x := rfl
  have hswap_inr (x : StrictLowerIdx d) : swap (.inr x) = .inl x := rfl
  have hJ_entry (x y : idxType) :
      J_sub x y = (TauCeti.jacobiMatrixAt P v *ᵥ
        (Pi.single (swap y) (1 : ℂ) : σ → ℂ)) (rEmb x) := by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]; rfl
  have hJ_mulVec (w : σ → ℂ) (p : Fin d × Fin d) :
      (TauCeti.jacobiMatrixAt P v *ᵥ w) p =
        (if h : p.1 < p.2 then w (.inr ⟨p, h⟩) else 0) +
          (Matrix.of (fun i j ↦ if h : j < i then w (.inl ⟨(i, j), h⟩) else 0) * N₀ -
            N₀ * Matrix.of (fun i j ↦ if h : j < i then w (.inl ⟨(i, j), h⟩) else 0))
            p.1 p.2 := by
    rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
    let inlD : ℂ → TrivSqZeroExt ℂ ℂ := TrivSqZeroExt.inl
    let inrD : ℂ → TrivSqZeroExt ℂ ℂ := TrivSqZeroExt.inr
    let η : σ → TrivSqZeroExt ℂ ℂ := fun s ↦ inlD (v s) + inrD (w s)
    let ΔL : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j ↦ if h : j < i then w (.inl ⟨(i, j), h⟩) else 0
    let ΔN : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j ↦ if h : i < j then w (.inr ⟨(i, j), h⟩) else 0
    have hinl1 : (1 : Matrix (Fin d) (Fin d) ℂ).map inlD = 1 := by
      ext i j <;> by_cases hij : i = j <;> simp [inlD, Matrix.one_apply, hij]
    have hmul_inr (A B : Matrix (Fin d) (Fin d) ℂ) : A.map inrD * B.map inrD = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [inrD]; rw [Matrix.map_apply, Matrix.map_apply, TrivSqZeroExt.inr_mul_inr]
    have hLη : (MvPolynomial.aeval η).mapMatrix L_poly =
        (1 : Matrix (Fin d) (Fin d) (TrivSqZeroExt ℂ ℂ)) + ΔL.map inrD := by
      rw [← hinl1]; refine Matrix.ext fun i j ↦ ?_
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, L_poly, strictLowerPoly,
        Matrix.of_apply, Matrix.add_apply, η, v, ΔL, inlD, inrD]
      split_ifs with h₁ h₂
      · rw [MvPolynomial.aeval_X, Sum.elim_inl, Matrix.one_apply_ne h₁.ne']
      · subst h₂; rw [map_one, Matrix.one_apply_eq, TrivSqZeroExt.inl_one,
          TrivSqZeroExt.inr_zero, add_zero]
      · rw [map_zero, Matrix.one_apply_ne h₂, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero,
          add_zero]
    have hNη : (MvPolynomial.aeval η).mapMatrix N_poly = N₀.map inlD + ΔN.map inrD := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, N_poly, strictUpperPoly,
        Matrix.of_apply, Matrix.add_apply, η, v, ΔN, inlD, inrD]
      split_ifs with h
      · rw [MvPolynomial.aeval_X, Sum.elim_inr]
      · have hne : ¬((i : ℕ) + 1 = (j : ℕ)) := by have : j.1 ≤ i.1 := not_lt.mp h; omega
        simp only [N₀, Matrix.of_apply, hne, ↓reduceIte, map_zero, TrivSqZeroExt.inl_zero ℂ,
          TrivSqZeroExt.inr_zero ℂ, add_zero]
    have hLadjη : (MvPolynomial.aeval η).mapMatrix L_poly.adjugate = 1 - ΔL.map inrD := by
      have hmul := congrArg (MvPolynomial.aeval η).mapMatrix hL_mul_adj
      rw [map_mul, map_one, hLη] at hmul
      have hinvL : (1 - ΔL.map inrD) * (1 + ΔL.map inrD) = 1 := by
        rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hmul_inr]; abel
      have h2 := congrArg ((1 - ΔL.map inrD) * ·) hmul
      rwa [← Matrix.mul_assoc, hinvL, Matrix.one_mul, Matrix.mul_one] at h2
    have hmul_inl_inr (A B : Matrix (Fin d) (Fin d) ℂ) :
        A.map inlD * B.map inrD = (A * B).map inrD := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, inlD, inrD, TrivSqZeroExt.inl_mul_inr,
        TrivSqZeroExt.inr_sum ℂ, smul_eq_mul]
    have hmul_inr_inl (A B : Matrix (Fin d) (Fin d) ℂ) :
        A.map inrD * B.map inlD = (A * B).map inrD := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, inlD, inrD, TrivSqZeroExt.inr_mul_inl,
        TrivSqZeroExt.inr_sum ℂ, op_smul_eq_mul]
    have hPη : (MvPolynomial.aeval η).mapMatrix P_mat =
        N₀.map inlD + (ΔN + ΔL * N₀ - N₀ * ΔL).map inrD := by
      dsimp only [P_mat]
      rw [map_mul, map_mul, hLη, hNη, hLadjη, one_add_mul, mul_add, hmul_inr, add_zero,
        hmul_inr_inl, mul_sub, mul_one, add_mul, add_mul, hmul_inr, add_zero, hmul_inl_inr,
        hmul_inr, add_zero]
      ext i j <;> simp [inlD, inrD]
    change ((MvPolynomial.aeval η).mapMatrix P_mat p.1 p.2).snd = _
    rw [hPη]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, inlD, inrD,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, ΔN, ΔL,
      Matrix.of_apply]
    ring
  have hzero_inr (y₀ : StrictUpperIdx d) :
      Matrix.of (fun i j : Fin d ↦ if h : j < i then
        (Pi.single (.inr y₀) (1 : ℂ) : σ → ℂ) (.inl ⟨(i, j), h⟩) else 0) = 0 := by
    ext i j; by_cases h : j < i <;> simp
  have hsingle_inl (y₀ : StrictLowerIdx d) (r c : Fin d) :
      let Eab : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun row col ↦
        if h : col < row then
          (Pi.single (.inl y₀) (1 : ℂ) : σ → ℂ) (.inl ⟨(row, col), h⟩)
        else 0
      (Eab * N₀) r c = (if r = y₀.1.1 ∧ (y₀.1.2 : ℕ) + 1 = (c : ℕ) then 1 else 0) ∧
        (N₀ * Eab) r c = (if (r : ℕ) + 1 = (y₀.1.1 : ℕ) ∧ c = y₀.1.2 then 1 else 0) := by
    intro Eab
    have hE_eq (row col : Fin d) :
        Eab row col = if row = y₀.1.1 ∧ col = y₀.1.2 then 1 else 0 := by
      dsimp only [Eab, Matrix.of_apply]
      by_cases hrc : row = y₀.1.1 ∧ col = y₀.1.2
      · rcases hrc with ⟨rfl, rfl⟩; simp [y₀.2]
      · split_ifs with hlt
        · rw [Pi.single_eq_of_ne (fun heq ↦ hrc (by cases heq; exact ⟨rfl, rfl⟩))]
        · rfl
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_apply, Finset.sum_eq_single y₀.1.2]
      · simp only [hE_eq, N₀, Matrix.of_apply]
        by_cases hra : r = y₀.1.1 <;> by_cases hbc : (y₀.1.2 : ℕ) + 1 = (c : ℕ) <;> simp_all
      · intro k _ hk; simp [hE_eq, hk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · rw [Matrix.mul_apply, Finset.sum_eq_single y₀.1.1]
      · simp only [hE_eq, N₀, Matrix.of_apply]
        by_cases hra : (r : ℕ) + 1 = (y₀.1.1 : ℕ) <;> by_cases hcb : c = y₀.1.2 <;> simp_all
      · intro k _ hk; simp [hE_eq, hk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  let rk : idxType → ℕ := Sum.elim (fun idx ↦ idx.1.1.1 * d + idx.1.2.1)
    (fun idx ↦ d * d + (d - idx.1.2.1) * d + idx.1.1.1)
  have hqr {q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d) (h : q₁ * d + r₁ = q₂ * d + r₂) :
      q₁ = q₂ ∧ r₁ = r₂ :=
    ⟨by rcases lt_trichotomy q₁ q₂ with _ | hq | _ <;> [nlinarith; exact hq; nlinarith],
      by rcases lt_trichotomy q₁ q₂ with _ | hq | _ <;> [nlinarith; (subst hq; omega); nlinarith]⟩
  have hrk_inj : Function.Injective rk := by
    rintro (⟨⟨i₁, j₁⟩, h₁⟩ | ⟨⟨a₁, b₁⟩, h₁⟩) (⟨⟨i₂, j₂⟩, h₂⟩ | ⟨⟨a₂, b₂⟩, h₂⟩) heq
    · rcases hqr j₁.isLt j₂.isLt heq with ⟨hi, hj⟩
      cases Fin.ext hi; cases Fin.ext hj; rfl
    · simp only [rk, Sum.elim_inl, Sum.elim_inr] at heq
      have : 1 ≤ d - b₂.1 := by omega
      exfalso; nlinarith [i₁.isLt, j₁.isLt, a₂.isLt]
    · simp only [rk, Sum.elim_inl, Sum.elim_inr] at heq
      have : 1 ≤ d - b₁.1 := by omega
      exfalso; nlinarith [i₂.isLt, j₂.isLt, a₁.isLt]
    · simp only [rk, Sum.elim_inr] at heq
      rcases hqr a₁.isLt a₂.isLt (by linarith : (d - b₁.1) * d + a₁.1 = (d - b₂.1) * d + a₂.1)
        with ⟨hb, ha⟩
      cases Fin.ext (by omega : b₁.1 = b₂.1); cases Fin.ext ha; rfl
  have hnot_lt (x₀ : StrictLowerIdx d) : ¬ sub1 x₀ < x₀.1.2 := by
    rw [Fin.lt_def]; have : (x₀.1.2 : ℕ) < x₀.1.1 := x₀.2; simp only [sub1]; omega
  have hJ_diag : ∀ x : idxType, J_sub x x = match x with | .inl _ => 1 | .inr _ => -1 := by
    rintro (x₀ | x₀)
    · rw [hJ_entry, hJ_mulVec, hrEmb_inl, hswap_inl, hzero_inr, Matrix.zero_mul,
        Matrix.mul_zero, sub_self, Matrix.zero_apply, add_zero, dite_eq_left x₀.2,
        Pi.single_eq_same]
    · obtain ⟨h1, h2⟩ := hsingle_inl x₀ (sub1 x₀) x₀.1.2
      rw [hJ_entry, hJ_mulVec, hrEmb_inr, hswap_inr, dite_eq_right (hnot_lt x₀), zero_add,
        Matrix.sub_apply, h1, h2, ite_eq_right (fun ⟨h, _⟩ ↦ by
          have := congrArg Fin.val h; simp only [sub1] at this; have := x₀.2; omega),
        ite_eq_left ⟨by simp only [sub1]; have := x₀.2; omega, rfl⟩]
      norm_num
  have hJ_tri : J_sub.BlockTriangular rk := by
    intro x y hyx
    rcases x with x₀ | x₀
    · rcases y with y₀ | y₀
      · have hne : x₀ ≠ y₀ := fun h ↦ by cases h; exact lt_irrefl _ hyx
        rw [hJ_entry, hJ_mulVec, hrEmb_inl, hswap_inl, hzero_inr, Matrix.zero_mul,
          Matrix.mul_zero, sub_self, Matrix.zero_apply, add_zero, dite_eq_left x₀.2,
          Pi.single_eq_of_ne (fun h ↦ hne (by cases h; rfl))]
      · rcases x₀ with ⟨⟨i, j⟩, hij⟩; rcases y₀ with ⟨⟨a', b'⟩, hba'⟩
        simp only [rk, Sum.elim_inl, Sum.elim_inr] at hyx
        have : i.1 * d + j.1 < d * d := by nlinarith [i.isLt, j.isLt]
        have : 1 ≤ d - b'.1 := by omega
        exfalso; nlinarith [a'.isLt]
    · rcases y with y₀ | y₀
      · clear hyx
        rw [hJ_entry, hJ_mulVec, hrEmb_inr, hswap_inl, hzero_inr, Matrix.zero_mul,
          Matrix.mul_zero, sub_self, Matrix.zero_apply, add_zero, dite_eq_right (hnot_lt x₀)]
      · obtain ⟨h1, h2⟩ := hsingle_inl y₀ (sub1 x₀) x₀.1.2
        rcases x₀ with ⟨⟨a, b⟩, hba⟩; rcases y₀ with ⟨⟨a', b'⟩, hba'⟩
        simp only [rk, Sum.elim_inr] at hyx
        have hble : b.1 ≤ b'.1 := by
          by_contra! hgt
          have hsub : (d - b.1) + 1 ≤ d - b'.1 := by omega
          have : (d - b.1) * d + a.1 < (d - b'.1) * d + a'.1 := by nlinarith [a.isLt]
          omega
        rw [hJ_entry, hJ_mulVec, hrEmb_inr, hswap_inr,
          dite_eq_right (hnot_lt ⟨(a, b), hba⟩), zero_add, Matrix.sub_apply, h1, h2,
          ite_eq_right (by rintro ⟨_, hbc⟩; dsimp only at hbc; omega),
          ite_eq_right (by
            rintro ⟨ha', hb'⟩
            have ha_eq : a = a' := Fin.ext (by
              simp only [sub1] at ha'; have : (b : ℕ) < a := hba; omega)
            subst ha_eq; cases hb'; exact lt_irrefl _ hyx), sub_self]
  have hdet_J : J_sub.det ≠ 0 := by
    rw [hJ_tri.det_eq_prod_diag hrk_inj]
    exact Finset.prod_ne_zero_iff.2 fun x _ ↦ by rw [hJ_diag]; rcases x with _ | _ <;> simp
  have hdet : ((TauCeti.jacobiMatrixAt P v).submatrix (eDim.toEmbedding.trans rEmb)
      (eDim.toEmbedding.trans swap.toEmbedding)).det ≠ 0 := by
    change (J_sub.submatrix eDim eDim).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self eDim J_sub]; exact hdet_J
  let _ : TopologicalSpace (σ → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ σ
  have hlo := AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    P isOpen_univ (Set.mem_univ v) (eDim.toEmbedding.trans rEmb)
    (eDim.toEmbedding.trans swap.toEmbedding) hdet
  rwa [Set.image_univ] at hlo

/-- The complex nilpotent cone $\mathcal{P}_d$ has exact Zariski topological Krull dimension
$d(d - 1)$. -/
theorem topologicalKrullDim_nilpotentVariety (d : ℕ) :
    @topologicalKrullDim {y // y ∈ nilpotentVariety d}
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (Fin d × Fin d))) =
      ((d * (d - 1) : ℕ) : WithBot ℕ∞) :=
  le_antisymm (nilpotentVariety_krullDim_le d) (nilpotentVariety_krullDim_ge d)

end AffineZariskiVariety

end Papers.arxiv_2405_06190
