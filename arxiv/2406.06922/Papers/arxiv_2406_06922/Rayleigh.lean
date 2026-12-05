module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_06922.Defs

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Rayleigh Quotients and Quadratic Forms for $B_\alpha$-Matrices

This module establishes the Hermitian Rayleigh quotient characterizations, extremal unit
eigenvector existence, quadratic-form identities for `bAlphaMatrix`, sorted-eigenvalue uniqueness
from spectrum multisets, and smallest adjacency eigenvalue sign results needed across Sections 3–4.

## Main declarations

- **Hermitian Rayleigh quotients (`Papers.arxiv_2406_06922`)**:
  `eigenvalues₀_neg_eq`, `eigenvalues₀_last_mul_dotProduct_le`,
  `dotProduct_mulVec_le_eigenvalues₀_zero`,
  `mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_zero`,
  `mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_last`,
  `exists_unit_eigenvector_eigenvalues₀_zero`,
  `exists_unit_eigenvector_eigenvalues₀_last`.
- **$B_\alpha$ quadratic forms and spectral helpers (`Papers.arxiv_2406_06922`)**:
  `dotProduct_bAlphaMatrix_mulVec`, `dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap`,
  `dotProduct_bAlphaMatrix_mulVec_le`, `bAlphaEigenvalues_last_mul_dotProduct_le`,
  `bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_zero`,
  `bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_last`,
  `exists_unit_eigenvector_bAlphaEigenvalues_zero`,
  `exists_unit_eigenvector_bAlphaEigenvalues_last`,
  `bAlphaEigenvalues_eq_of_antitone`,
  `adjEigenvalues_last_nonpos`, `adjEigenvalues_last_neg_of_edgeFinset_nonempty`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`:
- Section 3, equation `\label{eq2}`: `dotProduct_bAlphaMatrix_mulVec`.
- Section 3, smallest adjacency eigenvalue sign:
  `adjEigenvalues_last_nonpos`, `adjEigenvalues_last_neg_of_edgeFinset_nonempty`.
- Section 4, equation `\label{FG0}`:
  `dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap`,
  `dotProduct_mulVec_le_eigenvalues₀_zero`, `eigenvalues₀_last_mul_dotProduct_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Polynomial

/-! ### 1. Hermitian Rayleigh Quotient Characterizations -/

section HermitianRayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isHermitian_dotProduct_mulVec_eq_sum_eigenvalues₀ {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (x : V → ℝ) :
    let hS := isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hS.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin (Fintype.card V),
        hA.eigenvalues₀ i * ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 ∧
      ∑ i : Fin (Fintype.card V), ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 = x ⬝ᵥ x := by
  intro hS b
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hinner : RCLike.re (inner ℝ (toEuclideanLin A xL) xL) = x ⬝ᵥ (A *ᵥ x) := by
    simp [xL, PiLp.inner_apply, dotProduct]
  have hnorm : (∑ i : Fin (Fintype.card V), ‖b.repr xL i‖ ^ 2) = x ⬝ᵥ x := by
    have hb := b.sum_sq_norm_inner_right xL
    simp only [← b.repr_apply_apply] at hb
    rw [hb, PiLp.norm_sq_eq_of_L2]
    simp [xL, dotProduct, Real.norm_eq_abs, sq]
  exact ⟨hinner.symm.trans (hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) xL), hnorm⟩

private lemma isHermitian_exists_unit_eigenvector_eigenvalues₀ {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card V)) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.eigenvalues₀ k • v := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hA.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  · have h := hA.mulVec_eigenvectorBasis (e k)
    have heig : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
      simp [IsHermitian.eigenvalues, e]
    rwa [heig] at h

/-- Negating a real Hermitian matrix reverses and negates its decreasingly ordered eigenvalues:
`hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ (Fin.rev i)`. -/
theorem eigenvalues₀_neg_eq {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card V)) :
    hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ (Fin.rev i) := by
  let f : Fin (Fintype.card V) → ℝ := fun k ↦ -hA.eigenvalues₀ (Fin.rev k)
  have hf : Antitone f := fun a b hab ↦
    neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))
  have hchar : (-A).charpoly =
      ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f k)) := by
    have hA_prod : A.charpoly =
        ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ k)) := by
      rw [hA.charpoly_eq]
      exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
        fun _ ↦ rfl
    have hneg_char : (-A).charpoly =
        (-1 : ℝ[X]) ^ Fintype.card V * Polynomial.comp A.charpoly (-Polynomial.X) := by
      rw [Matrix.charpoly, Matrix.charpoly]
      have hmat : (-A).charmatrix =
          -(A.charmatrix.map (Polynomial.compRingHom (-Polynomial.X))) := by
        refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab
          simp [Matrix.charmatrix_apply_eq]
          ring
        · simp [Matrix.charmatrix_apply_ne, hab]
      rw [hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [hneg_char, hA_prod, Polynomial.prod_comp]
    have hpow : (-1 : ℝ[X]) ^ Fintype.card V =
        ∏ _k : Fin (Fintype.card V), (-1 : ℝ[X]) := by
      simp
    rw [hpow, ← Finset.prod_mul_distrib]
    calc
      ∏ k : Fin (Fintype.card V),
          (-1 : ℝ[X]) *
            Polynomial.comp (Polynomial.X - Polynomial.C (hA.eigenvalues₀ k)) (-Polynomial.X)
          = ∏ k : Fin (Fintype.card V),
              (Polynomial.X - Polynomial.C (-hA.eigenvalues₀ k)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
            ring
      _ = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f k)) :=
            Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ by simp [f]
  have hroots : (-A).charpoly.roots = Multiset.map f Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (((-A).charpoly.roots.map RCLike.re).sort (· ≥ ·)) = List.ofFn f := by
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
    simp only [Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn
  exact congrFun (List.ofFn_inj.mp (hA.neg.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)) i

variable [Nonempty V]

/-- **Rayleigh quotient lower bound**: for any real Hermitian matrix `A` on a nonempty finite index
type `V` and any vector `x : V → ℝ`, `λ_n(A) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)`. -/
theorem eigenvalues₀_last_mul_dotProduct_le {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨hspec, hnorm⟩ := isHermitian_dotProduct_mulVec_eq_sum_eigenvalues₀ hA x
  rw [hspec, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt))
      (sq_nonneg _)

/-- **Rayleigh quotient upper bound**: for any real Hermitian matrix `A` on a nonempty finite index
type `V` and any vector `x : V → ℝ`, `x ⬝ᵥ (A *ᵥ x) ≤ λ_1(A) * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_eigenvalues₀_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  obtain ⟨hspec, hnorm⟩ := isHermitian_dotProduct_mulVec_eq_sum_eigenvalues₀ hA x
  rw [hspec, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Fin.zero_le i)) (sq_nonneg _)

/-- If a real vector `x` attains the Rayleigh upper bound
`x ⬝ᵥ (A *ᵥ x) = λ_1(A) * (x ⬝ᵥ x)` for a real Hermitian matrix `A` on a nonempty finite index
type `V`, then `x` is an eigenvector of `A` with eigenvalue `λ_1(A)`. -/
theorem mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_zero {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {x : V → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x)) :
    A *ᵥ x = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x := by
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA
  have hmax : hsymm.maxEigenvalue = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hsymm.maxEigenvalue_eq_eigenvalues₀_zero
  rw [← hmax] at hx ⊢
  exact hsymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct hx

/-- If a real vector `x` attains the Rayleigh lower bound
`x ⬝ᵥ (A *ᵥ x) = λ_n(A) * (x ⬝ᵥ x)` for a real Hermitian matrix `A` on a nonempty finite index
type `V`, then `x` is an eigenvector of `A` with eigenvalue `λ_n(A)`. -/
theorem mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_last {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {x : V → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) =
      hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * (x ⬝ᵥ x)) :
    A *ᵥ x =
      hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x := by
  let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA
  let w : V → ℝ := A *ᵥ x - μ • x
  have hC : 0 ≤ w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w) :=
    sub_nonneg.mpr (eigenvalues₀_last_mul_dotProduct_le hA w)
  let C : ℝ := w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w)
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := fun t ↦ by
    let c : V → ℝ := x + t • w
    have hc : 0 ≤ c ⬝ᵥ (A *ᵥ c) - μ * (c ⬝ᵥ c) :=
      sub_nonneg.mpr (eigenvalues₀_last_mul_dotProduct_le hA c)
    have hsym : x ⬝ᵥ (A *ᵥ w) = (A *ᵥ x) ⬝ᵥ w :=
      hsymm.dotProduct_mulVec_comm.trans (dotProduct_comm w (A *ᵥ x))
    have hw_sq : w ⬝ᵥ w = (A *ᵥ x) ⬝ᵥ w - μ * (x ⬝ᵥ w) := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hexp : c ⬝ᵥ (A *ᵥ c) - μ * (c ⬝ᵥ c) = 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := by
      simp only [c, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        mulVec_add, mulVec_smul, smul_eq_mul]
      rw [hsym, dotProduct_comm w x, dotProduct_comm w (A *ᵥ x),
        show C = w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w) from rfl, hw_sq]
      linear_combination hx
    linarith
  have hww_le : w ⬝ᵥ w ≤ 0 := by
    have ht := hquad (-(w ⬝ᵥ w) / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have hmul : 0 ≤ -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
      have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (C + 1))
      have hne : C + 1 ≠ 0 := hC1.ne'
      have hid : (2 * (-(w ⬝ᵥ w) / (C + 1)) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / (C + 1)) ^ 2 * C) * (C + 1) ^ 2 = -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
        field_simp
        ring
      linarith
    have hsq_nonpos : (w ⬝ᵥ w) ^ 2 ≤ 0 := by nlinarith
    have hsq0 : (w ⬝ᵥ w) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    exact (sq_eq_zero_iff.mp hsq0).le
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w)).mpr hne
    linarith
  exact sub_eq_zero.mp hw0

/-- Every real Hermitian matrix `A` on a nonempty finite index type `V` admits a unit eigenvector
`v ⬝ᵥ v = 1` for its largest eigenvalue `λ_1(A)`. -/
theorem exists_unit_eigenvector_eigenvalues₀_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v :=
  isHermitian_exists_unit_eigenvector_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩

/-- Every real Hermitian matrix `A` on a nonempty finite index type `V` admits a unit eigenvector
`v ⬝ᵥ v = 1` for its smallest eigenvalue `λ_n(A)`. -/
theorem exists_unit_eigenvector_eigenvalues₀_last {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧
      A *ᵥ v = hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • v :=
  isHermitian_exists_unit_eigenvector_eigenvalues₀ hA
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

end HermitianRayleigh

/-! ### 2. Quadratic Forms and Spectral Wrappers for `bAlphaMatrix` -/

section QuadraticForms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quadratic-form identity for `bAlphaMatrix G α` in terms of vertex degrees and edge squared
differences:
$x^T B_\alpha(G) x = \alpha \sum_i d_i x_i^2 + (1 - 2\alpha) \sum_{\{i,j\} \in E(G)} (x_i - x_j)^2$.
-/
theorem dotProduct_bAlphaMatrix_mulVec {R : Type*} [Field R] [CharZero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : R) (x : V → R) :
    x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
      α * (∑ i : V, (G.degree i : R) * x i ^ 2) +
        (1 - 2 * α) * ((∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2) := by
  rw [bAlphaMatrix_eq_lap_add_deg G α, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, add_comm]
  congr 1
  · rw [G.dotProduct_mulVec_degMatrix x]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' R x]

/-- Quadratic-form identity for `bAlphaMatrix G α` in terms of adjacency products and edge squared
differences:
$x^T B_\alpha(G) x = 2\alpha \sum_{\{i,j\} \in E(G)} x_i x_j
  + (1 - \alpha) \sum_{\{i,j\} \in E(G)} (x_i - x_j)^2$. -/
theorem dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap {R : Type*} [Field R] [CharZero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (x : V → R) :
    x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
      α * (∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0) +
        (1 - α) * ((∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2) := by
  rw [bAlphaMatrix_def G α, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    G.dotProduct_mulVec_adjMatrix x x, ← Matrix.toLinearMap₂'_apply',
    G.lapMatrix_toLinearMap₂' R x]

/-- Uniqueness of sorted $B_\alpha$-eigenvalues from an antitone function matching `bAlphaSpectrum`.
-/
theorem bAlphaEigenvalues_eq_of_antitone {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hspec : bAlphaSpectrum G α = Multiset.map f Finset.univ.val) :
    bAlphaEigenvalues G α = f := by
  have hsort : ((bAlphaCharpoly G α).roots.map RCLike.re).sort (· ≥ ·) = List.ofFn f := by
    rw [← bAlphaSpectrum_def, hspec]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn
  rw [bAlphaEigenvalues_def]
  have hsort₀ := (isHermitian_bAlphaMatrix G α).sort_roots_charpoly_eq_eigenvalues₀
  rw [← bAlphaCharpoly_def] at hsort₀
  exact List.ofFn_inj.mp (hsort₀.symm.trans hsort)

variable [Nonempty V]

/-- Rayleigh quotient upper bound for `bAlphaMatrix G α`. -/
theorem dotProduct_bAlphaMatrix_mulVec_le (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (x : V → ℝ) :
    x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) ≤ bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  rw [bAlphaEigenvalues_apply]
  exact dotProduct_mulVec_le_eigenvalues₀_zero (isHermitian_bAlphaMatrix G α) x

/-- Rayleigh quotient lower bound for `bAlphaMatrix G α`. -/
theorem bAlphaEigenvalues_last_mul_dotProduct_le (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (x : V → ℝ) :
    bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (x ⬝ᵥ x) ≤
      x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) := by
  rw [bAlphaEigenvalues_apply]
  exact eigenvalues₀_last_mul_dotProduct_le (isHermitian_bAlphaMatrix G α) x

/-- Equality in the Rayleigh upper bound for `bAlphaMatrix G α` yields an eigenvector for `λ₁`. -/
theorem bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) {x : V → ℝ}
    (hx : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
      bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x)) :
    bAlphaMatrix G α *ᵥ x = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ • x := by
  rw [bAlphaEigenvalues_apply] at hx ⊢
  exact mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_zero (isHermitian_bAlphaMatrix G α) hx

/-- Equality in the Rayleigh lower bound for `bAlphaMatrix G α` yields an eigenvector for `λ_n`. -/
theorem bAlphaMatrix_mulVec_eq_smul_of_dotProduct_eq_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) {x : V → ℝ}
    (hx : x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) =
      bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (x ⬝ᵥ x)) :
    bAlphaMatrix G α *ᵥ x =
      bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x := by
  rw [bAlphaEigenvalues_apply] at hx ⊢
  exact mulVec_eq_smul_of_dotProduct_eq_eigenvalues₀_last (isHermitian_bAlphaMatrix G α) hx

/-- Existence of a unit eigenvector of `bAlphaMatrix G α` for `λ₁(B_\alpha)`. -/
theorem exists_unit_eigenvector_bAlphaEigenvalues_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧
      bAlphaMatrix G α *ᵥ v = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ • v := by
  simpa only [bAlphaEigenvalues_apply] using
    exists_unit_eigenvector_eigenvalues₀_zero (isHermitian_bAlphaMatrix G α)

/-- Existence of a unit eigenvector of `bAlphaMatrix G α` for `λ_n(B_\alpha)`. -/
theorem exists_unit_eigenvector_bAlphaEigenvalues_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧
      bAlphaMatrix G α *ᵥ v =
        bAlphaEigenvalues G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ •
          v := by
  simpa only [bAlphaEigenvalues_apply] using
    exists_unit_eigenvector_eigenvalues₀_last (isHermitian_bAlphaMatrix G α)

/-- On a nonempty finite vertex type, the smallest adjacency eigenvalue `ρ_n(G)` is nonpositive. -/
theorem adjEigenvalues_last_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
  have hle :
      (Fintype.card V : ℝ) *
          G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i := by
    calc (Fintype.card V : ℝ) *
            G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
        = ∑ _i : Fin (Fintype.card V),
            G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
          simp
      _ ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i :=
          Finset.sum_le_sum fun i _ ↦ G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.is_lt)
  rw [hsum] at hle
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact nonpos_of_mul_nonpos_right hle hpos

/-- If a finite simple graph `G` has at least one edge, then its smallest adjacency eigenvalue
`ρ_n(G)` is strictly negative. -/
theorem adjEigenvalues_last_neg_of_edgeFinset_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  obtain ⟨e, he_mem⟩ := he
  have he_edge : e ∈ G.edgeSet := G.mem_edgeFinset.mp he_mem
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he_edge
    have hne : u ≠ v := G.ne_of_adj huv
    let x : V → ℝ := Pi.single u 1 - Pi.single v 1
    have hxx : x ⬝ᵥ x = 2 := by
      rw [show x = Pi.single u 1 - Pi.single v 1 from rfl, dotProduct_sub, sub_dotProduct,
        sub_dotProduct, dotProduct_single, dotProduct_single, dotProduct_single, dotProduct_single,
        Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
      norm_num
    have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = -2 := by
      rw [show x = Pi.single u 1 - Pi.single v 1 from rfl, Matrix.mulVec_sub, dotProduct_sub,
        sub_dotProduct, sub_dotProduct, Matrix.mulVec_single, Matrix.mulVec_single,
        single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
      simp only [Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul, mul_one, one_mul,
        adjMatrix_apply, G.loopless.irrefl, huv, huv.symm, ↓reduceIte]
      norm_num
    have hray := eigenvalues₀_last_mul_dotProduct_le G.isHermitian_adjMatrix_real x
    rw [hxx, hquad, ← adjEigenvalues_def] at hray
    linarith

end QuadraticForms

end Papers.arxiv_2406_06922
