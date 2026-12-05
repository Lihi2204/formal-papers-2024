module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.LinearAlgebra.Matrix.GroupInverse
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries for Spherical Two-Distance Sets and Graph Eigenvalues

This module establishes the spectral graph theory and matrix inertia preliminaries for Jiang Zhou's
paper *Spherical two-distance sets and graph eigenvalues* (`arXiv:2402.11787`).

## Main declarations

- **All-ones vector and matrix**: `allOnes`, `allOnes_def`, `allOnes_apply`, `allOnesMatrix`,
  `allOnesMatrix_def`, `allOnesMatrix_apply`, `vecMulVec_allOnes`, `isSymm_allOnesMatrix`,
  `isHermitian_allOnesMatrix`, `dotProduct_allOnes_self`.
- **Signature and eigenvalue codimension**: `isHermitian_signature_eq_matrix_signature`,
  `eigenvalueCodimension`, `eigenvalueCodimension_def`, `eigenvalueCodimension_eq_card_sub_nullity`,
  `eigenvalueCodimension_eq_card_eigenvalues_ne`,
  `eigenvalueCodimension_eq_card_adjEigenvalues_ne`, `eigenvalueCodimension_eq_rank_sub`,
  `eigenvalueCodimension_le_card`.
- **Least adjacency eigenvalue lower bound**: `lemma_2_1_minEigenvalue`, `lemma_2_1`.
- **Rank-one Hermitian inertia update formulas (`c < 0`)**: `isHermitian_add_smul_vecMulVec`,
  `lemma_2_4_case1`, `lemma_2_4_case2`, `lemma_2_4_case3`, `lemma_2_4_case3_one_le_posInertia`,
  `lemma_2_4_case4`, `lemma_2_4_case4_one_le_posInertia`.
- **Rank-one Hermitian inertia update formulas (`c > 0`)**: `lemma_2_5_case1`, `lemma_2_5_case2`,
  `lemma_2_5_case3`, `lemma_2_5_case3_one_le_negInertia`, `lemma_2_5_case4`,
  `lemma_2_5_case4_one_le_negInertia`.
-/

@[expose] public section

open Matrix
open scoped Finset Polynomial

namespace Papers.arxiv_2402_11787

/-! ### 1. All-Ones Vector, All-Ones Matrix, and Signature Bridge -/

section AllOnes

/-- The all-ones column vector on `V`. -/
def allOnes (V : Type*) : V → ℝ := fun _ ↦ 1

/-- Definitional expansion of `allOnes`. -/
theorem allOnes_def (V : Type*) : allOnes V = fun _ ↦ 1 := rfl

/-- Entrywise evaluation of `allOnes`. -/
@[simp, grind =]
theorem allOnes_apply (V : Type*) (u : V) : allOnes V u = 1 := rfl

/-- The all-ones matrix on `V × V`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (V : Type*) (u v : V) : allOnesMatrix V u v = 1 := rfl

/-- The outer product of `allOnes V` with itself equals `allOnesMatrix V`. -/
@[simp, grind =]
theorem vecMulVec_allOnes (V : Type*) :
    Matrix.vecMulVec (allOnes V) (allOnes V) = allOnesMatrix V := by
  ext u v
  simp [Matrix.vecMulVec_apply]

/-- The all-ones matrix `allOnesMatrix V` is symmetric. -/
theorem isSymm_allOnesMatrix (V : Type*) : (allOnesMatrix V).IsSymm := by
  ext u v
  simp

/-- The all-ones matrix `allOnesMatrix V` is Hermitian. -/
theorem isHermitian_allOnesMatrix (V : Type*) : (allOnesMatrix V).IsHermitian :=
  isSymm_allOnesMatrix V

/-- The self dot product of `allOnes V` equals `Fintype.card V`. -/
@[simp, grind =]
theorem dotProduct_allOnes_self (V : Type*) [Fintype V] :
    allOnes V ⬝ᵥ allOnes V = Fintype.card V := by
  simp [dotProduct]

end AllOnes

section SignatureBridge

/-- For a real symmetric matrix `A`, its Hermitian signature equals `Matrix.signature A`. -/
theorem isHermitian_signature_eq_matrix_signature {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : hA.signature = Matrix.signature A := by
  have hmap : A.map ((↑) : ℝ → ℝ) = A := by
    ext i j
    simp
  have hA' : (A.map ((↑) : ℝ → ℝ)).IsHermitian := hmap ▸ hA
  have key : ∀ {B : Matrix ι ι ℝ} (hB : B.IsHermitian),
      B = A → hB.signature = hA.signature := by
    rintro B hB rfl
    rfl
  rw [← key hA' hmap, Matrix.IsHermitian.signature_map_ofReal]

end SignatureBridge

/-! ### 2. Eigenvalue Codimension -/

section Codimension

/-- The codimension of `lam` as an eigenvalue of `G`, defined by `rank (lam • 1 - A(G))`. -/
noncomputable def eigenvalueCodimension {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) : ℕ := by
  classical exact (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank

/-- Definitional formula for `eigenvalueCodimension` with a given `DecidableEq V` instance. -/
theorem eigenvalueCodimension_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam = (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  rw [eigenvalueCodimension]
  congr!

/-- The codimension of `lam` in `G` equals `|V| - nullity (lam • 1 - A(G))`. -/
theorem eigenvalueCodimension_eq_card_sub_nullity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam =
      Fintype.card V - (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).nullity := by
  rw [eigenvalueCodimension_def]
  have h := (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank_add_nullity
  omega

/-- The codimension of `lam` in `G` equals the number of matrix-indexed adjacency eigenvalues
different from `lam`, counted with multiplicity. -/
theorem eigenvalueCodimension_eq_card_eigenvalues_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam =
      #{i : V | G.isHermitian_adjMatrix_real.eigenvalues i ≠ lam} := by
  classical
  let p : ℝ[X] := Polynomial.C lam - Polynomial.X
  have hp : Polynomial.aeval (G.adjMatrix ℝ) p = lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hrk : (Polynomial.aeval (G.adjMatrix ℝ) p).rank =
      #{i : V | (G.isHermitian_adjMatrix_real.aeval p).eigenvalues i ≠ 0} := by
    rw [(G.isHermitian_adjMatrix_real.aeval p).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [eigenvalueCodimension_def, ← hp, hrk,
    G.isHermitian_adjMatrix_real.card_eigenvalues_aeval p (fun x ↦ x ≠ 0)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, sub_ne_zero]
  exact ne_comm

/-- The codimension of `lam` in `G` equals the number of sorted adjacency eigenvalues
`G.adjEigenvalues` different from `lam`, counted with multiplicity. -/
theorem eigenvalueCodimension_eq_card_adjEigenvalues_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam =
      #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≠ lam} := by
  classical
  rw [eigenvalueCodimension_eq_card_eigenvalues_ne,
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x ≠ lam),
    SimpleGraph.adjEigenvalues_def]

/-- `eigenvalueCodimension G lam` also equals `rank (A(G) - lam • 1)`. -/
theorem eigenvalueCodimension_eq_rank_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam = (G.adjMatrix ℝ - lam • (1 : Matrix V V ℝ)).rank := by
  rw [eigenvalueCodimension_def, ← neg_sub (G.adjMatrix ℝ) (lam • (1 : Matrix V V ℝ)),
    Matrix.rank_neg]

/-- The eigenvalue codimension never exceeds the number of vertices. -/
theorem eigenvalueCodimension_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenvalueCodimension G lam ≤ Fintype.card V := by
  classical
  rw [eigenvalueCodimension_def]
  simpa using (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank_le_card_width

end Codimension

/-! ### 3. Lower Bound on the Smallest Adjacency Eigenvalue -/

section MinEigenvalueBound

private lemma card_mul_card_le_floor_mul_ceil (n a b : ℕ) (hab : a + b = n) :
    (a : ℝ) * (b : ℝ) ≤ (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hhalf : (2 * k : ℝ) / 2 = ((k : ℤ) : ℝ) := by push_cast; ring
    have hfl : (⌊(2 * k : ℝ) / 2⌋ : ℝ) = k := by rw [hhalf, Int.floor_intCast]; simp
    have hcl : (⌈(2 * k : ℝ) / 2⌉ : ℝ) = k := by rw [hhalf, Int.ceil_intCast]; simp
    rw [Nat.cast_mul, Nat.cast_ofNat, hfl, hcl]
    have hsum : (a : ℝ) + b = 2 * k := by exact_mod_cast hab
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  · have hfl_int : ⌊(2 * k + 1 : ℝ) / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> [push_cast; push_cast] <;> linarith
    have hcl_int : ⌈(2 * k + 1 : ℝ) / 2⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> [push_cast; push_cast] <;> linarith
    have hdiv : ((2 * k + 1 : ℕ) : ℝ) / 2 = (2 * k + 1 : ℝ) / 2 := by push_cast; rfl
    rw [hdiv, hfl_int, hcl_int]
    push_cast
    have hsum : (a : ℝ) + b = 2 * k + 1 := by exact_mod_cast hab
    rcases le_or_gt a k with ha | ha
    · have haR : (a : ℝ) ≤ k := by exact_mod_cast ha
      nlinarith
    · have haR : (k : ℝ) + 1 ≤ a := by exact_mod_cast ha
      nlinarith

private lemma neg_dotProduct_adjMatrix_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    -(v ⬝ᵥ G.adjMatrix ℝ *ᵥ v) ≤
      2 * (∑ u ∈ Finset.univ.filter (fun u : V ↦ 0 ≤ v u), |v u|) *
        (∑ w ∈ Finset.univ.filter (fun w : V ↦ v w < 0), |v w|) := by
  let V₁ : Finset V := Finset.univ.filter fun u : V ↦ 0 ≤ v u
  let V₂ : Finset V := Finset.univ.filter fun w : V ↦ v w < 0
  have hdot : -(v ⬝ᵥ G.adjMatrix ℝ *ᵥ v) =
      ∑ u : V, ∑ w : V, if G.Adj u w then -(v u * v w) else 0 := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
    rw [← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  have hterm : ∀ u w : V,
      (if G.Adj u w then -(v u * v w) else 0) ≤
        (if 0 ≤ v u ∧ v w < 0 then |v u| * |v w| else 0) +
          (if v u < 0 ∧ 0 ≤ v w then |v u| * |v w| else 0) := by
    intro u w
    by_cases hu : 0 ≤ v u <;> by_cases hw : 0 ≤ v w
    · have h0 : 0 ≤ v u * v w := mul_nonneg hu hw
      simp only [hu, hw, not_lt.mpr hw, not_lt.mpr hu, and_false, false_and, ↓reduceIte, add_zero]
      split_ifs <;> linarith
    · have hwlt : v w < 0 := lt_of_not_ge hw
      have hprod : |v u| * |v w| = -(v u * v w) := by
        rw [abs_of_nonneg hu, abs_of_neg hwlt]; ring
      have hnn : 0 ≤ -(v u * v w) := by nlinarith
      simp only [hu, hwlt, and_self, hw, and_false, ↓reduceIte, add_zero, hprod]
      split_ifs <;> linarith
    · have hult : v u < 0 := lt_of_not_ge hu
      have hprod : |v u| * |v w| = -(v u * v w) := by
        rw [abs_of_neg hult, abs_of_nonneg hw]; ring
      have hnn : 0 ≤ -(v u * v w) := by nlinarith
      simp only [hu, false_and, ↓reduceIte, hult, hw, and_self, zero_add, hprod]
      split_ifs <;> linarith
    · have hult : v u < 0 := lt_of_not_ge hu
      have hwlt : v w < 0 := lt_of_not_ge hw
      have h0 : 0 ≤ v u * v w := mul_nonneg_of_nonpos_of_nonpos hult.le hwlt.le
      simp only [hu, false_and, ↓reduceIte, hw, and_false, add_zero]
      split_ifs <;> linarith
  have hsum1 : (∑ u : V, ∑ w : V, if 0 ≤ v u ∧ v w < 0 then |v u| * |v w| else 0) =
      (∑ u ∈ V₁, |v u|) * (∑ w ∈ V₂, |v w|) := by
    rw [Finset.sum_mul]
    simp only [V₁, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : 0 ≤ v u
    · simp [hu, V₂, Finset.sum_filter, Finset.mul_sum]
    · simp [hu]
  have hsum2 : (∑ u : V, ∑ w : V, if v u < 0 ∧ 0 ≤ v w then |v u| * |v w| else 0) =
      (∑ u ∈ V₂, |v u|) * (∑ w ∈ V₁, |v w|) := by
    rw [Finset.sum_mul]
    simp only [V₂, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : v u < 0
    · simp [hu, V₁, Finset.sum_filter, Finset.mul_sum]
    · simp [hu]
  calc -(v ⬝ᵥ G.adjMatrix ℝ *ᵥ v)
      = ∑ u : V, ∑ w : V, if G.Adj u w then -(v u * v w) else 0 := hdot
    _ ≤ ∑ u : V, ∑ w : V,
          ((if 0 ≤ v u ∧ v w < 0 then |v u| * |v w| else 0) +
            (if v u < 0 ∧ 0 ≤ v w then |v u| * |v w| else 0)) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ hterm u w
    _ = (∑ u : V, ∑ w : V, if 0 ≤ v u ∧ v w < 0 then |v u| * |v w| else 0) +
          (∑ u : V, ∑ w : V, if v u < 0 ∧ 0 ≤ v w then |v u| * |v w| else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ u ∈ V₁, |v u|) * (∑ w ∈ V₂, |v w|) := by rw [hsum1, hsum2]; ring

/-- Lower bound on `minEigenvalue` of the real adjacency matrix of a finite nonempty simple
graph. -/
theorem lemma_2_1_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    -(Real.sqrt ((⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) *
        (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ))) ≤
      G.isHermitian_adjMatrix_real.minEigenvalue := by
  classical
  let hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  let k₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i₀ : V := e k₀
  let v : V → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have hnorm_sq : ∑ u : V, v u ^ 2 = 1 := by
    have hn : ‖hA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [v, Real.norm_eq_abs, sq_abs] using hn
  have hquad : v ⬝ᵥ G.adjMatrix ℝ *ᵥ v = hA.minEigenvalue := by
    have heig := hA.eigenvalues_eq i₀
    simp only [RCLike.re_to_real, star_trivial] at heig
    rw [← heig, hA.minEigenvalue_eq_eigenvalues₀_last, ← hA.eigenvalues_apply_equivOfCardEq k₀]
  let V₁ : Finset V := Finset.univ.filter fun u : V ↦ 0 ≤ v u
  let V₂ : Finset V := Finset.univ.filter fun w : V ↦ v w < 0
  have hV₂ : V₂ = Finset.univ.filter fun w : V ↦ ¬ (0 ≤ v w) := by
    ext w
    simp [V₂]
  have hcard : V₁.card + V₂.card = Fintype.card V := by
    rw [hV₂]
    simpa [V₁] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun u : V ↦ 0 ≤ v u)
  let a : ℝ := ∑ u ∈ V₁, v u ^ 2
  let b : ℝ := ∑ w ∈ V₂, v w ^ 2
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hab : a + b = 1 := by
    have hs : a + b = ∑ u : V, v u ^ 2 := by
      dsimp [a, b]
      rw [hV₂]
      simpa [V₁] using Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset V)) (p := fun u : V ↦ 0 ≤ v u) (f := fun u ↦ v u ^ 2)
    exact hs.trans hnorm_sq
  have hcs1 : (∑ u ∈ V₁, |v u|) ^ 2 ≤ (V₁.card : ℝ) * a := by
    simpa [a, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq V₁ (fun _ ↦ (1 : ℝ)) (fun u ↦ |v u|)
  have hcs2 : (∑ w ∈ V₂, |v w|) ^ 2 ≤ (V₂.card : ℝ) * b := by
    simpa [b, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq V₂ (fun _ ↦ (1 : ℝ)) (fun w ↦ |v w|)
  have h4ab : 4 * a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  have hcard_prod : (V₁.card : ℝ) * (V₂.card : ℝ) ≤
      (⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ) :=
    card_mul_card_le_floor_mul_ceil (Fintype.card V) V₁.card V₂.card hcard
  let S₁ : ℝ := ∑ u ∈ V₁, |v u|
  let S₂ : ℝ := ∑ w ∈ V₂, |v w|
  have hS_sq : (2 * S₁ * S₂) ^ 2 ≤
      (⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ) := by
    have hV1 : (0 : ℝ) ≤ V₁.card := Nat.cast_nonneg _
    have hV2 : (0 : ℝ) ≤ V₂.card := Nat.cast_nonneg _
    calc (2 * S₁ * S₂) ^ 2 = 4 * S₁ ^ 2 * S₂ ^ 2 := by ring
      _ ≤ 4 * ((V₁.card : ℝ) * a) * ((V₂.card : ℝ) * b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcs1 (by norm_num)) hcs2 (sq_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg hV1 ha0))
      _ = ((V₁.card : ℝ) * (V₂.card : ℝ)) * (4 * a * b) := by ring
      _ ≤ ((V₁.card : ℝ) * (V₂.card : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h4ab (mul_nonneg hV1 hV2)
      _ ≤ (⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ) := by
          simpa using hcard_prod
  have hsqrt : 2 * S₁ * S₂ ≤
      Real.sqrt ((⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ)) :=
    Real.le_sqrt_of_sq_le hS_sq
  have hneg_le : -hA.minEigenvalue ≤ 2 * S₁ * S₂ := by
    rw [← hquad]
    exact neg_dotProduct_adjMatrix_le G v
  linarith

/-- Lower bound on the smallest adjacency eigenvalue of a connected finite simple graph. -/
theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    -(Real.sqrt ((⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card V : ℝ) / 2⌉ : ℝ))) ≤
      G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) one_pos⟩ := by
  have hne : Nonempty V := hG.nonempty
  have h := lemma_2_1_minEigenvalue G
  rwa [G.isHermitian_adjMatrix_real.minEigenvalue_eq_eigenvalues₀_last,
    ← SimpleGraph.adjEigenvalues_def] at h

end MinEigenvalueBound

/-! ### 4. Rank-One Perturbation Inertia Formulas (`c < 0` and `c > 0`) -/

section RankOneInertia

/-- Adding a real scalar multiple of `Matrix.vecMulVec u u` preserves Hermiticity. -/
theorem isHermitian_add_smul_vecMulVec {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (u : ι → ℝ) (c : ℝ) : (M + c • Matrix.vecMulVec u u).IsHermitian := by
  refine hM.add ?_
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma isHermitian_smul_vecMulVec {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    (c • Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma dotProduct_self_ne_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    u ⬝ᵥ u ≠ 0 := by
  intro h0
  rw [dotProduct] at h0
  have hzero : ∀ i ∈ (Finset.univ : Finset ι), u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp h0
  apply hu
  ext i
  exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))

private lemma posInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posInertia = hB.posInertia := by
  subst h
  rfl

private lemma negInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.negInertia = hB.negInertia := by
  subst h
  rfl

private lemma inertia_smul_vecMulVec_of_neg {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : u ≠ 0) {c : ℝ} (hc : c < 0) :
    let E : Matrix ι ι ℝ := c • Matrix.vecMulVec u u
    let hE : E.IsHermitian := isHermitian_smul_vecMulVec u c
    hE.posInertia = 0 ∧ hE.negInertia = 1 := by
  classical
  intro E hE
  have hnegPSD : (-E).PosSemidef := by
    have hps : (Matrix.vecMulVec u u).PosSemidef := by
      simpa [Pi.star_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
    simpa [E, neg_smul] using hps.smul (neg_pos.mpr hc).le
  have hneg0 : hE.neg.negInertia = 0 := by
    rw [hE.neg.negInertia_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact not_lt_of_ge (hnegPSD.eigenvalues_nonneg i)
  have hpos0 : hE.posInertia = 0 := by
    rw [← hE.negInertia_neg]
    exact hneg0
  have hrank : E.rank = 1 := by
    have hrange : LinearMap.range E.mulVecLin = Submodule.span ℝ {u} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        rw [Matrix.mulVecLin_apply, show E *ᵥ z = (c * (u ⬝ᵥ z)) • u by
          simp [E, smul_mulVec, Matrix.vecMulVec_mulVec, smul_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      · rw [Submodule.span_singleton_le_iff_mem]
        have hdot0 : u ⬝ᵥ u ≠ 0 := dotProduct_self_ne_zero hu
        have hcu : c * (u ⬝ᵥ u) ≠ 0 := mul_ne_zero hc.ne hdot0
        refine ⟨(c * (u ⬝ᵥ u))⁻¹ • u, ?_⟩
        rw [Matrix.mulVecLin_apply]
        calc E *ᵥ ((c * (u ⬝ᵥ u))⁻¹ • u)
            = c • (Matrix.vecMulVec u u *ᵥ ((c * (u ⬝ᵥ u))⁻¹ • u)) := by
              simp [E, Matrix.smul_mulVec]
          _ = c • ((u ⬝ᵥ ((c * (u ⬝ᵥ u))⁻¹ • u)) • u) := by
              rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
          _ = ((c * (u ⬝ᵥ u)) * (c * (u ⬝ᵥ u))⁻¹) • u := by
              rw [dotProduct_smul, smul_eq_mul, smul_smul]
              congr 1
              ring
          _ = u := by rw [mul_inv_cancel₀ hcu, one_smul]
    rw [Matrix.rank, hrange, finrank_span_singleton hu]
  have hsum := hE.posInertia_add_negInertia_eq_rank
  omega

private lemma lemma_2_4_case1_reduce_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ}
    (hu : u ∉ Set.range M.mulVec) :
    ∃ u₀ : ι → ℝ, M *ᵥ u₀ = 0 ∧ u₀ ≠ 0 ∧
      ∃ P : Matrix ι ι ℝ, IsUnit P.det ∧
        P * (M + c • Matrix.vecMulVec u u) * Pᵀ = M + c • Matrix.vecMulVec u₀ u₀ := by
  let x : ι → ℝ := drazinInverse M *ᵥ u
  let u₁ : ι → ℝ := M *ᵥ x
  let u₀ : ι → ℝ := u - u₁
  have hgrp := hM.isGroupInvertible
  have hcomm : M * drazinInverse M = drazinInverse M * M :=
    (isDrazinInverseOf_one_iff_mul_and_comm.mp hgrp.isDrazinInverseOf_drazinInverse).2.2
  have hmul : M * drazinInverse M * M = M := hgrp.mul_drazinInverse_mul
  have hMu₁ : M *ᵥ u₁ = M *ᵥ u := by
    dsimp [u₁, x]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc M M (drazinInverse M),
      hcomm, ← Matrix.mul_assoc, hmul]
  have hMu₀ : M *ᵥ u₀ = 0 := by
    simp [u₀, Matrix.mulVec_sub, hMu₁]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hEq : u = u₁ := sub_eq_zero.mp h0
    exact hu ⟨x, hEq.symm⟩
  have hdot_pos : u₀ ⬝ᵥ u₀ ≠ 0 := dotProduct_self_ne_zero hu₀_ne
  let b : ι → ℝ := (u₀ ⬝ᵥ u₀)⁻¹ • u₀
  have hMb : M *ᵥ b = 0 := by
    simp [b, Matrix.mulVec_smul, hMu₀]
  have hbM : b ᵥ* M = 0 := by
    rw [← Matrix.mulVec_transpose, hM.isSymm, hMb]
  have hbu₁ : b ⬝ᵥ u₁ = 0 := by
    dsimp [u₁]
    rw [dotProduct_mulVec, hbM, zero_dotProduct]
  have hbu₀ : b ⬝ᵥ u₀ = 1 := by
    simp [b, smul_dotProduct, inv_mul_cancel₀ hdot_pos]
  have hbu : b ⬝ᵥ u = 1 := by
    have hu_split : u = u₀ + u₁ := by simp [u₀]
    rw [hu_split, dotProduct_add, hbu₀, hbu₁, add_zero]
  let P : Matrix ι ι ℝ := 1 - Matrix.vecMulVec u₁ b
  have hPdet : IsUnit P.det := by
    rw [TauCeti.det_one_sub_vecMulVec, hbu₁, sub_zero]
    exact isUnit_one
  have hPM : P * M = M := by
    simp [P, Matrix.sub_mul, Matrix.vecMulVec_mul, hbM]
  have hPMPT : P * M * Pᵀ = M := by
    rw [hPM]
    simp [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec,
      Matrix.mul_sub, Matrix.mul_vecMulVec, hMb]
  have hPu : P *ᵥ u = u₀ := by
    simp [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hbu, u₀]
  have hPuuPT : P * Matrix.vecMulVec u u * Pᵀ = Matrix.vecMulVec u₀ u₀ := by
    rw [Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, hPu]
  refine ⟨u₀, hMu₀, hu₀_ne, P, hPdet, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, hPMPT, Matrix.mul_smul, Matrix.smul_mul, hPuuPT]

private lemma rank_add_smul_vecMulVec_of_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {u₀ : ι → ℝ} (hMu₀ : M *ᵥ u₀ = 0)
    (hu₀ : u₀ ≠ 0) {c : ℝ} (hc : c < 0) :
    (M + c • Matrix.vecMulVec u₀ u₀).rank = M.rank + 1 := by
  let E : Matrix ι ι ℝ := c • Matrix.vecMulVec u₀ u₀
  have hdot_ne : u₀ ⬝ᵥ u₀ ≠ 0 := dotProduct_self_ne_zero hu₀
  have hcu_ne : c * (u₀ ⬝ᵥ u₀) ≠ 0 := mul_ne_zero hc.ne hdot_ne
  have hEz (z : ι → ℝ) : E *ᵥ z = (c * (u₀ ⬝ᵥ z)) • u₀ := by
    simp [E, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, smul_smul]
  have hu₀_mem : u₀ ∈ LinearMap.range (M + E).mulVecLin := by
    refine ⟨(c * (u₀ ⬝ᵥ u₀))⁻¹ • u₀, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.mulVec_smul, hMu₀, smul_zero, zero_add,
      hEz, dotProduct_smul, smul_eq_mul]
    rw [show c * ((c * (u₀ ⬝ᵥ u₀))⁻¹ * (u₀ ⬝ᵥ u₀)) =
        (c * (u₀ ⬝ᵥ u₀)) * (c * (u₀ ⬝ᵥ u₀))⁻¹ by ring, mul_inv_cancel₀ hcu_ne, one_smul]
  have hrange : LinearMap.range (M + E).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ Submodule.span ℝ {u₀} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, hEz]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨z, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_singleton u₀))))
    · rintro _ ⟨z, rfl⟩
      have hsub : (M + E).mulVecLin z - (c * (u₀ ⬝ᵥ z)) • u₀ = M.mulVecLin z := by
        simp [hEz]
      rw [← hsub]
      exact Submodule.sub_mem _ ⟨z, rfl⟩ (Submodule.smul_mem _ _ hu₀_mem)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hu₀_mem
  have hdisj : Disjoint (LinearMap.range M.mulVecLin) (Submodule.span ℝ {u₀}) := by
    rw [Submodule.disjoint_def]
    rintro y ⟨z, rfl⟩ hy_span
    rw [Submodule.mem_span_singleton] at hy_span
    rcases hy_span with ⟨t, ht⟩
    have hdot0 : t * (u₀ ⬝ᵥ u₀) = 0 := by
      calc t * (u₀ ⬝ᵥ u₀) = u₀ ⬝ᵥ (t • u₀) := by simp [dotProduct_smul]
        _ = u₀ ⬝ᵥ (M.mulVecLin z) := by rw [ht]
        _ = (u₀ ᵥ* M) ⬝ᵥ z := by rw [Matrix.mulVecLin_apply, dotProduct_mulVec]
        _ = (M *ᵥ u₀) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose, hM.isSymm]
        _ = 0 := by rw [hMu₀, zero_dotProduct]
    have ht0 : t = 0 := (mul_eq_zero.mp hdot0).resolve_right hdot_ne
    rw [← ht, ht0, zero_smul]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (Submodule.span ℝ {u₀})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu₀, ← hrange] at hgrass
  dsimp only [E] at hgrass
  simpa only [Matrix.rank] using hgrass

/-- Case (1) of the rank-one negative update (`c < 0`, `u ∉ range M`): positive inertia is
unchanged and negative inertia increases by `1`. -/
theorem lemma_2_4_case1 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) (hu : u ∉ Set.range M.mulVec) :
    hMc.posInertia = hM.posInertia ∧ hMc.negInertia = hM.negInertia + 1 := by
  classical
  obtain ⟨u₀, hMu₀, hu₀_ne, P, hPdet, hPeq⟩ := lemma_2_4_case1_reduce_ortho hM u hu
  let E : Matrix ι ι ℝ := c • Matrix.vecMulVec u₀ u₀
  have hE : E.IsHermitian := isHermitian_smul_vecMulVec u₀ c
  have hME : (M + E).IsHermitian := hM.add hE
  have hPeq' : P * (M + c • Matrix.vecMulVec u u) * Pᴴ = M + E := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPeq
  have hpos_congr : hMc.posInertia = hME.posInertia := by
    rw [← hMc.posInertia_congr hPdet]
    exact posInertia_congr_eq hPeq' _ hME
  have hneg_congr : hMc.negInertia = hME.negInertia := by
    rw [← hMc.negInertia_congr hPdet]
    exact negInertia_congr_eq hPeq' _ hME
  have hE_in := inertia_smul_vecMulVec_of_neg hu₀_ne hc
  change hE.posInertia = 0 ∧ hE.negInertia = 1 at hE_in
  have hpos_le : hME.posInertia ≤ hM.posInertia := by
    simpa [hE_in.1] using hM.posInertia_add_le hE
  have hneg_le : hME.negInertia ≤ hM.negInertia + 1 := by
    simpa [hE_in.2] using hM.negInertia_add_le hE
  have hrank : (M + E).rank = M.rank + 1 :=
    rank_add_smul_vecMulVec_of_mulVec_eq_zero hM hMu₀ hu₀_ne hc
  have hsum1 := hME.posInertia_add_negInertia_eq_rank
  have hsum2 := hM.posInertia_add_negInertia_eq_rank
  omega

private lemma lemma_2_4_range_rank_sig {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {u : ι → ℝ} {c : ℝ} (hc : c < 0)
    {x : ι → ℝ} (hx : u = M *ᵥ x) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ -c⁻¹ - x ⬝ᵥ u
    (M + c • Matrix.vecMulVec u u).rank + 1 = M.rank + S.rank ∧
      1 + Matrix.signature (M + c • Matrix.vecMulVec u u) =
        Matrix.signature M + Matrix.signature S := by
  classical
  intro S
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ -c⁻¹
  let U : Matrix ι (Fin 1) ℝ := Matrix.replicateCol (Fin 1) u
  let X : Matrix ι (Fin 1) ℝ := Matrix.replicateCol (Fin 1) x
  let B : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ := Matrix.fromBlocks M U Uᵀ D
  have hc_neg_inv_pos : 0 < (-c⁻¹ : ℝ) := neg_pos.mpr (inv_lt_zero.mpr hc)
  have hc_neg_inv_ne : (-c⁻¹ : ℝ) ≠ 0 := hc_neg_inv_pos.ne'
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal _
  have hD_det : D.det = -c⁻¹ := by simp [D]
  have hD_unit : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det D).mpr (by rw [hD_det]; exact hc_neg_inv_ne.isUnit)
  have hD_inv : D⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ -c := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [D, hc.ne]
  have hSchur : M - U * D⁻¹ * Uᵀ = M + c • Matrix.vecMulVec u u := by
    ext i j
    simp [U, hD_inv, Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  have hD_rank : D.rank = 1 := by
    rw [Matrix.rank_diagonal]
    simp [hc_neg_inv_ne]
  have hD_sig : Matrix.signature D = 1 := by
    rw [Matrix.signature_diagonal]
    simp [hc_neg_inv_pos]
  have hBrk_schur : B.rank = (M + c • Matrix.vecMulVec u u).rank + 1 := by
    have h := Matrix.rank_fromBlocks_of_isUnit₂₂ M U Uᵀ hD_unit
    rwa [hSchur, hD_rank] at h
  have hBsig_schur : Matrix.signature B = 1 + Matrix.signature (M + c • Matrix.vecMulVec u u) := by
    have h := Matrix.signature_fromBlocks_of_isUnit₂₂ M U hD_symm hD_unit
    dsimp only [B]
    rw [h, hSchur, hD_sig, add_comm]
  let L : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ := Matrix.blockLowerShear (-Xᵀ)
  have hL_det : IsUnit L.det := by
    rw [Matrix.det_blockLowerShear]
    exact isUnit_one
  have hL_T : Lᵀ = Matrix.blockUpperShear (-X) := by
    simp [L, Matrix.transpose_blockLowerShear]
  have hXTM : Xᵀ * M = Uᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply, X, U]
    have hrow : (∑ k : ι, x k * M k j) = (M *ᵥ x) j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← hM.isSymm.apply j k]
    rw [hrow, ← hx]
  have hMX : M * X = U := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, X, U]
    have hrow : (∑ k : ι, M i k * x k) = (M *ᵥ x) i := rfl
    rw [hrow, ← hx]
  have hXTU : Xᵀ * U = Matrix.diagonal fun _ : Fin 1 ↦ x ⬝ᵥ u := by
    ext i j
    fin_cases i
    fin_cases j
    simp [X, U, Matrix.mul_apply, dotProduct]
  have hDS : D - Xᵀ * U = S := by
    rw [hXTU]
    ext i j
    fin_cases i
    fin_cases j
    simp [D, S]
  have hL_congr : L * B * Lᵀ = Matrix.fromBlocks M 0 0 S := by
    rw [hL_T]
    dsimp only [L]
    rw [Matrix.blockLowerShear_def, Matrix.blockUpperShear_def]
    have h22 : -(Xᵀ * U) + D = S := by rw [← hDS, sub_eq_add_neg, add_comm]
    simp only [B, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg, hXTM, neg_add_cancel, hMX]
    rw [h22]
    congr 1
    ext i j
    simp
  have hBrk_shear : B.rank = M.rank + S.rank := by
    have hLT_det : IsUnit Lᵀ.det := by
      rw [Matrix.det_transpose]
      exact hL_det
    have hr := congrArg Matrix.rank hL_congr
    rwa [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hLT_det,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL_det,
      Matrix.rank_fromBlocks_zero] at hr
  have hBsig_shear : Matrix.signature B = Matrix.signature M + Matrix.signature S := by
    rw [← Matrix.signature_congr hL_det B, hL_congr, Matrix.signature_fromBlocks_zero]
  exact ⟨hBrk_schur.symm.trans hBrk_shear, hBsig_schur.symm.trans hBsig_shear⟩

private lemma two_mul_inertia_eq_rank_sig {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    (2 * hA.posInertia : ℤ) = A.rank + Matrix.signature A ∧
      (2 * hA.negInertia : ℤ) = A.rank - Matrix.signature A := by
  have hp := hA.two_mul_posInertia
  have hn := hA.two_mul_negInertia
  rw [isHermitian_signature_eq_matrix_signature hA] at hp hn
  exact ⟨hp, hn⟩

private lemma neg_mul_neg_inv_sub_eq {c x : ℝ} (hc : c ≠ 0) :
    (-c) * (-c⁻¹ - x) = 1 + c * x := by
  field_simp
  ring

/-- Case (2) of the rank-one negative update (`c < 0`, `u = M *ᵥ x`, `-1 < c * (x ⬝ᵥ u)`):
both positive and negative inertia are unchanged. -/
theorem lemma_2_4_case2 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : -1 < c * (x ⬝ᵥ u)) :
    hMc.posInertia = hM.posInertia ∧ hMc.negInertia = hM.negInertia := by
  classical
  obtain ⟨hrk, hsig⟩ := lemma_2_4_range_rank_sig hM hc hx
  have hs_pos : 0 < -c⁻¹ - x ⬝ᵥ u := by
    have hmul : 0 < (-c) * (-c⁻¹ - x ⬝ᵥ u) := by
      rw [neg_mul_neg_inv_sub_eq hc.ne]
      linarith
    nlinarith [neg_pos.mpr hc]
  have hS_rk : (Matrix.diagonal fun _ : Fin 1 ↦ -c⁻¹ - x ⬝ᵥ u).rank = 1 := by
    rw [Matrix.rank_diagonal]
    simp [hs_pos.ne']
  have hS_sig : Matrix.signature (Matrix.diagonal fun _ : Fin 1 ↦ -c⁻¹ - x ⬝ᵥ u) = 1 := by
    rw [Matrix.signature_diagonal]
    simp [hs_pos]
  rw [hS_rk] at hrk
  rw [hS_sig] at hsig
  obtain ⟨hp1, hn1⟩ := two_mul_inertia_eq_rank_sig hMc
  obtain ⟨hp2, hn2⟩ := two_mul_inertia_eq_rank_sig hM
  omega

private lemma lemma_2_4_case3_aux {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) < -1) :
    1 ≤ hM.posInertia ∧
      hMc.posInertia = hM.posInertia - 1 ∧ hMc.negInertia = hM.negInertia + 1 := by
  classical
  obtain ⟨hrk, hsig⟩ := lemma_2_4_range_rank_sig hM hc hx
  have hs_neg : -c⁻¹ - x ⬝ᵥ u < 0 := by
    have hmul : (-c) * (-c⁻¹ - x ⬝ᵥ u) < 0 := by
      rw [neg_mul_neg_inv_sub_eq hc.ne]
      linarith
    nlinarith [neg_pos.mpr hc]
  have hS_rk : (Matrix.diagonal fun _ : Fin 1 ↦ -c⁻¹ - x ⬝ᵥ u).rank = 1 := by
    rw [Matrix.rank_diagonal]
    simp [hs_neg.ne]
  have hS_sig : Matrix.signature (Matrix.diagonal fun _ : Fin 1 ↦ -c⁻¹ - x ⬝ᵥ u) = -1 := by
    rw [Matrix.signature_diagonal]
    simp [hs_neg, not_lt_of_gt hs_neg]
  rw [hS_rk] at hrk
  rw [hS_sig] at hsig
  obtain ⟨hp1, hn1⟩ := two_mul_inertia_eq_rank_sig hMc
  obtain ⟨hp2, hn2⟩ := two_mul_inertia_eq_rank_sig hM
  omega

/-- In case (3) of the rank-one negative update, `M` has positive inertia at least `1`. -/
theorem lemma_2_4_case3_one_le_posInertia {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    {x : ι → ℝ} (hx : u = M *ᵥ x) (hcx : c * (x ⬝ᵥ u) < -1) :
    1 ≤ hM.posInertia :=
  (lemma_2_4_case3_aux hM u hc (isHermitian_add_smul_vecMulVec hM u c) hx hcx).1

/-- Case (3) of the rank-one negative update (`c < 0`, `u = M *ᵥ x`, `c * (x ⬝ᵥ u) < -1`):
positive inertia decreases by `1` and negative inertia increases by `1`. -/
theorem lemma_2_4_case3 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) < -1) :
    hMc.posInertia = hM.posInertia - 1 ∧ hMc.negInertia = hM.negInertia + 1 :=
  (lemma_2_4_case3_aux hM u hc hMc hx hcx).2

private lemma lemma_2_4_case4_aux {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) = -1) :
    1 ≤ hM.posInertia ∧
      hMc.posInertia = hM.posInertia - 1 ∧ hMc.negInertia = hM.negInertia := by
  classical
  obtain ⟨hrk, hsig⟩ := lemma_2_4_range_rank_sig hM hc hx
  have hs_zero : (-c⁻¹ - x ⬝ᵥ u : ℝ) = 0 := by
    have hmul : (-c) * (-c⁻¹ - x ⬝ᵥ u) = 0 := by
      rw [neg_mul_neg_inv_sub_eq hc.ne]
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (neg_pos.mpr hc).ne'
  have hS_zero : (Matrix.diagonal fun _ : Fin 1 ↦ -c⁻¹ - x ⬝ᵥ u) = 0 := by
    ext i j
    simp [hs_zero]
  rw [hS_zero, Matrix.rank_zero, add_zero] at hrk
  rw [hS_zero, Matrix.signature_zero, add_zero] at hsig
  obtain ⟨hp1, hn1⟩ := two_mul_inertia_eq_rank_sig hMc
  obtain ⟨hp2, hn2⟩ := two_mul_inertia_eq_rank_sig hM
  omega

/-- In case (4) of the rank-one negative update, `M` has positive inertia at least `1`. -/
theorem lemma_2_4_case4_one_le_posInertia {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    {x : ι → ℝ} (hx : u = M *ᵥ x) (hcx : c * (x ⬝ᵥ u) = -1) :
    1 ≤ hM.posInertia :=
  (lemma_2_4_case4_aux hM u hc (isHermitian_add_smul_vecMulVec hM u c) hx hcx).1

/-- Case (4) of the rank-one negative update (`c < 0`, `u = M *ᵥ x`, `c * (x ⬝ᵥ u) = -1`):
positive inertia decreases by `1` and negative inertia is unchanged. -/
theorem lemma_2_4_case4 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : c < 0)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) = -1) :
    hMc.posInertia = hM.posInertia - 1 ∧ hMc.negInertia = hM.negInertia :=
  (lemma_2_4_case4_aux hM u hc hMc hx hcx).2

private lemma neg_inertia_add_smul_vecMulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (u : ι → ℝ) (c : ℝ) (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian)
    (hNeg : (-M + (-c) • Matrix.vecMulVec u u).IsHermitian) :
    hNeg.posInertia = hMc.negInertia ∧ hNeg.negInertia = hMc.posInertia := by
  have heq : -M + (-c) • Matrix.vecMulVec u u = -(M + c • Matrix.vecMulVec u u) := by
    rw [neg_smul, neg_add]
  have hp : hNeg.posInertia = hMc.neg.posInertia := posInertia_congr_eq heq hNeg hMc.neg
  have hn : hNeg.negInertia = hMc.neg.negInertia := negInertia_congr_eq heq hNeg hMc.neg
  rw [hMc.posInertia_neg] at hp
  rw [hMc.negInertia_neg] at hn
  exact ⟨hp, hn⟩

private lemma neg_mulVec_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (-M) *ᵥ (-x) = M *ᵥ x := by
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

/-- Case (1) of the rank-one positive update (`c > 0`, `u ∉ range M`): positive inertia
increases by `1` and negative inertia is unchanged. -/
theorem lemma_2_5_case1 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) (hu : u ∉ Set.range M.mulVec) :
    hMc.posInertia = hM.posInertia + 1 ∧ hMc.negInertia = hM.negInertia := by
  have hNeg : (-M + (-c) • Matrix.vecMulVec u u).IsHermitian :=
    isHermitian_add_smul_vecMulVec hM.neg u (-c)
  have hu' : u ∉ Set.range (-M).mulVec := by
    rintro ⟨y, hy⟩
    exact hu ⟨-y, by simpa [Matrix.neg_mulVec, Matrix.mulVec_neg] using hy⟩
  have h24 := lemma_2_4_case1 hM.neg u (neg_lt_zero.mpr hc) hNeg hu'
  have hsw := neg_inertia_add_smul_vecMulVec u c hMc hNeg
  rw [hM.posInertia_neg, hM.negInertia_neg] at h24
  omega

/-- Case (2) of the rank-one positive update (`c > 0`, `u = M *ᵥ x`, `-1 < c * (x ⬝ᵥ u)`):
both positive and negative inertia are unchanged. -/
theorem lemma_2_5_case2 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : -1 < c * (x ⬝ᵥ u)) :
    hMc.posInertia = hM.posInertia ∧ hMc.negInertia = hM.negInertia := by
  have hNeg : (-M + (-c) • Matrix.vecMulVec u u).IsHermitian :=
    isHermitian_add_smul_vecMulVec hM.neg u (-c)
  have hx' : u = (-M) *ᵥ (-x) := by rw [neg_mulVec_neg, hx]
  have hcx' : -1 < (-c) * ((-x) ⬝ᵥ u) := by simpa using hcx
  have h24 := lemma_2_4_case2 hM.neg u (neg_lt_zero.mpr hc) hNeg hx' hcx'
  have hsw := neg_inertia_add_smul_vecMulVec u c hMc hNeg
  rw [hM.posInertia_neg, hM.negInertia_neg] at h24
  omega

/-- In case (3) of the rank-one positive update, `M` has negative inertia at least `1`. -/
theorem lemma_2_5_case3_one_le_negInertia {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    {x : ι → ℝ} (hx : u = M *ᵥ x) (hcx : c * (x ⬝ᵥ u) < -1) :
    1 ≤ hM.negInertia := by
  have h := lemma_2_4_case3_one_le_posInertia hM.neg u (neg_lt_zero.mpr hc) (x := -x)
    (by rw [neg_mulVec_neg, hx]) (by simpa using hcx)
  simpa [hM.posInertia_neg] using h

/-- Case (3) of the rank-one positive update (`c > 0`, `u = M *ᵥ x`, `c * (x ⬝ᵥ u) < -1`):
positive inertia increases by `1` and negative inertia decreases by `1`. -/
theorem lemma_2_5_case3 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) < -1) :
    hMc.posInertia = hM.posInertia + 1 ∧ hMc.negInertia = hM.negInertia - 1 := by
  have hNeg : (-M + (-c) • Matrix.vecMulVec u u).IsHermitian :=
    isHermitian_add_smul_vecMulVec hM.neg u (-c)
  have hx' : u = (-M) *ᵥ (-x) := by rw [neg_mulVec_neg, hx]
  have hcx' : (-c) * ((-x) ⬝ᵥ u) < -1 := by simpa using hcx
  have h24 := lemma_2_4_case3 hM.neg u (neg_lt_zero.mpr hc) hNeg hx' hcx'
  have hsw := neg_inertia_add_smul_vecMulVec u c hMc hNeg
  rw [hM.posInertia_neg, hM.negInertia_neg] at h24
  omega

/-- In case (4) of the rank-one positive update, `M` has negative inertia at least `1`. -/
theorem lemma_2_5_case4_one_le_negInertia {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    {x : ι → ℝ} (hx : u = M *ᵥ x) (hcx : c * (x ⬝ᵥ u) = -1) :
    1 ≤ hM.negInertia := by
  have h := lemma_2_4_case4_one_le_posInertia hM.neg u (neg_lt_zero.mpr hc) (x := -x)
    (by rw [neg_mulVec_neg, hx]) (by simpa using hcx)
  simpa [hM.posInertia_neg] using h

/-- Case (4) of the rank-one positive update (`c > 0`, `u = M *ᵥ x`, `c * (x ⬝ᵥ u) = -1`):
positive inertia is unchanged and negative inertia decreases by `1`. -/
theorem lemma_2_5_case4 {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hMc : (M + c • Matrix.vecMulVec u u).IsHermitian) {x : ι → ℝ} (hx : u = M *ᵥ x)
    (hcx : c * (x ⬝ᵥ u) = -1) :
    hMc.posInertia = hM.posInertia ∧ hMc.negInertia = hM.negInertia - 1 := by
  have hNeg : (-M + (-c) • Matrix.vecMulVec u u).IsHermitian :=
    isHermitian_add_smul_vecMulVec hM.neg u (-c)
  have hx' : u = (-M) *ᵥ (-x) := by rw [neg_mulVec_neg, hx]
  have hcx' : (-c) * ((-x) ⬝ᵥ u) = -1 := by simpa using hcx
  have h24 := lemma_2_4_case4 hM.neg u (neg_lt_zero.mpr hc) hNeg hx' hcx'
  have hsw := neg_inertia_add_smul_vecMulVec u c hMc hNeg
  rw [hM.posInertia_neg, hM.negInertia_neg] at h24
  omega

end RankOneInertia

end Papers.arxiv_2402_11787
