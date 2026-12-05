module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.Basic
public import PaperLib.LinearAlgebra.Matrix.StochasticDivisible
public import PaperLib.Analysis.Matrix.SimilarityNorm

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Stochastic Root Exponents and Limits (`arXiv:2409.11125`, Section 4)

Formalization of Section 4 of Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Diagonal similarity reduction (`diagSimilarityStochastic`)**:
   - Every entrywise nonnegative irreducible matrix `A` with Perron root `r > 0` and positive right
     eigenvector `u > 0` (`A *ᵥ u = r • u`) is diagonally similar via `diagonal u` to the
     irreducible row-stochastic matrix `(diagonal u)⁻¹ * (r⁻¹ • A) * diagonal u`, preserving
     powers and matching nonnegative root exponents with stochastic root exponents.
2. **Basic properties of `P_+(A)` (Lemma `\label{lem:P+_basic}`)**:
   - Divisibility closure `dvd_mem_stochasticRootExponents` and period-coprimality
     `stochasticRootExponents A ⊆ coprimePosNat (matrixPeriod A)` proved via return-time periods.
3. **Unit-modulus irreducible stochastic matrices (Lemma `\label{lem:all_eigs_abs_1}`)**:
   - Every nonsingular irreducible row-stochastic matrix whose eigenvalues all lie on the unit
     circle is permutation-similar to `Matrix.directedCycle ℝ n`.
4. **Structure of stochastic root limits (Proposition `\label{prop:on limits}`)**:
   - When `A` is irreducible, arbitrarily finely divisible, and has stationary distribution `w`,
     `stochasticRootLimits A` is nonempty, and every `L ∈ stochasticRootLimits A` is
     row-stochastic with `w ᵥ* L = w` and permutation-similar to a direct sum of
     `algMult 1 (L.map Complex.ofReal)` irreducible row-stochastic blocks.
5. **Nonsingular stochastic root limits (Theorem `\label{thm:nonsinglimit}`)**:
   - When `A` is nonsingular, irreducible, and arbitrarily finely divisible, every
     `L ∈ stochasticRootLimits A` is permutation-similar to a direct sum of directed cycles
     whose sizes sum to `n` and whose block count equals `algMult 1 (L.map Complex.ofReal)`.
   - Moreover, `A` commutes with every `L ∈ stochasticRootLimits A`, so an irreducible
     `L ∈ stochasticRootLimits A` forces `IsPermSimilar L (directedCycle ℝ n)` and
     complex diagonalizability `IsComplexDiagonalizable (A.map Complex.ofReal)` (and circulant
     structure when `L = directedCycle ℝ n`).
6. **Orders of block-cycle limits and `L * A₀` constructions (Proposition 4.8 and
   Theorem `\label{prop:LA}`)**:
   - Exact order characterization `L ^ c = 1 ↔ c ∈ arithProgPos l₀ 0` for `1 ≤ c` and
     `l₀ = Finset.univ.lcm sizes`.
   - For `L` permutation-similar to a direct sum of directed cycles of positive sizes and `A₀`
     admitting either a commuting Metzler zero-row-sum generator `Q` (`A₀ = NormedSpace.exp Q`)
     or a commuting convergent family of stochastic roots, `A = L * A₀` is row-stochastic with
     `L ∈ stochasticRootLimits A` and `coprimePosNat l₀ ⊆ stochasticRootExponents A`.

## Main declarations

* `nonnegMatrices`, `diagSimilarityStochastic`,
  `diagSimilarityStochastic_mem_rowStochastic`, `isIrreducible_diagSimilarityStochastic_iff`,
  `diagSimilarityStochastic_pow`, `stochasticRootExponents_diagSimilarityStochastic_eq`
* `isIrreducible_of_pow_isIrreducible`,
  `stochasticRootExponents_subset_coprimePosNat_matrixPeriod`, `lem_P_plus_basic`
* `lem_all_eigs_abs_1`
* `prop_on_limits`
* `isUnit_det_of_mem_stochasticRootLimits`, `thm_nonsinglimit`
* `commute_of_mem_stochasticRootLimits`,
  `isComplexDiagonalizable_of_mem_stochasticRootLimits_directedCycle`
* `prop_blockCycle_pow_eq_one_iff`, `thm_LA_of_commuting_roots`, `thm_LA`,
  `thm_LA_noncommuting_generator_counterexample`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Section 4, excluding concrete numerical
examples (`Examples.lean`):
* Diagonal similarity reduction (Section 4 intro): `diagSimilarityStochastic`,
  `diagSimilarityStochastic_mem_rowStochastic`, `isIrreducible_diagSimilarityStochastic_iff`,
  `stochasticRootExponents_diagSimilarityStochastic_eq`.
* Lemma `\label{lem:P+_basic}`: `stochasticRootExponents_subset_coprimePosNat_matrixPeriod`,
  `lem_P_plus_basic`.
* Lemma `\label{lem:all_eigs_abs_1}`: `lem_all_eigs_abs_1`.
* Proposition `\label{prop:on limits}`: `prop_on_limits`.
* Theorem `\label{thm:nonsinglimit}` and Corollary `\label{cor:A,L simple eigs}` remark:
  `thm_nonsinglimit`, `commute_of_mem_stochasticRootLimits`,
  `isComplexDiagonalizable_of_mem_stochasticRootLimits_directedCycle`.
* Proposition following Example `\label{ex:small limits}` and Theorem `\label{prop:LA}`:
  `prop_blockCycle_pow_eq_one_iff`, `thm_LA_of_commuting_roots`, `thm_LA`,
  `thm_LA_noncommuting_generator_counterexample`.

## Formalization Notes

1. **Theorem `\label{prop:LA}` (`AFDmatrices.tex`, lines 746–758) non-commuting generator step**:
   The proof deduces `(L exp(Q / (k l₀ + 1)))^{k l₀ + 1} = L^{k l₀ + 1} exp Q = L A₀` from
   `Commute A₀ L` (`A₀ = exp Q`), which requires `Commute Q L`.
   `thm_LA_noncommuting_generator_counterexample` constructs `n = 3`, `L = 1 ⊕ C₂` (`l₀ = 2`), and
   `Q = (4π / √3) • (C₃ - 1)` where `A₀ = exp Q ∈ S_3^+` is nonsingular, infinitely divisible,
   and commutes with `L`, yet `¬ Commute Q L` and `(L exp(Q / 3))^3 ≠ L A₀`. `thm_LA` and
   `thm_LA_of_commuting_roots` state the repaired commuting-generator and commuting-root theorems.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Diagonal similarity reduction to row-stochastic matrices -/

section DiagonalSimilarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of entrywise nonnegative real `ι × ι` matrices. -/
def nonnegMatrices (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {M : Matrix ι ι ℝ | ∀ i j, 0 ≤ M i j}

/-- Definitional expansion of `nonnegMatrices`. -/
theorem nonnegMatrices_def (ι : Type*) :
    nonnegMatrices ι = {M : Matrix ι ι ℝ | ∀ i j, 0 ≤ M i j} := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp, grind =]
theorem mem_nonnegMatrices {M : Matrix ι ι ℝ} :
    M ∈ nonnegMatrices ι ↔ ∀ i j, 0 ≤ M i j := Iff.rfl

/-- Diagonal similarity rescaling `(diagonal u)⁻¹ * (r⁻¹ • A) * diagonal u` converting an
entrywise nonnegative matrix `A` with `A *ᵥ u = r • u` (`r > 0`, `u > 0`) into a row-stochastic
matrix. -/
noncomputable def diagSimilarityStochastic (r : ℝ) (u : ι → ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (diagonal u)⁻¹ * (r⁻¹ • A) * diagonal u

/-- Definitional expansion of `diagSimilarityStochastic`. -/
theorem diagSimilarityStochastic_def (r : ℝ) (u : ι → ℝ) (A : Matrix ι ι ℝ) :
    diagSimilarityStochastic r u A = (diagonal u)⁻¹ * (r⁻¹ • A) * diagonal u := rfl

private lemma inv_diagonal_eq {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) :
    (diagonal u)⁻¹ = diagonal (fun i ↦ (u i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hu i)]
  · simp [hij]

@[simp, grind =]
theorem diagSimilarityStochastic_apply {r : ℝ} {u : ι → ℝ} (hu : ∀ i, u i ≠ 0)
    (A : Matrix ι ι ℝ) (i j : ι) :
    diagSimilarityStochastic r u A i j = (u i)⁻¹ * r⁻¹ * A i j * u j := by
  rw [diagSimilarityStochastic_def, inv_diagonal_eq hu]
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  ring

/-- If `A` is entrywise nonnegative and `A *ᵥ u = r • u` with `r > 0` and `u > 0`, then
`diagSimilarityStochastic r u A` is row-stochastic. -/
theorem diagSimilarityStochastic_mem_rowStochastic {A : Matrix ι ι ℝ}
    (hA : A ∈ nonnegMatrices ι) {r : ℝ} (hr : 0 < r) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hAu : A *ᵥ u = r • u) : diagSimilarityStochastic r u A ∈ rowStochastic ℝ ι := by
  have hu_ne : ∀ i, u i ≠ 0 := fun i ↦ (hu i).ne'
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [diagSimilarityStochastic_apply hu_ne]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (inv_nonneg.mpr hr.le))
      (hA i j)) (hu j).le
  · simp_rw [diagSimilarityStochastic_apply hu_ne, mul_assoc ((u i)⁻¹ * r⁻¹), ← Finset.mul_sum]
    have hrow : ∑ j, A i j * u j = r * u i := by
      simpa [mulVec, dotProduct] using congrFun hAu i
    rw [hrow]
    field_simp [hu_ne i, hr.ne']

/-- Natural-number powers commute with diagonal similarity rescaling. -/
theorem diagSimilarityStochastic_pow {r : ℝ} {u : ι → ℝ} (hu : ∀ i, u i ≠ 0)
    (B : Matrix ι ι ℝ) (c : ℕ) :
    (diagSimilarityStochastic r u B) ^ c = diagSimilarityStochastic (r ^ c) u (B ^ c) := by
  induction c with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, diagSimilarityStochastic_def, inv_one, one_smul,
      Matrix.mul_one, nonsing_inv_mul]
    rw [det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i)
  | succ c ih =>
    rw [pow_succ, ih, diagSimilarityStochastic_def, diagSimilarityStochastic_def]
    have hunit : IsUnit (diagonal u).det := by
      rw [det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i)
    have hpow_r : (r ^ c)⁻¹ * r⁻¹ = (r ^ (c + 1))⁻¹ := by
      rw [pow_succ, _root_.mul_inv_rev, mul_comm]
    calc ((diagonal u)⁻¹ * ((r ^ c)⁻¹ • B ^ c) * diagonal u) *
            ((diagonal u)⁻¹ * (r⁻¹ • B) * diagonal u)
        = (diagonal u)⁻¹ * ((r ^ c)⁻¹ • B ^ c) *
            (diagonal u * (diagonal u)⁻¹) * (r⁻¹ • B) * diagonal u := by
            simp only [Matrix.mul_assoc]
      _ = (diagonal u)⁻¹ * (((r ^ c)⁻¹ • B ^ c) * (r⁻¹ • B)) * diagonal u := by
            rw [mul_nonsing_inv _ hunit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (diagonal u)⁻¹ * ((r ^ (c + 1))⁻¹ • B ^ (c + 1)) * diagonal u := by
            rw [smul_mul_smul_comm, ← pow_succ, hpow_r]

/-- Diagonal similarity rescaling by strictly positive `r` and `u` preserves and reflects
irreducibility. -/
theorem isIrreducible_diagSimilarityStochastic_iff {A : Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    (diagSimilarityStochastic r u A).IsIrreducible ↔ A.IsIrreducible := by
  have hu_ne : ∀ i, u i ≠ 0 := fun i ↦ (hu i).ne'
  have hnn_iff : (∀ i j, 0 ≤ diagSimilarityStochastic r u A i j) ↔ ∀ i j, 0 ≤ A i j := by
    refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
    · have h0 := h i j
      rw [diagSimilarityStochastic_apply hu_ne] at h0
      have hpos : 0 < (u i)⁻¹ * r⁻¹ := mul_pos (inv_pos.mpr (hu i)) (inv_pos.mpr hr)
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h0 (hu j)) hpos
    · rw [diagSimilarityStochastic_apply hu_ne]
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (inv_nonneg.mpr hr.le))
        (h i j)) (hu j).le
  have hedge_iff : ∀ {s : ℝ}, 0 < s → ∀ (M : Matrix ι ι ℝ) (i j : ι),
      0 < diagSimilarityStochastic s u M i j ↔ 0 < M i j := fun {s} hs M i j ↦ by
    rw [diagSimilarityStochastic_apply hu_ne]
    have hpos : 0 < (u i)⁻¹ * s⁻¹ := mul_pos (inv_pos.mpr (hu i)) (inv_pos.mpr hs)
    exact ⟨fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h (hu j).le) hpos.le,
      fun h ↦ mul_pos (mul_pos hpos h) (hu j)⟩
  refine ⟨fun hirr ↦ ?_, fun hirr ↦ ?_⟩
  · have hnnA := hnn_iff.mp hirr.nonneg
    rw [isIrreducible_iff_forall_hasAccess hnnA]
    intro i j
    obtain ⟨k, hk1, hk_pos⟩ := hirr.hasAccess i j
    rw [diagSimilarityStochastic_pow hu_ne A k] at hk_pos
    exact ⟨k, hk1, (hedge_iff (pow_pos hr k) (A ^ k) i j).mp hk_pos⟩
  · have hnnP := hnn_iff.mpr hirr.nonneg
    rw [isIrreducible_iff_forall_hasAccess hnnP]
    intro i j
    obtain ⟨k, hk1, hk_pos⟩ := hirr.hasAccess i j
    refine ⟨k, hk1, ?_⟩
    rw [diagSimilarityStochastic_pow hu_ne A k]
    exact (hedge_iff (pow_pos hr k) (A ^ k) i j).mpr hk_pos

/-- Any stochastic root exponent of `diagSimilarityStochastic r u A` is a nonnegative root
exponent of `A`. -/
theorem stochasticRootExponents_diagSimilarityStochastic_subset {A : Matrix ι ι ℝ}
    {r : ℝ} (hr : 0 < r) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    stochasticRootExponents (diagSimilarityStochastic r u A) ⊆
      rootExponents (nonnegMatrices ι) A := by
  have hu_ne : ∀ i, u i ≠ 0 := fun i ↦ (hu i).ne'
  rintro c ⟨hc, B, hB, hpow⟩
  have hB' : B ∈ rowStochastic ℝ ι := hB
  let s : ℝ := r ^ ((c : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
  let B₀ : Matrix ι ι ℝ := s • (diagonal u * B * (diagonal u)⁻¹)
  have hB₀_nn : B₀ ∈ nonnegMatrices ι := by
    intro i j
    rw [mem_rowStochastic_iff_sum] at hB'
    dsimp only [B₀]
    simp only [Matrix.smul_apply, smul_eq_mul, inv_diagonal_eq hu_ne, diagonal_mul, mul_diagonal]
    exact mul_nonneg hs_pos.le (mul_nonneg (mul_nonneg (hu i).le (hB'.1 i j))
      (inv_nonneg.mpr (hu j).le))
  refine ⟨hc, B₀, hB₀_nn, ?_⟩
  have hdiag : diagSimilarityStochastic s u B₀ = B := by
    ext i j
    rw [diagSimilarityStochastic_apply hu_ne]
    dsimp only [B₀]
    simp only [Matrix.smul_apply, smul_eq_mul, inv_diagonal_eq hu_ne, diagonal_mul, mul_diagonal]
    field_simp [hu_ne i, hu_ne j, hs_pos.ne']
  have hsc : s ^ c = r := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hconj := diagSimilarityStochastic_pow (r := s) hu_ne B₀ c
  rw [hdiag, hsc, hpow] at hconj
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hconj
  rw [diagSimilarityStochastic_apply hu_ne, diagSimilarityStochastic_apply hu_ne] at hij
  have hcancel : (u i)⁻¹ * r⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hu_ne i)) (inv_ne_zero hr.ne')
  exact mul_left_cancel₀ hcancel (mul_right_cancel₀ (hu_ne j) hij.symm)

/-- For an irreducible nonnegative matrix `A` with positive Perron root `r` and positive right
eigenvector `u`, nonnegative root exponents of `A` coincide with stochastic root exponents of
`diagSimilarityStochastic r u A`. -/
theorem stochasticRootExponents_diagSimilarityStochastic_eq [Nonempty ι] {A : Matrix ι ι ℝ}
    (hirr : A.IsIrreducible) {r : ℝ} (hr : 0 < r) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hAu : A *ᵥ u = r • u) :
    stochasticRootExponents (diagSimilarityStochastic r u A) =
      rootExponents (nonnegMatrices ι) A := by
  refine Set.Subset.antisymm (stochasticRootExponents_diagSimilarityStochastic_subset hr hu) ?_
  have hu_ne : ∀ i, u i ≠ 0 := fun i ↦ (hu i).ne'
  rintro c ⟨hc, B, hB_nn, hpow⟩
  let P : Matrix ι ι ℝ := diagSimilarityStochastic r u A
  have hP_sto : P ∈ rowStochastic ℝ ι :=
    diagSimilarityStochastic_mem_rowStochastic hirr.nonneg hr hu hAu
  have hP_irr : P.IsIrreducible :=
    (isIrreducible_diagSimilarityStochastic_iff hr hu).mpr hirr
  let s : ℝ := r ^ ((c : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
  have hsc : s ^ c = r := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let Q : Matrix ι ι ℝ := diagSimilarityStochastic s u B
  have hQ_nn : ∀ i j, 0 ≤ Q i j := fun i j ↦ by
    dsimp only [Q]
    rw [diagSimilarityStochastic_apply hu_ne]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (inv_nonneg.mpr hs_pos.le))
      (hB_nn i j)) (hu j).le
  have hQ_pow : Q ^ c = P := by
    dsimp only [Q, P]
    rw [diagSimilarityStochastic_pow hu_ne B c, hsc, hpow]
  have hQ_irr : Q.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hQ_nn]
    intro i j
    obtain ⟨m, hm1, hm_pos⟩ := hP_irr.hasAccess i j
    refine ⟨c * m, Nat.mul_pos hc hm1, ?_⟩
    rwa [pow_mul, hQ_pow]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hy_nn : (0 : ι → ℝ) ≤ Q *ᵥ 1 := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQ_nn i j) zero_le_one
  have hy_ne : Q *ᵥ 1 ≠ 0 := by
    intro h0
    have hi₀ : ∑ j, Q i₀ j = 0 := by simpa [mulVec, dotProduct] using congrFun h0 i₀
    have hrow0 : ∀ j, Q i₀ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hQ_nn i₀ a).mp hi₀ j (Finset.mem_univ j)
    obtain ⟨k, hk1, hk_pos⟩ := hQ_irr.hasAccess i₀ i₀
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [pow_succ', Matrix.mul_apply] at hk_pos
    simp [hrow0] at hk_pos
  have hPy : P *ᵥ (Q *ᵥ 1) = (1 : ℝ) • (Q *ᵥ 1) := by
    rw [one_smul, mulVec_mulVec, ← hQ_pow, (Commute.self_pow Q c).symm.eq, ← mulVec_mulVec,
      hQ_pow, hP_sto.2]
  obtain ⟨α, hα, hy_eq⟩ := hP_irr.exists_pos_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one)
    (by rw [one_smul]; exact hP_sto.2) hy_nn hy_ne hPy
  have hQ_pow_one : ∀ k : ℕ, (Q ^ k) *ᵥ 1 = α ^ k • 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hy_eq, smul_smul, ← pow_succ]
      rfl
  have hα_pow : α ^ c = 1 := by
    have h1 := congrFun (hQ_pow_one c) i₀
    rw [hQ_pow, hP_sto.2] at h1
    simpa using h1.symm
  have hα_one : α = 1 :=
    (pow_left_inj₀ hα.le zero_le_one (by omega)).mp (hα_pow.trans (one_pow c).symm)
  rw [hα_one, one_smul] at hy_eq
  exact ⟨hc, Q, ⟨hQ_nn, hy_eq⟩, hQ_pow⟩

end DiagonalSimilarity

/-! ### 2. Basic properties of `P_+(A)` (Lemma 4.1) -/

section LemmaPPlusBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any entrywise nonnegative matrix `B` with `B ^ c = A` (`1 ≤ c`) is irreducible whenever `A`
is irreducible. -/
theorem isIrreducible_of_pow_isIrreducible {A B : Matrix ι ι ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) {c : ℕ} (hc : 1 ≤ c) (hpow : B ^ c = A)
    (hirr : A.IsIrreducible) : B.IsIrreducible := by
  rw [isIrreducible_iff_forall_hasAccess hB_nn]
  intro i j
  obtain ⟨m, hm1, hm_pos⟩ := hirr.hasAccess i j
  refine ⟨c * m, Nat.mul_pos hc hm1, ?_⟩
  rwa [pow_mul, hpow]

private lemma pow_mul_diag_pos_of_pow_diag_pos {B : Matrix ι ι ℝ} (hB_nn : ∀ i j, 0 ≤ B i j)
    {i₀ : ι} {k : ℕ} (hk : 0 < (B ^ k) i₀ i₀) (s : ℕ) :
    0 < (B ^ ((s + 1) * k)) i₀ i₀ := by
  have hpow_nn : ∀ m : ℕ, ∀ a b : ι, 0 ≤ (B ^ m) a b := fun m a b ↦ by
    induction m generalizing a b with
    | zero => by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih a x) (hB_nn x b)
  induction s with
  | zero => simpa using hk
  | succ s ih =>
    have hexp : (s + 1 + 1) * k = (s + 1) * k + k := by ring
    rw [hexp, pow_add, Matrix.mul_apply]
    have hterm : 0 < (B ^ ((s + 1) * k)) i₀ i₀ * (B ^ k) i₀ i₀ := mul_pos ih hk
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun x _ ↦ mul_nonneg (hpow_nn ((s + 1) * k) i₀ x) (hpow_nn k x i₀)) (Finset.mem_univ i₀))

/-- **Lemma 4.1 (2)**: for an irreducible row-stochastic matrix `A`,
every `c ∈ stochasticRootExponents A` is coprime to `matrixPeriod A`. -/
theorem stochasticRootExponents_subset_coprimePosNat_matrixPeriod [Nonempty ι]
    {A : Matrix ι ι ℝ} (_hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) :
    stochasticRootExponents A ⊆ coprimePosNat (matrixPeriod A) := by
  rintro c ⟨hc, B, hB, hpow⟩
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ nonneg_of_mem_rowStochastic hB
  have hirrB : B.IsIrreducible := isIrreducible_of_pow_isIrreducible hB_nn hc hpow hirr
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hperA : matrixPeriod A = statePeriod A i₀ := matrixPeriod_eq_statePeriod hirr i₀
  have hperB : matrixPeriod B = statePeriod B i₀ := matrixPeriod_eq_statePeriod hirrB i₀
  have hj₀ : ∃ j₀ : ι, 0 < B i₀ j₀ := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ j : ι, B i₀ j = 0 := fun j ↦ le_antisymm (hno j) (hB_nn i₀ j)
    have hsum := sum_row_of_mem_rowStochastic hB i₀
    simp [hall0] at hsum
  obtain ⟨j₀, hj₀_pos⟩ := hj₀
  obtain ⟨m, hm1, hm_pos⟩ := hirr.hasAccess i₀ j₀
  obtain ⟨r, hr1, hr_pos⟩ := hirrB.hasAccess j₀ i₀
  have hB_pow_nn : ∀ k : ℕ, ∀ a b : ι, 0 ≤ (B ^ k) a b := fun k a b ↦ by
    induction k generalizing a b with
    | zero => by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih a x) (hB_nn x b)
  have hret1 : 0 < (B ^ (1 + r)) i₀ i₀ := by
    rw [pow_add, pow_one, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hj₀_pos hr_pos)
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hB_nn i₀ x) (hB_pow_nn r x i₀))
        (Finset.mem_univ j₀))
  have hret2 : 0 < (B ^ (c * m + r)) i₀ i₀ := by
    rw [pow_add, Matrix.mul_apply]
    have hcm_pos : 0 < (B ^ (c * m)) i₀ j₀ := by rwa [pow_mul, hpow]
    exact lt_of_lt_of_le (mul_pos hcm_pos hr_pos)
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hB_pow_nn (c * m) i₀ x) (hB_pow_nn r x i₀))
        (Finset.mem_univ j₀))
  have hdvdB1 : statePeriod B i₀ ∣ 1 + r := statePeriod_dvd_of_pow_pos (by omega) hret1
  have hdvdB2 : statePeriod B i₀ ∣ c * m + r := statePeriod_dvd_of_pow_pos (by omega) hret2
  have hdvdA_B : statePeriod A i₀ ∣ statePeriod B i₀ := by
    rw [dvd_statePeriod_iff]
    intro k hk1 hk_pos
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hc
    have hAk_pos : 0 < (A ^ k) i₀ i₀ := by
      rw [← hpow, ← pow_mul]
      exact pow_mul_diag_pos_of_pow_diag_pos hB_nn hk_pos s
    exact statePeriod_dvd_of_pow_pos hk1 hAk_pos
  have hdvdB_sub : (statePeriod B i₀ : ℤ) ∣ (c : ℤ) * (m : ℤ) - 1 := by
    have h1 : (statePeriod B i₀ : ℤ) ∣ ((1 + r : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvdB1
    have h2 : (statePeriod B i₀ : ℤ) ∣ ((c * m + r : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvdB2
    have hdiff := dvd_sub h2 h1
    push_cast at hdiff
    convert hdiff using 1
    ring
  have hdvdA_sub : (statePeriod A i₀ : ℤ) ∣ (c : ℤ) * (m : ℤ) - 1 :=
    dvd_trans (Int.ofNat_dvd.mpr hdvdA_B) hdvdB_sub
  refine ⟨hc, ?_⟩
  rw [hperA, Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  have hdvd_c : (Nat.gcd c (statePeriod A i₀) : ℤ) ∣ (c : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.gcd_dvd_left c _)
  have hdvd_h : (Nat.gcd c (statePeriod A i₀) : ℤ) ∣ (statePeriod A i₀ : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.gcd_dvd_right c _)
  have hdvd_one : (Nat.gcd c (statePeriod A i₀) : ℤ) ∣ 1 := by
    have hcm : (Nat.gcd c (statePeriod A i₀) : ℤ) ∣ (c : ℤ) * (m : ℤ) :=
      dvd_mul_of_dvd_left hdvd_c (m : ℤ)
    have hsub := dvd_sub hcm (dvd_trans hdvd_h hdvdA_sub)
    convert hsub using 1
    ring
  exact hne1 (Int.ofNat_dvd.mp hdvd_one |> Nat.dvd_one.mp)

/-- **Lemma 4.1**: for an irreducible row-stochastic matrix `A`,
`stochasticRootExponents A` is closed under positive divisors and contained in
`coprimePosNat (matrixPeriod A)`. -/
theorem lem_P_plus_basic [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) :
    (∀ {a b : ℕ}, a ∈ stochasticRootExponents A → 1 ≤ b → b ∣ a →
      b ∈ stochasticRootExponents A) ∧
    stochasticRootExponents A ⊆ coprimePosNat (matrixPeriod A) :=
  ⟨fun ha hb hdvd ↦ dvd_mem_stochasticRootExponents ha hb hdvd,
   stochasticRootExponents_subset_coprimePosNat_matrixPeriod hA hirr⟩

end LemmaPPlusBasic

/-! ### 3. Irreducible stochastic matrices with unit-modulus eigenvalues (Lemma 4.2) -/

section LemmaAllEigsAbsOne

/-- **Lemma 4.2**: if `A ∈ rowStochastic ℝ (Fin n)` is nonsingular
and irreducible and every nonzero complex eigenvalue `lam` of `A` satisfies `‖lam‖ = 1`, then
`IsPermSimilar A (directedCycle ℝ n)`. -/
theorem lem_all_eigs_abs_1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hdet : IsUnit A.det) (hirr : A.IsIrreducible)
    (heig : ∀ lam ∈ nonzeroSpectrum (A.map Complex.ofReal), ‖lam‖ = 1) :
    IsPermSimilar A (directedCycle ℝ n) := by
  refine isPermSimilar_directedCycle_of_isIrreducible_of_forall_eigenvalue_norm_eq_one hA hirr ?_
  intro lam hlam
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have hdetC : (A.map Complex.ofReal).det = 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, hlam, mul_zero]
    rw [show (A.map Complex.ofReal).det = (A.det : ℂ) from
      (RingHom.map_det Complex.ofRealHom A).symm, Complex.ofReal_eq_zero] at hdetC
    exact hdet.ne_zero hdetC
  exact heig lam (mem_nonzeroSpectrum.mpr ⟨hlam0, hlam⟩)

end LemmaAllEigsAbsOne

/-! ### 4. Structure of stochastic root limits (Proposition 4.4) -/

section PropOnLimits

private lemma algMult_one_ofReal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    algMult 1 (L.map Complex.ofReal) = L.charpoly.rootMultiplicity 1 := by
  rw [algMult_def]
  change ((L.map Complex.ofRealHom).charpoly).rootMultiplicity (Complex.ofRealHom 1) =
    L.charpoly.rootMultiplicity 1
  rw [Matrix.charpoly_map]
  exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm

/-- **Proposition 4.4**: if `A` is irreducible, arbitrarily finely
divisible, and has stationary distribution `w`, then `stochasticRootLimits A` is nonempty, and every
`L ∈ stochasticRootLimits A` is row-stochastic with `w ᵥ* L = w` and permutation-similar to a
block-diagonal direct sum of `algMult 1 (L.map Complex.ofReal)` irreducible row-stochastic
blocks. -/
theorem prop_on_limits {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hAFD : IsArbitrarilyFinelyDivisible A) {w : Fin n → ℝ} (hw : IsStationaryDist A w) :
    (stochasticRootLimits A).Nonempty ∧
      ∀ L ∈ stochasticRootLimits A,
        L ∈ rowStochastic ℝ (Fin n) ∧ w ᵥ* L = w ∧
          ∃ (t : ℕ) (sizes : Fin t → ℕ) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
            (blocks : ∀ k, Matrix (Fin (sizes k)) (Fin (sizes k)) ℝ),
            t = algMult 1 (L.map Complex.ofReal) ∧
              (∀ k, 1 ≤ sizes k) ∧ ∑ k, sizes k = n ∧
              (∀ k, blocks k ∈ rowStochastic ℝ (Fin (sizes k)) ∧ (blocks k).IsIrreducible) ∧
              IsPermSimilar L (sigmaBlockDiagEquiv blocks e) := by
  have hne : Nonempty (Fin n) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hsum := hw.2.1
    simp at hsum
  refine ⟨stochasticRootLimits_nonempty_of_isArbitrarilyFinelyDivisible hAFD, fun L hL ↦ ?_⟩
  have hL_sto : L ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  obtain ⟨c, B, _, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  obtain ⟨w₀, _, hw_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hA hirr
  have hw0_eq : w = w₀ := hw_uniq w hw
  have hwB : ∀ i : ℕ, w ᵥ* B i = w := fun i ↦ by
    have hirrB : (B i).IsIrreducible :=
      isIrreducible_of_pow_isIrreducible (fun a b ↦ nonneg_of_mem_rowStochastic (hBS i))
        (hc1 i) (hpow i) hirr
    obtain ⟨v, hv, _⟩ := existsUnique_isStationaryDist_of_isIrreducible (hBS i) hirrB
    have hvA : IsStationaryDist A v :=
      ⟨hv.1, hv.2.1, by rw [← hpow i]; exact isStationaryDist_vecMul_pow hv (c i)⟩
    have hvw : v = w₀ := hw_uniq v hvA
    rw [hw0_eq, ← hvw]
    exact hv.2.2
  have hwL : w ᵥ* L = w := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ w ᵥ* M) := by
      refine continuous_pi fun j ↦ ?_
      simp only [vecMul, dotProduct]
      refine Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ ?_
      simp only [Finset.sum_insert hi]
      have hterm : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ w i * M i j) :=
        continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
      exact hterm.add ih
    have ht : Tendsto (fun i : ℕ ↦ w ᵥ* B i) atTop (𝓝 (w ᵥ* L)) :=
      (hcont.tendsto L).comp hlim
    simp_rw [hwB] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  obtain ⟨t, sizes, blocks, e, hsizes, hsum, hblocks, hperm, ht⟩ :=
    exists_permSimilar_sigmaBlockDiagEquiv_of_mem_rowStochastic_of_pos_vecMul hL_sto hw.1 hwL
  exact ⟨hL_sto, hwL, t, sizes, e, blocks, ht.trans (algMult_one_ofReal L).symm,
    hsizes, hsum, hblocks, hperm⟩

end PropOnLimits

/-! ### 5. Nonsingular stochastic root limits (Theorem 4.6 & Corollary) -/

section TheoremNonsingLimit

private lemma abs_det_eq_one_of_mem_stochasticRootLimits {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit A.det) (hL : L ∈ stochasticRootLimits A) : |L.det| = 1 := by
  obtain ⟨c, B, hc_mono, hc1, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hA_pos : 0 < |A.det| := abs_pos.mpr hdet.ne_zero
  have hseq : ∀ i : ℕ, |(B i).det| = |A.det| ^ ((c i : ℝ)⁻¹) := fun i ↦ by
    have hpow_det : |(B i).det| ^ (c i) = (|A.det| ^ ((c i : ℝ)⁻¹)) ^ (c i) := by
      rw [← abs_pow, ← Matrix.det_pow, hpow i, ← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by have := hc1 i; omega)), Real.rpow_one]
    exact (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg hA_pos.le _)
      (by have := hc1 i; omega)).mp hpow_det
  have hlim_det : Tendsto (fun i : ℕ ↦ |(B i).det|) atTop (𝓝 |L.det|) :=
    ((continuous_abs.comp (Continuous.matrix_det continuous_id)).tendsto L).comp hlim
  have hlim_rpow : Tendsto (fun i : ℕ ↦ |A.det| ^ ((c i : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun i : ℕ ↦ (c i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hc_mono.tendsto_atTop)
    have hcont := ((Real.continuous_const_rpow hA_pos.ne').tendsto 0).comp hexp
    simpa [Function.comp_def, Real.rpow_zero] using hcont
  simp_rw [hseq] at hlim_det
  exact tendsto_nhds_unique hlim_det hlim_rpow

/-- Every limit `L ∈ stochasticRootLimits A` of a nonsingular matrix `A` satisfies `|L.det| = 1`
and is nonsingular (`IsUnit L.det`). -/
theorem isUnit_det_of_mem_stochasticRootLimits {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit A.det) (hL : L ∈ stochasticRootLimits A) : IsUnit L.det := by
  have habs := abs_det_eq_one_of_mem_stochasticRootLimits hdet hL
  refine Ne.isUnit fun h0 ↦ ?_
  rw [h0, abs_zero] at habs
  exact zero_ne_one habs

private lemma isPermSimilar_sigmaBlockDiagEquiv {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    {blocks₁ blocks₂ : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R}
    (h : ∀ k : Fin t, IsPermSimilar (blocks₁ k) (blocks₂ k))
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    IsPermSimilar (sigmaBlockDiagEquiv blocks₁ e) (sigmaBlockDiagEquiv blocks₂ e) := by
  choose σ hσ using h
  refine ⟨e.symm.trans ((Equiv.sigmaCongrRight σ).trans e), ?_⟩
  ext p q
  simp only [sigmaBlockDiagEquiv_def, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  rcases h1 : e.symm p with ⟨k₁, i⟩
  rcases h2 : e.symm q with ⟨k₂, j⟩
  dsimp only
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [blockDiagonal'_apply_eq]
    have hij := congrArg (fun M : Matrix (Fin (sizes k₁)) (Fin (sizes k₁)) R ↦ M i j) (hσ k₁)
    simpa [reindex_apply, submatrix_apply] using hij
  · simp [blockDiagonal'_apply, hk]

/-- **Theorem 4.6**: let `A ∈ rowStochastic ℝ (Fin n)` be nonsingular
and irreducible with `(stochasticRootExponents A).Infinite`, and let `L ∈ stochasticRootLimits A`.
Then `L` is permutation-similar to a direct sum of `t = algMult 1 (L.map Complex.ofReal)`
directed cycles whose sizes `sizes k ≥ 1` sum to `n`. -/
theorem thm_nonsinglimit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hdet : IsUnit A.det) (hirr : A.IsIrreducible)
    (hAFD : IsArbitrarilyFinelyDivisible A) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L ∈ stochasticRootLimits A) :
    ∃ (t : ℕ) (sizes : Fin t → ℕ) (e : (Σ k, Fin (sizes k)) ≃ Fin n),
      t = algMult 1 (L.map Complex.ofReal) ∧
        (∀ k, 1 ≤ sizes k) ∧ ∑ k, sizes k = n ∧
        IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e) := by
  cases n with
  | zero =>
    have ht0 : algMult 1 (L.map Complex.ofReal) = 0 := by
      rw [algMult_def]
      exact Polynomial.rootMultiplicity_eq_zero (by simp [Matrix.charpoly_isEmpty])
    refine ⟨0, Fin.elim0, Equiv.equivOfIsEmpty _ _, ht0.symm, fun k ↦ Fin.elim0 k, rfl, ?_⟩
    exact ⟨Equiv.refl (Fin 0), Subsingleton.elim _ _⟩
  | succ m =>
    have hL_unit : IsUnit L.det := isUnit_det_of_mem_stochasticRootLimits hdet hL
    have heigL : ∀ nu : ℂ, (L.map Complex.ofReal).charpoly.IsRoot nu → ‖nu‖ = 1 := by
      intro nu hnu
      have hdich : ‖nu‖ = 1 ∨ nu = 0 :=
        isRoot_charpoly_norm_eq_one_or_zero_of_mem_stochasticRootLimits hL (by convert hnu)
      rcases hdich with h1 | rfl
      · exact h1
      · exfalso
        have hdetC : (L.map Complex.ofReal).det = 0 := by
          rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, hnu, mul_zero]
        rw [show (L.map Complex.ofReal).det = (L.det : ℂ) from
          (RingHom.map_det Complex.ofRealHom L).symm, Complex.ofReal_eq_zero] at hdetC
        exact hL_unit.ne_zero hdetC
    obtain ⟨w, hw, _⟩ := existsUnique_isStationaryDist_of_isIrreducible hA hirr
    obtain ⟨_, hprops⟩ := prop_on_limits hA hirr hAFD hw
    obtain ⟨_, _, t, sizes, e, blocks, ht, hsizes, hsum, hblocks, hperm⟩ := hprops L hL
    have hchar_eq : (L.map Complex.ofReal).charpoly =
        ∏ k : Fin t, ((blocks k).map Complex.ofReal).charpoly := by
      have hpermC : IsPermSimilar (L.map Complex.ofReal)
          ((sigmaBlockDiagEquiv blocks e).map Complex.ofReal) := by
        obtain ⟨σ, hσ⟩ := hperm
        exact ⟨σ, by rw [← hσ]; ext i j; rfl⟩
      rw [hpermC.charpoly_eq]
      change ((sigmaBlockDiagEquiv blocks e).map Complex.ofRealHom).charpoly = _
      rw [Matrix.charpoly_map, charpoly_sigmaBlockDiagEquiv, Polynomial.map_prod]
      congr 1
      ext k : 1
      exact (Matrix.charpoly_map (blocks k) Complex.ofRealHom).symm
    have hcyc : ∀ k : Fin t, IsPermSimilar (blocks k) (directedCycle ℝ (sizes k)) := fun k ↦ by
      refine isPermSimilar_directedCycle_of_isIrreducible_of_forall_eigenvalue_norm_eq_one
        (hblocks k).1 (hblocks k).2 fun nu hnu ↦ heigL nu ?_
      rw [Polynomial.IsRoot.def, hchar_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hnu
    exact ⟨t, sizes, e, ht, hsizes, hsum, hperm.trans (isPermSimilar_sigmaBlockDiagEquiv hcyc e)⟩

/-- Every matrix `A` commutes with every limit `L ∈ stochasticRootLimits A` (in particular, when
`L = directedCycle ℝ n`, `A` commutes with `directedCycle ℝ n` and is therefore circulant). -/
theorem commute_of_mem_stochasticRootLimits {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L ∈ stochasticRootLimits A) : Commute A L := by
  obtain ⟨c, B, _, _, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hcommB : ∀ i : ℕ, A * B i = B i * A := fun i ↦ by
    rw [← hpow i]
    exact (Commute.self_pow (B i) (c i)).symm
  have hl : Tendsto (fun i : ℕ ↦ A * B i) atTop (𝓝 (A * L)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto L).comp hlim
  have hr : Tendsto (fun i : ℕ ↦ B i * A) atTop (𝓝 (L * A)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto L).comp hlim
  simp_rw [hcommB] at hl
  exact tendsto_nhds_unique hl hr

private lemma rootMultiplicity_X_pow_sub_one_eq_one {n : ℕ} (hn : 0 < n) {nu : ℂ}
    (hnu : ((X ^ n - 1 : ℂ[X])).IsRoot nu) :
    ((X ^ n - 1 : ℂ[X])).rootMultiplicity nu = 1 := by
  have hp_ne : (X ^ n - 1 : ℂ[X]) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have h1 : (1 : ℂ[X]) = C 1 := by simp
    rw [h1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  have hnu_pow : nu ^ n = 1 := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hnu
  have hnu_ne : nu ≠ 0 := fun h0 ↦ by simp [h0, hn.ne'] at hnu_pow
  have hderiv : Polynomial.eval nu ((X ^ n - 1 : ℂ[X])).derivative ≠ 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hnu_ne)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hnu
  have hderiv_eq : ((X ^ n - 1 : ℂ[X])).derivative =
      (X - C nu) * q.derivative + q := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, add_comm]
  have hq_eval : q.eval nu ≠ 0 := by
    intro hq0
    apply hderiv
    rw [hderiv_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add, hq0]
  have hnot_dvd : ¬ (X - C nu) ∣ q := fun hdvd ↦ hq_eval (Polynomial.dvd_iff_isRoot.mp hdvd)
  rw [hq, Polynomial.rootMultiplicity_mul (by rw [← hq]; exact hp_ne),
    Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl,
    Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hnot_dvd), add_zero]

/-- **Corollary to Theorem 4.6 (Section 4, lines 630–631)**: if `A ∈ rowStochastic ℝ (Fin n)` is
nonsingular and `L ∈ stochasticRootLimits A` satisfies `IsPermSimilar L (directedCycle ℝ n)`, then
`A.map Complex.ofReal` is diagonalizable over `ℂ` (`IsComplexDiagonalizable`). -/
theorem isComplexDiagonalizable_of_mem_stochasticRootLimits_directedCycle {n : ℕ}
    {A L : Matrix (Fin n) (Fin n) ℝ} (hL : L ∈ stochasticRootLimits A)
    (hcyc : IsPermSimilar L (directedCycle ℝ n)) :
    IsComplexDiagonalizable (A.map Complex.ofReal) := by
  cases n with
  | zero =>
    exact ⟨1, Fin.elim0, by simp, Subsingleton.elim _ _⟩
  | succ m =>
    classical
    have hn : 0 < m + 1 := Nat.succ_pos m
    let LC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := L.map Complex.ofReal
    have hLC_char : LC.charpoly = X ^ (m + 1) - 1 := by
      have hcycC : IsPermSimilar LC ((directedCycle ℝ (m + 1)).map Complex.ofReal) := by
        obtain ⟨σ, hσ⟩ := hcyc
        exact ⟨σ, by rw [← hσ]; ext i j; rfl⟩
      rw [hcycC.charpoly_eq]
      change ((directedCycle ℝ (m + 1)).map Complex.ofRealHom).charpoly = _
      rw [Matrix.charpoly_map, charpoly_directedCycle ℝ hn]
      simp
    obtain ⟨c, B, _, hc1, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
    let BC : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i ↦ (B i).map Complex.ofReal
    have hlimC : Tendsto BC atTop (𝓝 LC) :=
      ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto L).comp hlim
    obtain ⟨r, hr, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
      (T := LC.charpoly.roots.toFinset) (U := fun _ ↦ Set.univ) fun _ _ ↦ Filter.univ_mem
    have hdisj : ∀ ν₁ ∈ LC.charpoly.roots.toFinset, ∀ ν₂ ∈ LC.charpoly.roots.toFinset,
        ν₁ ≠ ν₂ → Disjoint (Metric.ball ν₁ r) (Metric.ball ν₂ r) := by
      intro ν₁ h₁ ν₂ h₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hlt := hsep ν₁ h₁ ν₂ h₂ hne
      have htri : dist ν₁ ν₂ ≤ dist ν₁ z + dist z ν₂ := dist_triangle ν₁ z ν₂
      rw [dist_comm ν₁ z] at htri
      linarith [Metric.mem_ball.mp hz₁, Metric.mem_ball.mp hz₂]
    obtain ⟨-, hcounts⟩ := Polynomial.eventually_roots_mem_iUnion_and_countP_eq
      (P := fun i ↦ (BC i).charpoly) (Q := LC.charpoly) (d := m + 1)
      (fun i ↦ Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
      (fun i ↦ by simp) (by simp)
      (fun k ↦ Matrix.tendsto_charpoly_coeff hlimC k) hr hdisj
    have hev_all : ∀ᶠ i in atTop, ∀ ν ∈ LC.charpoly.roots.toFinset,
        Multiset.countP (· ∈ Metric.ball ν r) (BC i).charpoly.roots = 1 := by
      refine (eventually_all_finset LC.charpoly.roots.toFinset).mpr fun ν hν ↦ ?_
      filter_upwards [hcounts ν hν] with i hi
      rw [hi, Polynomial.count_roots, hLC_char]
      exact rootMultiplicity_X_pow_sub_one_eq_one hn
        ((Polynomial.mem_roots (by rw [← hLC_char]; exact (Matrix.charpoly_monic _).ne_zero)).mp
          (hLC_char ▸ Multiset.mem_toFinset.mp hν))
    obtain ⟨i₀, hi₀⟩ := hev_all.exists
    have hcard_L : Fintype.card LC.charpoly.roots.toFinset = m + 1 := by
      rw [Fintype.card_coe]
      have hnodup : LC.charpoly.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro ν
        by_cases hν : ν ∈ LC.charpoly.roots
        · rw [Polynomial.count_roots, hLC_char]
          exact le_of_eq (rootMultiplicity_X_pow_sub_one_eq_one hn
            ((Polynomial.mem_roots (by rw [← hLC_char]; exact (Matrix.charpoly_monic _).ne_zero)).mp
              (hLC_char ▸ hν)))
        · simp [Multiset.count_eq_zero.mpr hν]
      rw [Multiset.toFinset_card_of_nodup hnodup,
        Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hinj_map : ∀ ν ∈ LC.charpoly.roots.toFinset,
        ∃ z ∈ (BC i₀).charpoly.roots, z ∈ Metric.ball ν r := fun ν hν ↦
      Multiset.countP_pos.mp (by rw [hi₀ ν hν]; exact Nat.one_pos)
    choose f hf_mem hf_ball using hinj_map
    let eL : Fin (m + 1) ≃ LC.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq hcard_L).symm
    let μ : Fin (m + 1) → ℂ := fun k ↦ f (eL k).1 (eL k).2
    have hμ_inj : Function.Injective μ := by
      intro k₁ k₂ hμ_eq
      by_contra hne
      have heL_ne : (eL k₁).1 ≠ (eL k₂).1 := fun h ↦ hne (eL.injective (Subtype.ext h))
      have hb₂ : f (eL k₁).1 (eL k₁).2 ∈ Metric.ball (eL k₂).1 r := by
        have hμ' : f (eL k₁).1 (eL k₁).2 = f (eL k₂).1 (eL k₂).2 := hμ_eq
        rw [hμ']
        exact hf_ball _ (eL k₂).2
      exact Set.disjoint_left.mp (hdisj _ (eL k₁).2 _ (eL k₂).2 heL_ne)
        (hf_ball _ (eL k₁).2) hb₂
    have heig_B : ∀ k : Fin (m + 1),
        Module.End.HasEigenvector (BC i₀).mulVecLin (μ k) (Classical.choose
          ((Module.End.hasEigenvalue_iff_isRoot_charpoly (BC i₀).mulVecLin (μ k)).mpr (by
            rw [Matrix.charpoly_mulVecLin]
            exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
              (hf_mem _ (eL k).2))).exists_hasEigenvector) := fun k ↦
      Classical.choose_spec
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly (BC i₀).mulVecLin (μ k)).mpr (by
          rw [Matrix.charpoly_mulVecLin]
          exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
            (hf_mem _ (eL k).2))).exists_hasEigenvector
    let v : Fin (m + 1) → Fin (m + 1) → ℂ := fun k ↦ Classical.choose
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly (BC i₀).mulVecLin (μ k)).mpr (by
        rw [Matrix.charpoly_mulVecLin]
        exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
          (hf_mem _ (eL k).2))).exists_hasEigenvector
    have hli : LinearIndependent ℂ v :=
      Module.End.eigenvectors_linearIndependent' (BC i₀).mulVecLin μ (v := v) hμ_inj heig_B
    let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k ↦ v k i
    have hV_unit : IsUnit V.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨x, hx0, hVx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      apply hx0
      refine funext (Fintype.linearIndependent_iff.mp hli x ?_)
      ext i
      have hi := congrFun hVx i
      simpa [V, mulVec, dotProduct, mul_comm] using hi
    have hBV : BC i₀ * V = V * diagonal μ := by
      ext i k
      rw [Matrix.mul_apply, mul_diagonal]
      have hik := congrFun (heig_B k).apply_eq_smul i
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hik
      rw [mul_comm] at hik
      simpa [V, v] using hik
    have hAV : A.map Complex.ofReal * V = V * diagonal (fun k ↦ (μ k) ^ (c i₀)) := by
      have hpowC : (BC i₀) ^ (c i₀) = A.map Complex.ofReal := by
        rw [← hpow i₀]
        exact (map_pow (RingHom.mapMatrix (m := Fin (m + 1)) Complex.ofRealHom) (B i₀) (c i₀)).symm
      rw [← hpowC]
      have hiter : ∀ s : ℕ, (BC i₀) ^ s * V = V * diagonal (fun k ↦ (μ k) ^ s) := fun s ↦ by
        induction s with
        | zero => simp
        | succ s ih =>
          rw [pow_succ, Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
            diagonal_mul_diagonal]
          congr 1
      exact hiter (c i₀)
    exact ⟨V, fun k ↦ (μ k) ^ (c i₀), hV_unit, (inv_mul_mul_eq_diagonal_iff hV_unit).mpr hAV⟩

end TheoremNonsingLimit

/-! ### 6. Orders of block-cycle limits and `L * A₀` constructions
(Proposition 4.8 & Theorem 4.9) -/

section PropAndTheoremLA

/-- **Proposition 4.8** (`AFDmatrices.tex`, line 740): for `L` permutation-similar to a direct sum
of directed cycles of positive sizes `sizes k ≥ 1` and `l₀ = Finset.univ.lcm sizes`, a positive
integer `c ≥ 1` satisfies `L ^ c = 1` if and only if `c ∈ arithProgPos l₀ 0` (i.e., `c = l₀ * k`
for some `k ≥ 1`). -/
theorem prop_blockCycle_pow_eq_one_iff {t n : ℕ} {sizes : Fin t → ℕ}
    (hsizes : ∀ k, 1 ≤ sizes k) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
    {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e))
    {c : ℕ} (hc : 1 ≤ c) :
    L ^ c = 1 ↔ c ∈ arithProgPos (Finset.univ.lcm sizes) 0 := by
  rw [pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle hsizes e hL c,
    mem_arithProgPos]
  have hl₀ : 1 ≤ Finset.univ.lcm sizes := one_le_univ_lcm hsizes
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, mul_zero] at hc
      omega
    exact ⟨k, hk1, by ring⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, by ring⟩

/-- **Theorem 4.9 (`\label{prop:LA}`, commuting-root form)**: if `L` is permutation-similar to a
direct sum of directed cycles of positive sizes with `l₀ = Finset.univ.lcm sizes`, and `A₀` admits
a family `R c` (`1 ≤ c`) of row-stochastic `c`-th roots commuting with `L` and converging to `1`,
then `A = L * A₀` is row-stochastic with `L ∈ stochasticRootLimits A` and
`coprimePosNat l₀ ⊆ stochasticRootExponents A`. -/
theorem thm_LA_of_commuting_roots {t n : ℕ} {sizes : Fin t → ℕ}
    (hsizes : ∀ k, 1 ≤ sizes k) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
    {L A₀ : Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e))
    (hR : ∀ c : ℕ, 1 ≤ c → R c ∈ rowStochastic ℝ (Fin n) ∧ (R c) ^ c = A₀ ∧ Commute (R c) L)
    (hR_lim : Tendsto R atTop (𝓝 1)) :
    let l₀ := Finset.univ.lcm sizes
    L * A₀ ∈ rowStochastic ℝ (Fin n) ∧
      L ∈ stochasticRootLimits (L * A₀) ∧
      arithProgPos l₀ 1 ⊆ stochasticRootExponents (L * A₀) ∧
      coprimePosNat l₀ ⊆ stochasticRootExponents (L * A₀) := by
  intro l₀
  obtain ⟨hA_sto, hroots, hlim, hcop⟩ :=
    blockCycle_mul_commuting_roots hsizes e hL hR hR_lim
  have hl₀ : 1 ≤ l₀ := one_le_univ_lcm hsizes
  have hsubseq : Tendsto (fun k : ℕ ↦ k * l₀ + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by nlinarith⟩
  have hlim_mem : L ∈ stochasticRootLimits (L * A₀) :=
    mem_rootLimits_of_tendsto_atTop hsubseq (fun k ↦ Nat.le_add_left 1 _)
      (fun k ↦ (hroots k).1) (fun k ↦ (hroots k).2) hlim
  refine ⟨hA_sto, hlim_mem, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨Nat.le_add_left 1 _, L * R (k * l₀ + 1), (hroots k).1,
      by rw [mul_comm l₀ k]; exact (hroots k).2⟩
  · obtain ⟨B, hB_sto, hB_pow⟩ := hcop x hx.1 hx.2
    exact ⟨hx.1, B, hB_sto, hB_pow⟩

/-- **Theorem 4.9 (`\label{prop:LA}`, Metzler generator form)**: if `L` is permutation-similar to a
direct sum of directed cycles of positive sizes with `l₀ = Finset.univ.lcm sizes`, and
`A₀ = NormedSpace.exp Q` for a Metzler zero-row-sum matrix `Q` commuting with `L`, then
`A = L * A₀` is a nonsingular row-stochastic matrix with `L ∈ stochasticRootLimits A` and
`coprimePosNat l₀ ⊆ stochasticRootExponents A`. -/
theorem thm_LA {t n : ℕ} {sizes : Fin t → ℕ}
    (hsizes : ∀ k, 1 ≤ sizes k) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
    {L Q : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e))
    (hQ : Q.IsMetzler) (hrow : Q *ᵥ 1 = 0) (hcomm : Commute Q L) :
    let l₀ := Finset.univ.lcm sizes
    let A := L * NormedSpace.exp Q
    A ∈ rowStochastic ℝ (Fin n) ∧ IsUnit A ∧
      L ∈ stochasticRootLimits A ∧
      arithProgPos l₀ 1 ⊆ stochasticRootExponents A ∧
      coprimePosNat l₀ ⊆ stochasticRootExponents A := by
  intro l₀ A
  obtain ⟨hA_sto, hA_unit, _, hroots, hlim, hcop⟩ :=
    blockCycle_mul_exp_generator_properties hsizes e hL hQ hrow hcomm
  have hl₀ : 1 ≤ l₀ := one_le_univ_lcm hsizes
  have hsubseq : Tendsto (fun k : ℕ ↦ k * l₀ + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by nlinarith⟩
  have hlim_mem : L ∈ stochasticRootLimits A :=
    mem_rootLimits_of_tendsto_atTop hsubseq (fun k ↦ Nat.le_add_left 1 _)
      (fun k ↦ (hroots k).1) (fun k ↦ (hroots k).2) hlim
  refine ⟨hA_sto, hA_unit, hlim_mem, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨Nat.le_add_left 1 _, L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q),
      (hroots k).1, by rw [mul_comm l₀ k]; exact (hroots k).2⟩
  · obtain ⟨B, hB_sto, hB_pow⟩ := hcop x hx.1 hx.2
    exact ⟨hx.1, B, hB_sto, hB_pow⟩

private lemma finThreeBlockCycle_eq :
    finThreeBlockCycle = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1], ![0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [finThreeBlockCycle_def, sigmaBlockDiagEquiv_apply, directedCycle_apply,
      Matrix.of_apply, Matrix.cons_val'] <;>
    first
    | (rw [dite_eq_left (by decide), ite_eq_left (by decide)]; norm_num)
    | (rw [dite_eq_left (by decide), ite_eq_right (by decide)]; norm_num)
    | (rw [dite_eq_right (by decide)]; norm_num)

private noncomputable def skewCycleThree : Matrix (Fin 3) (Fin 3) ℝ :=
  directedCycle ℝ 3 - directedCycle ℝ 3 ^ 2

private noncomputable def symCycleThree : Matrix (Fin 3) (Fin 3) ℝ :=
  directedCycle ℝ 3 + directedCycle ℝ 3 ^ 2 - (2 : ℝ) • 1

private lemma skewCycleThree_eq :
    skewCycleThree = Matrix.of ![![(0 : ℝ), 1, -1], ![-1, 0, 1], ![1, -1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [skewCycleThree, Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_three,
      directedCycle_apply, Matrix.of_apply, Matrix.cons_val'] <;>
    norm_num [Nat.ModEq]

private lemma symCycleThree_eq :
    symCycleThree = Matrix.of ![![(-2 : ℝ), 1, 1], ![1, -2, 1], ![1, 1, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [symCycleThree, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sq, Matrix.mul_apply, Fin.sum_univ_three,
      directedCycle_apply, Matrix.of_apply, Matrix.cons_val'] <;>
    norm_num [Nat.ModEq]

private lemma skewCycleThree_sq : skewCycleThree ^ 2 = symCycleThree := by
  rw [skewCycleThree_eq, symCycleThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma skewCycleThree_cube : skewCycleThree ^ 3 = (-3 : ℝ) • skewCycleThree := by
  rw [skewCycleThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_three, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma commute_skewCycleThree_symCycleThree : Commute skewCycleThree symCycleThree := by
  rw [Commute, SemiconjBy, skewCycleThree_eq, symCycleThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma commute_finThreeBlockCycle_symCycleThree :
    Commute finThreeBlockCycle symCycleThree := by
  rw [Commute, SemiconjBy, finThreeBlockCycle_eq, symCycleThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma finThreeBlockCycle_mul_skewCycleThree_mul :
    finThreeBlockCycle * skewCycleThree * finThreeBlockCycle = -skewCycleThree := by
  rw [finThreeBlockCycle_eq, skewCycleThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma finThreeBlockCycle_mul_self :
    finThreeBlockCycle * finThreeBlockCycle = 1 := by
  rw [finThreeBlockCycle_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

section MatrixExpAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma matrix_exp_add_of_commute {A B : Matrix (Fin 3) (Fin 3) ℝ} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute hAB

end MatrixExpAux

private lemma smul_skewCycleThree_sq (θ : ℝ) :
    ((θ / Real.sqrt 3) • skewCycleThree) ^ 2 = (θ ^ 2 / 3) • skewCycleThree ^ 2 := by
  rw [sq, sq skewCycleThree, smul_mul_smul_comm]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  congr 1
  field_simp
  rw [h3]

private lemma smul_skewCycleThree_sq_mul_skew (θ : ℝ) :
    ((θ / Real.sqrt 3) • skewCycleThree) ^ 2 * skewCycleThree = (-θ ^ 2) • skewCycleThree := by
  rw [smul_skewCycleThree_sq, smul_mul_assoc, ← pow_succ, skewCycleThree_cube, smul_smul]
  congr 1
  ring

private lemma smul_skewCycleThree_sq_mul_skew_sq (θ : ℝ) :
    ((θ / Real.sqrt 3) • skewCycleThree) ^ 2 * skewCycleThree ^ 2 =
      (-θ ^ 2) • skewCycleThree ^ 2 := by
  rw [sq skewCycleThree, ← mul_assoc, smul_skewCycleThree_sq_mul_skew, smul_mul_assoc]

private lemma smul_skewCycleThree_pow_odd (θ : ℝ) (k : ℕ) :
    ((θ / Real.sqrt 3) • skewCycleThree) ^ (2 * k + 1) =
      ((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / Real.sqrt 3) • skewCycleThree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add, ih, mul_smul_comm,
      smul_skewCycleThree_sq_mul_skew, smul_smul]
    congr 1
    ring

private lemma smul_skewCycleThree_pow_even (θ : ℝ) (k : ℕ) :
    ((θ / Real.sqrt 3) • skewCycleThree) ^ (2 * k + 2) =
      ((-1 : ℝ) ^ k * θ ^ (2 * k + 2) / 3) • skewCycleThree ^ 2 := by
  induction k with
  | zero => simpa [pow_two] using smul_skewCycleThree_sq θ
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 + (2 * k + 2) by omega, pow_add, ih, mul_smul_comm,
      smul_skewCycleThree_sq_mul_skew_sq, smul_smul]
    congr 1
    ring

private lemma exp_div_sqrt_three_smul_skewCycleThree (θ : ℝ) :
    NormedSpace.exp ((θ / Real.sqrt 3) • skewCycleThree) =
      1 + (Real.sin θ / Real.sqrt 3) • skewCycleThree +
        ((1 - Real.cos θ) / 3) • skewCycleThree ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (θ / Real.sqrt 3) • skewCycleThree
  have hsin_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / (2 * k + 1).factorial) :=
    Real.hasSum_sin θ |>.summable
  have hcos_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * θ ^ (2 * k) / (2 * k).factorial) :=
    Real.hasSum_cos θ |>.summable
  have hcos_split : Real.cos θ =
      1 + ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) / (2 * (k + 1)).factorial := by
    rw [Real.cos_eq_tsum, hcos_sum.tsum_eq_zero_add]
    simp
  have hcos_sub : -(∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) =
      1 - Real.cos θ := by linarith
  ext i j
  have hhas := Matrix.exp_series_hasSum_exp_apply M i j
  have heven_sum :
      Summable (fun k : ℕ ↦ (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j)) :=
    hhas.summable.comp_injective (i := fun k : ℕ ↦ 2 * k + 1) (fun _ _ h ↦ by dsimp at h; omega)
  have hodd_sum :
      Summable (fun k : ℕ ↦ (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j)) :=
    hhas.summable.comp_injective (i := fun k : ℕ ↦ 2 * k + 2) (fun _ _ h ↦ by dsimp at h; omega)
  have hpart : ∀ N : ℕ,
      (∑ m ∈ Finset.range (2 * N + 1), ((m.factorial⁻¹ : ℚ) • (M ^ m) i j)) =
        ((0 : ℕ).factorial⁻¹ : ℚ) • (M ^ 0) i j +
          ((∑ k ∈ Finset.range N, (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j)) +
            (∑ k ∈ Finset.range N, (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N + 1),
      ((m.factorial⁻¹ : ℚ) • (M ^ m) i j)) atTop (𝓝 (NormedSpace.exp M i j)) :=
    hhas.tendsto_sum_nat.comp (StrictMono.tendsto_atTop fun _ _ h ↦ by omega)
  have hlim2 : Tendsto (fun N : ℕ ↦
      ((0 : ℕ).factorial⁻¹ : ℚ) • (M ^ 0) i j +
        ((∑ k ∈ Finset.range N, (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j)) +
          (∑ k ∈ Finset.range N, (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j))))
      atTop (𝓝 (((0 : ℕ).factorial⁻¹ : ℚ) • (M ^ 0) i j +
        ((∑' k : ℕ, (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j)) +
          (∑' k : ℕ, (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j))))) :=
    tendsto_const_nhds.add (heven_sum.hasSum.tendsto_sum_nat.add hodd_sum.hasSum.tendsto_sum_nat)
  rw [tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hpart N).symm)]
  have h0 : ((0 : ℕ).factorial⁻¹ : ℚ) • (M ^ 0) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    simp
  have hodd_term : ∀ k : ℕ, (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j) =
      ((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / (2 * k + 1).factorial) *
        (skewCycleThree i j / Real.sqrt 3) := fun k ↦ by
    dsimp only [M]
    rw [smul_skewCycleThree_pow_odd, Matrix.smul_apply, smul_eq_mul, Rat.smul_def,
      Rat.cast_inv, Rat.cast_natCast]
    ring
  have heven_term : ∀ k : ℕ, (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j) =
      (-((-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) / (2 * (k + 1)).factorial)) *
        ((skewCycleThree ^ 2) i j / 3) := fun k ↦ by
    dsimp only [M]
    rw [smul_skewCycleThree_pow_even, Matrix.smul_apply, smul_eq_mul, Rat.smul_def,
      Rat.cast_inv, Rat.cast_natCast, pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  have hodd_eq :
      (∑' k : ℕ, (((2 * k + 1).factorial⁻¹ : ℚ) • (M ^ (2 * k + 1)) i j)) =
        (Real.sin θ / Real.sqrt 3) * skewCycleThree i j := by
    simp_rw [hodd_term]
    rw [tsum_mul_right, ← Real.sin_eq_tsum]
    ring
  have heven_eq :
      (∑' k : ℕ, (((2 * k + 2).factorial⁻¹ : ℚ) • (M ^ (2 * k + 2)) i j)) =
        ((1 - Real.cos θ) / 3) * (skewCycleThree ^ 2) i j := by
    simp_rw [heven_term, neg_mul]
    rw [tsum_neg, tsum_mul_right, ← neg_mul, hcos_sub]
    ring
  rw [h0, hodd_eq, heven_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc]

/-- **Counterexample to the non-commuting generator step in Theorem 4.9**:
for `n = 3` and `L = finThreeBlockCycle` (`1 ⊕ C₂`, block cycle lcm `l₀ = 2`), the Metzler
zero-row-sum matrix `Q = (4π / √3) • (C₃ - 1)` generates a nonsingular infinitely divisible
row-stochastic matrix `A₀ = NormedSpace.exp Q` that commutes with `L`, yet `Q` does not commute
with `L` and `(L * NormedSpace.exp ((3 : ℝ)⁻¹ • Q)) ^ 3 ≠ L * A₀` (`k = 1`, `k * l₀ + 1 = 3`). -/
theorem thm_LA_noncommuting_generator_counterexample :
    let L := finThreeBlockCycle
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      (4 * Real.pi / Real.sqrt 3) • (directedCycle ℝ 3 - 1)
    let A₀ := NormedSpace.exp Q
    Q.IsMetzler ∧ Q *ᵥ 1 = 0 ∧
      A₀ ∈ rowStochastic ℝ (Fin 3) ∧ IsUnit A₀ ∧ IsInfinitelyDivisibleStochastic A₀ ∧
      Commute A₀ L ∧ ¬ Commute Q L ∧
      (L * NormedSpace.exp ((3 : ℝ)⁻¹ • Q)) ^ 3 ≠ L * A₀ := by
  intro L Q A₀
  have hQ_metz : Q.IsMetzler := fun i j hij ↦ by
    have hscale : 0 ≤ 4 * Real.pi / Real.sqrt 3 := by positivity
    have hdir : 0 ≤ (directedCycle ℝ 3 - 1) i j := by
      simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, sub_zero, directedCycle_apply]
      split_ifs <;> norm_num
    simpa [Q] using mul_nonneg hscale hdir
  have hQ_row : Q *ᵥ 1 = 0 := by
    have hdir_row : (directedCycle ℝ 3 - 1) *ᵥ 1 = 0 := by
      ext i
      fin_cases i <;>
        simp only [Matrix.sub_apply, Matrix.one_apply, directedCycle_apply, mulVec, dotProduct,
          Fin.sum_univ_three, Pi.zero_apply, Pi.one_apply, mul_one] <;>
        norm_num [Nat.ModEq]
    rw [show Q = (4 * Real.pi / Real.sqrt 3) • (directedCycle ℝ 3 - 1) from rfl,
      smul_mulVec, hdir_row, smul_zero]
  obtain ⟨hA₀_sto, hA₀_unit, _, R, hR, _⟩ :=
    hasGenerator_of_isMetzler_zero_rowSum hQ_metz hQ_row
  have hA₀_id : IsInfinitelyDivisibleStochastic A₀ := by
    refine ⟨hA₀_sto, Set.Subset.antisymm (fun c hc ↦ hc.1) (fun c hc ↦ ?_)⟩
    obtain ⟨hRc_sto, hRc_pow⟩ := hR c hc
    exact ⟨hc, R c, hRc_sto, hRc_pow⟩
  have hQ_split :
      Q = (2 * Real.pi / Real.sqrt 3) • symCycleThree +
        (2 * Real.pi / Real.sqrt 3) • skewCycleThree := by
    rw [symCycleThree_eq, skewCycleThree_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, directedCycle_apply, Matrix.of_apply, Matrix.cons_val'] <;>
      norm_num [Nat.ModEq] <;>
      ring
  have hA₀_eq : A₀ = NormedSpace.exp ((2 * Real.pi / Real.sqrt 3) • symCycleThree) := by
    dsimp only [A₀]
    rw [hQ_split,
      matrix_exp_add_of_commute
        ((commute_skewCycleThree_symCycleThree.symm.smul_left _).smul_right _),
      exp_div_sqrt_three_smul_skewCycleThree]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  have hcomm_A₀ : Commute A₀ L := by
    rw [hA₀_eq]
    exact (commute_finThreeBlockCycle_symCycleThree.symm.smul_left _).exp_left
  have hncomm_Q : ¬ Commute Q L := by
    intro hcomm
    have h01 := congrFun (congrFun hcomm.eq 0) 1
    have hL01 : (Q * L) 0 1 = 0 := by
      simp only [L, finThreeBlockCycle_eq, Q, directedCycle_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val']
      norm_num [Nat.ModEq]
    have hR01 : (L * Q) 0 1 = 4 * Real.pi / Real.sqrt 3 := by
      simp only [L, finThreeBlockCycle_eq, Q, directedCycle_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val']
      norm_num [Nat.ModEq]
    have hpos : (0 : ℝ) < 4 * Real.pi / Real.sqrt 3 := by positivity
    linarith
  have hnot_pow : (L * NormedSpace.exp ((3 : ℝ)⁻¹ • Q)) ^ 3 ≠ L * A₀ := by
    intro hp
    let P3 : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ)⁻¹ • Q
    have hP3_eq : P3 =
        (2 * Real.pi / Real.sqrt 3 / 3) • symCycleThree +
          (2 * Real.pi / Real.sqrt 3 / 3) • skewCycleThree := by
      dsimp only [P3]
      rw [hQ_split, smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    have hLPL : L * P3 * L =
        (2 * Real.pi / Real.sqrt 3 / 3) • symCycleThree -
          (2 * Real.pi / Real.sqrt 3 / 3) • skewCycleThree := by
      rw [hP3_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        finThreeBlockCycle_mul_skewCycleThree_mul, smul_neg,
        commute_finThreeBlockCycle_symCycleThree.eq, mul_assoc, finThreeBlockCycle_mul_self,
        mul_one, ← sub_eq_add_neg]
    have hcomm_LPL_P3 : Commute (L * P3 * L) P3 := by
      rw [hLPL, hP3_eq]
      have hc1 : Commute symCycleThree symCycleThree := Commute.refl _
      have hc2 : Commute symCycleThree skewCycleThree := commute_skewCycleThree_symCycleThree.symm
      have hc3 : Commute skewCycleThree symCycleThree := commute_skewCycleThree_symCycleThree
      have hc4 : Commute skewCycleThree skewCycleThree := Commute.refl _
      exact ((hc1.smul_left _).smul_right _).add_right ((hc2.smul_left _).smul_right _)
        |>.sub_left (((hc3.smul_left _).smul_right _).add_right ((hc4.smul_left _).smul_right _))
    have hL_unit : IsUnit L :=
      ⟨⟨L, L, finThreeBlockCycle_mul_self, finThreeBlockCycle_mul_self⟩, rfl⟩
    have hLexp : L * NormedSpace.exp P3 * L = NormedSpace.exp (L * P3 * L) := by
      have hconj := Matrix.exp_conj L P3 hL_unit
      have hLinv : L⁻¹ = L := Matrix.inv_eq_right_inv finThreeBlockCycle_mul_self
      simpa [hLinv] using hconj.symm
    have hB3 : (L * NormedSpace.exp P3) ^ 3 =
        L * A₀ * NormedSpace.exp (((2 * Real.pi / 3) / Real.sqrt 3) • skewCycleThree) := by
      calc (L * NormedSpace.exp P3) ^ 3
          = L * ((NormedSpace.exp P3 * L) * (NormedSpace.exp P3 * L) * NormedSpace.exp P3) := by
              simp only [pow_three, mul_assoc]
        _ = L * ((NormedSpace.exp P3 * (L * NormedSpace.exp P3 * L)) * NormedSpace.exp P3) := by
              have hmid : (NormedSpace.exp P3 * L) * (NormedSpace.exp P3 * L) =
                  NormedSpace.exp P3 * (L * NormedSpace.exp P3 * L) := by
                simp only [mul_assoc]
              rw [hmid]
        _ = L * ((NormedSpace.exp P3 * NormedSpace.exp (L * P3 * L)) * NormedSpace.exp P3) := by
              rw [hLexp]
        _ = L * NormedSpace.exp (P3 + (L * P3 * L) + P3) := by
              rw [← matrix_exp_add_of_commute hcomm_LPL_P3.symm,
                ← matrix_exp_add_of_commute ((Commute.refl P3).add_left hcomm_LPL_P3)]
        _ = L * NormedSpace.exp ((2 * Real.pi / Real.sqrt 3) • symCycleThree +
              ((2 * Real.pi / 3) / Real.sqrt 3) • skewCycleThree) := by
              congr 2
              rw [hLPL, hP3_eq]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              ring
        _ = L * A₀ * NormedSpace.exp (((2 * Real.pi / 3) / Real.sqrt 3) • skewCycleThree) := by
              rw [matrix_exp_add_of_commute
                ((commute_skewCycleThree_symCycleThree.symm.smul_left _).smul_right _),
                ← hA₀_eq, mul_assoc]
    rw [hB3] at hp
    have hLA_unit : IsUnit (L * A₀) := hL_unit.mul hA₀_unit
    have hexp_one : NormedSpace.exp (((2 * Real.pi / 3) / Real.sqrt 3) • skewCycleThree) = 1 :=
      hLA_unit.mul_left_cancel (hp.trans (mul_one (L * A₀)).symm)
    rw [exp_div_sqrt_three_smul_skewCycleThree, skewCycleThree_sq] at hexp_one
    have h01 := congrFun (congrFun hexp_one 0) 1
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      skewCycleThree_eq, symCycleThree_eq, Matrix.of_apply, Matrix.cons_val'] at h01
    norm_num [hsin, hcos] at h01
    field_simp at h01
    linarith
  exact ⟨hQ_metz, hQ_row, hA₀_sto, hA₀_unit, hA₀_id, hcomm_A₀, hncomm_Q, hnot_pow⟩

end PropAndTheoremLA

end Papers.arxiv_2409_11125
