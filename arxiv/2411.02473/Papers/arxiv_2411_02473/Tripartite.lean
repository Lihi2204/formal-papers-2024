module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v1), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.BidiagContraction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tripartite Schmidt Decomposition Characterization and Counterexamples

Formalizes Section 2 (`thm:tripartite`, tripartite algorithm, square and rectangular
characterizations, and counterexamples to the literal `IsDiagonalizingPair` and single-slice
claims) of `arXiv:2411.02473v1` inside `Papers.«arxiv-2411.02473»`.

## Main declarations

- `tripartiteAlgorithmLam`, `tripartiteAlgorithmVecs`, `tripartiteAlgorithmReconstruct`: explicit
  reconstruction of a positive-coefficient tripartite Schmidt decomposition from `(P, Q)` and a
  rectangular scaled unitary `S`.
- `isSchmidtDecomposable_tripartite_iff`,
  `isSchmidtDecomposable_tripartite_iff_exists_isRectScaledUnitary`,
  `isSchmidtDecomposable_tripartite_square_iff`,
  `isSchmidtDecomposable_tripartite_square_iff_exists_isScaledUnitary`: repaired general and
  square tripartite characterizations.
- `tripartiteParityState`, `counterexample_tripartite_literal_thm`,
  `counterexample_tripartite_single_slice_selection`: counterexamples to the literal
  `IsDiagonalizingPair` formulation of `thm:tripartite` and single-slice `A_0` selection.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v1`): Section 2 (lines 191–249).

## Formalization notes

- `counterexample_tripartite_literal_thm` and `counterexample_tripartite_single_slice_selection`:
  for `(1/2)(|000⟩ + |011⟩ + |101⟩ + |110⟩)`, `PositivelyCommutes A` and `IsDiagonalizingPair A 1 1`
  hold and `(1, 1)` diagonalizes `A_0`, yet `S(1, 1)` is not scaled unitary; the repaired
  characterization uses `IsBidiagonalizingPair`.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Tripartite Algorithm and Characterization (`thm:tripartite`, L194–249) -/

/-- Candidate Schmidt weights extracted from `S = tripartiteDiagMatrix` by taking square roots of
the diagonal entries of `S * Sᴴ`. -/
noncomputable def tripartiteAlgorithmLam {r m : ℕ} (S : Matrix (Fin r) (Fin m) ℂ)
    (l : Fin r) : ℝ :=
  Real.sqrt (((S * Sᴴ) l l).re)

/-- Definitional expansion of `tripartiteAlgorithmLam`. -/
theorem tripartiteAlgorithmLam_def {r m : ℕ} (S : Matrix (Fin r) (Fin m) ℂ) (l : Fin r) :
    tripartiteAlgorithmLam S l = Real.sqrt (((S * Sᴴ) l l).re) := by rfl

/-- Support rank of the positive weights extracted by the tripartite algorithm. -/
@[reducible, expose] noncomputable def tripartiteAlgorithmRank {r m : ℕ}
    (S : Matrix (Fin r) (Fin m) ℂ) : ℕ :=
  (Finset.univ.filter (fun l : Fin r ↦ 0 < tripartiteAlgorithmLam S l)).card

/-- Definitional expansion of `tripartiteAlgorithmRank`. -/
theorem tripartiteAlgorithmRank_def {r m : ℕ} (S : Matrix (Fin r) (Fin m) ℂ) :
    tripartiteAlgorithmRank S =
      (Finset.univ.filter (fun l : Fin r ↦ 0 < tripartiteAlgorithmLam S l)).card := by rfl

/-- Positive Schmidt weights produced by the tripartite algorithm on the filtered support. -/
noncomputable def tripartiteAlgorithmReconstructLam {r m : ℕ}
    (S : Matrix (Fin r) (Fin m) ℂ) : Fin (tripartiteAlgorithmRank S) → ℝ :=
  let s := Finset.univ.filter (fun l : Fin r ↦ 0 < tripartiteAlgorithmLam S l)
  fun a ↦ tripartiteAlgorithmLam S ((Finset.equivFin s).symm a).1

/-- Evaluation of `tripartiteAlgorithmReconstructLam`. -/
theorem tripartiteAlgorithmReconstructLam_apply {r m : ℕ}
    (S : Matrix (Fin r) (Fin m) ℂ) (a : Fin (tripartiteAlgorithmRank S)) :
    tripartiteAlgorithmReconstructLam S a =
      tripartiteAlgorithmLam S
        ((Finset.equivFin (Finset.univ.filter (fun l ↦ 0 < tripartiteAlgorithmLam S l))).symm
          a).1 := by rfl

/-- Orthonormal Schmidt basis vectors reconstructed by the tripartite algorithm from `S, P, Q`. -/
noncomputable def tripartiteAlgorithmVecs {d : Fin 3 → ℕ}
    (S : Matrix (Fin (min (d 1) (d 2))) (Fin (d 0)) ℂ)
    (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ) :
    ∀ k : Fin 3, Fin (tripartiteAlgorithmRank S) → (Fin (d k) → ℂ) :=
  let s := Finset.univ.filter (fun l : Fin (min (d 1) (d 2)) ↦ 0 < tripartiteAlgorithmLam S l)
  let e : Fin (tripartiteAlgorithmRank S) ≃ s := (Finset.equivFin s).symm
  fun k a ↦ match k with
    | ⟨0, _⟩ => fun i ↦ S (e a).1 i / (tripartiteAlgorithmReconstructLam S a : ℂ)
    | ⟨1, _⟩ => fun j ↦ (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j
        ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_left _ _)⟩
    | ⟨2, _⟩ => fun o ↦ (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)
        ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_right _ _)⟩ o

/-- Evaluation of `tripartiteAlgorithmVecs` at party `0`. -/
theorem tripartiteAlgorithmVecs_zero {d : Fin 3 → ℕ}
    (S : Matrix (Fin (min (d 1) (d 2))) (Fin (d 0)) ℂ)
    (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ)
    (a : Fin (tripartiteAlgorithmRank S)) (i : Fin (d 0)) :
    tripartiteAlgorithmVecs S P Q 0 a i =
      S ((Finset.equivFin
        (Finset.univ.filter (fun l ↦ 0 < tripartiteAlgorithmLam S l))).symm a).1 i /
        (tripartiteAlgorithmReconstructLam S a : ℂ) := by rfl

/-- Evaluation of `tripartiteAlgorithmVecs` at party `1`. -/
theorem tripartiteAlgorithmVecs_one {d : Fin 3 → ℕ}
    (S : Matrix (Fin (min (d 1) (d 2))) (Fin (d 0)) ℂ)
    (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ)
    (a : Fin (tripartiteAlgorithmRank S)) (j : Fin (d 1)) :
    let idx := ((Finset.equivFin
      (Finset.univ.filter (fun l ↦ 0 < tripartiteAlgorithmLam S l))).symm a).1
    tripartiteAlgorithmVecs S P Q 1 a j =
      (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j
        ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_left _ _)⟩ := by rfl

/-- Evaluation of `tripartiteAlgorithmVecs` at party `2`. -/
theorem tripartiteAlgorithmVecs_two {d : Fin 3 → ℕ}
    (S : Matrix (Fin (min (d 1) (d 2))) (Fin (d 0)) ℂ)
    (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ)
    (a : Fin (tripartiteAlgorithmRank S)) (o : Fin (d 2)) :
    let idx := ((Finset.equivFin
      (Finset.univ.filter (fun l ↦ 0 < tripartiteAlgorithmLam S l))).symm a).1
    tripartiteAlgorithmVecs S P Q 2 a o =
      (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)
        ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_right _ _)⟩ o := by rfl

/-- Correctness of the tripartite algorithm (`main.tex:238–249`): given a bi-diagonalizing pair
`(P, Q)` whose diagonal matrix `S = tripartiteDiagMatrix (tripartiteFinFun ψ) P Q` is rectangular
scaled unitary, `tripartiteAlgorithmReconstructLam` and `tripartiteAlgorithmVecs` explicitly
witness `HasSchmidtDecompOfRank ψ (tripartiteAlgorithmRank S)`. -/
theorem tripartiteAlgorithmReconstruct {d : Fin 3 → ℕ}
    {ψ : (∀ k : Fin 3, Fin (d k)) → ℂ}
    {P : Matrix.unitaryGroup (Fin (d 1)) ℂ} {Q : Matrix.unitaryGroup (Fin (d 2)) ℂ}
    (hbi : IsBidiagonalizingPair (tripartiteMatrixSet (tripartiteFinFun ψ)) P Q)
    (hS : IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q)) :
    let S := tripartiteDiagMatrix (tripartiteFinFun ψ) P Q
    let lam := tripartiteAlgorithmReconstructLam S
    let u := tripartiteAlgorithmVecs S P Q
    (∀ a, 0 < lam a) ∧
    (∀ k, IsOrthonormalVecFamily (u k)) ∧
    (∀ x, ψ x = ∑ a : Fin (tripartiteAlgorithmRank S),
      (lam a : ℂ) * ∏ k : Fin 3, u k a (x k)) ∧
    HasSchmidtDecompOfRank ψ (tripartiteAlgorithmRank S) := by
  intro S lam u
  obtain ⟨lam₀, U₀, hlam₀_nonneg, _, hU₀, hS_eq⟩ := (isRectScaledUnitary_iff _).mp hS
  have hS_eq' : S = Matrix.diagonal (fun l' ↦ (lam₀ l' : ℂ)) * U₀ := hS_eq
  have hlam_eq : ∀ l : Fin (min (d 1) (d 2)), tripartiteAlgorithmLam S l = lam₀ l := by
    intro l
    have hSS : (S * Sᴴ) l l = ((lam₀ l ^ 2 : ℝ) : ℂ) := by
      rw [hS_eq', Matrix.mul_apply]
      have hrow : ∀ i : Fin (d 0),
          (Matrix.diagonal (fun l' ↦ (lam₀ l' : ℂ)) * U₀) l i *
            (Matrix.diagonal (fun l' ↦ (lam₀ l' : ℂ)) * U₀)ᴴ i l =
            (lam₀ l : ℂ) * (lam₀ l : ℂ) * (U₀ l i * star (U₀ l i)) := fun i ↦ by
        simp [Matrix.conjTranspose_apply]; ring
      simp_rw [hrow, ← Finset.mul_sum]
      rcases eq_or_lt_of_le (hlam₀_nonneg l) with h0 | hpos
      · simp [← h0]
      · have hdot : ∑ i : Fin (d 0), U₀ l i * star (U₀ l i) = 1 := by
          simpa [dotProduct] using hU₀ l l hpos hpos
        rw [hdot, mul_one]; norm_cast; ring
    rw [tripartiteAlgorithmLam_def, hSS, Complex.ofReal_re, Real.sqrt_sq (hlam₀_nonneg l)]
  let s := Finset.univ.filter (fun l : Fin (min (d 1) (d 2)) ↦ 0 < tripartiteAlgorithmLam S l)
  let e : Fin (tripartiteAlgorithmRank S) ≃ s := (Finset.equivFin s).symm
  have hlam_pos : ∀ a : Fin (tripartiteAlgorithmRank S), 0 < lam a := fun a ↦ by
    dsimp only [lam]; rw [tripartiteAlgorithmReconstructLam_apply]
    exact (Finset.mem_filter.mp (e a).2).2
  have hu0 : IsOrthonormalVecFamily (u 0) := by
    rw [isOrthonormalVecFamily_iff]; intro a b
    have ha_pos : 0 < lam₀ (e a).1 := by rw [← hlam_eq]; exact hlam_pos a
    have hb_pos : 0 < lam₀ (e b).1 := by rw [← hlam_eq]; exact hlam_pos b
    have hvec (c : Fin (tripartiteAlgorithmRank S)) : u 0 c = U₀ (e c).1 := by
      ext i
      dsimp only [u]; rw [tripartiteAlgorithmVecs_zero]
      have hlam_c : tripartiteAlgorithmReconstructLam S c = lam₀ (e c).1 := by
        rw [tripartiteAlgorithmReconstructLam_apply]; exact hlam_eq (e c).1
      have hne : (lam₀ (e c).1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by rw [← hlam_c]; exact hlam_pos c))
      rw [hlam_c]; dsimp only [e, s]; nth_rw 1 [hS_eq']
      rw [Matrix.diagonal_mul, mul_div_cancel_left₀ _ hne]
    rw [hvec a, hvec b, dotProduct_star_left_eq_star_right, hU₀ _ _ ha_pos hb_pos]
    have hinj : (e a).1 = (e b).1 ↔ a = b := by rw [Subtype.coe_inj, e.apply_eq_iff_eq]
    by_cases hab : a = b <;> simp [hab, hinj]
  have hinj_e : Function.Injective (fun a : Fin (tripartiteAlgorithmRank S) ↦ (e a).1.1) :=
    fun a b hab ↦ e.injective (Subtype.ext (Fin.ext hab))
  have hu1 : IsOrthonormalVecFamily (u 1) :=
    unitary_col_orthonormal P (fun a ↦ ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_left _ _)⟩)
      (fun _ _ hab ↦ hinj_e (by simpa [Fin.ext_iff] using hab))
  have hu2 : IsOrthonormalVecFamily (u 2) :=
    unitary_row_orthonormal Q (fun a ↦ ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_right _ _)⟩)
      (fun _ _ hab ↦ hinj_e (by simpa [Fin.ext_iff] using hab))
  have hu : ∀ k : Fin 3, IsOrthonormalVecFamily (u k) := fun k ↦ by fin_cases k <;> assumption
  have hψ : ∀ x, ψ x = ∑ a : Fin (tripartiteAlgorithmRank S),
      (lam a : ℂ) * ∏ k : Fin 3, u k a (x k) := by
    intro x
    let i := x 0; let j := x 1; let o := x 2
    let Ai := tripartiteMatrixSet (tripartiteFinFun ψ) i
    let R := (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)ᴴ * Ai *
      (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ
    have hAi : Ai = (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) * R *
        (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) := by
      simp only [R, Matrix.mul_assoc]
      rw [conj_mul_unitary_fin Q, Matrix.mul_one, ← Matrix.mul_assoc, unitary_mul_conj_fin P,
        Matrix.one_mul]
    have hx_eq : ψ x = Ai j o := by
      change ψ x = tripartiteMatrixSet (tripartiteFinFun ψ) i j o
      rw [tripartiteMatrixSet_apply, tripartiteFinFun_apply]
      congr 1; funext m; fin_cases m <;> simp [i, j, o]
    have hdiag_S : ∀ l : Fin (min (d 1) (d 2)), rectDiagVec R l = S l i :=
      fun _ ↦ by dsimp only [S]; rw [tripartiteDiagMatrix_apply]
    rw [hx_eq, hAi, eq_sum_rectDiagVec_mul_of_isRectDiagonal
      ((isBidiagonalizingPair_iff _ _ _).mp hbi i)]
    have hsum_S : ∑ l : Fin (min (d 1) (d 2)), rectDiagVec R l *
          (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j ⟨l.1, lt_of_lt_of_le l.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) ⟨l.1, lt_of_lt_of_le l.2 (min_le_right _ _)⟩ o =
        ∑ l : Fin (min (d 1) (d 2)), S l i *
          (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j ⟨l.1, lt_of_lt_of_le l.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)
            ⟨l.1, lt_of_lt_of_le l.2 (min_le_right _ _)⟩ o :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hdiag_S l]
    rw [hsum_S]
    have hsub : ∑ l : Fin (min (d 1) (d 2)), S l i * (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j
          ⟨l.1, lt_of_lt_of_le l.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) ⟨l.1, lt_of_lt_of_le l.2 (min_le_right _ _)⟩ o =
        ∑ l ∈ s, S l i * (P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) j
          ⟨l.1, lt_of_lt_of_le l.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)
            ⟨l.1, lt_of_lt_of_le l.2 (min_le_right _ _)⟩ o := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun l _ hls ↦ ?_).symm
      have hzero : lam₀ l = 0 := by
        rw [← hlam_eq l]
        exact le_antisymm (by simpa [s] using hls) (by rw [hlam_eq l]; exact hlam₀_nonneg l)
      have hSzero : S l i = 0 := by
        nth_rw 1 [hS_eq']; rw [Matrix.diagonal_mul, hzero]; simp
      simp [hSzero]
    rw [hsub, ← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.prod_univ_three]
    have hne : (lam a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam_pos a))
    have hu0_mul : (lam a : ℂ) * u 0 a i = S (e a).1 i := by
      dsimp only [u, lam]; rw [tripartiteAlgorithmVecs_zero]; exact mul_div_cancel₀ _ hne
    dsimp only [u, i, j, o] at hu0_mul ⊢
    rw [tripartiteAlgorithmVecs_one, tripartiteAlgorithmVecs_two]
    dsimp only [e, s] at hu0_mul ⊢
    rw [← hu0_mul]; ring
  exact ⟨hlam_pos, hu, hψ, (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, u, hlam_pos, hu, hψ⟩⟩

private theorem isRectScaledUnitary_tripartiteDiagMatrix_implies_bidiagonalizing {d : Fin 3 → ℕ}
    {ψ : (∀ k : Fin 3, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ)
    {P : Matrix.unitaryGroup (Fin (d 1)) ℂ} {Q : Matrix.unitaryGroup (Fin (d 2)) ℂ}
    (hS : IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q)) :
    IsBidiagonalizingPair (tripartiteMatrixSet (tripartiteFinFun ψ)) P Q := by
  let S := tripartiteDiagMatrix (tripartiteFinFun ψ) P Q
  have htr := (isDiag_mul_conjTranspose_of_isRectScaledUnitary hS).2
  have hS_norm : ∑ l : Fin (min (d 1) (d 2)), ∑ i : Fin (d 0), ‖S l i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
    rw [← trace_self_mul_conjTranspose_eq_sum_norm_sq, htr, Complex.ofReal_one]
  have hA_norm : ∑ i : Fin (d 0), ∑ j : Fin (d 1), ∑ k : Fin (d 2),
      ‖tripartiteMatrixSet (tripartiteFinFun ψ) i j k‖ ^ 2 = 1 := by
    rw [isNormalizedVec_iff, stateNormSq_apply, tripartiteIdxSum] at hnorm
    simpa [tripartiteMatrixSet_apply, tripartiteFinFun_apply] using hnorm
  refine isBidiagonalizingPair_of_diag_norm_sq_eq _ P Q ?_
  calc ∑ i : Fin (d 0), ∑ l : Fin (min (d 1) (d 2)),
          ‖rectDiagVec ((P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)ᴴ *
            tripartiteMatrixSet (tripartiteFinFun ψ) i *
            (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ) l‖ ^ 2
      = ∑ i : Fin (d 0), ∑ l : Fin (min (d 1) (d 2)), ‖S l i‖ ^ 2 := by
        simp [S, tripartiteDiagMatrix_apply]
    _ = ∑ l : Fin (min (d 1) (d 2)), ∑ i : Fin (d 0), ‖S l i‖ ^ 2 := Finset.sum_comm
    _ = 1 := hS_norm
    _ = ∑ i : Fin (d 0), ∑ j : Fin (d 1), ∑ k : Fin (d 2),
          ‖tripartiteMatrixSet (tripartiteFinFun ψ) i j k‖ ^ 2 := hA_norm.symm

/-- Forward direction of the repaired tripartite characterization (`thm:tripartite`):
every normalized Schmidt-decomposable tripartite state admits a bi-diagonalizing pair `(P, Q)`
whose diagonal matrix `tripartiteDiagMatrix` is rectangular scaled unitary. -/
theorem isBidiagonalizingPair_and_isRectScaledUnitary_of_isSchmidtDecomposable {d : Fin 3 → ℕ}
    {ψ : (∀ k : Fin 3, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ)
    (hsch : IsSchmidtDecomposable ψ) :
    ∃ (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ),
      IsBidiagonalizingPair (tripartiteMatrixSet (tripartiteFinFun ψ)) P Q ∧
      IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
  obtain ⟨r, hr⟩ := (isSchmidtDecomposable_iff _).mp hsch
  obtain ⟨lam, u, hlam, hu, hψ⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  have hr1 : r ≤ d 1 := card_le_of_isOrthonormalVecFamily (hu 1)
  have hr2 : r ≤ d 2 := card_le_of_isOrthonormalVecFamily (hu 2)
  have hrm : r ≤ min (d 1) (d 2) := le_min hr1 hr2
  obtain ⟨P, hP⟩ := exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily (hu 1)
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_row_eq_of_isOrthonormalVecFamily (hu 2)
  have hsum_lam : ∑ l : Fin r, lam l ^ 2 = 1 := by
    rw [isNormalizedVec_iff] at hnorm
    exact (stateNormSq_eq_sum_sq_of_schmidt (by omega) hu hψ).symm.trans hnorm
  have hPAQ : ∀ (i : Fin (d 0)) (a : Fin (d 1)) (b : Fin (d 2)),
      ((P : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)ᴴ *
        tripartiteMatrixSet (tripartiteFinFun ψ) i *
        (Q : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ) a b =
      if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < r then
        (lam ⟨a.1, h.2⟩ : ℂ) * u 0 ⟨a.1, h.2⟩ i
      else 0 := by
    intro i a b
    refine bidiagonalize_rank_sum hr1 hr2 (fun l ↦ (lam l : ℂ) * u 0 l i) hP hQ _ ?_ a b
    intro j k; rw [tripartiteMatrixSet_apply, tripartiteFinFun_apply, hψ]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Fin.prod_univ_three]; simp [mul_assoc]
  refine ⟨P, Q, ?_, ?_⟩
  · rw [isBidiagonalizingPair_iff]; intro i; rw [isRectDiagonal_iff]; intro a b hab
    rw [hPAQ i a b, dite_eq_right_iff.mpr (fun h ↦ absurd h.1 hab)]
  · rw [isRectScaledUnitary_iff]
    let lam' : Fin (min (d 1) (d 2)) → ℝ := fun l ↦ if hl : l.1 < r then lam ⟨l.1, hl⟩ else 0
    let U' : Matrix (Fin (min (d 1) (d 2))) (Fin (d 0)) ℂ :=
      Matrix.of fun l i ↦ if hl : l.1 < r then u 0 ⟨l.1, hl⟩ i else 0
    refine ⟨lam', U', ?_, ?_, ?_, ?_⟩
    · intro l; dsimp only [lam']; split_ifs <;> [exact le_of_lt (hlam _); exact le_rfl]
    · simpa [lam'] using (sum_sq_prefix_eq hrm lam).trans hsum_lam
    · intro l₁ l₂ hl₁ hl₂
      have hlt1 : l₁.1 < r := by by_contra h; simp [lam', h] at hl₁
      have hlt2 : l₂.1 < r := by by_contra h; simp [lam', h] at hl₂
      have hu1 : U' l₁ = u 0 ⟨l₁.1, hlt1⟩ := by ext i; simp [U', hlt1]
      have hu2 : U' l₂ = u 0 ⟨l₂.1, hlt2⟩ := by ext i; simp [U', hlt2]
      rw [hu1, hu2]
      rw [show dotProduct (u 0 ⟨l₁.1, hlt1⟩) (star (u 0 ⟨l₂.1, hlt2⟩)) =
          star (dotProduct (star (u 0 ⟨l₁.1, hlt1⟩)) (u 0 ⟨l₂.1, hlt2⟩)) from by
          rw [dotProduct_star_left_eq_star_right, star_star]]
      rw [(isOrthonormalVecFamily_iff _).mp (hu 0) ⟨l₁.1, hlt1⟩ ⟨l₂.1, hlt2⟩]
      by_cases heq : l₁ = l₂
      · subst heq; simp
      · simp [heq, show (l₁ : ℕ) ≠ (l₂ : ℕ) from fun h ↦ heq (Fin.ext h)]
    · ext l i; rw [tripartiteDiagMatrix_apply, rectDiagVec_apply, hPAQ, Matrix.diagonal_mul]
      dsimp only [lam', U']; by_cases hlt : l.1 < r <;> simp [hlt]

/-- Repaired general/rectangular tripartite characterization (`thm:tripartite`, L194–237):
a normalized tripartite state `ψ` is Schmidt decomposable iff there exists a unitary pair `(P, Q)`
that simultaneously bi-diagonalizes `tripartiteMatrixSet (tripartiteFinFun ψ)` and makes
`tripartiteDiagMatrix (tripartiteFinFun ψ) P Q` rectangular scaled unitary. -/
theorem isSchmidtDecomposable_tripartite_iff {d : Fin 3 → ℕ}
    {ψ : (∀ k : Fin 3, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ),
        IsBidiagonalizingPair (tripartiteMatrixSet (tripartiteFinFun ψ)) P Q ∧
        IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
  constructor
  · exact isBidiagonalizingPair_and_isRectScaledUnitary_of_isSchmidtDecomposable hnorm
  · rintro ⟨P, Q, hbi, hS⟩
    exact (isSchmidtDecomposable_iff _).mpr ⟨_, (tripartiteAlgorithmReconstruct hbi hS).2.2.2⟩

/-- Sharp norm-preservation tripartite characterization: `IsSchmidtDecomposable ψ` holds iff
there exists `(P, Q)` such that `tripartiteDiagMatrix (tripartiteFinFun ψ) P Q` is rectangular
scaled unitary (normalization automatically forces off-diagonals of `Pᴴ A_i Qᴴ` to vanish). -/
theorem isSchmidtDecomposable_tripartite_iff_exists_isRectScaledUnitary {d : Fin 3 → ℕ}
    {ψ : (∀ k : Fin 3, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ (P : Matrix.unitaryGroup (Fin (d 1)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 2)) ℂ),
        IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
  rw [isSchmidtDecomposable_tripartite_iff hnorm]
  constructor
  · rintro ⟨P, Q, _, hS⟩; exact ⟨P, Q, hS⟩
  · rintro ⟨P, Q, hS⟩
    exact ⟨P, Q, isRectScaledUnitary_tripartiteDiagMatrix_implies_bidiagonalizing hnorm hS, hS⟩

/-- Square `d₀ × d₀ × d₀` tripartite characterization (`thm:tripartite`) using
`IsScaledUnitary` and `IsBidiagonalizingPair`. -/
theorem isSchmidtDecomposable_tripartite_square_iff {d₀ : ℕ}
    {ψ : (∀ _ : Fin 3, Fin d₀) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ P Q : Matrix.unitaryGroup (Fin d₀) ℂ,
        IsBidiagonalizingPair (tripartiteMatrixSet (tripartiteFinFun ψ)) P Q ∧
        IsScaledUnitary (tripartiteDiagSquareMatrix (tripartiteFinFun ψ) P Q) := by
  rw [isSchmidtDecomposable_tripartite_iff hnorm]
  constructor
  · rintro ⟨P, Q, hbi, hS⟩
    exact ⟨P, Q, hbi, (isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary _ P Q).mp hS⟩
  · rintro ⟨P, Q, hbi, hS⟩
    exact ⟨P, Q, hbi, (isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary _ P Q).mpr hS⟩

/-- Sharp square `d₀ × d₀ × d₀` tripartite characterization: `IsSchmidtDecomposable ψ` iff
`tripartiteDiagSquareMatrix (tripartiteFinFun ψ) P Q` is `IsScaledUnitary` for some `(P, Q)`. -/
theorem isSchmidtDecomposable_tripartite_square_iff_exists_isScaledUnitary {d₀ : ℕ}
    {ψ : (∀ _ : Fin 3, Fin d₀) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ P Q : Matrix.unitaryGroup (Fin d₀) ℂ,
        IsScaledUnitary (tripartiteDiagSquareMatrix (tripartiteFinFun ψ) P Q) := by
  rw [isSchmidtDecomposable_tripartite_iff_exists_isRectScaledUnitary hnorm]
  constructor
  · rintro ⟨P, Q, hS⟩
    exact ⟨P, Q, (isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary _ P Q).mp hS⟩
  · rintro ⟨P, Q, hS⟩
    exact ⟨P, Q, (isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary _ P Q).mpr hS⟩

/-! ### 2. Tripartite Counterexamples (Literal `thm:tripartite` & Single-`A_i` Selection) -/

/-- Three-qubit state `(1/2)(|000⟩ + |011⟩ + |101⟩ + |110⟩)` witnessing both the literal
`thm:tripartite` counterexample and the single-slice `A_0` selection counterexample. -/
noncomputable def tripartiteParityState : (∀ _ : Fin 3, Fin 2) → ℂ :=
  fun x ↦ if x 0 + x 1 + x 2 = 0 then (1 / 2 : ℂ) else 0

/-- Definitional expansion of `tripartiteParityState`. -/
theorem tripartiteParityState_def :
    tripartiteParityState = fun x ↦ if x 0 + x 1 + x 2 = 0 then (1 / 2 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `tripartiteParityState`. -/
@[simp, grind =]
theorem tripartiteParityState_apply (x : ∀ _ : Fin 3, Fin 2) :
    tripartiteParityState x = if x 0 + x 1 + x 2 = 0 then (1 / 2 : ℂ) else 0 := by rfl

/-- `tripartiteParityState` is normalized. -/
theorem isNormalizedVec_tripartiteParityState : IsNormalizedVec tripartiteParityState := by
  rw [isNormalizedVec_iff, stateNormSq_apply, tripartiteIdxSum]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, Complex.norm_of_nonneg (by norm_num)]; norm_num
  simp only [Fin.sum_univ_two, Fin.isValue, tripartiteParityState_apply, tripartiteIndex_zero,
    tripartiteIndex_one, tripartiteIndex_two]
  norm_num [hnorm_half]

/-- `tripartiteParityState` admits an explicit rank-2 Schmidt decomposition in the `|±⟩` basis
(columns of `hadamard2`), so `IsSchmidtDecomposable tripartiteParityState`. -/
theorem hasSchmidtDecompOfRank_tripartiteParityState :
    HasSchmidtDecompOfRank tripartiteParityState 2 := by
  rw [hasSchmidtDecompOfRank_iff]
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
  let u : ∀ _ : Fin 3, Fin 2 → (Fin 2 → ℂ) :=
    fun _ l j ↦ (hadamard2 : Matrix (Fin 2) (Fin 2) ℂ) j l
  refine ⟨lam, u, fun _ ↦ by positivity,
    fun _ ↦ unitary_col_orthonormal hadamard2 id Function.injective_id, fun x ↦ ?_⟩
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 4 := by
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
        = (((Real.sqrt 2 : ℂ) ^ 2) ^ 2)⁻¹ := by ring
      _ = ((2 : ℂ) ^ 2)⁻¹ := by rw [hsq]
      _ = 1 / 4 := by norm_num
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hfin2 (x 0) with h0 | h0 <;> rcases hfin2 (x 1) with h1 | h1 <;>
    rcases hfin2 (x 2) with h2 | h2 <;>
    simp only [tripartiteParityState_apply, h0, h1, h2, Fin.sum_univ_two, Fin.prod_univ_three,
      Fin.isValue, lam, u, hadamard2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_div, Complex.ofReal_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc, h4] <;>
    norm_num

/-- `tripartiteParityState` is Schmidt decomposable (with `(P, Q) = (hadamard2, hadamard2)`). -/
theorem isSchmidtDecomposable_tripartiteParityState :
    IsSchmidtDecomposable tripartiteParityState :=
  (isSchmidtDecomposable_iff _).mpr ⟨2, hasSchmidtDecompOfRank_tripartiteParityState⟩

private theorem tripartiteParityState_slice0 :
    tripartiteMatrixSet (tripartiteFinFun tripartiteParityState) 0 =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [tripartiteMatrixSet_apply, tripartiteFinFun_apply]

private theorem tripartiteParityState_slice1 :
    tripartiteMatrixSet (tripartiteFinFun tripartiteParityState) 1 =
      Matrix.of ![![0, (1 / 2 : ℂ)], ![(1 / 2 : ℂ), 0]] := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [tripartiteMatrixSet_apply, tripartiteFinFun_apply]

/-- Counterexample to the literal statement of `thm:tripartite` (`main.tex:194–200`):
for `tripartiteParityState`, `PositivelyCommutes A` holds and `(P, Q) = (1, 1)` is an
`IsDiagonalizingPair A 1 1`, yet `S(1, 1)` is NOT scaled unitary (even though
`IsSchmidtDecomposable tripartiteParityState` holds). -/
theorem counterexample_tripartite_literal_thm :
    let ψ := tripartiteParityState
    let A := tripartiteMatrixSet (tripartiteFinFun ψ)
    let P : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let Q : Matrix.unitaryGroup (Fin 2) ℂ := 1
    IsNormalizedVec ψ ∧
    IsSchmidtDecomposable ψ ∧
    PositivelyCommutes A ∧
    IsDiagonalizingPair A P Q ∧
    ¬ IsScaledUnitary (tripartiteDiagSquareMatrix (tripartiteFinFun ψ) P Q) ∧
    ¬ IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
  intro ψ A P Q
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [← Complex.ofReal_ofNat]; exact Complex.conj_ofReal 2
  have hgram0 : (A 0)ᴴ * A 0 = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A 0 * (A 0)ᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    constructor <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, ψ, tripartiteParityState_slice0, Matrix.mul_apply] <;> norm_num
  have hgram1 : (A 1)ᴴ * A 1 = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A 1 * (A 1)ᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    constructor <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, ψ, tripartiteParityState_slice1, Matrix.mul_apply, hconj2] <;> norm_num
  have hcomm : PositivelyCommutes A := by
    rw [positivelyCommutes_iff]; constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hgram0.1, hgram1.1, Commute.refl]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hgram0.2, hgram1.2, Commute.refl]
  have hdiag : IsDiagonalizingPair A P Q := by
    rw [isDiagonalizingPair_iff]; intro i
    refine ⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, ?_, ?_⟩ <;> fin_cases i <;> dsimp
    · rw [hgram0.1]; ext a b; fin_cases a <;> fin_cases b <;> simp [Q]
    · rw [hgram1.1]; ext a b; fin_cases a <;> fin_cases b <;> simp [Q]
    · rw [hgram0.2]; ext a b; fin_cases a <;> fin_cases b <;> simp [P]
    · rw [hgram1.2]; ext a b; fin_cases a <;> fin_cases b <;> simp [P]
  have hnot_rect : ¬ IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
    intro hS
    have hdiagS := (isDiag_mul_conjTranspose_of_isRectScaledUnitary hS).1
    have h01 : (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q *
        (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q)ᴴ)
        ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := hdiagS (by simp [Fin.ext_iff])
    have hP1 : (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hQ1 : (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tripartiteDiagMatrix_apply,
      rectDiagVec_apply, hP1, hQ1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Fin.sum_univ_two, Fin.isValue] at h01
    simp [ψ] at h01
  have hnot_sq : ¬ IsScaledUnitary (tripartiteDiagSquareMatrix (tripartiteFinFun ψ) P Q) :=
    fun h ↦ hnot_rect ((isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary _ P Q).mpr h)
  exact ⟨isNormalizedVec_tripartiteParityState, isSchmidtDecomposable_tripartiteParityState,
    hcomm, hdiag, hnot_sq, hnot_rect⟩

/-- Counterexample to single-slice `(P, Q)` selection (`main.tex:239–243`): for
`tripartiteParityState`, choosing `(P, Q) = (1, 1)` from the single slice `A_0 = (1/2) I_2`
diagonalizes `A_0 * A_0ᴴ`, `A_0ᴴ * A_0`, and `Pᴴ * A_0 * Qᴴ`, yet fails to bi-diagonalize `A_1`
and fails to make `S` scaled unitary, even though `tripartiteParityState` is Schmidt
decomposable. -/
theorem counterexample_tripartite_single_slice_selection :
    let ψ := tripartiteParityState
    let A := tripartiteMatrixSet (tripartiteFinFun ψ)
    let P : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let Q : Matrix.unitaryGroup (Fin 2) ℂ := 1
    IsSchmidtDecomposable ψ ∧
    IsRectDiagonal ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A 0 *
      (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
    (∃ d : Fin 2 → ℝ, (∀ k, 0 ≤ d k) ∧
      (A 0)ᴴ * A 0 = (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        Matrix.diagonal (fun k ↦ (d k : ℂ)) * (Q : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A 0 * (A 0)ᴴ = (P : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun k ↦ (d k : ℂ)) * (P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
    ¬ IsBidiagonalizingPair A P Q ∧
    ¬ IsRectScaledUnitary (tripartiteDiagMatrix (tripartiteFinFun ψ) P Q) := by
  intro ψ A P Q
  have hlit := counterexample_tripartite_literal_thm
  have hA0_diag : IsRectDiagonal ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A 0 *
      (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
    rw [isRectDiagonal_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A, ψ, tripartiteParityState_slice0, P, Q]
  have hnot_bi : ¬ IsBidiagonalizingPair A P Q := by
    intro hbi
    have h01 := (isRectDiagonal_iff _).mp ((isBidiagonalizingPair_iff _ _ _).mp hbi 1) 0 1
      (by decide)
    have hP1 : (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hQ1 : (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hA1 : A 1 0 1 = 1 / 2 := by simp [A, ψ]
    simp [hP1, hQ1, hA1] at h01
  exact ⟨hlit.2.1, hA0_diag, (isDiagonalizingPair_iff _ _ _).mp hlit.2.2.2.1 0, hnot_bi,
    hlit.2.2.2.2.2⟩

end Papers.arxiv_2411_02473
