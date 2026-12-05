module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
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
# Quadripartite Schmidt Decomposition Characterization and Counterexample

Formalizes Section 3 (Theorem 6, `\label{thm:quadripartite}`, quadripartite reconstruction
algorithm, repaired characterization, and `|0000⟩` counterexample to literal
`IsUnitDecomposableLiteral`) of `arXiv:2411.02473v5` inside `Papers.«arxiv-2411.02473»`.

## Main declarations

- `quadripartiteReconstructLam`, `quadripartiteReconstructVecs`,
  `quadripartiteAlgorithmReconstruct`, `isSchmidtDecomposable_quadripartite_iff`,
  `isSchmidtDecomposable_quadripartite_iff_exists_isUnitDecomposable`: repaired quadripartite
  characterization and explicit Schmidt reconstruction.
- `quadripartiteKet0000`, `counterexample_quadripartite_literal_unitDecomposable`: 4-qubit
  `|0000⟩` counterexample showing `IsUnitDecomposableLiteral` fails for every `(P, Q)`.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Section 3 (lines 263–320).
- `counterexample_quadripartite_literal_unitDecomposable`: for `|0000⟩`, `IsSchmidtDecomposable`
  holds (rank 1), yet `IsUnitDecomposableLiteral` fails for all `(P, Q)`; the repaired theorem
  uses `IsBidiagonalizingPair` and `IsUnitDecomposable`.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Quadripartite Algorithm and Characterization (`thm:quadripartite`, L264–308) -/

/-- Support rank of a nonnegative weight family `lam : Fin r → ℝ`. -/
@[reducible, expose] noncomputable def quadripartiteReconstructRank {r : ℕ}
    (lam : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter (fun k : Fin r ↦ 0 < lam k)).card

/-- Definitional expansion of `quadripartiteReconstructRank`. -/
theorem quadripartiteReconstructRank_def {r : ℕ} (lam : Fin r → ℝ) :
    quadripartiteReconstructRank lam =
      (Finset.univ.filter (fun k : Fin r ↦ 0 < lam k)).card := by rfl

/-- Positive Schmidt weights extracted by filtering `lam` to `{k | 0 < lam k}`. -/
noncomputable def quadripartiteReconstructLam {r : ℕ} (lam : Fin r → ℝ) :
    Fin (quadripartiteReconstructRank lam) → ℝ :=
  let s := Finset.univ.filter (fun k : Fin r ↦ 0 < lam k)
  fun a ↦ lam ((Finset.equivFin s).symm a).1

/-- Evaluation of `quadripartiteReconstructLam`. -/
theorem quadripartiteReconstructLam_apply {r : ℕ} (lam : Fin r → ℝ)
    (a : Fin (quadripartiteReconstructRank lam)) :
    quadripartiteReconstructLam lam a =
      lam ((Finset.equivFin (Finset.univ.filter (fun k ↦ 0 < lam k))).symm a).1 := by rfl

/-- Orthonormal Schmidt vectors reconstructed from the rank-1 factorizations `(uA, uB)` of `D_k`
and the unitary pair `(P, Q)` (`main.tex:304–306`). -/
noncomputable def quadripartiteReconstructVecs {d : Fin 4 → ℕ}
    (lam : Fin (min (d 2) (d 3)) → ℝ)
    (uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ)
    (uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ)
    (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ) :
    ∀ k : Fin 4, Fin (quadripartiteReconstructRank lam) → (Fin (d k) → ℂ) :=
  let s := Finset.univ.filter (fun idx : Fin (min (d 2) (d 3)) ↦ 0 < lam idx)
  let e : Fin (quadripartiteReconstructRank lam) ≃ s := (Finset.equivFin s).symm
  fun k a ↦ match k with
    | ⟨0, _⟩ => uA (e a).1
    | ⟨1, _⟩ => uB (e a).1
    | ⟨2, _⟩ => fun n ↦ (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n
        ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_left _ _)⟩
    | ⟨3, _⟩ => fun o ↦ (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)
        ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_right _ _)⟩ o

/-- Evaluation of `quadripartiteReconstructVecs` at party `0`. -/
theorem quadripartiteReconstructVecs_zero {d : Fin 4 → ℕ}
    (lam : Fin (min (d 2) (d 3)) → ℝ)
    (uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ)
    (uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ)
    (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ)
    (a : Fin (quadripartiteReconstructRank lam)) :
    quadripartiteReconstructVecs lam uA uB P Q 0 a =
      uA ((Finset.equivFin (Finset.univ.filter (fun idx ↦ 0 < lam idx))).symm a).1 := by rfl

/-- Evaluation of `quadripartiteReconstructVecs` at party `1`. -/
theorem quadripartiteReconstructVecs_one {d : Fin 4 → ℕ}
    (lam : Fin (min (d 2) (d 3)) → ℝ)
    (uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ)
    (uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ)
    (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ)
    (a : Fin (quadripartiteReconstructRank lam)) :
    quadripartiteReconstructVecs lam uA uB P Q 1 a =
      uB ((Finset.equivFin (Finset.univ.filter (fun idx ↦ 0 < lam idx))).symm a).1 := by rfl

/-- Evaluation of `quadripartiteReconstructVecs` at party `2`. -/
theorem quadripartiteReconstructVecs_two {d : Fin 4 → ℕ}
    (lam : Fin (min (d 2) (d 3)) → ℝ)
    (uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ)
    (uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ)
    (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ)
    (a : Fin (quadripartiteReconstructRank lam)) (n : Fin (d 2)) :
    let idx := ((Finset.equivFin (Finset.univ.filter (fun k ↦ 0 < lam k))).symm a).1
    quadripartiteReconstructVecs lam uA uB P Q 2 a n =
      (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n
        ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_left _ _)⟩ := by rfl

/-- Evaluation of `quadripartiteReconstructVecs` at party `3`. -/
theorem quadripartiteReconstructVecs_three {d : Fin 4 → ℕ}
    (lam : Fin (min (d 2) (d 3)) → ℝ)
    (uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ)
    (uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ)
    (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ)
    (a : Fin (quadripartiteReconstructRank lam)) (o : Fin (d 3)) :
    let idx := ((Finset.equivFin (Finset.univ.filter (fun k ↦ 0 < lam k))).symm a).1
    quadripartiteReconstructVecs lam uA uB P Q 3 a o =
      (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)
        ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_right _ _)⟩ o := by rfl

/-- Correctness of the explicit quadripartite reconstruction (`main.tex:297–307`): given `(P, Q)`
bi-diagonalizing `quadripartiteMatrixSet (quadripartiteFinFun ψ)` and a unit decomposition
`(lam, uA, uB)` of `D = quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q`,
`quadripartiteReconstructLam` and `quadripartiteReconstructVecs` explicitly witness
`HasSchmidtDecompOfRank ψ (quadripartiteReconstructRank lam)`. -/
theorem quadripartiteReconstruct_spec {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ}
    {P : Matrix.unitaryGroup (Fin (d 2)) ℂ} {Q : Matrix.unitaryGroup (Fin (d 3)) ℂ}
    (hbi : IsBidiagonalizingPair (quadripartiteMatrixSet (quadripartiteFinFun ψ)) P Q)
    {lam : Fin (min (d 2) (d 3)) → ℝ}
    {uA : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ}
    {uB : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ}
    (hnonneg : ∀ k, 0 ≤ lam k)
    (huA : ∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
      dotProduct (star (uA k₁)) (uA k₂) = if k₁ = k₂ then 1 else 0)
    (huB : ∀ k₁ k₂, 0 < lam k₁ → 0 < lam k₂ →
      dotProduct (star (uB k₁)) (uB k₂) = if k₁ = k₂ then 1 else 0)
    (hD : ∀ k l m, quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q k l m =
      (lam k : ℂ) * uA k l * uB k m) :
    let lam' := quadripartiteReconstructLam lam
    let u' := quadripartiteReconstructVecs lam uA uB P Q
    (∀ a, 0 < lam' a) ∧
    (∀ k, IsOrthonormalVecFamily (u' k)) ∧
    (∀ x, ψ x = ∑ a : Fin (quadripartiteReconstructRank lam),
      (lam' a : ℂ) * ∏ k : Fin 4, u' k a (x k)) ∧
    HasSchmidtDecompOfRank ψ (quadripartiteReconstructRank lam) := by
  intro lam' u'
  let s := Finset.univ.filter (fun k : Fin (min (d 2) (d 3)) ↦ 0 < lam k)
  let e : Fin (quadripartiteReconstructRank lam) ≃ s := (Finset.equivFin s).symm
  have hlam_pos : ∀ a, 0 < lam' a := fun a ↦ by
    dsimp only [lam']; rw [quadripartiteReconstructLam_apply]
    exact (Finset.mem_filter.mp (e a).2).2
  have hinj_e : Function.Injective (fun a : Fin (quadripartiteReconstructRank lam) ↦ (e a).1.1) :=
    fun a b hab ↦ e.injective (Subtype.ext (Fin.ext hab))
  have hinj_sub : ∀ a b : Fin (quadripartiteReconstructRank lam), (e a).1 = (e b).1 ↔ a = b :=
    fun a b ↦ by rw [Subtype.coe_inj, e.apply_eq_iff_eq]
  have hu0 : IsOrthonormalVecFamily (u' 0) := by
    rw [isOrthonormalVecFamily_iff]; intro a b
    have hdot := huA (e a).1 (e b).1 (hlam_pos a) (hlam_pos b)
    dsimp only [u']; rw [quadripartiteReconstructVecs_zero, quadripartiteReconstructVecs_zero]
    change dotProduct (star (uA (e a).1)) (uA (e b).1) = _
    rw [hdot]; by_cases hab : a = b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hinj_sub a b).mpr hab) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hinj_sub a b).mp h) hab,
        ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  have hu1 : IsOrthonormalVecFamily (u' 1) := by
    rw [isOrthonormalVecFamily_iff]; intro a b
    have hdot := huB (e a).1 (e b).1 (hlam_pos a) (hlam_pos b)
    dsimp only [u']; rw [quadripartiteReconstructVecs_one, quadripartiteReconstructVecs_one]
    change dotProduct (star (uB (e a).1)) (uB (e b).1) = _
    rw [hdot]; by_cases hab : a = b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hinj_sub a b).mpr hab) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hinj_sub a b).mp h) hab,
        ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  have hu2 : IsOrthonormalVecFamily (u' 2) :=
    unitary_col_orthonormal P (fun a ↦ ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_left _ _)⟩)
      (fun _ _ hab ↦ hinj_e (by simpa [Fin.ext_iff] using hab))
  have hu3 : IsOrthonormalVecFamily (u' 3) :=
    unitary_row_orthonormal Q (fun a ↦ ⟨(e a).1.1, lt_of_lt_of_le (e a).1.2 (min_le_right _ _)⟩)
      (fun _ _ hab ↦ hinj_e (by simpa [Fin.ext_iff] using hab))
  have hu : ∀ k : Fin 4, IsOrthonormalVecFamily (u' k) := fun k ↦ by fin_cases k <;> assumption
  have hψ : ∀ x, ψ x = ∑ a : Fin (quadripartiteReconstructRank lam),
      (lam' a : ℂ) * ∏ k : Fin 4, u' k a (x k) := by
    intro x
    let l := x 0; let m := x 1; let n := x 2; let o := x 3
    let Alm := quadripartiteMatrixSet (quadripartiteFinFun ψ) (l, m)
    let R := (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ * Alm *
      (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)ᴴ
    have hAlm : Alm = (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) * R *
        (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ) := by
      simp only [R, Matrix.mul_assoc]
      rw [conj_mul_unitary_fin Q, Matrix.mul_one, ← Matrix.mul_assoc, unitary_mul_conj_fin P,
        Matrix.one_mul]
    have hx_eq : ψ x = Alm n o := by
      change ψ x = quadripartiteMatrixSet (quadripartiteFinFun ψ) (l, m) n o
      rw [quadripartiteMatrixSet_apply, quadripartiteFinFun_apply]
      congr 1; funext idx; fin_cases idx <;> simp [l, m, n, o]
    have hdiag_D : ∀ k : Fin (min (d 2) (d 3)),
        rectDiagVec R k = (lam k : ℂ) * uA k l * uB k m := fun k ↦ by
      rw [← hD k l m, quadripartiteSliceMatrices_apply]
    rw [hx_eq, hAlm, eq_sum_rectDiagVec_mul_of_isRectDiagonal
      ((isBidiagonalizingPair_iff _ _ _).mp hbi (l, m))]
    have hsum_R : ∑ k : Fin (min (d 2) (d 3)), rectDiagVec R k *
          (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ) ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩ o =
        ∑ k : Fin (min (d 2) (d 3)), ((lam k : ℂ) * uA k l * uB k m) *
          (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)
            ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩ o :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hdiag_D k]
    rw [hsum_R]
    have hsub : ∑ k : Fin (min (d 2) (d 3)), ((lam k : ℂ) * uA k l * uB k m) *
        (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ *
        (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ) ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩ o =
        ∑ k ∈ s, ((lam k : ℂ) * uA k l * uB k m) *
          (P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ) n ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ *
          (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)
            ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩ o := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ ?_).symm
      have hzero : lam k = 0 := le_antisymm (by simpa [s] using hks) (hnonneg k)
      simp [hzero]
    rw [hsub, ← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.prod_univ_four]
    dsimp only [lam', u', l, m, n, o]
    rw [quadripartiteReconstructLam_apply, quadripartiteReconstructVecs_zero,
      quadripartiteReconstructVecs_one, quadripartiteReconstructVecs_two,
      quadripartiteReconstructVecs_three]
    dsimp only [e, s]; ring
  exact ⟨hlam_pos, hu, hψ, (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam', u', hlam_pos, hu, hψ⟩⟩

/-- Algorithmic quadripartite Schmidt-decomposition reconstruction from `(P, Q)` and
`IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q)`. -/
theorem quadripartiteAlgorithmReconstruct {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ}
    {P : Matrix.unitaryGroup (Fin (d 2)) ℂ} {Q : Matrix.unitaryGroup (Fin (d 3)) ℂ}
    (hbi : IsBidiagonalizingPair (quadripartiteMatrixSet (quadripartiteFinFun ψ)) P Q)
    (hD : IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q)) :
    ∃ r ≤ min (d 2) (d 3), HasSchmidtDecompOfRank ψ r := by
  obtain ⟨lam, uA, uB, hnonneg, _, huA, huB, hD_eq⟩ := (isUnitDecomposable_iff _).mp hD
  refine ⟨quadripartiteReconstructRank lam, (Finset.card_filter_le _ _).trans (by simp),
    (quadripartiteReconstruct_spec hbi hnonneg huA huB hD_eq).2.2.2⟩

private theorem isUnitDecomposable_quadripartite_implies_bidiagonalizing {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ)
    {P : Matrix.unitaryGroup (Fin (d 2)) ℂ} {Q : Matrix.unitaryGroup (Fin (d 3)) ℂ}
    (hD : IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q)) :
    IsBidiagonalizingPair (quadripartiteMatrixSet (quadripartiteFinFun ψ)) P Q := by
  let D := quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q
  obtain ⟨lam, uA, uB, hnonneg, hsum, huA, huB, hD_eq⟩ := (isUnitDecomposable_iff _).mp hD
  have hD_norm : ∑ k : Fin (min (d 2) (d 3)), ∑ l : Fin (d 0), ∑ m : Fin (d 1),
      ‖D k l m‖ ^ 2 = 1 := by
    have hk : ∀ k : Fin (min (d 2) (d 3)),
        ∑ l : Fin (d 0), ∑ m : Fin (d 1), ‖D k l m‖ ^ 2 = lam k ^ 2 := by
      intro k
      have hterm : ∀ l : Fin (d 0), ∀ m : Fin (d 1),
          ‖D k l m‖ ^ 2 = lam k ^ 2 * (‖uA k l‖ ^ 2 * ‖uB k m‖ ^ 2) := fun l m ↦ by
        change ‖quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q k l m‖ ^ 2 = _
        rw [hD_eq k l m, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg k)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rcases eq_or_lt_of_le (hnonneg k) with h0 | hpos
      · simp [← h0]
      · have hnorm_vec : ∀ {n : ℕ} {v : Fin n → ℂ},
            dotProduct (star v) v = 1 → ∑ i : Fin n, ‖v i‖ ^ 2 = 1 := fun hv ↦ by
          apply Complex.ofReal_injective; rw [Complex.ofReal_sum, Complex.ofReal_one]
          simp_rw [norm_sq_complex_eq_star_mul]; simpa [dotProduct] using hv
        have hA1 := hnorm_vec (by simpa using huA k k hpos hpos)
        have hB1 := hnorm_vec (by simpa using huB k k hpos hpos)
        simp_rw [hB1, mul_one]; rw [hA1, mul_one]
    simp_rw [hk, hsum]
  have hA_norm : ∑ p : Fin (d 0) × Fin (d 1), ∑ n : Fin (d 2), ∑ o : Fin (d 3),
      ‖quadripartiteMatrixSet (quadripartiteFinFun ψ) p n o‖ ^ 2 = 1 := by
    rw [isNormalizedVec_iff, stateNormSq_apply, quadripartiteIdxSum] at hnorm
    rw [Fintype.sum_prod_type]
    simpa [quadripartiteMatrixSet_apply, quadripartiteFinFun_apply] using hnorm
  refine isBidiagonalizingPair_of_diag_norm_sq_eq _ P Q ?_
  calc ∑ p : Fin (d 0) × Fin (d 1), ∑ k : Fin (min (d 2) (d 3)),
          ‖rectDiagVec ((P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ *
            quadripartiteMatrixSet (quadripartiteFinFun ψ) p *
            (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)ᴴ) k‖ ^ 2
      = ∑ p : Fin (d 0) × Fin (d 1), ∑ k : Fin (min (d 2) (d 3)), ‖D k p.1 p.2‖ ^ 2 := by
        simp [D, quadripartiteSliceMatrices_apply]
    _ = ∑ k : Fin (min (d 2) (d 3)), ∑ l : Fin (d 0), ∑ m : Fin (d 1), ‖D k l m‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    _ = 1 := hD_norm
    _ = ∑ p : Fin (d 0) × Fin (d 1), ∑ n : Fin (d 2), ∑ o : Fin (d 3),
          ‖quadripartiteMatrixSet (quadripartiteFinFun ψ) p n o‖ ^ 2 := hA_norm.symm

/-- Forward direction of the repaired quadripartite characterization (`thm:quadripartite`):
every normalized Schmidt-decomposable quadripartite state admits a bi-diagonalizing pair `(P, Q)`
whose slice matrices `quadripartiteSliceMatrices` are unit-decomposable. -/
theorem isBidiagonalizingPair_and_isUnitDecomposable_of_isSchmidtDecomposable {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ)
    (hsch : IsSchmidtDecomposable ψ) :
    ∃ (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ),
      IsBidiagonalizingPair (quadripartiteMatrixSet (quadripartiteFinFun ψ)) P Q ∧
      IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q) := by
  obtain ⟨r, hr⟩ := (isSchmidtDecomposable_iff _).mp hsch
  obtain ⟨lam, u, hlam, hu, hψ⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  have hr2 : r ≤ d 2 := card_le_of_isOrthonormalVecFamily (hu 2)
  have hr3 : r ≤ d 3 := card_le_of_isOrthonormalVecFamily (hu 3)
  have hrm : r ≤ min (d 2) (d 3) := le_min hr2 hr3
  obtain ⟨P, hP⟩ := exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily (hu 2)
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_row_eq_of_isOrthonormalVecFamily (hu 3)
  have hsum_lam : ∑ k : Fin r, lam k ^ 2 = 1 := by
    rw [isNormalizedVec_iff] at hnorm
    exact (stateNormSq_eq_sum_sq_of_schmidt (by omega) hu hψ).symm.trans hnorm
  have hPAQ : ∀ (l : Fin (d 0)) (m : Fin (d 1)) (a : Fin (d 2)) (b : Fin (d 3)),
      ((P : Matrix (Fin (d 2)) (Fin (d 2)) ℂ)ᴴ *
        quadripartiteMatrixSet (quadripartiteFinFun ψ) (l, m) *
        (Q : Matrix (Fin (d 3)) (Fin (d 3)) ℂ)ᴴ) a b =
      if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < r then
        (lam ⟨a.1, h.2⟩ : ℂ) * u 0 ⟨a.1, h.2⟩ l * u 1 ⟨a.1, h.2⟩ m
      else 0 := by
    intro l m a b
    refine bidiagonalize_rank_sum hr2 hr3
      (fun k ↦ (lam k : ℂ) * u 0 k l * u 1 k m) hP hQ _ ?_ a b
    intro n o; rw [quadripartiteMatrixSet_apply, quadripartiteFinFun_apply, hψ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.prod_univ_four]; simp [mul_assoc]
  refine ⟨P, Q, ?_, ?_⟩
  · rw [isBidiagonalizingPair_iff]; rintro ⟨l, m⟩; rw [isRectDiagonal_iff]; intro a b hab
    rw [hPAQ l m a b, dite_eq_right_iff.mpr (fun h ↦ absurd h.1 hab)]
  · rw [isUnitDecomposable_iff]
    let lam' : Fin (min (d 2) (d 3)) → ℝ := fun k ↦ if hk : k.1 < r then lam ⟨k.1, hk⟩ else 0
    let u' : Fin (min (d 2) (d 3)) → Fin (d 0) → ℂ :=
      fun k ↦ if hk : k.1 < r then u 0 ⟨k.1, hk⟩ else 0
    let v' : Fin (min (d 2) (d 3)) → Fin (d 1) → ℂ :=
      fun k ↦ if hk : k.1 < r then u 1 ⟨k.1, hk⟩ else 0
    refine ⟨lam', u', v', ?_, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [lam']; split_ifs <;> [exact le_of_lt (hlam _); exact le_rfl]
    · simpa [lam'] using (sum_sq_prefix_eq hrm lam).trans hsum_lam
    · intro k₁ k₂ hk₁ hk₂
      have hlt1 : k₁.1 < r := by by_contra h; simp [lam', h] at hk₁
      have hlt2 : k₂.1 < r := by by_contra h; simp [lam', h] at hk₂
      have heq : (⟨k₁.1, hlt1⟩ : Fin r) = ⟨k₂.1, hlt2⟩ ↔ k₁ = k₂ := by simp [Fin.ext_iff]
      simpa [u', hlt1, hlt2, heq] using
        (isOrthonormalVecFamily_iff _).mp (hu 0) ⟨k₁.1, hlt1⟩ ⟨k₂.1, hlt2⟩
    · intro k₁ k₂ hk₁ hk₂
      have hlt1 : k₁.1 < r := by by_contra h; simp [lam', h] at hk₁
      have hlt2 : k₂.1 < r := by by_contra h; simp [lam', h] at hk₂
      have heq : (⟨k₁.1, hlt1⟩ : Fin r) = ⟨k₂.1, hlt2⟩ ↔ k₁ = k₂ := by simp [Fin.ext_iff]
      simpa [v', hlt1, hlt2, heq] using
        (isOrthonormalVecFamily_iff _).mp (hu 1) ⟨k₁.1, hlt1⟩ ⟨k₂.1, hlt2⟩
    · intro k l m; rw [quadripartiteSliceMatrices_apply, rectDiagVec_apply, hPAQ]
      dsimp only [lam', u', v']; by_cases hlt : k.1 < r <;> simp [hlt]

/-- Repaired quadripartite characterization (`thm:quadripartite`, L264–308): a normalized
quadripartite state `ψ` is Schmidt decomposable iff there exists `(P, Q)` bi-diagonalizing
`quadripartiteMatrixSet (quadripartiteFinFun ψ)` such that
`quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q` is unit-decomposable. -/
theorem isSchmidtDecomposable_quadripartite_iff {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ),
        IsBidiagonalizingPair (quadripartiteMatrixSet (quadripartiteFinFun ψ)) P Q ∧
        IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q) := by
  constructor
  · exact isBidiagonalizingPair_and_isUnitDecomposable_of_isSchmidtDecomposable hnorm
  · rintro ⟨P, Q, hbi, hD⟩
    obtain ⟨r, _, hr⟩ := quadripartiteAlgorithmReconstruct hbi hD
    exact (isSchmidtDecomposable_iff _).mpr ⟨r, hr⟩

/-- Sharp norm-preservation quadripartite characterization: `IsSchmidtDecomposable ψ` iff
`quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q` is `IsUnitDecomposable` for some
`(P, Q)`. -/
theorem isSchmidtDecomposable_quadripartite_iff_exists_isUnitDecomposable {d : Fin 4 → ℕ}
    {ψ : (∀ k : Fin 4, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) :
    IsSchmidtDecomposable ψ ↔
      ∃ (P : Matrix.unitaryGroup (Fin (d 2)) ℂ) (Q : Matrix.unitaryGroup (Fin (d 3)) ℂ),
        IsUnitDecomposable (quadripartiteSliceMatrices (quadripartiteFinFun ψ) P Q) := by
  rw [isSchmidtDecomposable_quadripartite_iff hnorm]
  constructor
  · rintro ⟨P, Q, _, hD⟩; exact ⟨P, Q, hD⟩
  · rintro ⟨P, Q, hD⟩
    exact ⟨P, Q, isUnitDecomposable_quadripartite_implies_bidiagonalizing hnorm hD, hD⟩

/-! ### 2. Quadripartite Literal-Definition Counterexample (`|0000⟩`) -/

/-- Four-qubit product state `|0000⟩`. -/
def quadripartiteKet0000 : (∀ _ : Fin 4, Fin 2) → ℂ :=
  fun x ↦ if x = 0 then 1 else 0

/-- Definitional expansion of `quadripartiteKet0000`. -/
theorem quadripartiteKet0000_def :
    quadripartiteKet0000 = fun x ↦ if x = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `quadripartiteKet0000`. -/
@[simp, grind =]
theorem quadripartiteKet0000_apply (x : ∀ _ : Fin 4, Fin 2) :
    quadripartiteKet0000 x = if x = 0 then 1 else 0 := by rfl

/-- `|0000⟩` is normalized. -/
theorem isNormalizedVec_quadripartiteKet0000 : IsNormalizedVec quadripartiteKet0000 := by
  rw [isNormalizedVec_iff, stateNormSq_apply,
    Finset.sum_eq_single (0 : ∀ _ : Fin 4, Fin 2)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `|0000⟩` has an explicit rank-1 Schmidt decomposition. -/
theorem hasSchmidtDecompOfRank_quadripartiteKet0000 :
    HasSchmidtDecompOfRank quadripartiteKet0000 1 := by
  rw [hasSchmidtDecompOfRank_iff]
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let u : ∀ _ : Fin 4, Fin 1 → (Fin 2 → ℂ) := fun _ _ j ↦ if j = 0 then 1 else 0
  refine ⟨lam, u, fun _ ↦ by norm_num, fun _ ↦ ?_, fun x ↦ ?_⟩
  · rw [isOrthonormalVecFamily_iff]; intro a b; fin_cases a; fin_cases b; simp [u, dotProduct]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      lam, Complex.ofReal_one, one_mul, Fin.prod_univ_four, u, quadripartiteKet0000_apply]
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, x k ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
      have h0 : (∏ i : Fin 4, if x i = 0 then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr (fun h ↦ absurd h hk))
      rw [Fin.prod_univ_four] at h0; exact h0.symm

/-- `|0000⟩` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_quadripartiteKet0000 :
    IsSchmidtDecomposable quadripartiteKet0000 :=
  (isSchmidtDecomposable_iff _).mpr ⟨1, hasSchmidtDecompOfRank_quadripartiteKet0000⟩

/-- Erratum counterexample to literal `IsUnitDecomposableLiteral` (`main.tex:253–270`):
for the 4-qubit product state `|0000⟩`, `IsNormalizedVec` and `IsSchmidtDecomposable` both hold,
yet for ALL `P, Q : Matrix.unitaryGroup (Fin 2) ℂ`,
`¬ IsUnitDecomposableLiteral (quadripartiteSliceMatrices (quadripartiteFinFun |0000⟩) P Q)`. -/
theorem counterexample_quadripartite_literal_unitDecomposable :
    IsNormalizedVec quadripartiteKet0000 ∧
    IsSchmidtDecomposable quadripartiteKet0000 ∧
    ∀ P Q : Matrix.unitaryGroup (Fin 2) ℂ,
      ¬ IsUnitDecomposableLiteral
        (quadripartiteSliceMatrices (quadripartiteFinFun quadripartiteKet0000) P Q) := by
  refine ⟨isNormalizedVec_quadripartiteKet0000, isSchmidtDecomposable_quadripartiteKet0000, ?_⟩
  intro P Q hlit
  obtain ⟨lam, U, V, _, _, hrank, _, hU, _, hD⟩ := (isUnitDecomposableLiteral_iff _).mp hlit
  let D := quadripartiteSliceMatrices (quadripartiteFinFun quadripartiteKet0000) P Q
  have hD_off : ∀ (k : Fin (min 2 2)) (l m : Fin 2), (l, m) ≠ (0, 0) → D k l m = 0 := by
    intro k l m hlm
    have hmat_zero : quadripartiteMatrixSet (quadripartiteFinFun quadripartiteKet0000) (l, m) =
        0 := by
      ext n o
      rw [quadripartiteMatrixSet_apply, quadripartiteFinFun_apply, quadripartiteKet0000_apply,
        Matrix.zero_apply, ite_eq_right_iff]
      intro hx
      exact absurd (Prod.ext (by simpa using congr_fun hx 0)
        (by simpa using congr_fun hx 1)) hlm
    simp [D, quadripartiteSliceMatrices_apply, rectDiagVec_apply, hmat_zero]
  have hD00_ne : ∀ k : Fin (min 2 2), D k 0 0 ≠ 0 := by
    intro k h00
    have hDzero : D k = 0 := by
      ext l m; fin_cases l <;> fin_cases m
      exacts [h00, hD_off k 0 1 (by decide), hD_off k 1 0 (by decide), hD_off k 1 1 (by decide)]
    have hrk : (D k).rank = 1 := hrank k
    rw [hDzero, Matrix.rank_zero] at hrk; exact zero_ne_one hrk
  have hU0_ne : ∀ k : Fin (min 2 2), U 0 k ≠ 0 := fun k hU0 ↦
    hD00_ne k (by dsimp only [D]; rw [hD k 0 0, hU0, mul_zero, zero_mul])
  have hV0_ne : ∀ k : Fin (min 2 2), V 0 k ≠ 0 := fun k hV0 ↦
    hD00_ne k (by dsimp only [D]; rw [hD k 0 0, hV0, mul_zero])
  have hlam_ne : ∀ k : Fin (min 2 2), (lam k : ℂ) ≠ 0 := fun k hlam0 ↦
    hD00_ne k (by dsimp only [D]; rw [hD k 0 0, hlam0, zero_mul, zero_mul])
  have hU1_eq : ∀ k : Fin (min 2 2), U 1 k = 0 := fun k ↦ by
    have h10 : D k 1 0 = 0 := hD_off k 1 0 (by decide)
    rw [show D k 1 0 = (lam k : ℂ) * U 1 k * V 0 k from hD k 1 0] at h10
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right (hV0_ne k))).resolve_left (hlam_ne k)
  let k0 : Fin (min 2 2) := ⟨0, by decide⟩; let k1 : Fin (min 2 2) := ⟨1, by decide⟩
  have h01 := congr_fun₂ hU.1 k0 k1
  rw [Matrix.mul_apply, Matrix.one_apply_ne (by simp [k0, k1, Fin.ext_iff]),
    Fin.sum_univ_two] at h01
  change Uᴴ k0 0 * U 0 k1 + Uᴴ k0 1 * U 1 k1 = 0 at h01
  simp only [Matrix.conjTranspose_apply, hU1_eq k0, hU1_eq k1, mul_zero, add_zero] at h01
  rcases mul_eq_zero.mp h01 with hstar | h01_ne
  · exact hU0_ne k0 (star_eq_zero.mp hstar)
  · exact hU0_ne k1 h01_ne

end Papers.arxiv_2411_02473
