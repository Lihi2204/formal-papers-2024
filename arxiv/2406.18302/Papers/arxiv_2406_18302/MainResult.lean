module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Cyclic
public import Papers.arxiv_2406_18302.JordanEstimate
public import Papers.arxiv_2406_18302.RationalLowerBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorem, Cyclic Regular Points, Local Lifting, Non-Vacuity, and Errata Counterexamples

Final synthesis for Tran Duc Anh, *Rank of the derivative of the projection to symmetrized
polydisc* (`arXiv:2406.18302v1`, Sections 2.2, 2.4, and 3):

1. **Main theorem (`thm:main_result`)**: combining the Jordan/Vandermonde upper bound
   (`finrank_range_fderiv_symmetrizationMap_le`) and the Rational Canonical Form perturbation
   lower bound (`natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap`) proves that the
   rank of the derivative of `symmetrizationMap n` at `B` equals `(minpoly ℂ B).natDegree`
   (phrased for total `fderiv`, `fderivWithin` on `spectralBall n`, cardinal `LinearMap.rank`,
   and the paper's minimal-positive-degree predicate `IsMinimalPolyOfPaper`).
2. **Cyclic regular points and local lifting (Section 3, line 230)**: `B ∈ spectralBall n` has
   surjective derivative `fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B` if and only
   if `Module.End.IsCyclicEnd B.mulVecLin`, and every regular (cyclic) point in
   `spectralBall n` admits local holomorphic lifts (`HasLocalLifting`).
3. **Intended-domain joint non-vacuity**: explicit non-scalar, non-diagonal, non-cyclic `4 × 4`
   matrix in `spectralBall 4` with distinct eigenvalues `{0, 1/2}` and nontrivial Jordan block,
   witnessing `1 < (minpoly ℂ B).natDegree < 4` and derivative rank `3`.
4. **Source discrepancy counterexamples**: genuine `spectralBall` counterexamples for the four minor
   local formula discrepancies at `main.tex` lines 171, 187, 203/205, and 226.

## Main declarations

* `Papers.arxiv_2406_18302.finrank_range_fderiv_symmetrizationMap_eq_natDegree_minpoly`,
  `Papers.arxiv_2406_18302.finrank_range_fderivWithin_symmetrizationMap_spectralBall`,
  `Papers.arxiv_2406_18302.rank_fderivWithin_symmetrizationMap_spectralBall`,
  `finrank_range_fderivWithin_symmetrizationMap_eq_natDegree_of_isMinimalPoly`.
* `Papers.arxiv_2406_18302.surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd`,
  `Papers.arxiv_2406_18302.companionSection`,
  `Papers.arxiv_2406_18302.symmetrizationMap_companionSection`,
  `Papers.arxiv_2406_18302.hasLocalLifting_of_isCyclicEnd`,
  `Papers.arxiv_2406_18302.hasLocalLifting_of_surjective_fderivWithin`.
* `Papers.arxiv_2406_18302.nonDegenerateWitnessB`,
  `Papers.arxiv_2406_18302.nonDegenerateWitnessB_properties`.
* `Papers.arxiv_2406_18302.ErrataCounterexamples.erratum_line171_counterexample`,
  `Papers.arxiv_2406_18302.ErrataCounterexamples.erratum_line187_counterexample`,
  `Papers.arxiv_2406_18302.ErrataCounterexamples.erratum_line203_counterexample`,
  `Papers.arxiv_2406_18302.ErrataCounterexamples.erratum_line205_counterexample`,
  `Papers.arxiv_2406_18302.ErrataCounterexamples.erratum_line226_counterexample`.

## Source correspondence

* Theorem 2.2.1 (`main.tex`, line 142):
  `finrank_range_fderivWithin_symmetrizationMap_spectralBall`,
  `rank_fderivWithin_symmetrizationMap_spectralBall`,
  `finrank_range_fderivWithin_symmetrizationMap_eq_natDegree_of_isMinimalPoly`.
* Section 3 (`main.tex`, line 230) and Definition 2.1.2 (line 135):
  `surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd`,
  `hasLocalLifting_of_isCyclicEnd`, `hasLocalLifting_of_surjective_fderivWithin`.

## Formalization Notes

* Line 171: `erratum_line171_counterexample` (`σ_k` vs `σ_{n - k}`).
* Line 187: `erratum_line187_counterexample` (missing leading `(t^n)^{(k)}(λ)` term).
* Lines 203 & 205: `erratum_line203_counterexample` and `erratum_line205_counterexample`
  (confluent Vandermonde index/multiplicity exponent).
* Line 226: `erratum_line226_counterexample` (vanishing non-pivot coefficient in `σ_k(B + ζ H)`).
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators

/-! ### 1. Main theorem (`thm:main_result`) -/

section MainTheorem

/-- **Main theorem** (total Fréchet derivative form): for every `B : Matrix (Fin n) (Fin n) ℂ`,
the rank of `fderiv ℂ (symmetrizationMap n) B` equals `(minpoly ℂ B).natDegree`. -/
theorem finrank_range_fderiv_symmetrizationMap_eq_natDegree_minpoly {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (symmetrizationMap n) B).toLinearMap) =
      (minpoly ℂ B).natDegree :=
  le_antisymm (finrank_range_fderiv_symmetrizationMap_le B)
    (natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap B)

/-- **Main theorem** (`fderivWithin` on `spectralBall n`, `Module.finrank` form):
for every `B ∈ spectralBall n`, the rank of the derivative of `symmetrizationMap n` within
`spectralBall n` at `B` equals `(minpoly ℂ B).natDegree`. -/
theorem finrank_range_fderivWithin_symmetrizationMap_spectralBall {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ spectralBall n) :
    Module.finrank ℂ
        (LinearMap.range
          (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B).toLinearMap) =
      (minpoly ℂ B).natDegree := by
  rw [fderivWithin_symmetrizationMap_eq_fderiv hB,
    finrank_range_fderiv_symmetrizationMap_eq_natDegree_minpoly]

/-- **Main theorem** (`LinearMap.rank` cardinal form on `spectralBall n`):
for every `B ∈ spectralBall n`, `LinearMap.rank` of `(fderivWithin ℂ π Ω_n B).toLinearMap`
equals `(minpoly ℂ B).natDegree`. -/
theorem rank_fderivWithin_symmetrizationMap_spectralBall {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ spectralBall n) :
    LinearMap.rank (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B).toLinearMap =
      ((minpoly ℂ B).natDegree : Cardinal) := by
  change Module.rank ℂ
      (LinearMap.range (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B).toLinearMap) = _
  rw [← Module.finrank_eq_rank, finrank_range_fderivWithin_symmetrizationMap_spectralBall hB]

/-- Every polynomial satisfying `IsMinimalPolyOfPaper B P` for `n > 0` has degree equal to
`(minpoly ℂ B).natDegree` (even without assuming `P.Monic`). -/
theorem natDegree_eq_natDegree_minpoly_of_isMinimalPolyOfPaper {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℂ} {P : Polynomial ℂ} (hP_min : IsMinimalPolyOfPaper B P) :
    P.natDegree = (minpoly ℂ B).natDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isMinimalPolyOfPaper_iff] at hP_min
  rcases hP_min with ⟨hP_pos, hP_aeval, hP_le⟩
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP_pos
  have hint : IsIntegral ℂ B := Algebra.IsIntegral.isIntegral B
  have h1 : (minpoly ℂ B).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ B hP_aeval) hP_ne
  have h2 : P.natDegree ≤ (minpoly ℂ B).natDegree :=
    hP_le (minpoly ℂ B) (minpoly.natDegree_pos hint) (minpoly.aeval ℂ B)
  exact le_antisymm h2 h1

/-- **Main theorem** phrased directly via `IsMinimalPolyOfPaper`:
for `n > 0`, `B ∈ spectralBall n`, and any `P` of smallest positive degree with `P(B) = 0`,
`finrank (range (fderivWithin ℂ π Ω_n B)) = P.natDegree`. -/
theorem finrank_range_fderivWithin_symmetrizationMap_eq_natDegree_of_isMinimalPoly {n : ℕ}
    (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ spectralBall n)
    {P : Polynomial ℂ} (hP_min : IsMinimalPolyOfPaper B P) :
    Module.finrank ℂ
        (LinearMap.range
          (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B).toLinearMap) =
      P.natDegree := by
  rw [finrank_range_fderivWithin_symmetrizationMap_spectralBall hB,
    natDegree_eq_natDegree_minpoly_of_isMinimalPolyOfPaper hn hP_min]

end MainTheorem

/-! ### 2. Cyclic regular points and local holomorphic lifting (Section 3, line 230) -/

section RegularPointsAndLocalLifting

/-- Differential regularity characterization: a matrix `B ∈ spectralBall n` is a regular point
of `symmetrizationMap n` (surjective derivative into `ℂ^n`) if and only if
`Module.End.IsCyclicEnd B.mulVecLin`. -/
theorem surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ spectralBall n) :
    Function.Surjective (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B) ↔
      Module.End.IsCyclicEnd B.mulVecLin := by
  let L := (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B).toLinearMap
  change Function.Surjective L ↔ Module.End.IsCyclicEnd B.mulVecLin
  have hlin : B.mulVecLin = Matrix.toLin' B := rfl
  rw [← LinearMap.range_eq_top,
    Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank (f := B.mulVecLin),
    hlin, Matrix.minpoly_toLin', Module.finrank_fin_fun]
  constructor
  · intro htop
    have hfin : Module.finrank ℂ (LinearMap.range L) = n := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    exact (finrank_range_fderivWithin_symmetrizationMap_spectralBall hB).symm.trans hfin
  · intro hdeg
    have hfin : Module.finrank ℂ (LinearMap.range L) = Module.finrank ℂ (Fin n → ℂ) := by
      rw [Module.finrank_fin_fun,
        finrank_range_fderivWithin_symmetrizationMap_spectralBall hB, hdeg]
    exact Submodule.eq_top_of_finrank_eq hfin

/-- Affine-linear companion right-inverse `w ↦ C(w)` of `symmetrizationMap n`, sending
`w = (w_1, ..., w_n)` to the Kostant companion matrix of `P_{[w]}(t)`. -/
def companionSection (n : ℕ) (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.kostantCompanion fun j ↦ (-1 : ℂ) ^ (j.1 + 1) * w j

/-- Definitional expansion of `companionSection`. -/
theorem companionSection_def (n : ℕ) (w : Fin n → ℂ) :
    companionSection n w =
      Matrix.kostantCompanion fun j ↦ (-1 : ℂ) ^ (j.1 + 1) * w j := by rfl

/-- The characteristic polynomial of `companionSection n w` equals `polyOfVector w`. -/
theorem charpoly_companionSection (n : ℕ) (w : Fin n → ℂ) :
    (companionSection n w).charpoly = polyOfVector w := by
  rw [companionSection_def, Matrix.charpoly_kostantCompanion, polyOfVector_def]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]

/-- `companionSection n` is a global right inverse to `symmetrizationMap n`. -/
@[simp]
theorem symmetrizationMap_companionSection (n : ℕ) (w : Fin n → ℂ) :
    symmetrizationMap n (companionSection n w) = w := by
  ext j
  have hjn : j.1 + 1 ≤ n := Nat.succ_le_of_lt j.isLt
  rw [symmetrizationMap_apply, sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly hjn,
    charpoly_companionSection, polyOfVector_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro k _ hne
    exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by omega))).elim
  · intro hmem
    exact (hmem (Finset.mem_univ j)).elim

private lemma contDiff_companionSection (n : ℕ) :
    ContDiff ℂ ω (companionSection n) := by
  let L : (Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Matrix.of fun i j ↦
          if i.1 + 1 = j.1 then 0
          else if i.1 + 1 = n then -((-1 : ℂ) ^ ((Fin.rev j).1 + 1) * w (Fin.rev j))
          else 0
        map_add' := fun u v ↦ by
          ext i j; dsimp
          split_ifs <;> ring
        map_smul' := fun c u ↦ by
          ext i j; dsimp
          split_ifs
          · simp
          · simp; ring
          · simp }
  let C₀ : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0
  have heq : companionSection n = fun w ↦ C₀ + L w := by
    ext w i j
    rw [companionSection_def, Matrix.kostantCompanion_apply, Matrix.add_apply]
    dsimp [C₀, L]
    split_ifs <;> simp
  rw [heq]
  exact contDiff_const.add L.contDiff

private lemma isSimilar_companionSection_of_isCyclicEnd {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hcyc : Module.End.IsCyclicEnd B.mulVecLin) :
    B.IsSimilar (companionSection n (symmetrizationMap n B)) := by
  have hlin : B.mulVecLin = Matrix.toLin' B := rfl
  have hdeg : (minpoly ℂ B).natDegree = n := by
    have h0 := (Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank (f := B.mulVecLin)).mp hcyc
    rwa [hlin, Matrix.minpoly_toLin', Module.finrank_fin_fun] at h0
  have hmin_eq_cp : minpoly ℂ B = B.charpoly :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral B)) B.charpoly_monic
      (minpoly.dvd ℂ B (Matrix.aeval_self_charpoly B))
      (by simp [hdeg, B.charpoly_natDegree_eq_dim])).symm
  obtain ⟨A, _, _, hsim⟩ := exists_isSimilar_fromBlocks_kostantCompanion B
  let hm := natDegree_minpoly_le_dim B
  let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
  suffices heq :
      (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion (minpolyCompanionCoeffs B))).reindex e e =
        companionSection n (symmetrizationMap n B) by
    rwa [heq] at hsim
  ext i j
  let i' : Fin (minpoly ℂ B).natDegree := finCongr hdeg.symm i
  let j' : Fin (minpoly ℂ B).natDegree := finCongr hdeg.symm j
  have hei : e.symm i = Sum.inr i' := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    dsimp [e, i']
    omega
  have hej : e.symm j = Sum.inr j' := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    dsimp [e, j']
    omega
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hei, hej, Matrix.fromBlocks_apply₂₂,
    companionSection_def, Matrix.kostantCompanion_apply, Matrix.kostantCompanion_apply]
  have hi_val : i'.1 = i.1 := rfl
  have hj_val : j'.1 = j.1 := rfl
  rw [hi_val, hj_val]
  split_ifs with h1 h2 h3
  · rfl
  · congr 1
    rw [minpolyCompanionCoeffs_apply, Fin.val_rev, hj_val, hdeg, hmin_eq_cp,
      ← polyOfVector_symmetrizationMap]
    have hidx : n - 1 - (n - (j.1 + 1)) = j.1 := by omega
    rw [hidx, polyOfVector_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ (j.isLt.ne h).elim), zero_add,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Fin.rev j)]
    · rw [Fin.val_rev]
      have hsub : j.1 = n - (n - (j.1 + 1) + 1) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    · intro k _ hne
      exact ite_eq_right_iff.mpr fun hk ↦ (hne (Fin.ext (by rw [Fin.val_rev]; omega))).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · omega
  · omega
  · rfl

/-- Local holomorphic lifting at cyclic matrices: if `B ∈ spectralBall n` satisfies
`Module.End.IsCyclicEnd B.mulVecLin` and `φ : 𝔻_ε → ℂ^n` (`0 < ε`) is holomorphic with
`φ(0) = π(B)`, then `φ` lifts locally to a holomorphic map `Φ : 𝔻_{ε'} → spectralBall n`
(`0 < ε' < ε`) with `Φ(0) = B` and `π ∘ Φ = φ` (`HasLocalLifting ε φ B`). -/
theorem hasLocalLifting_of_isCyclicEnd {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {φ : ℂ → Fin n → ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B ∈ spectralBall n) (hcyc : Module.End.IsCyclicEnd B.mulVecLin)
    (hφ_hol : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ε))
    (hφ0 : φ 0 = symmetrizationMap n B) :
    HasLocalLifting ε φ B := by
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp (isSimilar_companionSection_of_isCyclicEnd hcyc).symm
  let conjCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
        map_add' := fun X Y ↦ by simp [mul_add, add_mul]
        map_smul' := fun c X ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let Φ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ conjCLM (companionSection n (φ z))
  have hΦ0 : Φ 0 = B := by
    dsimp [Φ, conjCLM]
    rw [hφ0]
    exact hP
  have hsec_diff : Differentiable ℂ (fun w ↦ conjCLM (companionSection n w)) :=
    (conjCLM.contDiff.comp (contDiff_companionSection n)).differentiable (by simp)
  have hΦ_hol : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) ε) :=
    hsec_diff.comp_differentiableOn hφ_hol
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε := Metric.mem_ball_self hε
  have hΦ_cont0 : ContinuousAt Φ 0 :=
    (hΦ_hol.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hpre : Φ ⁻¹' spectralBall n ∈ 𝓝 (0 : ℂ) :=
    hΦ_cont0.preimage_mem_nhds ((isOpen_spectralBall n).mem_nhds (hΦ0 ▸ hB))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ε' : ℝ := min (ε / 2) δ
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) hδ_pos
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [hasLocalLifting_iff]
  refine ⟨ε', ⟨hε'_pos, hε'_lt⟩, Φ, hΦ_hol.mono (Metric.ball_subset_ball hε'_lt.le), ?_, hΦ0, ?_⟩
  · intro z hz
    exact hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
  · intro z _
    dsimp [Φ, conjCLM]
    rw [symmetrizationMap_units_conj, symmetrizationMap_companionSection]

/-- Differential regularity implies local lifting: every regular point `B ∈ spectralBall n` of
`symmetrizationMap n` admits local holomorphic lifts (`HasLocalLifting`). -/
theorem hasLocalLifting_of_surjective_fderivWithin {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {φ : ℂ → Fin n → ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B ∈ spectralBall n)
    (hreg : Function.Surjective (fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B))
    (hφ_hol : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ε))
    (hφ0 : φ 0 = symmetrizationMap n B) :
    HasLocalLifting ε φ B :=
  hasLocalLifting_of_isCyclicEnd hε hB
    ((surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd hB).mp hreg) hφ_hol hφ0

end RegularPointsAndLocalLifting

/-! ### 3. Non-degenerate intended-domain witness on `spectralBall 4` -/

section IntendedDomainWitness

private def witnessSizes : Fin 2 → ℕ
  | 0 => 2
  | 1 => 1

private def witnessBlk : (p : Fin 2) → Fin (witnessSizes p) → ℕ
  | 0 => fun i ↦ if i.1 = 0 then 1 else 2
  | 1 => fun _ ↦ 1

private lemma witness_block_sum :
    ∑ p : Fin 2, ∑ i : Fin (witnessSizes p), witnessBlk p i = 4 := by
  decide

/-- Concrete non-scalar, non-diagonal, non-cyclic `4 × 4` matrix in `spectralBall 4` with two
distinct eigenvalues `0` (Jordan block sizes `1, 2`) and `1 / 2` (Jordan block size `1`), so
`minpoly = X^2 (X - 1/2)` has strictly intermediate degree `3 ∈ (1, 4)`. -/
noncomputable def nonDegenerateWitnessB : Matrix (Fin 4) (Fin 4) ℂ :=
  groupedJordanMatrix (![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) witnessBlk witness_block_sum

/-- Joint intended-domain verification on `nonDegenerateWitnessB`:
`nonDegenerateWitnessB ∈ spectralBall 4`, it is non-cyclic, its minimal polynomial has degree
`3` (`1 < 3 < 4`), and `fderivWithin ℂ (symmetrizationMap 4) (spectralBall 4)` at
`nonDegenerateWitnessB` has rank `3` (hence is not surjective). -/
theorem nonDegenerateWitnessB_properties :
    let P : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 / 2 : ℂ))
    nonDegenerateWitnessB ∈ spectralBall 4 ∧
      IsMinimalPolyOfPaper nonDegenerateWitnessB P ∧
      (minpoly ℂ nonDegenerateWitnessB).natDegree = 3 ∧
      ¬ Module.End.IsCyclicEnd nonDegenerateWitnessB.mulVecLin ∧
      Module.finrank ℂ
          (LinearMap.range
            (fderivWithin ℂ (symmetrizationMap 4) (spectralBall 4)
              nonDegenerateWitnessB).toLinearMap) = 3 ∧
      ¬ Function.Surjective
          (fderivWithin ℂ (symmetrizationMap 4) (spectralBall 4) nonDegenerateWitnessB) := by
  intro P
  let Λ : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  have hΛ_inj : Function.Injective Λ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [Λ] at hab ⊢
  have hs_pos : ∀ p : Fin 2, 0 < witnessSizes p := by decide
  have hblk_pos : ∀ (p : Fin 2) (i : Fin (witnessSizes p)), 0 < witnessBlk p i := by decide
  have hblk_mono : ∀ p : Fin 2, Monotone (witnessBlk p) := by decide
  have hB_def : nonDegenerateWitnessB = groupedJordanMatrix Λ witnessBlk witness_block_sum := rfl
  have hspec :
      spectrum ℂ nonDegenerateWitnessB = Set.range Λ :=
    spectrum_eq_range_of_isSimilar_groupedJordanMatrix witness_block_sum hs_pos hblk_pos
      (hB_def ▸ Matrix.IsSimilar.refl _)
  have hmem : nonDegenerateWitnessB ∈ spectralBall 4 := by
    rw [mem_spectralBall_iff_forall_mem_spectrum, hspec]
    rintro z ⟨p, rfl⟩
    fin_cases p
    · simp [Λ]
    · simp [Λ]; norm_num
  have hmin : minpoly ℂ nonDegenerateWitnessB = P := by
    rw [minpoly_eq_prod_X_sub_pow_maxBlock hΛ_inj witness_block_sum hs_pos hblk_mono
      (hB_def ▸ Matrix.IsSimilar.refl _), Fin.prod_univ_two]
    dsimp [P, Λ, witnessSizes, witnessBlk]
    simp
  have hdeg : (minpoly ℂ nonDegenerateWitnessB).natDegree = 3 := by
    rw [hmin]
    have hmon1 : (Polynomial.X ^ 2 : Polynomial ℂ).Monic := Polynomial.monic_X_pow 2
    have hmon2 : (Polynomial.X - Polynomial.C (1 / 2 : ℂ)).Monic := Polynomial.monic_X_sub_C _
    rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_sub_C]
  have hP_min : IsMinimalPolyOfPaper nonDegenerateWitnessB P := by
    rw [← hmin]
    exact isMinimalPolyOfPaper_minpoly (by decide : 0 < 4) nonDegenerateWitnessB
  have hnot_cyc : ¬ Module.End.IsCyclicEnd nonDegenerateWitnessB.mulVecLin := by
    have hlin : nonDegenerateWitnessB.mulVecLin = Matrix.toLin' nonDegenerateWitnessB := rfl
    rw [Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank
      (f := nonDegenerateWitnessB.mulVecLin), hlin, Matrix.minpoly_toLin', Module.finrank_fin_fun,
      hdeg]
    decide
  have hrank :
      Module.finrank ℂ
          (LinearMap.range
            (fderivWithin ℂ (symmetrizationMap 4) (spectralBall 4)
              nonDegenerateWitnessB).toLinearMap) = 3 := by
    rw [finrank_range_fderivWithin_symmetrizationMap_spectralBall hmem, hdeg]
  have hnot_surj :
      ¬ Function.Surjective
          (fderivWithin ℂ (symmetrizationMap 4) (spectralBall 4) nonDegenerateWitnessB) := by
    rwa [surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd hmem]
  exact ⟨hmem, hP_min, hdeg, hnot_cyc, hrank, hnot_surj⟩

end IntendedDomainWitness

/-! ### 4. Genuine-domain (`B ∈ spectralBall n`) source discrepancy counterexamples -/

namespace ErrataCounterexamples

/-- Counterexample on `spectralBall 2` (`n = 2`, `B = 0`, `λ = 0`, `k = 0`) showing that
`P_{[π(B)]}^{(0)}(0) = 0`, whereas `0! * σ_0(0 • I - B) = 1` (`0 ≠ 1`; repaired by replacing
`σ_k` with `σ_{n - k}` in `iteratedDeriv_eval_polyOfVector_symmetrizationMap`). -/
theorem erratum_line171_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := 0
    B ∈ spectralBall 2 ∧
      B.charpoly.IsRoot 0 ∧
      iteratedDeriv 0 (fun t ↦ (polyOfVector (symmetrizationMap 2 B)).eval t) 0 ≠
        (Nat.factorial 0 : ℂ) *
          sigmaCoeff 2 0 ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B) := by
  intro B
  have hcp : B.charpoly = Polynomial.X ^ 2 := by
    have htri : B.IsUpperTriangular := fun _ _ _ ↦ rfl
    rw [Matrix.charpoly_of_isUpperTriangular B htri]
    simp [B]
  have hB : B ∈ spectralBall 2 := by
    rw [mem_spectralBall_iff_forall_isRoot, hcp]
    intro z hz
    simp at hz
    simp [hz]
  have hroot : B.charpoly.IsRoot 0 := by simp [hcp]
  refine ⟨hB, hroot, ?_⟩
  rw [iteratedDeriv_zero, eval_polyOfVector_symmetrizationMap, sigmaCoeff_zero]
  simp [B]

/-- Counterexample on `spectralBall 2` (`n = 2`, `B = (1/2) I_2`, `λ = 1/2`, `k = 0`) showing
that `P_{[π(B)]}^{(0)}(1/2) = 0`, whereas `v^{(0)}(1/2) ⬝ᵥ π(B) = -1/4` (`0 ≠ -1/4`; repaired
by including the `(t^n)^{(k)}(λ)` term in `iteratedDeriv_eval_polyOfVector`). -/
theorem erratum_line187_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    B ∈ spectralBall 2 ∧
      B.charpoly.IsRoot (1 / 2) ∧
      iteratedDeriv 0 (fun t ↦ (polyOfVector (symmetrizationMap 2 B)).eval t) (1 / 2) ≠
        iteratedDeriv 0 (derivVec 2) (1 / 2) ⬝ᵥ symmetrizationMap 2 B := by
  intro B
  have hcp : B.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ 2 := by
    have htri : B.IsUpperTriangular := fun i j hij ↦ by
      have hne : i ≠ j := hij.ne'
      simp [B, hne]
    rw [Matrix.charpoly_of_isUpperTriangular B htri]
    simp [B]
  have hB : B ∈ spectralBall 2 := by
    rw [mem_spectralBall_iff_forall_isRoot, hcp]
    intro z hz
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero] at hz
    rw [hz]
    norm_num
  have hroot : B.charpoly.IsRoot (1 / 2) := by simp [hcp]
  refine ⟨hB, hroot, ?_⟩
  rw [iteratedDeriv_zero, iteratedDeriv_zero]
  have hlhs : (polyOfVector (symmetrizationMap 2 B)).eval (1 / 2) = 0 := by
    rw [eval_polyOfVector_symmetrizationMap]
    have hzero : (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B = 0 := sub_self _
    rw [hzero]
    simp
  have hpair := eval_polyOfVector_eq_pow_add_dotProduct (symmetrizationMap 2 B) (1 / 2)
  rw [hlhs] at hpair ⊢
  intro heq
  rw [← heq, add_zero] at hpair
  norm_num at hpair

/-- Counterexample on `spectralBall 4` (`n = 4`, `B = diag(0, 0, 1/2, 1/4)`, `λ₁ = 0`,
`λ₃ = 1/2`, `λ₄ = 1/4`) for the `[v(λ₁), v'(λ₁), v(λ₃), v(λ₄)]` confluent Vandermonde determinant:
the actual determinant has norm `1 / 256`, whereas excluding index `3` gives `±(λ₄ - λ₁)` of
norm `1 / 4`, and even replacing `i, j ≠ 3` by `i, j ≠ 2` with unrepeated linear factors
`(λ₃ - λ₁)(λ₄ - λ₁)(λ₄ - λ₃)` gives norm `1 / 32` (repaired by the multiplicity-weighted product
in `det_confluentDerivVecMatrix` and `det_confluentDerivVecMatrix_single_mult`). -/
theorem erratum_line203_counterexample :
    let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![0, 0, (1 / 2 : ℂ), (1 / 4 : ℂ)]
    let r : Fin 3 → ℕ := ![2, 1, 1]
    let lam : Fin 3 → ℂ := ![0, 1 / 2, 1 / 4]
    have hsum : ∑ p : Fin 3, r p = 4 := by decide
    B ∈ spectralBall 4 ∧
      B.charpoly.IsRoot (lam 0) ∧
      B.charpoly.IsRoot (lam 1) ∧
      B.charpoly.IsRoot (lam 2) ∧
      ‖(confluentDerivVecMatrix r lam hsum).det‖ = (1 / 256 : ℝ) ∧
      (∀ s : ℂ, (s = 1 ∨ s = -1) →
        (confluentDerivVecMatrix r lam hsum).det ≠ s * (lam 2 - lam 0)) ∧
      (∀ s : ℂ, (s = 1 ∨ s = -1) →
        (confluentDerivVecMatrix r lam hsum).det ≠
          s * ((lam 1 - lam 0) * (lam 2 - lam 0) * (lam 2 - lam 1))) := by
  intro B r lam hsum
  have hcp :
      B.charpoly =
        Polynomial.X * Polynomial.X *
          (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
          (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_four]
    simp [mul_assoc]
  have hB : B ∈ spectralBall 4 := by
    rw [mem_spectralBall_iff_forall_isRoot, hcp]
    intro z hz
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with ((rfl | rfl) | hz2) | hz3
    · simp
    · simp
    · rw [sub_eq_zero.mp hz2]; norm_num
    · rw [sub_eq_zero.mp hz3]; norm_num
  have hr2 : r 2 = 1 := rfl
  have hl0 : lam 0 = 0 := rfl
  have hl1 : lam 1 = 1 / 2 := rfl
  have hl2 : lam 2 = 1 / 4 := rfl
  have hdet : (confluentDerivVecMatrix r lam hsum).det = -(1 / 256 : ℂ) := by
    rw [det_confluentDerivVecMatrix, Fin.prod_univ_three, Fin.prod_univ_three]
    have hIoi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hIoi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [hIoi0, hIoi1, hIoi2, Finset.prod_pair (by decide), Finset.prod_singleton,
      Finset.prod_empty]
    have hf0 : (∏ a : Fin (r 0), (a.1.factorial : ℂ)) = 1 := by
      change (∏ a : Fin 2, (a.1.factorial : ℂ)) = 1
      rw [Fin.prod_univ_two]; norm_num
    have hf1 : (∏ a : Fin (r 1), (a.1.factorial : ℂ)) = 1 := by
      change (∏ a : Fin 1, (a.1.factorial : ℂ)) = 1
      rw [Fin.prod_univ_one]; norm_num
    have hf2 : (∏ a : Fin (r 2), (a.1.factorial : ℂ)) = 1 := by
      change (∏ a : Fin 1, (a.1.factorial : ℂ)) = 1
      rw [Fin.prod_univ_one]; norm_num
    rw [hf0, hf1, hf2, hl0, hl1, hl2, hr2]
    have hr0_val : r 0 = 2 := rfl
    have hr1_val : r 1 = 1 := rfl
    rw [hr0_val, hr1_val]
    norm_num
  have hnorm : ‖(confluentDerivVecMatrix r lam hsum).det‖ = (1 / 256 : ℝ) := by
    rw [hdet]; norm_num
  refine ⟨hB, by simp [hcp, hl0], by simp [hcp, hl1], by simp [hcp, hl2], hnorm, ?_, ?_⟩
  · intro s hs
    rw [hdet, hl0, hl2]
    rcases hs with rfl | rfl <;> norm_num
  · intro s hs
    rw [hdet, hl0, hl1, hl2]
    rcases hs with rfl | rfl <;> norm_num

/-- Counterexample on `spectralBall 3` (`n = 3`, `B = diag(0, 0, 1/2)`, `k = 1`, `λ₁ = 0`,
`λ₂ = 1/2`) showing that `det [v(0), v'(0), v(1/2)] = -1/4` (norm `1/4`), whereas
`± 1! * (1/2 - 0) = ± 1/2` (norm `1/2`; repaired by the exponent `k + 1` in
`det_confluentDerivVecMatrix_single_mult`). -/
theorem erratum_line205_counterexample :
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, (1 / 2 : ℂ)]
    let r : Fin 2 → ℕ := ![2, 1]
    let lam : Fin 2 → ℂ := ![0, 1 / 2]
    have hsum : ∑ p : Fin 2, r p = 3 := by decide
    B ∈ spectralBall 3 ∧
      B.charpoly.IsRoot (lam 0) ∧
      B.charpoly.IsRoot (lam 1) ∧
      ‖(confluentDerivVecMatrix r lam hsum).det‖ = (1 / 4 : ℝ) ∧
      ‖(Nat.factorial 1 : ℂ) * (lam 1 - lam 0)‖ = (1 / 2 : ℝ) ∧
      ‖(confluentDerivVecMatrix r lam hsum).det‖ ≠
        ‖(Nat.factorial 1 : ℂ) * (lam 1 - lam 0)‖ ∧
      ∀ s : ℂ, (s = 1 ∨ s = -1) →
        (confluentDerivVecMatrix r lam hsum).det ≠
          s * (Nat.factorial 1 : ℂ) * (lam 1 - lam 0) := by
  intro B r lam hsum
  have hcp :
      B.charpoly =
        Polynomial.X * Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp [mul_assoc]
  have hB : B ∈ spectralBall 3 := by
    rw [mem_spectralBall_iff_forall_isRoot, hcp]
    intro z hz
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with (rfl | rfl) | hz2
    · simp
    · simp
    · rw [sub_eq_zero.mp hz2]
      norm_num
  have hdet : (confluentDerivVecMatrix r lam hsum).det = -(1 / 4 : ℂ) := by
    rw [det_confluentDerivVecMatrix, Fin.prod_univ_two, Fin.prod_univ_two]
    have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty]
    have hr0 :
        (∏ a : Fin (r 0), (a.1.factorial : ℂ)) = 1 := by
      change (∏ a : Fin 2, (a.1.factorial : ℂ)) = 1
      rw [Fin.prod_univ_two]
      norm_num
    have hr1 :
        (∏ a : Fin (r 1), (a.1.factorial : ℂ)) = 1 := by
      change (∏ a : Fin 1, (a.1.factorial : ℂ)) = 1
      rw [Fin.prod_univ_one]
      norm_num
    rw [hr0, hr1]
    simp only [r, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hn1 : ‖(confluentDerivVecMatrix r lam hsum).det‖ = (1 / 4 : ℝ) := by
    rw [hdet]
    norm_num
  have hn2 : ‖(Nat.factorial 1 : ℂ) * (lam 1 - lam 0)‖ = (1 / 2 : ℝ) := by
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hB, by simp [hcp, lam], by simp [hcp, lam], hn1, hn2, by rw [hn1, hn2]; norm_num, ?_⟩
  intro s hs
  rw [hdet]
  simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.factorial_one, Nat.cast_one, mul_one, sub_zero]
  rcases hs with rfl | rfl <;> norm_num

/-- Block-size tuple `(1, 2)` for the `3 × 3` Rational Canonical Form non-pivot perturbation
counterexample. -/
def erratum226Sizes : Fin 2 → ℕ
  | 0 => 1
  | 1 => 2

/-- Counterexample on `spectralBall 3` directly in Rational Canonical Form (`l = 2`,
`erratum226Sizes = (1, 2)`, invariant factors `X ∣ X^2`, `m = 2`, `k = 2`, `h = (0, 1)`)
showing that `σ_2(B + ζ H) = 0` for all `ζ : ℂ`, so the coefficient of `h_m = h_2` in
`σ_2(B + ζ H)` vanishes rather than being nonzero (repaired by
`sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge` and `coeff_charpoly_mul_X_pow_sub_eq_one`,
which guarantee a nonzero coefficient `(-1)^k ζ` on the pivot `h_{m - k + 1}`). -/
theorem erratum_line226_counterexample :
    let coeff : ∀ u : Fin 2, Fin (erratum226Sizes u) → ℂ := fun _ _ ↦ 0
    have hsum : ∑ u : Fin 2, erratum226Sizes u = 3 := by decide
    have hl : 0 < 2 := by decide
    let B : Matrix (Fin 3) (Fin 3) ℂ := rationalFormMatrix erratum226Sizes coeff hsum
    let h : Fin (erratum226Sizes ⟨2 - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ :=
      fun j ↦ if j.1 = 0 then 0 else 1
    Monotone erratum226Sizes ∧
      (∀ u v : Fin 2, u ≤ v →
        (Matrix.kostantCompanion (coeff u)).charpoly ∣
          (Matrix.kostantCompanion (coeff v)).charpoly) ∧
      B ∈ spectralBall 3 ∧
      (minpoly ℂ B).natDegree = 2 ∧
      (∀ ζ : ℂ, sigmaCoeff 3 2 (B + ζ • rationalPerturbMatrix erratum226Sizes hsum hl h) = 0) ∧
      sigmaCoeff 3 2 (B + (1 : ℂ) • rationalPerturbMatrix erratum226Sizes hsum hl h) = 0 := by
  intro coeff hsum hl B h
  have hmono : Monotone erratum226Sizes := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp [erratum226Sizes] at huv ⊢
  have hcp0 : (Matrix.kostantCompanion (coeff 0)).charpoly = Polynomial.X := by
    rw [Matrix.charpoly_kostantCompanion]
    change Polynomial.X ^ 1 +
      ∑ j : Fin 1, Polynomial.C (coeff 0 j.rev) * Polynomial.X ^ j.1 = Polynomial.X
    rw [Fin.sum_univ_one]
    simp [coeff]
  have hcp1 : (Matrix.kostantCompanion (coeff 1)).charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly_kostantCompanion]
    change Polynomial.X ^ 2 +
      ∑ j : Fin 2, Polynomial.C (coeff 1 j.rev) * Polynomial.X ^ j.1 = Polynomial.X ^ 2
    rw [Fin.sum_univ_two]
    simp [coeff]
  have hdvd_chain :
      ∀ u v : Fin 2, u ≤ v →
        (Matrix.kostantCompanion (coeff u)).charpoly ∣
          (Matrix.kostantCompanion (coeff v)).charpoly := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact dvd_rfl
    · change (Matrix.kostantCompanion (coeff 0)).charpoly ∣
        (Matrix.kostantCompanion (coeff 1)).charpoly
      rw [hcp0, hcp1]
      exact ⟨Polynomial.X, sq Polynomial.X⟩
    · simp at huv
    · exact dvd_rfl
  have hB_cp : B.charpoly = Polynomial.X ^ 3 := by
    rw [charpoly_rationalFormMatrix, Fin.prod_univ_two, hcp0, hcp1]
    ring
  have hB_mem : B ∈ spectralBall 3 := by
    rw [mem_spectralBall_iff_forall_isRoot, hB_cp]
    intro z hz
    simp at hz
    simp [hz]
  have hB_entry : ∀ i j : Fin 3, B i j = if i = 1 ∧ j = 2 then 1 else 0 := by
    have h0 : (0 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := rfl
    have h1 : (1 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := rfl
    have h2 : (2 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨1, by decide⟩⟩) := rfl
    have M_def : B = Matrix.sigmaBlockDiag erratum226Sizes hsum
        (fun u ↦ Matrix.kostantCompanion (coeff u)) := rationalFormMatrix_def _ _ _
    intro i j
    rw [M_def]
    fin_cases i <;> fin_cases j
    · change Matrix.sigmaBlockDiag _ _ _ (0 : Fin 3) (0 : Fin 3) = _
      rw [h0, Matrix.sigmaBlockDiag_apply_same, Matrix.kostantCompanion_apply]; simp [coeff]
    · change Matrix.sigmaBlockDiag _ _ _ (0 : Fin 3) (1 : Fin 3) = _
      rw [h0, h1, Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide)]; simp
    · change Matrix.sigmaBlockDiag _ _ _ (0 : Fin 3) (2 : Fin 3) = _
      rw [h0, h2, Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide)]; simp
    · change Matrix.sigmaBlockDiag _ _ _ (1 : Fin 3) (0 : Fin 3) = _
      rw [h1, h0, Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide)]; simp
    · change Matrix.sigmaBlockDiag _ _ _ (1 : Fin 3) (1 : Fin 3) = _
      rw [h1, Matrix.sigmaBlockDiag_apply_same, Matrix.kostantCompanion_apply]; simp [coeff]
    · change Matrix.sigmaBlockDiag _ _ _ (1 : Fin 3) (2 : Fin 3) = 1
      rw [h1, h2, Matrix.sigmaBlockDiag_apply_same, Matrix.kostantCompanion_apply]; simp
    · change Matrix.sigmaBlockDiag _ _ _ (2 : Fin 3) (0 : Fin 3) = 0
      exact h2 ▸ h0 ▸ Matrix.sigmaBlockDiag_apply_ne _ _ _ (by decide) _ _
    · change Matrix.sigmaBlockDiag _ _ _ (2 : Fin 3) (1 : Fin 3) = 0
      rw [h2, h1, Matrix.sigmaBlockDiag_apply_same, Matrix.kostantCompanion_apply]; simp [coeff]
    · change Matrix.sigmaBlockDiag _ _ _ (2 : Fin 3) (2 : Fin 3) = _
      rw [h2, Matrix.sigmaBlockDiag_apply_same, Matrix.kostantCompanion_apply]; simp [coeff]
  have hdeg_min : (minpoly ℂ B).natDegree = 2 := by
    have hsq : B ^ 2 = 0 := by
      ext i j
      rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [hB_entry]
    have haeval_sq : Polynomial.aeval B (Polynomial.X ^ 2 : Polynomial ℂ) = 0 := by
      simpa [map_pow, Polynomial.aeval_X] using hsq
    have hle : (minpoly ℂ B).natDegree ≤ 2 := by
      have hdvd := minpoly.dvd ℂ B haeval_sq
      simpa using Polynomial.natDegree_le_of_dvd hdvd (Polynomial.monic_X_pow 2).ne_zero
    have hgt : 1 < (minpoly ℂ B).natDegree := by
      by_contra hle1'
      have hle1 : (minpoly ℂ B).natDegree ≤ 1 := Nat.le_of_not_gt hle1'
      have hmon : (minpoly ℂ B).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
      have hpos : 0 < (minpoly ℂ B).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral B)
      have hdeg1 : (minpoly ℂ B).natDegree = 1 := by omega
      have hlin : minpoly ℂ B = Polynomial.X + Polynomial.C ((minpoly ℂ B).coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp [Polynomial.coeff_X]
        · rw [zero_add, ← hdeg1, Polynomial.coeff_natDegree, hmon.leadingCoeff, hdeg1]
          simp [Polynomial.coeff_X]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (by omega : (minpoly ℂ B).natDegree < k + 2)]
          simp [Polynomial.coeff_X]
      have haeval0 : Polynomial.aeval B (minpoly ℂ B) = 0 := minpoly.aeval ℂ B
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at haeval0
      have hentry := congrFun (congrFun haeval0 1) 2
      simp [hB_entry] at hentry
    omega
  have hsig0 :
      ∀ ζ : ℂ,
        sigmaCoeff 3 2 (B + ζ • rationalPerturbMatrix erratum226Sizes hsum hl h) = 0 := by
    intro ζ
    have hform :=
      sigmaCoeff_rationalFormMatrix_add_smul erratum226Sizes coeff hsum hl (by decide : 2 ≤ 3) h ζ
    dsimp only at hform
    rw [charpoly_rationalFormMatrix, Fin.prod_univ_one] at hform
    have hcp_init :
        (Matrix.kostantCompanion
          (coeff ⟨(0 : Fin 1).1,
            Nat.lt_of_lt_of_le (0 : Fin 1).isLt (Nat.sub_le 2 1)⟩)).charpoly = Polynomial.X :=
      hcp0
    rw [hcp_init] at hform
    have hB_sig : sigmaCoeff 3 2 (rationalFormMatrix erratum226Sizes coeff hsum) = 0 := by
      change sigmaCoeff 3 2 B = 0
      rw [sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly (by decide : 2 ≤ 3), hB_cp]
      simp
    rw [hB_sig, zero_add] at hform
    have hsum0 :
        (∑ r : Fin (erratum226Sizes ⟨2 - 1, Nat.sub_lt hl zero_lt_one⟩),
          (-1 : ℂ) ^ 2 * (Polynomial.X * Polynomial.X ^ r.1).coeff (3 - 2) * h r) = 0 := by
      change (∑ r : Fin 2,
          (-1 : ℂ) ^ 2 * (Polynomial.X * Polynomial.X ^ r.1).coeff 1 * h r) = 0
      rw [Fin.sum_univ_two]
      simp [h]
    rw [hsum0, mul_zero] at hform
    exact hform
  exact ⟨hmono, hdvd_chain, hB_mem, hdeg_min, hsig0, hsig0 1⟩

end ErrataCounterexamples

end Papers.arxiv_2406_18302
