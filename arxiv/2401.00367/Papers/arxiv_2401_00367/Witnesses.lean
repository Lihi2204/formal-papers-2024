module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven W. Su, "Special Stable Matrices and
   Their Non-square Counterpart", arXiv:2401.00367, https://arxiv.org/abs/2401.00367. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00367.Defs
import Papers.arxiv_2401_00367.SquareTheory
public import Papers.arxiv_2401_00367.NonSquareTheory
public import Papers.arxiv_2401_00367.DUS

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Concrete non-degenerate witnesses and source-discrepancy counterexamples for Steven W. Su's
preprint *Special Stable Matrices and Their Non-square Counterpart* (`arXiv:2401.00367`):

1. **Non-degenerate intended-domain non-vacuity witnesses**:
   - Concrete partition `witnessP := ![2, 1]` (`m = 2`, `n = 3`) with `witnessP_pos` and
     `witnessP_sum`.
   - Coupled upper-triangular Hurwitz plant `(witnessPlantF, witnessPlantG, witnessPlantC,
     witnessPlantD)` whose steady-state gain equals `witnessNormalMatrix`, jointly witnessing
     normal, Metzler, D-stable, simultaneous positive diagonally balanced dominant, simultaneous
     Volterra–Lyapunov stable, non-square D-stable, and closed-loop decentralized unconditional
     stabilization properties (`witnessNormalMatrix_joint_witness`).
   - Non-symmetric normal `2 × 2` witness `witnessNonSymmNormal` separating normality-based
     stability from the Metzler off-diagonal sign condition (`witnessNonSymmNormal_witness`).
   - Single-redundant-channel `2 × 3` matrix `witnessIndivOnlyMatrix` separating individual
     Volterra–Lyapunov stability from simultaneous Volterra–Lyapunov stability while achieving
     non-square D-stability (`witnessIndivOnly_separating_witness`).
   - Concrete card-betting payoff example (`witnessCardBettingKappa`,
     `witnessCardBetting_example`).
2. **Source discrepancy counterexamples**:
   - Unbounded nonnegative scaling counterexample showing no uniform `ε₀ > 0` exists in
     Theorem 1 over all unbounded `E ≥ 0` (`errata_thm1_unbounded_uniform_counterexample`).
   - Weak inequality (`≥` vs `>`) and upper-triangular index (`j > i`) counterexamples to the
     column diagonal dominance formula (`errata_def3_weak_ineq`, `errata_def3_index_gt`).
   - Proof-formula counterexamples for zero first channels and omitted scaling factors in the
     card-betting conversion (`errata_lem3_proof_zero_first_channel`,
     `errata_lem3_proof_missing_factor`).
   - Positive-stable `3 × 3` Metzler matrix that is neither D-stable nor Volterra–Lyapunov
     stable, refuting the union reading of the normal-plus-Metzler lemma
     (`errata_lem4_metzler_posStable_not_dStable`).
   - Non-square `2 × 3` matrix with one squared matrix equal to `1` but no stabilizing
     block-diagonal gain `K`, refuting the existential reading of the normal squared-matrix
     theorem (`errata_thm2_existential_any_counterexample`).

## Main declarations

* `Papers.«arxiv-2401.00367».witnessP`, `Papers.«arxiv-2401.00367».witnessP_pos`,
  `Papers.«arxiv-2401.00367».witnessP_sum`.
* `Papers.«arxiv-2401.00367».witnessNormalMatrix`, `Papers.«arxiv-2401.00367».witnessPlantF`,
  `Papers.«arxiv-2401.00367».witnessPlantC`, `Papers.«arxiv-2401.00367».witnessPlantD`,
  `Papers.«arxiv-2401.00367».witnessPlantG`,
  `Papers.«arxiv-2401.00367».witnessPlantF_isHurwitzStable`,
  `Papers.«arxiv-2401.00367».witnessSteadyStateGain_eq`,
  `Papers.«arxiv-2401.00367».witnessNormalMatrix_squaredMatrices_distinct_nondiag`,
  `Papers.«arxiv-2401.00367».witnessNormalMatrix_joint_witness`.
* `Papers.«arxiv-2401.00367».witnessNonSymmNormal`,
  `Papers.«arxiv-2401.00367».witnessNonSymmNormal_witness`.
* `Papers.«arxiv-2401.00367».witnessIndivOnlyMatrix`,
  `Papers.«arxiv-2401.00367».witnessIndivOnly_separating_witness`.
* `Papers.«arxiv-2401.00367».witnessCardBettingKappa`,
  `Papers.«arxiv-2401.00367».witnessCardBetting_example`.
* `Papers.«arxiv-2401.00367».errata_thm1_unbounded_uniform_counterexample`,
  `Papers.«arxiv-2401.00367».errata_def3_weak_ineq`,
  `Papers.«arxiv-2401.00367».errata_def3_index_gt`,
  `Papers.«arxiv-2401.00367».errata_lem3_proof_zero_first_channel`,
  `Papers.«arxiv-2401.00367».errata_lem3_proof_missing_factor`,
  `Papers.«arxiv-2401.00367».errata_lem4_metzler_posStable_not_dStable`,
  `Papers.«arxiv-2401.00367».errata_thm2_existential_any_counterexample`.

## Source correspondence

* `VO2.tex`:
  - Non-vacuity witnesses for Theorem `1` (`VO2.tex:149–158`), Lemma `2` (`VO2.tex:280–318`),
    Lemma `3` (`VO2.tex:323–404`), Lemma `4` (`VO2.tex:435–437`), Theorem `2`
    (`VO2.tex:446–457`), and the single-redundant-channel note (`VO2.tex:470–472`).
  - Counterexamples corresponding to `VO2.tex:151`, `VO2.tex:239`, `VO2.tex:392–394`,
    `VO2.tex:436`, and `VO2.tex:447`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2401_00367

/-! ### 1. Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete partition `p = ![2, 1]` with `m = 2` output groups and `n = 3` total inputs. -/
@[expose] def witnessP : Fin 2 → ℕ := ![2, 1]

/-- Positivity of every block size in `witnessP`. -/
theorem witnessP_pos : ∀ i, 0 < witnessP i := by
  intro i
  fin_cases i <;> decide

/-- Total input count of `witnessP` equals `3`. -/
theorem witnessP_sum : ∑ i, witnessP i = 3 := by
  decide

private lemma blockEquiv_witnessP_zero (r : Fin (witnessP 0)) :
    blockEquiv witnessP witnessP_sum ⟨0, r⟩ =
      ⟨r.1, by have : witnessP 0 = 2 := rfl; omega⟩ := by
  ext
  change ((finSigmaFinEquiv.trans (finCongr witnessP_sum) ⟨0, r⟩ : Fin 3) : ℕ) = r.1
  simp [Equiv.trans_apply, finCongr_apply, finSigmaFinEquiv_apply]

private lemma blockEquiv_witnessP_one (r : Fin (witnessP 1)) :
    blockEquiv witnessP witnessP_sum ⟨1, r⟩ =
      ⟨2 + r.1, by have : witnessP 1 = 1 := rfl; omega⟩ := by
  have hcast : ∀ (h : (1 : Fin 2).1 ≤ 2) (i : Fin (1 : Fin 2).1),
      (Fin.castLE h i : Fin 2) = 0 := fun _ i ↦ Fin.ext (Fin.eq_zero i ▸ rfl)
  ext
  change ((finSigmaFinEquiv.trans (finCongr witnessP_sum) ⟨1, r⟩ : Fin 3) : ℕ) = 2 + r.1
  rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [hcast, witnessP]

private lemma blockEquiv_p22_zero {p : Fin 2 → ℕ} (hsum : ∑ i, p i = 4) (hp0 : p 0 = 2)
    (r : Fin (p 0)) :
    blockEquiv p hsum ⟨0, r⟩ = ⟨r.1, by omega⟩ := by
  ext
  change ((finSigmaFinEquiv.trans (finCongr hsum) ⟨0, r⟩ : Fin 4) : ℕ) = r.1
  simp [Equiv.trans_apply, finCongr_apply, finSigmaFinEquiv_apply]

private lemma blockEquiv_p22_one {p : Fin 2 → ℕ} (hsum : ∑ i, p i = 4) (hp0 : p 0 = 2)
    (hp1 : p 1 = 2) (r : Fin (p 1)) :
    blockEquiv p hsum ⟨1, r⟩ = ⟨2 + r.1, by omega⟩ := by
  have hcast : ∀ (h : (1 : Fin 2).1 ≤ 2) (i : Fin (1 : Fin 2).1),
      (Fin.castLE h i : Fin 2) = 0 := fun _ i ↦ Fin.ext (Fin.eq_zero i ▸ rfl)
  ext
  change ((finSigmaFinEquiv.trans (finCongr hsum) ⟨1, r⟩ : Fin 4) : ℕ) = 2 + r.1
  rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [hcast, hp0]

private lemma fin_two_cases {k : ℕ} (hk : k = 2) (x : Fin k) :
    x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
  rcases x with ⟨_ | _ | m, hm⟩
  · left; rfl
  · right; rfl
  · omega

private lemma posDef_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    have hquad :
        star x ⬝ᵥ Matrix.diagonal ![a, b] *ᵥ x = a * x 0 ^ 2 + b * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    rcases hne with h0 | h1
    · have ha0 : 0 < a * x 0 ^ 2 := mul_pos ha (sq_pos_iff.2 h0)
      have hb1 : 0 ≤ b * x 1 ^ 2 := mul_nonneg hb.le (sq_nonneg _)
      linarith
    · have ha0 : 0 ≤ a * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have hb1 : 0 < b * x 1 ^ 2 := mul_pos hb (sq_pos_iff.2 h1)
      linarith

/-- Non-diagonal `2 × 3` real matrix whose two `2 × 2` squared matrices are distinct symmetric
positive-stable Metzler matrices. -/
@[expose] def witnessNormalMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![(4 : ℝ), 5, 1], ![1, 1, 4]]

/-- Coupled upper-triangular Hurwitz state matrix `F` on `Fin 2`. -/
@[expose] def witnessPlantF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-2 : ℝ), 1], ![0, -2]]

/-- Plant output matrix `C` for the coupled `Fin 2` witness plant. -/
@[expose] def witnessPlantC : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Plant feedthrough matrix `D` for the coupled `Fin 2` witness plant. -/
@[expose] def witnessPlantD : Matrix (Fin 2) (Fin 3) ℝ := 0

/-- Plant input matrix `G` chosen so that the steady-state gain equals `witnessNormalMatrix`. -/
@[expose] def witnessPlantG : Matrix (Fin 2) (Fin 3) ℝ :=
  -(witnessPlantF * witnessNormalMatrix)

/-- The coupled upper-triangular matrix `witnessPlantF` is Hurwitz stable (double eigenvalue at
`-2`). -/
theorem witnessPlantF_isHurwitzStable : witnessPlantF.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_def]
  intro z hz
  have haeval :
      Polynomial.aeval z witnessPlantF.charpoly =
        (witnessPlantF.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_two] at hz
  have hchar :
      (Matrix.scalar (Fin 2) z - witnessPlantF.map (algebraMap ℝ ℂ)) 0 0 *
          (Matrix.scalar (Fin 2) z - witnessPlantF.map (algebraMap ℝ ℂ)) 1 1 -
        (Matrix.scalar (Fin 2) z - witnessPlantF.map (algebraMap ℝ ℂ)) 0 1 *
          (Matrix.scalar (Fin 2) z - witnessPlantF.map (algebraMap ℝ ℂ)) 1 0 =
        (z + 2) ^ 2 := by
    simp [witnessPlantF, Matrix.scalar_apply]
    ring
  rw [hchar] at hz
  have hz2 : z = -2 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.1 hz)
  rw [hz2]
  norm_num

/-- The steady-state gain of `(witnessPlantF, witnessPlantG, witnessPlantC, witnessPlantD)` equals
`witnessNormalMatrix`. -/
theorem witnessSteadyStateGain_eq :
    steadyStateGain witnessPlantF witnessPlantG witnessPlantC witnessPlantD =
      witnessNormalMatrix := by
  have hdet : witnessPlantF.det = 4 := by
    rw [Matrix.det_fin_two]
    norm_num [witnessPlantF]
  have hunit : IsUnit witnessPlantF.det := isUnit_iff_ne_zero.2 (by rw [hdet]; norm_num)
  rw [steadyStateGain_def, witnessPlantD, witnessPlantC, witnessPlantG, Matrix.one_mul,
    zero_sub, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma witnessNormalMatrix_squared_zero
    {ζ : ∀ i : Fin 2, Fin (witnessP i)} (h0 : ζ 0 = ⟨0, by decide⟩) :
    squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ =
      Matrix.of ![![(4 : ℝ), 1], ![1, 4]] := by
  have h1 : ζ 1 = ⟨0, by decide⟩ := Fin.eq_zero (ζ 1)
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [squaredMatrix_apply, h0, h1, blockEquiv_witnessP_zero, blockEquiv_witnessP_one,
      witnessNormalMatrix]

private lemma witnessNormalMatrix_squared_one
    {ζ : ∀ i : Fin 2, Fin (witnessP i)} (h0 : ζ 0 = ⟨1, by decide⟩) :
    squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ =
      Matrix.of ![![(5 : ℝ), 1], ![1, 4]] := by
  have h1 : ζ 1 = ⟨0, by decide⟩ := Fin.eq_zero (ζ 1)
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [squaredMatrix_apply, h0, h1, blockEquiv_witnessP_zero, blockEquiv_witnessP_one,
      witnessNormalMatrix]

/-- The two `2 × 2` squared matrices of `witnessNormalMatrix` are distinct and non-diagonal. -/
theorem witnessNormalMatrix_squaredMatrices_distinct_nondiag :
    let ζ₀ : ∀ i : Fin 2, Fin (witnessP i) := fun i ↦ ⟨0, witnessP_pos i⟩
    let ζ₁ : ∀ i : Fin 2, Fin (witnessP i) := fun i ↦
      if h : i = 0 then h ▸ ⟨1, by decide⟩ else ⟨0, witnessP_pos i⟩
    squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₀ ≠
        squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₁ ∧
      squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₀ 0 1 ≠ 0 ∧
      squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₁ 0 1 ≠ 0 := by
  intro ζ₀ ζ₁
  have hζ₀ : squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₀ =
      Matrix.of ![![(4 : ℝ), 1], ![1, 4]] :=
    witnessNormalMatrix_squared_zero rfl
  have hζ₁ : squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ₁ =
      Matrix.of ![![(5 : ℝ), 1], ![1, 4]] :=
    witnessNormalMatrix_squared_one rfl
  rw [hζ₀, hζ₁]
  refine ⟨?_, by norm_num, by norm_num⟩
  intro hEq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
  norm_num at h00

/-- Joint non-vacuity witness showing that `witnessNormalMatrix` and the coupled Hurwitz plant
`(witnessPlantF, witnessPlantG, witnessPlantC, witnessPlantD)` satisfy normal, Metzler, D-stable,
simultaneous positive diagonally balanced dominant, simultaneous Volterra–Lyapunov stable,
non-square D-stable, and closed-loop decentralized unconditional stabilization conditions. -/
theorem witnessNormalMatrix_joint_witness :
    (∀ ζ, IsStarNormal (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ)) ∧
      (∀ ζ, (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ).IsMetzler) ∧
      (∀ ζ, IsDStable (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ)) ∧
      IsSimultaneousPosDiagBalancedDominant witnessP witnessP_sum witnessNormalMatrix ∧
      IsSimultaneousVolterraLyapunovStable witnessP witnessP_sum witnessNormalMatrix ∧
      IsNonSquareDStable witnessP witnessP_sum witnessNormalMatrix
        (blockDiagOnes witnessP witnessP_sum) ∧
      ∀ (E : Fin 3 → ℝ), (∀ r, 0 ≤ E r) →
        ∀ (J : Finset (Fin 2)), IsActiveChannels witnessP witnessP_sum E J →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (closedLoopPlant witnessPlantF witnessPlantG witnessPlantC witnessPlantD
              E (blockDiagOnes witnessP witnessP_sum) J ε).IsHurwitzStable := by
  have hnorm : ∀ ζ, IsStarNormal (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ) := by
    intro ζ
    refine ⟨?_⟩
    rcases fin_two_cases rfl (ζ 0) with h0 | h0
    · rw [witnessNormalMatrix_squared_zero h0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · rw [witnessNormalMatrix_squared_one h0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hmetz : ∀ ζ, (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ).IsMetzler := by
    intro ζ i j hij
    rcases fin_two_cases rfl (ζ 0) with h0 | h0
    · rw [witnessNormalMatrix_squared_zero h0]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [witnessNormalMatrix_squared_one h0]
      fin_cases i <;> fin_cases j <;> simp_all
  have hbal : IsSimultaneousPosDiagBalancedDominant witnessP witnessP_sum witnessNormalMatrix := by
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun ζ ↦ ?_⟩
    dsimp only
    rcases fin_two_cases rfl (ζ 0) with h0 | h0
    · rw [witnessNormalMatrix_squared_zero h0]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;>
          simp [Matrix.offDiagColSum_def, Matrix.diagonal_one, Fin.sum_univ_two,
            Function.swap, Matrix.vecHead, Matrix.vecTail] <;> norm_num
      · fin_cases i <;> simp [Matrix.diagonal_one]
    · rw [witnessNormalMatrix_squared_one h0]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j <;>
          simp [Matrix.offDiagColSum_def, Matrix.diagonal_one, Fin.sum_univ_two,
            Function.swap, Matrix.vecHead, Matrix.vecTail] <;> norm_num
      · fin_cases i <;> simp [Matrix.diagonal_one]
  have hsim : IsSimultaneousVolterraLyapunovStable witnessP witnessP_sum witnessNormalMatrix :=
    hbal.isSimultaneousVolterraLyapunovStable
  have hd : ∀ ζ, IsDStable (squaredMatrix witnessP witnessP_sum witnessNormalMatrix ζ) :=
    fun ζ ↦ (hsim.isIndividualVolterraLyapunovStable ζ).isDStable
  have hnsd :
      IsNonSquareDStable witnessP witnessP_sum witnessNormalMatrix
        (blockDiagOnes witnessP witnessP_sum) :=
    hsim.isNonSquareDStable witnessP_pos
  have hdus :
      ∀ (E : Fin 3 → ℝ), (∀ r, 0 ≤ E r) →
        ∀ (J : Finset (Fin 2)), IsActiveChannels witnessP witnessP_sum E J →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (closedLoopPlant witnessPlantF witnessPlantG witnessPlantC witnessPlantD
              E (blockDiagOnes witnessP witnessP_sum) J ε).IsHurwitzStable :=
    theorem1_dus witnessPlantF_isHurwitzStable (witnessSteadyStateGain_eq ▸ hnsd)
  exact ⟨hnorm, hmetz, hd, hbal, hsim, hnsd, hdus⟩

/-- Non-symmetric `2 × 2` normal real matrix with negative off-diagonal entry `(1, 0) = -1`. -/
@[expose] def witnessNonSymmNormal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ), 1], ![-1, 2]]

/-- `witnessNonSymmNormal` is normal, non-Metzler, positive stable, D-stable, and
Volterra–Lyapunov stable. -/
theorem witnessNonSymmNormal_witness :
    IsStarNormal witnessNonSymmNormal ∧
      ¬ witnessNonSymmNormal.IsMetzler ∧
      IsPosStable witnessNonSymmNormal ∧
      IsDStable witnessNonSymmNormal ∧
      IsVolterraLyapunovStable witnessNonSymmNormal := by
  have hnorm : IsStarNormal witnessNonSymmNormal := by
    refine ⟨?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessNonSymmNormal, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hnotMetz : ¬ witnessNonSymmNormal.IsMetzler := by
    intro h
    have h10 := h 1 0 (by decide)
    norm_num [witnessNonSymmNormal] at h10
  have hvl : IsVolterraLyapunovStable witnessNonSymmNormal := by
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    have hdiag :
        witnessNonSymmNormal * Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
            Matrix.diagonal (fun _ ↦ (1 : ℝ)) * witnessNonSymmNormalᵀ =
          Matrix.diagonal ![(4 : ℝ), 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessNonSymmNormal, Matrix.diagonal_one] <;> norm_num
    rw [hdiag]
    exact posDef_diagonal_fin2 (by norm_num) (by norm_num)
  exact ⟨hnorm, hnotMetz, hvl.isDStable.isPosStable, hvl.isDStable, hvl⟩

/-- Non-square `2 × 3` matrix with a single redundant input group (`p = ![2, 1]`) separating
individual from simultaneous Volterra–Lyapunov stability. -/
@[expose] def witnessIndivOnlyMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![(1 : ℝ), 1, 1], ![-20, -1, 1]]

private lemma witnessIndivOnly_squared_zero
    {ζ : ∀ i : Fin 2, Fin (witnessP i)} (h0 : ζ 0 = ⟨0, by decide⟩) :
    squaredMatrix witnessP witnessP_sum witnessIndivOnlyMatrix ζ =
      Matrix.of ![![(1 : ℝ), 1], ![-20, 1]] := by
  have h1 : ζ 1 = ⟨0, by decide⟩ := Fin.eq_zero (ζ 1)
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [squaredMatrix_apply, h0, h1, blockEquiv_witnessP_zero, blockEquiv_witnessP_one,
      witnessIndivOnlyMatrix]

private lemma witnessIndivOnly_squared_one
    {ζ : ∀ i : Fin 2, Fin (witnessP i)} (h0 : ζ 0 = ⟨1, by decide⟩) :
    squaredMatrix witnessP witnessP_sum witnessIndivOnlyMatrix ζ =
      Matrix.of ![![(1 : ℝ), 1], ![-1, 1]] := by
  have h1 : ζ 1 = ⟨0, by decide⟩ := Fin.eq_zero (ζ 1)
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [squaredMatrix_apply, h0, h1, blockEquiv_witnessP_zero, blockEquiv_witnessP_one,
      witnessIndivOnlyMatrix]

/-- `witnessIndivOnlyMatrix` is individually Volterra–Lyapunov stable and non-square D-stable
(with `blockDiagOnes`), yet not simultaneously Volterra–Lyapunov stable. -/
theorem witnessIndivOnly_separating_witness :
    IsIndividualVolterraLyapunovStable witnessP witnessP_sum witnessIndivOnlyMatrix ∧
      ¬ IsSimultaneousVolterraLyapunovStable witnessP witnessP_sum witnessIndivOnlyMatrix ∧
      IsNonSquareDStable witnessP witnessP_sum witnessIndivOnlyMatrix
        (blockDiagOnes witnessP witnessP_sum) := by
  have hindiv :
      IsIndividualVolterraLyapunovStable witnessP witnessP_sum witnessIndivOnlyMatrix := by
    intro ζ
    rcases fin_two_cases rfl (ζ 0) with h0 | h0
    · rw [witnessIndivOnly_squared_zero h0]
      refine ⟨![1, 20], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      have hdiag :
          Matrix.of ![![(1 : ℝ), 1], ![-20, 1]] * Matrix.diagonal ![1, 20] +
              Matrix.diagonal ![1, 20] * (Matrix.of ![![(1 : ℝ), 1], ![-20, 1]])ᵀ =
            Matrix.diagonal ![(2 : ℝ), 40] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMul_diagonal, Matrix.diagonal_mul] <;> norm_num
      rw [hdiag]
      exact posDef_diagonal_fin2 (by norm_num) (by norm_num)
    · rw [witnessIndivOnly_squared_one h0]
      refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      have hdiag :
          Matrix.of ![![(1 : ℝ), 1], ![-1, 1]] * Matrix.diagonal ![1, 1] +
              Matrix.diagonal ![1, 1] * (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]])ᵀ =
            Matrix.diagonal ![(2 : ℝ), 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMul_diagonal, Matrix.diagonal_mul] <;> norm_num
      rw [hdiag]
      exact posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hnotSim :
      ¬ IsSimultaneousVolterraLyapunovStable witnessP witnessP_sum witnessIndivOnlyMatrix := by
    rintro ⟨d, hd, hpos⟩
    let ζ₀ : ∀ i : Fin 2, Fin (witnessP i) := fun i ↦ ⟨0, witnessP_pos i⟩
    let ζ₁ : ∀ i : Fin 2, Fin (witnessP i) := fun i ↦
      if h : i = 0 then h ▸ ⟨1, by decide⟩ else ⟨0, witnessP_pos i⟩
    have hpd₀ := hpos ζ₀
    have hpd₁ := hpos ζ₁
    rw [witnessIndivOnly_squared_zero rfl] at hpd₀
    rw [witnessIndivOnly_squared_one rfl] at hpd₁
    have hd₀ : 0 < d 0 := hd 0
    have hd₁ : 0 < d 1 := hd 1
    let x : Fin 2 → ℝ := ![-(d 1 - 20 * d 0), 2 * d 0]
    have hx_ne : x ≠ 0 := by
      intro h0
      have h1 : x 1 = 0 := congrFun h0 1
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
    have hx_pos :
        0 < x ⬝ᵥ (Matrix.of ![![(1 : ℝ), 1], ![-20, 1]] * Matrix.diagonal d +
            Matrix.diagonal d * (Matrix.of ![![(1 : ℝ), 1], ![-20, 1]])ᵀ) *ᵥ x := by
      simpa [star_trivial] using hpd₀.dotProduct_mulVec_pos hx_ne
    have hx_eq :
        x ⬝ᵥ (Matrix.of ![![(1 : ℝ), 1], ![-20, 1]] * Matrix.diagonal d +
            Matrix.diagonal d * (Matrix.of ![![(1 : ℝ), 1], ![-20, 1]])ᵀ) *ᵥ x =
          2 * d 0 * (4 * d 0 * d 1 - (d 1 - 20 * d 0) ^ 2) := by
      simp [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecMul_diagonal,
        Matrix.diagonal_mul]
      ring
    rw [hx_eq] at hx_pos
    have hineq₀ : (d 1 - 20 * d 0) ^ 2 < 4 * d 0 * d 1 := by nlinarith
    let y : Fin 2 → ℝ := ![-(d 1 - d 0), 2 * d 0]
    have hy_ne : y ≠ 0 := by
      intro h0
      have h1 : y 1 = 0 := congrFun h0 1
      simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
    have hy_pos :
        0 < y ⬝ᵥ (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]] * Matrix.diagonal d +
            Matrix.diagonal d * (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]])ᵀ) *ᵥ y := by
      simpa [star_trivial] using hpd₁.dotProduct_mulVec_pos hy_ne
    have hy_eq :
        y ⬝ᵥ (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]] * Matrix.diagonal d +
            Matrix.diagonal d * (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]])ᵀ) *ᵥ y =
          2 * d 0 * (4 * d 0 * d 1 - (d 1 - d 0) ^ 2) := by
      simp [y, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecMul_diagonal,
        Matrix.diagonal_mul]
      ring
    rw [hy_eq] at hy_pos
    have hineq₁ : (d 1 - d 0) ^ 2 < 4 * d 0 * d 1 := by nlinarith
    have hlt : d 1 < 6 * d 0 := by
      by_contra hge
      push Not at hge
      nlinarith
    have hgt : 14 * d 0 < 20 * d 0 - d 1 := by linarith
    nlinarith
  have hnsd :
      IsNonSquareDStable witnessP witnessP_sum witnessIndivOnlyMatrix
        (blockDiagOnes witnessP witnessP_sum) :=
    singleRedundantChannel_isNonSquareDStable witnessP_pos
      ⟨0, fun i hi ↦ by fin_cases i <;> simp_all [witnessP]⟩ hindiv
  exact ⟨hindiv, hnotSim, hnsd⟩

/-- Concrete ratio function `κ` on partition `witnessP` with `κ 0 0 = 1`, `κ 0 1 = 3`,
and `κ 1 0 = 1`. -/
@[expose] def witnessCardBettingKappa : ∀ i : Fin 2, Fin (witnessP i) → ℝ :=
  fun i r ↦ if i = 0 ∧ r.1 = 1 then 3 else 1

/-- Concrete card-betting payoff verification on `witnessP` and `witnessCardBettingKappa`. -/
theorem witnessCardBetting_example :
    witnessCardBettingKappa 0 ⟨0, witnessP_pos 0⟩ = 1 ∧
      witnessCardBettingKappa 0 ⟨1, by decide⟩ = 3 ∧
      witnessCardBettingKappa 1 ⟨0, witnessP_pos 1⟩ = 1 ∧
      (∀ ζ, 0 < cardBettingPayoff witnessP witnessCardBettingKappa ζ) ∧
      cardBettingPayoff witnessP witnessCardBettingKappa (fun i ↦ ⟨0, witnessP_pos i⟩) = 1 ∧
      ∀ (k : Fin 2) (j : Fin (witnessP k)),
        cardRecordedPayoff 2 witnessP
            (cardBettingPayoff witnessP witnessCardBettingKappa) k j /
          cardRecordedPayoff 2 witnessP
            (cardBettingPayoff witnessP witnessCardBettingKappa) k ⟨0, witnessP_pos k⟩ =
          witnessCardBettingKappa k j := by
  have hkpos : ∀ i r, 0 < witnessCardBettingKappa i r := by
    intro i r
    dsimp [witnessCardBettingKappa]
    split_ifs <;> norm_num
  have hk₀ : ∀ i, witnessCardBettingKappa i ⟨0, witnessP_pos i⟩ = 1 := by
    intro i
    simp [witnessCardBettingKappa]
  have hpos : ∀ ζ, 0 < cardBettingPayoff witnessP witnessCardBettingKappa ζ :=
    cardBettingPayoff_pos hkpos
  have hzero :
      cardBettingPayoff witnessP witnessCardBettingKappa (fun i ↦ ⟨0, witnessP_pos i⟩) = 1 :=
    cardBettingPayoff_zero witnessP_pos hk₀
  have hdiv :
      ∀ (k : Fin 2) (j : Fin (witnessP k)),
        cardRecordedPayoff 2 witnessP
            (cardBettingPayoff witnessP witnessCardBettingKappa) k j /
          cardRecordedPayoff 2 witnessP
            (cardBettingPayoff witnessP witnessCardBettingKappa) k ⟨0, witnessP_pos k⟩ =
          witnessCardBettingKappa k j :=
    fun k j ↦ cardRecordedPayoff_div_eq witnessP_pos hpos
      (cardBettingPayoff_update witnessP_pos hk₀) k j
  refine ⟨by norm_num [witnessCardBettingKappa], by norm_num [witnessCardBettingKappa],
    by norm_num [witnessCardBettingKappa], hpos, hzero, hdiv⟩

end NonVacuityWitnesses

/-! ### 2. Compiling Source Discrepancy Counterexamples -/

section SourceDiscrepancyCounterexamples

/-- Weak diagonal dominance (`≥` rather than `>`) allows singular matrices that are neither
positive stable nor Volterra–Lyapunov stable, and likewise fails for the balanced dominance
matrix `|A| + |Aᵀ|`. -/
theorem errata_def3_weak_ineq :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      absEntrywise (A * (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        absEntrywise ((1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ)
    (∀ i, 0 < A i i) ∧
      (∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |A i j| ≤ |A i i|) ∧
      (∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |A j i| ≤ |A i i|) ∧
      A.det = 0 ∧
      ¬ IsPosStable A ∧
      ¬ IsVolterraLyapunovStable A ∧
      (∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |M i j| ≤ |M i i|) ∧
      M.IsColDiagDominant ∧
      (A * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ).det = 0 := by
  intro A M
  have hdiag : ∀ i, 0 < A i i := by
    intro i
    fin_cases i <;> norm_num [A]
  have hrow_gt :
      ∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |A i j| ≤ |A i i| := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [A]
  have hcol_gt :
      ∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |A j i| ≤ |A i i| := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [A]
  have hdet : A.det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hnotPos : ¬ IsPosStable A := fun h ↦ h.det_ne_zero hdet
  have hnotVL : ¬ IsVolterraLyapunovStable A := fun h ↦ hnotPos h.isDStable.isPosStable
  have hM_gt :
      ∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |M i j| ≤ |M i i| := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [M, A]
  have hM_col : M.IsColDiagDominant := by
    intro j
    fin_cases j <;> simp [M, A, Matrix.offDiagColSum_def, Fin.sum_univ_two]
  have hS_det :
      (A * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  exact ⟨hdiag, hrow_gt, hcol_gt, hdet, hnotPos, hnotVL, hM_gt, hM_col, hS_det⟩

/-- Summing only over `j > i` admits strictly upper-triangular-dominant matrices with arbitrarily
large off-diagonal entries above the diagonal, violating both strict and weak column diagonal
dominance. -/
theorem errata_def3_index_gt :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 3], ![0, 1]]
    (∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |B j i| < |B i i|) ∧
      ¬ B.IsStrictlyColDiagDominant ∧
      ¬ B.IsColDiagDominant := by
  intro B
  have hgt :
      ∀ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |B j i| < |B i i| := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [B]
  have hnotCol : ¬ B.IsColDiagDominant := by
    intro h
    have h1 := h 1
    simp [B, Matrix.offDiagColSum_def, Fin.sum_univ_two] at h1
  have hnotStrict : ¬ B.IsStrictlyColDiagDominant :=
    fun h ↦ hnotCol h.isColDiagDominant
  exact ⟨hgt, hnotStrict, hnotCol⟩

/-- An active channel profile `E = ![0, 1, 1]` on `witnessP` makes the first-channel weight
`(Matrix.diagonal E * K)` entry vanish even though block `0` is active via its second channel. -/
theorem errata_lem3_proof_zero_first_channel :
    let E : Fin 3 → ℝ := ![0, 1, 1]
    let K : Matrix (Fin 3) (Fin 2) ℝ := blockDiagOnes witnessP witnessP_sum
    (∀ r, 0 ≤ E r) ∧
      IsActiveChannels witnessP witnessP_sum E Finset.univ ∧
      (Matrix.diagonal E * K)
        (blockEquiv witnessP witnessP_sum ⟨0, ⟨0, witnessP_pos 0⟩⟩) 0 = 0 := by
  intro E K
  have hE : ∀ r, 0 ≤ E r := by
    intro r
    fin_cases r <;> norm_num [E]
  have hAct : IsActiveChannels witnessP witnessP_sum E Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun i _ ↦ ?_⟩
    fin_cases i
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp [E, blockEquiv_witnessP_zero]
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp [E, blockEquiv_witnessP_one]
  have hzero :
      (Matrix.diagonal E * K)
        (blockEquiv witnessP witnessP_sum ⟨0, ⟨0, witnessP_pos 0⟩⟩) 0 = 0 := by
    simp [E, blockEquiv_witnessP_zero, Matrix.diagonal_mul]
  exact ⟨hE, hAct, hzero⟩

/-- When `p = ![2, 2]` (`n = 4`) and all channel weights equal `1`, setting `d_i = 1` without
multiplying by the remaining block sums `∏_{q ≠ i} S_q` yields `(0, 0)` entry `4 ≠ 2`. -/
theorem errata_lem3_proof_missing_factor :
    let p : Fin 2 → ℕ := ![2, 2]
    let hsum : ∑ i, p i = 4 := by decide
    let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1]]
    let E : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let K : Matrix (Fin 4) (Fin 2) ℝ := blockDiagOnes p hsum
    let γ : (∀ i : Fin 2, Fin (p i)) → ℝ := fun _ ↦ (1 : ℝ)
    let d : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
    ((∑ ζ, γ ζ • squaredMatrix p hsum A ζ) * Matrix.diagonal d) 0 0 = 4 ∧
      (A * Matrix.diagonal E * K) 0 0 = 2 ∧
      (∑ ζ, γ ζ • squaredMatrix p hsum A ζ) * Matrix.diagonal d ≠
        A * Matrix.diagonal E * K := by
  intro p hsum A E K γ d
  have hsq : ∀ ζ : ∀ i : Fin 2, Fin (p i), squaredMatrix p hsum A ζ = 1 := by
    intro ζ
    rcases fin_two_cases (rfl : p 0 = 2) (ζ 0) with h0 | h0 <;>
      rcases fin_two_cases (rfl : p 1 = 2) (ζ 1) with h1 | h1 <;>
      · ext row col
        fin_cases row <;> fin_cases col <;>
          simp [squaredMatrix_apply, h0, h1, blockEquiv_p22_zero hsum rfl,
            blockEquiv_p22_one hsum rfl rfl, A]
  have hcard : Fintype.card (∀ i : Fin 2, Fin (p i)) = 4 := by
    rw [Fintype.card_pi]
    simp [p, Fin.prod_univ_two]
  have hlhs : ((∑ ζ, γ ζ • squaredMatrix p hsum A ζ) * Matrix.diagonal d) 0 0 = 4 := by
    have hsum_mat :
        ∑ ζ, γ ζ • squaredMatrix p hsum A ζ = (4 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [γ, hsq, hcard]
    rw [hsum_mat]
    simp only [d, Matrix.diagonal_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply_eq]
    norm_num
  have hrhs : (A * Matrix.diagonal E * K) 0 0 = 2 := by
    dsimp [K]
    rw [mul_diagonal_mul_blockDiagOnes_apply]
    change ∑ r : Fin 2, E (blockEquiv p hsum ⟨0, r⟩) * A 0 (blockEquiv p hsum ⟨0, r⟩) = 2
    rw [Fin.sum_univ_two]
    have hbe0 : blockEquiv p hsum ⟨0, (0 : Fin 2)⟩ = 0 :=
      blockEquiv_p22_zero hsum rfl ⟨0, by decide⟩
    have hbe1 : blockEquiv p hsum ⟨0, (1 : Fin 2)⟩ = 1 :=
      blockEquiv_p22_zero hsum rfl ⟨1, by decide⟩
    simp [E, hbe0, hbe1, A]
    norm_num
  have hne :
      (∑ ζ, γ ζ • squaredMatrix p hsum A ζ) * Matrix.diagonal d ≠
        A * Matrix.diagonal E * K := by
    intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    rw [hlhs, hrhs] at h00
    norm_num at h00
  exact ⟨hlhs, hrhs, hne⟩

/-- The `3 × 3` Metzler matrix `![![-1/2, 7/2, 0], ![0, 2, 1], ![1, 0, 2]]` is positive stable
(eigenvalues `3` and `(1 ± i √7)/4`), yet fails D-stability under `d = ![10, 1, 1]` and hence is
not Volterra–Lyapunov stable. -/
theorem errata_lem4_metzler_posStable_not_dStable :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(-1 / 2 : ℝ), 7 / 2, 0], ![0, 2, 1], ![1, 0, 2]]
    A.IsMetzler ∧
      IsPosStable A ∧
      ¬ IsDStable A ∧
      ¬ IsVolterraLyapunovStable A := by
  intro A
  have hmetz : A.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
    norm_num
  have hpos : IsPosStable A := by
    rw [isPosStable_iff]
    intro z hz
    have haeval :
        Polynomial.aeval z A.charpoly =
          (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_three] at hz
    have hpoly :
        (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 0 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 1 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 2 -
          (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 0 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 2 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 1 -
          (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 1 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 0 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 2 +
          (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 1 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 2 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 0 +
          (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 2 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 0 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 1 -
          (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 0 2 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 1 1 *
            (Matrix.scalar (Fin 3) z - A.map (algebraMap ℝ ℂ)) 2 0 =
          (z - 3) * (z ^ 2 - (1 / 2 : ℂ) * z + 1 / 2) := by
      simp [A, Matrix.scalar_apply]
      ring
    rw [hpoly, mul_eq_zero] at hz
    rcases hz with hlin | hquad
    · have hz3 : z = 3 := sub_eq_zero.1 hlin
      rw [hz3]
      norm_num
    · let w : ℂ := 2 * z - ((1 / 2 : ℝ) : ℂ)
      have hw : w ^ 2 = -((7 / 4 : ℝ) : ℂ) := by
        dsimp [w]
        push_cast
        linear_combination 4 * hquad
      have him' : w.re * w.im = 0 := by
        have h := congrArg Complex.im hw
        simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
        linarith
      have hre' : w.re ^ 2 - w.im ^ 2 = -(7 / 4 : ℝ) := by
        have h := congrArg Complex.re hw
        simp only [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re] at h
        linarith
      have him_ne : w.im ≠ 0 := by
        intro him0
        rw [him0] at hre'
        nlinarith [sq_nonneg w.re]
      have hre0 : w.re = 0 := (mul_eq_zero.1 him').resolve_right him_ne
      have hwre : w.re = 2 * z.re - 1 / 2 := by
        simp [w]
      linarith
  have hnotD : ¬ IsDStable A := by
    intro hD
    let d : Fin 3 → ℝ := ![10, 1, 1]
    have hd : ∀ i, 0 < d i := by
      intro i
      fin_cases i <;> norm_num [d]
    have hBd := hD d hd
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d * A
    let f : ℝ → ℝ := fun x ↦ (x + 5) * (x - 2) ^ 2 - 35
    have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 0) :=
      (((continuous_id.add continuous_const).mul
        ((continuous_id.sub continuous_const).pow 2)).sub continuous_const).continuousOn
    have hf_neg1 : (0 : ℝ) ≤ f (-1) := by norm_num [f]
    have hf_0 : f 0 ≤ (0 : ℝ) := by norm_num [f]
    have hivt := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hf_cont
    obtain ⟨x, hx_mem, hx_eq⟩ := hivt ⟨hf_0, hf_neg1⟩
    have hB_aeval : Polynomial.aeval (x : ℂ) B.charpoly = 0 := by
      have haeval :
          Polynomial.aeval (x : ℂ) B.charpoly =
            (B.map (algebraMap ℝ ℂ)).charpoly.eval (x : ℂ) := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_three]
      have hBc :
          (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 0 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 1 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 2 -
            (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 0 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 2 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 1 -
            (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 1 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 0 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 2 +
            (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 1 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 2 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 0 +
            (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 2 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 0 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 1 -
            (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 0 2 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 1 1 *
              (Matrix.scalar (Fin 3) (x : ℂ) - B.map (algebraMap ℝ ℂ)) 2 0 =
            (((x + 5) * (x - 2) ^ 2 - 35 : ℝ) : ℂ) := by
        simp [B, d, A, Matrix.diagonal_mul, Matrix.scalar_apply]
        ring
      rw [hBc]
      change ((f x : ℝ) : ℂ) = 0
      rw [hx_eq, Complex.ofReal_zero]
    have hx_pos : 0 < (x : ℂ).re := hBd (x : ℂ) hB_aeval
    rw [Complex.ofReal_re] at hx_pos
    exact absurd hx_mem.2 (not_le.2 hx_pos)
  have hnotVL : ¬ IsVolterraLyapunovStable A := fun h ↦ hnotD h.isDStable
  exact ⟨hmetz, hpos, hnotD, hnotVL⟩

/-- A `2 × 3` matrix with one squared matrix equal to `1` (normal, Metzler, and D-stable) need
not admit any stabilizing block-diagonal gain `K` when the second channel in block `0` is zero. -/
theorem errata_thm2_existential_any_counterexample :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1]]
    let ζ₀ : ∀ i : Fin 2, Fin (witnessP i) := fun i ↦ ⟨0, witnessP_pos i⟩
    (IsStarNormal (squaredMatrix witnessP witnessP_sum A ζ₀) ∧
      (squaredMatrix witnessP witnessP_sum A ζ₀).IsMetzler ∧
      IsDStable (squaredMatrix witnessP witnessP_sum A ζ₀)) ∧
      ¬ (∃ K : Matrix (Fin 3) (Fin 2) ℝ, IsNonSquareDStable witnessP witnessP_sum A K) ∧
      ¬ (∃ K : Matrix (Fin 3) (Fin 2) ℂ,
        IsNonSquareDStableComplex witnessP witnessP_sum A K) := by
  intro A ζ₀
  have hsq_one : squaredMatrix witnessP witnessP_sum A ζ₀ = 1 := by
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [squaredMatrix_apply, ζ₀, blockEquiv_witnessP_zero, blockEquiv_witnessP_one, A]
  have hnorm : IsStarNormal (squaredMatrix witnessP witnessP_sum A ζ₀) := by
    rw [hsq_one]
    exact ⟨by simp⟩
  have hmetz : (squaredMatrix witnessP witnessP_sum A ζ₀).IsMetzler := by
    rw [hsq_one]
    exact Matrix.isMetzler_one
  have hd : IsDStable (squaredMatrix witnessP witnessP_sum A ζ₀) := by
    rw [hsq_one]
    refine IsVolterraLyapunovStable.isDStable ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    have hdiag :
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
            Matrix.diagonal (fun _ ↦ (1 : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
          Matrix.diagonal ![(2 : ℝ), 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_one] <;> norm_num
    rw [hdiag]
    exact posDef_diagonal_fin2 (by norm_num) (by norm_num)
  let E : Fin 3 → ℝ := ![0, 1, 1]
  have hE : ∀ r, 0 ≤ E r := by
    intro r
    fin_cases r <;> norm_num [E]
  have hAct : IsActiveChannels witnessP witnessP_sum E Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun i _ ↦ ?_⟩
    fin_cases i
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp [E, blockEquiv_witnessP_zero]
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp [E, blockEquiv_witnessP_one]
  have hnotReal :
      ¬ ∃ K : Matrix (Fin 3) (Fin 2) ℝ, IsNonSquareDStable witnessP witnessP_sum A K := by
    rintro ⟨K, hK⟩
    have hpos := hK.2.2 E hE Finset.univ hAct
    have hK20 : K 2 0 = 0 := by
      have hblk := hK.1 1 0 ⟨0, witnessP_pos 1⟩ (by decide)
      rwa [blockEquiv_witnessP_one] at hblk
    have hcol0 : ∀ row : (Finset.univ : Finset (Fin 2)),
        principalSubmatrix (A * Matrix.diagonal E * K) Finset.univ
          row ⟨0, Finset.mem_univ 0⟩ = 0 := by
      intro row
      obtain ⟨r, _⟩ := row
      rw [principalSubmatrix_apply, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> simp [A, E, Matrix.diagonal_mul, hK20]
    have hdet0 :
        (principalSubmatrix (A * Matrix.diagonal E * K) Finset.univ).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero ⟨0, Finset.mem_univ 0⟩ hcol0
    exact hpos.det_ne_zero hdet0
  have hnotComplex :
      ¬ ∃ K : Matrix (Fin 3) (Fin 2) ℂ,
        IsNonSquareDStableComplex witnessP witnessP_sum A K := by
    rintro ⟨K, hK⟩
    have hpos := hK.2 E hE Finset.univ hAct
    have hK20 : K 2 0 = 0 := by
      have hblk := hK.1 1 0 ⟨0, witnessP_pos 1⟩ (by decide)
      rwa [blockEquiv_witnessP_one] at hblk
    let M : Matrix (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ℂ :=
      principalSubmatrix
        (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) Finset.univ
    have hcol0 : ∀ row : (Finset.univ : Finset (Fin 2)),
        M row ⟨0, Finset.mem_univ 0⟩ = 0 := by
      intro row
      obtain ⟨r, _⟩ := row
      change principalSubmatrix
        (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) Finset.univ
          ⟨r, _⟩ ⟨0, Finset.mem_univ 0⟩ = 0
      rw [principalSubmatrix_apply, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> simp [A, E, Matrix.diagonal_mul, hK20]
    have hdet0 : M.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero ⟨0, Finset.mem_univ 0⟩ hcol0
    have hchar0 : M.charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hdet0, mul_zero]
    have hlt := hpos 0 hchar0
    simp at hlt
  exact ⟨⟨hnorm, hmetz, hd⟩, hnotReal, hnotComplex⟩

/-- A `1 × 1` Hurwitz plant `(F, G, C, D)` with steady-state gain `1` and block-diagonal gain
`K = 1` satisfies `IsNonSquareDStable` and `IsNonSquareDStableComplex`, yet admits no uniform
low-gain threshold `ε₀ > 0` across all unbounded nonnegative scalings `E ≥ 0`: for any `ε₀ > 0`,
choosing `E = 2 / ε₀` and `ε = ε₀ / 2` yields purely imaginary closed-loop eigenvalues `±i`. -/
theorem errata_thm1_unbounded_uniform_counterexample :
    let p : Fin 1 → ℕ := ![1]
    let hsum : ∑ i, p i = 1 := by decide
    let F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    F.IsHurwitzStable ∧
      steadyStateGain F G C D = 1 ∧
      IsNonSquareDStable p hsum (steadyStateGain F G C D) K ∧
      IsNonSquareDStableComplex p hsum (steadyStateGain F G C D) (K.map (algebraMap ℝ ℂ)) ∧
      ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (E : Fin 1 → ℝ), (∀ r, 0 ≤ E r) →
            ∀ (J : Finset (Fin 1)), IsActiveChannels p hsum E J →
              ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
                (closedLoopPlant F G C D E K J ε).IsHurwitzStable) ∧
      ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (E : Fin 1 → ℝ), (∀ r, 0 ≤ E r) →
            ∀ (J : Finset (Fin 1)), IsActiveChannels p hsum E J →
              ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
                IsHurwitzStableC
                  (closedLoopPlantComplex F G C D E (K.map (algebraMap ℝ ℂ)) J ε)) := by
  intro p hsum F G C D K
  have hF : F.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_def]
    intro z hz
    have haeval :
        Polynomial.aeval z F.charpoly = (F.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, Matrix.det_unique] at hz
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, F] at hz
    have hz' : z + 1 = 0 := by
      simpa [sub_neg_eq_add] using hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz'
    rw [hz1]
    norm_num
  have hA : steadyStateGain F G C D = 1 := by
    have hF_neg : F = -1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [F]
    have hF_inv : (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = -1 :=
      Matrix.inv_eq_right_inv (by simp)
    rw [steadyStateGain_def, hF_neg, hF_inv]
    ext i j
    fin_cases i
    fin_cases j
    simp [D, C, G]
    norm_num
  have hNSD : IsNonSquareDStable p hsum (steadyStateGain F G C D) K := by
    refine ⟨?_, ?_, ?_⟩
    · intro i c r hic
      exact absurd (Subsingleton.elim i c) hic
    · intro i j
      fin_cases i
      fin_cases j
      norm_num [K]
    · intro E hE J hJ
      obtain ⟨j₀, hj₀⟩ := hJ.1
      have h0 : (0 : Fin 1) ∈ J := by
        rwa [Fin.eq_zero j₀] at hj₀
      obtain ⟨r₀, hr₀⟩ := hJ.2 0 h0
      have hE0 : 0 < E 0 := by
        simpa [Fin.eq_zero (blockEquiv p hsum ⟨0, r₀⟩)] using hr₀
      let _ : Unique J := ⟨⟨⟨0, h0⟩⟩, fun x ↦ Subtype.ext (Fin.eq_zero x.1)⟩
      rw [isPosStable_iff]
      intro z hz
      have haeval :
          Polynomial.aeval z (principalSubmatrix (steadyStateGain F G C D *
              Matrix.diagonal E * K) J).charpoly =
            ((principalSubmatrix (steadyStateGain F G C D *
              Matrix.diagonal E * K) J).map (algebraMap ℝ ℂ)).charpoly.eval z := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      rw [haeval, Matrix.eval_charpoly, Matrix.det_unique] at hz
      have hsub :
          principalSubmatrix (steadyStateGain F G C D * Matrix.diagonal E * K) J
              default default = E 0 := by
        rw [hA, Matrix.one_mul, show K = 1 from rfl, Matrix.mul_one, principalSubmatrix_apply]
        have hdef : (default : J).1 = 0 := Fin.eq_zero _
        simp [hdef]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, hsub,
        Complex.coe_algebraMap] at hz
      have hzE : z = (E 0 : ℂ) := sub_eq_zero.1 hz
      rw [hzE, Complex.ofReal_re]
      exact hE0
  have hNSDC :
      IsNonSquareDStableComplex p hsum (steadyStateGain F G C D) (K.map (algebraMap ℝ ℂ)) :=
    isNonSquareDStableComplex_map hNSD
  have hnotC :
      ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (E : Fin 1 → ℝ), (∀ r, 0 ≤ E r) →
            ∀ (J : Finset (Fin 1)), IsActiveChannels p hsum E J →
              ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
                IsHurwitzStableC
                  (closedLoopPlantComplex F G C D E (K.map (algebraMap ℝ ℂ)) J ε)) := by
    rintro ⟨ε₀, hε₀, hstab⟩
    let E : Fin 1 → ℝ := fun _ ↦ 2 / ε₀
    have hE : ∀ r, 0 ≤ E r := fun _ ↦ by positivity
    have hAct : IsActiveChannels p hsum E Finset.univ := by
      refine ⟨Finset.univ_nonempty, fun i _ ↦ ?_⟩
      fin_cases i
      refine ⟨⟨0, by decide⟩, ?_⟩
      change 0 < 2 / ε₀
      positivity
    have hε : ε₀ / 2 ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by linarith, by linarith⟩
    have hH := hstab E hE Finset.univ hAct (ε₀ / 2) hε
    let v : (Fin 1 ⊕ (Finset.univ : Finset (Fin 1))) → ℂ := fun x ↦
      match x with
      | Sum.inl _ => -((2 : ℂ) / (ε₀ : ℂ))
      | Sum.inr _ => 1 + Complex.I
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : v (Sum.inr ⟨0, Finset.mem_univ 0⟩) = 0 :=
        congrFun hv0 (Sum.inr ⟨0, Finset.mem_univ 0⟩)
      have hre : (1 + Complex.I).re = 0 := by
        simpa [v] using congrArg Complex.re h1
      norm_num at hre
    let _ : Unique (Finset.univ : Finset (Fin 1)) :=
      ⟨⟨⟨0, Finset.mem_univ 0⟩⟩, fun x ↦ Subtype.ext (Fin.eq_zero x.1)⟩
    have hmv :
        closedLoopPlantComplex F G C D E (K.map (algebraMap ℝ ℂ)) Finset.univ (ε₀ / 2) *ᵥ v =
          Complex.I • v := by
      rw [closedLoopPlantComplex_def]
      have h1_eq : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 :=
        fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.one_apply_eq]
      ext (a | b)
      · fin_cases a
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.submatrix_apply, Matrix.map_apply, id_eq, Matrix.diagonal_apply,
          Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, F, G, K, E, v, h1_eq]
        norm_num
        ring
      · obtain ⟨b0, hb0⟩ := b
        fin_cases b0
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.neg_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
          Matrix.diagonal_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul,
          C, D, K, E, v, h1_eq]
        norm_num
        have hε₀_ne : (ε₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₀.ne'
        field_simp
        ring_nf
        rw [Complex.I_sq]
        ring
    have hlt := (isHurwitzStableC_iff_forall_eigenvector _).1 hH Complex.I v hv_ne hmv
    simp at hlt
  have hnotR :
      ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (E : Fin 1 → ℝ), (∀ r, 0 ≤ E r) →
            ∀ (J : Finset (Fin 1)), IsActiveChannels p hsum E J →
              ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
                (closedLoopPlant F G C D E K J ε).IsHurwitzStable) := by
    rintro ⟨ε₀, hε₀, hstab⟩
    refine hnotC ⟨ε₀, hε₀, fun E hE J hJ ε hε ↦ ?_⟩
    rw [← closedLoopPlantComplex_map_eq, isHurwitzStableC_map_iff]
    exact hstab E hE J hJ ε hε
  exact ⟨hF, hA, hNSD, hNSDC, hnotR, hnotC⟩

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2401_00367
