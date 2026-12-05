module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "Discrete
   delayed perturbation of Mittag-Leffler function and its application to linear fractional
   delayed difference system", arXiv:2401.03299v1, https://arxiv.org/abs/2401.03299v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03299.DelayedSystem

/-!
# Special Cases: Commutative Systems, Delta Analogue, and Integer-Order Reduction

This module formalizes Section 5 (Special Cases) of Aydin and Mahmudov's paper
*Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional
delayed difference system* (`arXiv:2401.03299v1`), together with the integer-order reductions for
$\alpha = \beta = 1$ and counterexample witnesses for the printed Section 5 discrepancies.

## Main declarations

* `Papers.«arxiv-2401.03299».discreteDPMLTrunc_comm`,
  `Papers.«arxiv-2401.03299».discreteDPMLTrunc_comm_mulVec`,
  `Papers.«arxiv-2401.03299».generalSolution_comm_series`: repaired explicit series
  representation of `generalSolution` when `Commute M N`.
* `Papers.«arxiv-2401.03299».deltaInt`, `deltaInt_def`, `deltaInt_of_le`, `deltaInt_of_lt`,
  `deltaInt_self`, `deltaInt_swap`, `deltaInt_split`, `deltaInt_succ_right`, `deltaInt_congr`,
  `deltaInt_add`, `deltaInt_sub`, `deltaInt_neg`, `deltaInt_smul`,
  `nablaInt_eq_deltaInt_succ`, `deltaInt_eq_nablaInt_pred`, `deltaInt_succ_eq_nablaInt`: discrete
  forward delta integral on $\mathbb{Z}$ and its shift bridge to `nablaInt`.
* `Papers.«arxiv-2401.03299».nablaRLDiffVec_eq_deltaRLDiff`,
  `Papers.«arxiv-2401.03299».generalSolution_delta_eq`,
  `Papers.«arxiv-2401.03299».deltaRLDiff_generalSolution`: repaired delta-operator formulation
  matching `generalSolution` via $\nabla z(k) = \Delta z(k - 1)$.
* `Papers.«arxiv-2401.03299».nablaRLDiff_one_eq_backwardDiff`,
  `Papers.«arxiv-2401.03299».nablaRLDiff_one_succ`,
  `Papers.«arxiv-2401.03299».taylorMonomial_natCast_sub_pred`,
  `Papers.«arxiv-2401.03299».perturbMatrix_succ_succ_right`,
  `Papers.«arxiv-2401.03299».discreteDPMLTrunc_one_one_fundamental_left`,
  `Papers.«arxiv-2401.03299».discreteDPMLTrunc_one_one_fundamental_right`,
  `Papers.«arxiv-2401.03299».discreteDelayedSystemSolutionOneOne`,
  `Papers.«arxiv-2401.03299».discreteDelayedSystem_one_one_formula`,
  `Papers.«arxiv-2401.03299».discreteDelayedSystem_one_one_initial`,
  `Papers.«arxiv-2401.03299».discreteDelayedSystem_one_one_eq`,
  `Papers.«arxiv-2401.03299».discreteDelayedSystem_one_one_comm`: integer-order
  ($\alpha = \beta = 1$, $r = h + 1$) fundamental equations, noncommutative and commutative
  discrete variation-of-constants solution formulas, and initial/difference-equation verification.
* `Papers.«arxiv-2401.03299».proposition1_erratum_witness`,
  `Papers.«arxiv-2401.03299».proposition2_erratum_witness`: compiling counterexamples refuting the
  printed formulas of Section 5.

## Source correspondence

* Section 5 (`Special Cases`) of `F_D_Difference_System.tex`
  (`arXiv:2401.03299v1`):
  - Example 22, Proposition 23 (`\label{proposition1}`, repaired), and Remark 24:
    `discreteDPMLTrunc_comm`, `discreteDPMLTrunc_comm_mulVec`, `generalSolution_comm_series`,
    and `proposition1_erratum_witness`.
  - Example 25, Proposition 26 (`\label{proposition2}`, repaired), and Remark 27 (item 1):
    `deltaInt`, `nablaInt_eq_deltaInt_succ`, `deltaInt_succ_eq_nablaInt`,
    `nablaRLDiffVec_eq_deltaRLDiff`, `generalSolution_delta_eq`, `deltaRLDiff_generalSolution`,
    and `proposition2_erratum_witness`.
  - Remark 27 (items 2 and 3, $\alpha = \beta = 1$, $r = h + 1$):
    `nablaRLDiff_one_eq_backwardDiff`, `perturbMatrix_succ_succ_right`,
    `discreteDPMLTrunc_one_one_fundamental_left`, `discreteDPMLTrunc_one_one_fundamental_right`,
    `discreteDelayedSystemSolutionOneOne`, `discreteDelayedSystem_one_one_formula`,
    `discreteDelayedSystem_one_one_initial`, `discreteDelayedSystem_one_one_eq`,
    and `discreteDelayedSystem_one_one_comm`.
-/

public section

namespace Papers.arxiv_2401_03299

section CommutativeCase

open scoped Matrix Matrix.Norms.Operator

/-- Finite-block commutative formula for `discreteDPMLTrunc`: for any `k ≤ (P : ℤ) * r`, when
`Commute M N`, `discreteDPMLTrunc M N α β r k` expands as a `tsum` over `i` of a finite sum over
`j ≤ P` with coefficients `(Nat.choose i j : ℝ) • (M ^ (i - j) * N ^ j)`. -/
theorem discreteDPMLTrunc_comm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (hcomm : Commute M N)
    (α β : ℝ) (r : ℕ) {k : ℤ} {P : ℕ} (hk_le : k ≤ (P : ℤ) * (r : ℤ)) :
    discreteDPMLTrunc M N α β r k =
      ∑' i : ℕ, ∑ j ∈ Finset.range (P + 1),
        (taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
          (M ^ (i - j) * N ^ j) := by
  rw [discreteDPMLTrunc_eq_tsum_sum_range M N α β r hk_le]
  refine tsum_congr fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [perturbMatrix_comm hcomm i j, smul_smul]

/-- Vector evaluation of `discreteDPMLTrunc` under `Commute M N` for any `k ≤ (P : ℤ) * r`. -/
theorem discreteDPMLTrunc_comm_mulVec {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Commute M N) (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (r : ℕ) {k : ℤ} {P : ℕ} (hk_le : k ≤ (P : ℤ) * (r : ℤ)) (v : Fin n → ℝ) :
    discreteDPMLTrunc M N α β r k *ᵥ v =
      ∑' i : ℕ, ∑ j ∈ Finset.range (P + 1),
        (taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
          ((M ^ (i - j) * N ^ j) *ᵥ v) := by
  have hsum :
      Summable (fun i : ℕ ↦ ∑ j ∈ Finset.range (P + 1),
        taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
          perturbMatrix M N (i + 1) (j : ℤ)) :=
    summable_discreteDPML_summand N hM hα hβ P r k
  rw [discreteDPMLTrunc_eq_tsum_sum_range M N α β r hk_le]
  let L : Matrix (Fin n) (Fin n) ℝ →+ (Fin n → ℝ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_zero' := Matrix.zero_mulVec v }
  have hcont : Continuous L :=
    AddMonoidHomClass.continuous_of_bound L ‖v‖
      fun X ↦ (Matrix.linfty_opNorm_mulVec X v).trans (mul_comm _ _).le
  change L (∑' i : ℕ, ∑ j ∈ Finset.range (P + 1),
      taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (i + 1) (j : ℤ)) = _
  rw [← (hsum.hasSum.map L hcont).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  change (∑ j ∈ Finset.range (P + 1),
      taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (i + 1) (j : ℤ)) *ᵥ v = _
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [perturbMatrix_comm hcomm i j, smul_smul, Matrix.smul_mulVec]

/-- Commutative four-term double-series formula for `generalSolution` (repaired from the
index shift and missing `(1 - M)` factor): when `Commute M N`, `gelfandRadius M < 1`, `0 < α`,
`0 < r`, and `1 ≤ k`, setting `p = blockIndex r k`, `generalSolution M N α r φ f k` expands into
four series in `(i, j)` with `0 ≤ j ≤ p` and coefficients `(Nat.choose i j : ℝ) •
(M ^ (i - j) * N ^ j)` (and `M ^ (i + 1 - j)` on the `- M *ᵥ φ s` term), `(1 - M) *ᵥ φ (1 - r)`
in the leading term, and linear forcing `f s`. -/
theorem generalSolution_comm_series {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Commute M N) (hM : gelfandRadius M < 1) {α : ℝ} (hα : 0 < α) {r : ℕ} (hr : 0 < r)
    (φ f : ℤ → Fin n → ℝ) {k : ℤ} (hk : 1 ≤ k) :
    let p : ℕ := blockIndex r k
    generalSolution M N α r φ f k =
      (∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
          (taylorMonomial ((i + 1 : ℕ) * α - 1) k (((j : ℤ) - 1) * (r : ℤ)) *
            (Nat.choose i j : ℝ)) •
            ((M ^ (i - j) * N ^ j) *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))))) +
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i - j) * N ^ j) *ᵥ nablaRLDiffVec (-(r : ℤ)) α φ s)) -
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i + 1 - j) * N ^ j) *ᵥ φ s)) +
        (∑ s ∈ Finset.Icc 1 k,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i - j) * N ^ j) *ᵥ f s)) := by
  intro p
  have hp_le : k ≤ (p : ℤ) * (r : ℤ) := (blockIndex_spec hr hk).2
  have hcast_ord : ∀ i : ℕ, (i : ℝ) * α + α - 1 = ((i + 1 : ℕ) : ℝ) * α - 1 := fun i ↦ by
    push_cast; ring
  have hT1 :
      discreteDPMLTrunc M N α α r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) =
        ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
          (taylorMonomial ((i + 1 : ℕ) * α - 1) k (((j : ℤ) - 1) * (r : ℤ)) *
            (Nat.choose i j : ℝ)) •
            ((M ^ (i - j) * N ^ j) *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ)))) := by
    simpa only [hcast_ord] using
      discreteDPMLTrunc_comm_mulVec hcomm hM hα.le hα r hp_le ((1 - M) *ᵥ φ (1 - (r : ℤ)))
  have hT2 :
      (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)) =
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i - j) * N ^ j) *ᵥ nablaRLDiffVec (-(r : ℤ)) α φ s)) -
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i + 1 - j) * N ^ j) *ᵥ φ s)) := by
    simp_rw [Matrix.mulVec_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Icc] at hs
      have hle : k - (r : ℤ) - (s - 1) ≤ (p : ℤ) * (r : ℤ) := by omega
      simpa only [hcast_ord] using
        discreteDPMLTrunc_comm_mulVec hcomm hM hα.le hα r hle (nablaRLDiffVec (-(r : ℤ)) α φ s)
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Icc] at hs
      have hle : k - (r : ℤ) - (s - 1) ≤ (p : ℤ) * (r : ℤ) := by omega
      have hmul := discreteDPMLTrunc_comm_mulVec hcomm hM hα.le hα r hle (M *ᵥ φ s)
      simp only [hcast_ord] at hmul
      rw [hmul]
      refine tsum_congr fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ≤ i
      · have hcomm_N : Commute (N ^ j) M := hcomm.symm.pow_left j
        have hidx : i + 1 - j = (i - j) + 1 := by omega
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm_N.eq, ← Matrix.mul_assoc,
          ← pow_succ, ← hidx]
      · have hc : Nat.choose i j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
        simp [hc]
  have hT3 :
      nonhomogeneousSolution M N α r f k =
        ∑ s ∈ Finset.Icc 1 k,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
              (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
              ((M ^ (i - j) * N ^ j) *ᵥ f s) := by
    rw [nonhomogeneousSolution_of_pos M N α r f hk]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hle : k - (r : ℤ) - (s - 1) ≤ (p : ℤ) * (r : ℤ) := by omega
    simpa only [hcast_ord] using discreteDPMLTrunc_comm_mulVec hcomm hM hα.le hα r hle (f s)
  rw [generalSolution_def, homogeneousSolution_def, hT1, hT2, hT3]
  abel

/-- **Erratum witness for the printed commutative explicit solution**: with `M = (1 / 3) • 1`,
`N = (1 / 2) • 1` (commuting, `gelfandRadius M = 1 / 3 < 1`), `α = 1 / 2`, `r = 2`, `φ = 0`,
`f s = if s = 1 then 1 else 0`, and `k = 1` (`p = blockIndex r k = 1`), the printed formula yields
`(1 / 2) • 1` whereas `generalSolution M N α r φ f 1 = (3 / 2) • 1`. -/
theorem proposition1_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (1 / 3 : ℝ) • 1
    let N : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 0
    let f : ℤ → Fin 1 → ℝ := fun s _ ↦ if s = 1 then 1 else 0
    let k : ℤ := 1
    let p : ℕ := blockIndex r k
    let printed : Fin 1 → ℝ :=
      (∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
          (Nat.choose (i + 1) j : ℝ) •
            ((M ^ (i + 1 - j) * N ^ j) *ᵥ
              (taylorMonomial ((i + 1 : ℕ) * α - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
                φ (1 - (r : ℤ))))) +
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (Nat.choose (i + 1) j : ℝ) •
              ((M ^ (i + 1 - j) * N ^ j) *ᵥ
                (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
                  (((j : ℤ) - 1) * (r : ℤ)) • nablaRLDiffVec (-(r : ℤ)) α φ s))) -
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (Nat.choose (i + 1) j : ℝ) •
              ((M ^ (i + 2 - j) * N ^ j) *ᵥ
                (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
                  (((j : ℤ) - 1) * (r : ℤ)) • φ s))) +
        (∑ s ∈ Finset.Icc 1 k,
          ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
            (Nat.choose (i + 1) j : ℝ) •
              ((M ^ (i + 1 - j) * N ^ j) *ᵥ
                (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (s - 1))
                  (((j : ℤ) - 1) * (r : ℤ)) • f s)))
    Commute M N ∧ gelfandRadius M < 1 ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧
      printed ≠ generalSolution M N α r φ f k := by
  intro M N α r φ f k p printed
  have hcomm : Commute M N := Commute.smul_left (Commute.one_left N) (1 / 3 : ℝ)
  have hM : gelfandRadius M < 1 := by
    dsimp only [M]
    rw [gelfandRadius_smul, gelfandRadius_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hcomm, hM, by norm_num, by norm_num, by omega, ?_⟩
  have hp_eq : blockIndex r k = 1 := blockIndex_eq_of_mem (by omega) le_rfl (by decide) (by decide)
  have hφ0 : ∀ s, φ s = 0 := fun _ ↦ rfl
  have hphi_diff : ∀ s, nablaRLDiffVec (-(r : ℤ)) α φ s = 0 :=
    fun s ↦ nablaRLDiffVec_zero (-(r : ℤ)) α s
  have hmon_val : ∀ i : ℕ,
      taylorMonomial (((i + 1 : ℕ) : ℝ) * α - 1) (k - (r : ℤ) - ((1 : ℤ) - 1))
        ((((0 : ℕ) : ℤ) - 1) * (r : ℤ)) = 1 := fun i ↦ by
    have hpos : 0 < ((i + 1 : ℕ) : ℝ) * α - 1 + 1 := by
      dsimp only [α]
      linarith [show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) * (1 / 2) by positivity]
    rw [show k - (r : ℤ) - ((1 : ℤ) - 1) = -2 + 1 by decide,
      show ((((0 : ℕ) : ℤ) - 1) * (r : ℤ)) = -2 by decide]
    exact taylorMonomial_succ_self (Real.Gamma_pos_of_pos hpos).ne' (-2)
  have hmon_j1 : ∀ i : ℕ,
      taylorMonomial (((i + 1 : ℕ) : ℝ) * α - 1) (k - (r : ℤ) - ((1 : ℤ) - 1))
        ((((1 : ℕ) : ℤ) - 1) * (r : ℤ)) = 0 := fun i ↦ taylorMonomial_of_le _ (by decide)
  have hM_pow : ∀ m : ℕ, M ^ m = ((1 / 3 : ℝ) ^ m) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun m ↦ by
    dsimp only [M]
    rw [smul_pow, one_pow]
  let L : ℝ →+ (Fin 1 → ℝ) :=
    { toFun := fun x ↦ x • (1 : Fin 1 → ℝ)
      map_add' := fun x y ↦ add_smul x y _
      map_zero' := zero_smul ℝ _ }
  have hcont : Continuous L := continuous_id.smul continuous_const
  have hprinted_eq : printed = (1 / 2 : ℝ) • (1 : Fin 1 → ℝ) := by
    dsimp only [printed]
    simp only [hφ0, hphi_diff, smul_zero, Matrix.mulVec_zero, tsum_zero, Finset.sum_const_zero,
      zero_add, sub_zero, show p = 1 from hp_eq,
      show Finset.Icc (1 : ℤ) k = {1} by decide, Finset.sum_singleton]
    have hterm :
        (fun i : ℕ ↦ ∑ j ∈ Finset.range (1 + 1),
          (Nat.choose (i + 1) j : ℝ) • ((M ^ (i + 1 - j) * N ^ j) *ᵥ
            (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (1 - 1))
              (((j : ℤ) - 1) * (r : ℤ)) • f 1))) =
          fun i : ℕ ↦ ((1 / 3 : ℝ) ^ (i + 1)) • (1 : Fin 1 → ℝ) := by
      funext i
      rw [Finset.sum_range_succ, Finset.sum_range_one, hmon_j1 i, zero_smul, Matrix.mulVec_zero,
        smul_zero, add_zero, hmon_val i, one_smul, Nat.sub_zero, pow_zero, Matrix.mul_one,
        Nat.choose_zero_right, Nat.cast_one, one_smul, hM_pow (i + 1), Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext a
      simp [f]
    rw [hterm]
    have hs : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ (i + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hL := (hs.hasSum.map L hcont).tsum_eq
    have hsum1 : ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1) = 1 / 2 := by
      have hs0 : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hm : (fun i : ℕ ↦ (1 / 3 : ℝ) ^ (i + 1)) = fun i ↦ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ i :=
        funext fun i ↦ by rw [pow_succ']
      rw [hm, hs0.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hL' : (∑' i : ℕ, ((1 / 3 : ℝ) ^ (i + 1)) • (1 : Fin 1 → ℝ)) =
        (∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1)) • (1 : Fin 1 → ℝ) := hL
    rw [hL', hsum1]
  have hgen_eq : generalSolution M N α r φ f k = (3 / 2 : ℝ) • (1 : Fin 1 → ℝ) := by
    rw [generalSolution_comm_series hcomm hM (by norm_num) (by omega) φ f (by omega)]
    simp only [hφ0, hphi_diff, smul_zero, Matrix.mulVec_zero, tsum_zero, Finset.sum_const_zero,
      zero_add, sub_zero, hp_eq, show Finset.Icc (1 : ℤ) k = {1} by decide, Finset.sum_singleton]
    have hterm :
        (fun i : ℕ ↦ ∑ j ∈ Finset.range (1 + 1),
          (taylorMonomial ((i + 1 : ℕ) * α - 1) (k - (r : ℤ) - (1 - 1))
            (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
            ((M ^ (i - j) * N ^ j) *ᵥ f 1)) =
          fun i : ℕ ↦ ((1 / 3 : ℝ) ^ i) • (1 : Fin 1 → ℝ) := by
      funext i
      rw [Finset.sum_range_succ, Finset.sum_range_one, hmon_j1 i, zero_mul, zero_smul, add_zero,
        hmon_val i, one_mul, Nat.sub_zero, pow_zero, Matrix.mul_one,
        Nat.choose_zero_right, Nat.cast_one, one_smul, hM_pow i, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext a
      simp [f]
    rw [hterm]
    have hs : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hL := (hs.hasSum.map L hcont).tsum_eq
    have hL' : (∑' i : ℕ, ((1 / 3 : ℝ) ^ i) • (1 : Fin 1 → ℝ)) =
        (∑' i : ℕ, (1 / 3 : ℝ) ^ i) • (1 : Fin 1 → ℝ) := hL
    rw [hL', tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hprinted_eq, hgen_eq]
  intro h
  have h0 := congrFun h 0
  simp at h0
  norm_num at h0

end CommutativeCase

section DeltaAnalogue

open scoped Matrix Matrix.Norms.Operator

/-- Discrete Bohner--Peterson forward delta integral on `ℤ`:
`∑ s ∈ Finset.Ico a b, g s` for `a ≤ b`, and `- ∑ s ∈ Finset.Ico b a, g s` for `b < a`. -/
@[expose]
def deltaInt {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) : E :=
  if a ≤ b then ∑ s ∈ Finset.Ico a b, g s else -∑ s ∈ Finset.Ico b a, g s

/-- Definitional unfolding of `deltaInt`. -/
theorem deltaInt_def {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt a b g =
      if a ≤ b then ∑ s ∈ Finset.Ico a b, g s else -∑ s ∈ Finset.Ico b a, g s :=
  rfl

/-- Evaluation of `deltaInt a b g` when `a ≤ b`. -/
theorem deltaInt_of_le {E : Type*} [AddCommGroup E] {a b : ℤ} (h : a ≤ b) (g : ℤ → E) :
    deltaInt a b g = ∑ s ∈ Finset.Ico a b, g s := by simp [deltaInt_def, h]

/-- Evaluation of `deltaInt a b g` when `b < a`. -/
theorem deltaInt_of_lt {E : Type*} [AddCommGroup E] {a b : ℤ} (h : b < a) (g : ℤ → E) :
    deltaInt a b g = -∑ s ∈ Finset.Ico b a, g s := by simp [deltaInt_def, not_le.mpr h]

/-- Zero-length delta integral `deltaInt a a g = 0`. -/
@[simp]
theorem deltaInt_self {E : Type*} [AddCommGroup E] (a : ℤ) (g : ℤ → E) :
    deltaInt a a g = 0 := by simp [deltaInt_def]

/-- Orientation reversal `deltaInt b a g = -deltaInt a b g`. -/
theorem deltaInt_swap {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt b a g = -deltaInt a b g := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [deltaInt_of_lt h, deltaInt_of_le h.le]
  · simp
  · rw [deltaInt_of_le h.le, deltaInt_of_lt h, neg_neg]

private lemma deltaInt_split_of_le {E : Type*} [AddCommGroup E] {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) (g : ℤ → E) :
    deltaInt a c g = deltaInt a b g + deltaInt b c g := by
  rw [deltaInt_of_le (hab.trans hbc), deltaInt_of_le hab, deltaInt_of_le hbc]
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Domain additivity `deltaInt a c g = deltaInt a b g + deltaInt b c g`. -/
theorem deltaInt_split {E : Type*} [AddCommGroup E] (a b c : ℤ) (g : ℤ → E) :
    deltaInt a c g = deltaInt a b g + deltaInt b c g := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact deltaInt_split_of_le hab hbc g
    · rcases le_total a c with hac | hca
      · rw [deltaInt_split_of_le hac hcb g, deltaInt_swap b c g]; abel
      · rw [deltaInt_swap c a g, deltaInt_swap c b g, deltaInt_split_of_le hca hab g]; abel
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · rw [deltaInt_swap b a g, deltaInt_split_of_le hba hac g]; abel
      · rw [deltaInt_swap c a g, deltaInt_swap b a g, deltaInt_split_of_le hbc hca g]; abel
    · rw [deltaInt_swap c a g, deltaInt_swap b a g, deltaInt_swap c b g,
        deltaInt_split_of_le hcb hba g]; abel

/-- One-step increment `deltaInt a (b + 1) g = deltaInt a b g + g b`. -/
theorem deltaInt_succ_right {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt a (b + 1) g = deltaInt a b g + g b := by
  rw [deltaInt_split a b (b + 1) g, deltaInt_of_le (by omega : b ≤ b + 1),
    show Finset.Ico b (b + 1) = {b} by ext s; simp; omega, Finset.sum_singleton]

/-- Congruence for `deltaInt a b` on `[min a b, max a b)`. -/
theorem deltaInt_congr {E : Type*} [AddCommGroup E] {a b : ℤ} {g₁ g₂ : ℤ → E}
    (h : ∀ s, min a b ≤ s → s < max a b → g₁ s = g₂ s) :
    deltaInt a b g₁ = deltaInt a b g₂ := by
  rw [deltaInt_def, deltaInt_def]
  split_ifs with hab
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Ico] at hs
    exact h s (by rw [min_eq_left hab]; exact hs.1) (by rw [max_eq_right hab]; exact hs.2)
  · congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Ico] at hs
    have hlt : b < a := not_le.mp hab
    exact h s (by rw [min_eq_right hlt.le]; exact hs.1) (by rw [max_eq_left hlt.le]; exact hs.2)

/-- `deltaInt` of the zero function vanishes. -/
@[simp]
theorem deltaInt_zero {E : Type*} [AddCommGroup E] (a b : ℤ) :
    deltaInt a b (fun _ : ℤ ↦ (0 : E)) = 0 := by rw [deltaInt_def]; split_ifs <;> simp

/-- Additivity of `deltaInt`. -/
theorem deltaInt_add {E : Type*} [AddCommGroup E] (a b : ℤ) (g₁ g₂ : ℤ → E) :
    deltaInt a b (fun s ↦ g₁ s + g₂ s) = deltaInt a b g₁ + deltaInt a b g₂ := by
  rw [deltaInt_def, deltaInt_def, deltaInt_def]
  split_ifs <;> simp [Finset.sum_add_distrib, add_comm]

/-- Subtractivity of `deltaInt`. -/
theorem deltaInt_sub {E : Type*} [AddCommGroup E] (a b : ℤ) (g₁ g₂ : ℤ → E) :
    deltaInt a b (fun s ↦ g₁ s - g₂ s) = deltaInt a b g₁ - deltaInt a b g₂ := by
  rw [deltaInt_def, deltaInt_def, deltaInt_def]
  split_ifs <;> simp [Finset.sum_sub_distrib]; abel

/-- Negation commutes with `deltaInt`. -/
theorem deltaInt_neg {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt a b (fun s ↦ -g s) = -deltaInt a b g := by
  rw [deltaInt_def, deltaInt_def]; split_ifs <;> simp [Finset.sum_neg_distrib]

/-- Scalar multiplication commutes with `deltaInt`. -/
theorem deltaInt_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : ℤ) (c : ℝ) (g : ℤ → E) :
    deltaInt a b (fun s ↦ c • g s) = c • deltaInt a b g := by
  rw [deltaInt_def, deltaInt_def]; split_ifs <;> simp [Finset.smul_sum]

/-- Exact delta--nabla integral shift bridge: `nablaInt a b g = deltaInt a b (fun s ↦ g (s + 1))`.
-/
theorem nablaInt_eq_deltaInt_succ {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    nablaInt a b g = deltaInt a b (fun s ↦ g (s + 1)) := by
  rw [nablaInt_def, deltaInt_def]
  split_ifs with hab
  · refine Finset.sum_bij' (fun s _ ↦ s - 1) (fun s _ ↦ s + 1)
      (fun s hs ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hs ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun s _ ↦ by ring_nf)
  · congr 1
    refine Finset.sum_bij' (fun s _ ↦ s - 1) (fun s _ ↦ s + 1)
      (fun s hs ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hs ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun s _ ↦ by ring_nf)

/-- Reverse shift bridge `deltaInt a b g = nablaInt a b (fun s ↦ g (s - 1))`. -/
theorem deltaInt_eq_nablaInt_pred {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt a b g = nablaInt a b (fun s ↦ g (s - 1)) := by
  rw [nablaInt_eq_deltaInt_succ]
  simp only [add_sub_cancel_right]

/-- Inverse shift bridge `deltaInt a b (fun s ↦ g (s + 1)) = nablaInt a b g`. -/
theorem deltaInt_succ_eq_nablaInt {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    deltaInt a b (fun s ↦ g (s + 1)) = nablaInt a b g :=
  (nablaInt_eq_deltaInt_succ a b g).symm

/-- Bridge from vector-valued nabla Riemann--Liouville fractional difference
`nablaRLDiffVec a α z k` to `DiscreteFractional.deltaRLDiff (a + 1) α` via the delta--nabla dual
shift `k ↦ k - α`. -/
theorem nablaRLDiffVec_eq_deltaRLDiff {n : ℕ} (a : ℤ) (α : ℝ) (z : ℤ → Fin n → ℝ)
    (k : ℤ) (hα0 : 0 < α) (hα1 : α < 1) (j : Fin n) :
    nablaRLDiffVec a α z k j =
      DiscreteFractional.deltaRLDiff ((a : ℝ) + 1) α
        (fun x ↦ z (Int.floor x) j) ((k : ℝ) - α) := by
  rw [DiscreteFractional.deltaRLDiff_sub_eq_nablaRLDiff (a : ℝ) α (fun x ↦ z (Int.floor x) j)
      (k : ℝ), ← nablaRLDiffVec_eq_nablaRLDiff a hα0 hα1 (fun s ↦ z s j) k]
  rw [nablaRLDiffVec_def, nablaRLDiffVec_def]
  split_ifs <;> simp

/-- Delta-integral reformulation of `generalSolution` via `∇ z(k) = Δ z(k - 1)` for `0 < r`:
rewriting every discrete nabla integral in `generalSolution` using `nablaInt_eq_deltaInt_succ`
produces the equivalent delta-integral formula. -/
theorem generalSolution_delta_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) {r : ℕ} (hr : 0 < r) (φ f : ℤ → Fin n → ℝ) (k : ℤ) :
    generalSolution M N α r φ f k =
      discreteDPMLTrunc M N α α r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
        deltaInt (1 - (r : ℤ)) 0 (fun s ↦
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - s) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ (s + 1) - M *ᵥ φ (s + 1))) +
        deltaInt 0 k (fun s ↦
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - s) *ᵥ f (s + 1)) := by
  rw [generalSolution_def, homogeneousSolution_def, nonhomogeneousSolution_def,
    nablaInt_eq_deltaInt_succ 0 k]
  have h1 :
      (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)) =
        deltaInt (1 - (r : ℤ)) 0 (fun s ↦
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - s) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ (s + 1) - M *ᵥ φ (s + 1))) := by
    have hle : 1 - (r : ℤ) ≤ 0 := by omega
    have hsucc : (1 - (r : ℤ)) + 1 = 2 - (r : ℤ) := by ring
    have hnab :
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
              (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)) =
          nablaInt (1 - (r : ℤ)) 0 (fun s ↦
            discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
              (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)) := by
      rw [nablaInt_of_le hle, hsucc]
    rw [hnab, nablaInt_eq_deltaInt_succ]
    simp only [add_sub_cancel_right]
  have h2 :
      deltaInt 0 k (fun s ↦
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s + 1 - 1)) *ᵥ f (s + 1)) =
        deltaInt 0 k (fun s ↦
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - s) *ᵥ f (s + 1)) := by
    refine deltaInt_congr fun s _ _ ↦ ?_
    simp only [add_sub_cancel_right]
  rw [h1, h2]

/-- Difference equation for `generalSolution` expressed via `DiscreteFractional.deltaRLDiff`:
for `gelfandRadius M < 1`, `0 < α < 1`, `0 < r`, and `1 ≤ k`, each coordinate `j : Fin n`
satisfies the shifted delta Riemann--Liouville delayed difference equation at `k - α`. -/
theorem deltaRLDiff_generalSolution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ f : ℤ → Fin n → ℝ)
    {k : ℤ} (hk : 1 ≤ k) (j : Fin n) :
    DiscreteFractional.deltaRLDiff ((-(r : ℤ) : ℝ) + 1) α
        (fun x ↦ generalSolution M N α r φ f (Int.floor x) j) ((k : ℝ) - α) =
      (M *ᵥ generalSolution M N α r φ f k +
        N *ᵥ generalSolution M N α r φ f (k - (r : ℤ)) + f k) j := by
  have hbridge := nablaRLDiffVec_eq_deltaRLDiff (-(r : ℤ)) α
    (generalSolution M N α r φ f) k hα0 hα1 j
  rw [Int.cast_neg, Int.cast_natCast] at hbridge
  change DiscreteFractional.deltaRLDiff (-(r : ℝ) + 1) α
      (fun x ↦ generalSolution M N α r φ f (Int.floor x) j) ((k : ℝ) - α) = _
  rw [← hbridge, nablaRLDiffVec_generalSolution N hM hα0 hα1 hr φ f hk]

/-- **Erratum witness for the printed delta analogue formula**: with `M = 0`, `N = 0`, `α = 1 / 2`,
`r = 2`, `φ = 0`, and `f ≡ 1`, the printed formula evaluates to `0` at `k = 1` (since
`deltaInt 1 1 = 0`), whereas `generalSolution M N α r φ f 1 = 1 ≠ 0` (and at `k = 0`, the printed
formula evaluates to `-f(-1) = -(1 : Fin 1 → ℝ) ≠ 0 = φ 0`). -/
theorem proposition2_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 0
    let f : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let printed : ℤ → Fin 1 → ℝ := fun k ↦
      discreteDPML M N α α r (k - 1) *ᵥ φ (1 - (r : ℤ)) +
        deltaInt (-(r : ℤ)) (-1) (fun s ↦
          discreteDPML M N α α r (k - 1 - (r : ℤ) - s) *ᵥ (N *ᵥ φ s)) +
        deltaInt 1 k (fun s ↦
          discreteDPML M N α α r (k - (r : ℤ) - s) *ᵥ f (s - 1))
    gelfandRadius M < 1 ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧
      printed 1 ≠ generalSolution M N α r φ f 1 ∧ printed 0 ≠ φ 0 := by
  intro M N α r φ f printed
  refine ⟨by simp [M], by norm_num, by norm_num, by omega, ?_, ?_⟩
  · have hp1 : printed 1 = 0 := by
      dsimp only [printed]
      have hφ0 : φ (1 - (r : ℤ)) = 0 := rfl
      have hN0 : ∀ s, N *ᵥ φ s = 0 := fun s ↦ by simp [φ, N]
      simp [hφ0, hN0]
    have hg1 : generalSolution M N α r φ f 1 = (1 : Fin 1 → ℝ) := by
      rw [generalSolution_zero_left,
        show φ (1 - (r : ℤ)) = 0 from rfl, Matrix.mulVec_zero, zero_add]
      have hphi0 : ∀ s, nablaRLDiffVec (-(r : ℤ)) α φ s = 0 :=
        fun s ↦ nablaRLDiffVec_zero _ _ s
      have hsum0 :
          (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
              discreteDPMLTrunc 0 N α α r (1 - (r : ℤ) - (s - 1)) *ᵥ
                nablaRLDiffVec (-(r : ℤ)) α φ s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hphi0 s, Matrix.mulVec_zero]
      rw [hsum0, zero_add,
        nablaInt_of_le (by omega : (0 : ℤ) ≤ 1),
        show Finset.Icc ((0 : ℤ) + 1) 1 = {1} by decide, Finset.sum_singleton,
        show (1 : ℤ) - (r : ℤ) - (1 - 1) = 1 - (r : ℤ) by omega,
        discreteDPMLTrunc_succ_neg_r 0 N (by norm_num) (by norm_num) (by omega),
        tsum_eq_single (0 : ℕ) (fun i hi ↦ zero_pow hi), pow_zero, Matrix.one_mulVec]
      ext i; simp [f]
    rw [hp1, hg1]
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  · have hp0 : printed 0 = -(1 : Fin 1 → ℝ) := by
      dsimp only [printed]
      have hφ0 : φ (1 - (r : ℤ)) = 0 := rfl
      have hN0 : ∀ s, N *ᵥ φ s = 0 := fun s ↦ by simp [φ, N]
      simp only [hφ0, hN0, Matrix.mulVec_zero, deltaInt_zero, add_zero, zero_add]
      rw [deltaInt_of_lt (by omega : (0 : ℤ) < 1),
        show Finset.Ico (0 : ℤ) 1 = {0} by decide, Finset.sum_singleton,
        show (0 : ℤ) - (r : ℤ) - 0 = -(r : ℤ) by omega,
        discreteDPML_at_neg_r, Matrix.one_mulVec]
      ext i; simp [f]
    rw [hp0]
    intro h0
    have h00 := congrFun h0 0
    simp [φ] at h00

end DeltaAnalogue

section IntegerOrderSpecialization

open scoped Matrix Matrix.Norms.Operator

private lemma P_bound_spec {r : ℕ} (hr : 0 < r) {k : ℤ} :
    let P : ℕ := max 1 ((k - 1).toNat / r + 1)
    1 ≤ P ∧ k ≤ (P : ℤ) * (r : ℤ) := by
  intro P
  refine ⟨le_max_left _ _, ?_⟩
  have hle1 : (k - 1).toNat / r + 1 ≤ P := le_max_right _ _
  have hmul : (((k - 1).toNat / r + 1 : ℕ) : ℤ) * (r : ℤ) ≤ (P : ℤ) * (r : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right r hle1
  have hgt : (k - 1).toNat < ((k - 1).toNat / r + 1) * r := by
    rw [Nat.add_mul, one_mul, mul_comm ((k - 1).toNat / r) r]
    have hdm := Nat.div_add_mod (k - 1).toNat r
    have hmod := Nat.mod_lt (k - 1).toNat hr
    omega
  rcases le_or_gt k 1 with hk1 | hk1
  · have h1 : (1 : ℕ) ≤ P := le_max_left _ _
    have hr1 : (1 : ℤ) ≤ (P : ℤ) * (r : ℤ) := by exact_mod_cast Nat.mul_pos h1 hr
    omega
  · have hk_eq : ((k - 1).toNat : ℤ) = k - 1 := by omega
    have hgtZ : ((k - 1).toNat : ℤ) < (((k - 1).toNat / r + 1 : ℕ) : ℤ) * (r : ℤ) := by
      exact_mod_cast hgt
    omega

/-- At integer order `α = 1`, `DiscreteFractional.nablaRLDiff x₀ 1 y x` coincides with the first
backward difference `backwardDiff 1 y x = y x - y (x - 1)` for every
`x ∈ discreteRay (x₀ + 2)`. -/
theorem nablaRLDiff_one_eq_backwardDiff (x₀ : ℝ) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ DiscreteFractional.discreteRay (x₀ + 2)) :
    DiscreteFractional.nablaRLDiff x₀ 1 y x = backwardDiff (1 : ℝ) y x := by
  have hfl : Nat.floor (1 : ℝ) + 1 = 2 := by rw [Nat.floor_one]
  rw [DiscreteFractional.nablaRLDiff_def]
  dsimp only
  rw [hfl, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
  have hfun : DiscreteFractional.nablaFracSum x₀ 1 y =
      fun z ↦ DiscreteFractional.raySum (x₀ + 1) z y :=
    funext fun z ↦ DiscreteFractional.nablaFracSum_one x₀ y z
  rw [hfun, Function.iterate_succ_apply, Function.iterate_one, backwardDiff_apply]
  have hx1 : x ∈ DiscreteFractional.discreteRay (x₀ + 1) := by
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hx
    exact ⟨m + 1, by push_cast; ring⟩
  have hxm1 : x - 1 ∈ DiscreteFractional.discreteRay (x₀ + 1) := by
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hx
    exact ⟨m, by ring⟩
  rw [DiscreteFractional.backwardDiff_raySum_eq_self hx1 y,
    DiscreteFractional.backwardDiff_raySum_eq_self hxm1 y, ← backwardDiff_apply]

/-- Boundary-step evaluation at `x₀ + 1`: `nablaRLDiff x₀ 1 y (x₀ + 1) = y (x₀ + 1)`. -/
theorem nablaRLDiff_one_succ (x₀ : ℝ) (y : ℝ → ℝ) :
    DiscreteFractional.nablaRLDiff x₀ 1 y (x₀ + 1) = y (x₀ + 1) := by
  have hfl : Nat.floor (1 : ℝ) + 1 = 2 := by rw [Nat.floor_one]
  rw [DiscreteFractional.nablaRLDiff_def]
  dsimp only
  rw [hfl, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
  have hfun : DiscreteFractional.nablaFracSum x₀ 1 y =
      fun z ↦ DiscreteFractional.raySum (x₀ + 1) z y :=
    funext fun z ↦ DiscreteFractional.nablaFracSum_one x₀ y z
  rw [hfun, Function.iterate_succ_apply, Function.iterate_one, backwardDiff_apply,
    backwardDiff_apply, backwardDiff_apply, DiscreteFractional.raySum_self,
    DiscreteFractional.raySum_of_lt (by linarith), DiscreteFractional.raySum_of_lt (by linarith),
    sub_zero, sub_zero, sub_zero]

/-- Backward difference identity for natural-order Taylor monomials: for all `m : ℕ` and
`k, a : ℤ`,
`taylorMonomial (m + 1 : ℕ) k a - taylorMonomial (m + 1 : ℕ) (k - 1) a = taylorMonomial m k a`. -/
theorem taylorMonomial_natCast_sub_pred (m : ℕ) (k a : ℤ) :
    taylorMonomial ((m + 1 : ℕ) : ℝ) k a - taylorMonomial ((m + 1 : ℕ) : ℝ) (k - 1) a =
      taylorMonomial (m : ℝ) k a := by
  have hΓm1 : Real.Gamma ((m + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓm2 : Real.Gamma ((m + 2 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rcases lt_trichotomy k (a + 1) with hlt | rfl | hgt
  · have hk1 : k ≤ a := by omega
    have hk2 : k - 1 ≤ a := by omega
    rw [taylorMonomial_of_le _ hk1, taylorMonomial_of_le _ hk2, taylorMonomial_of_le _ hk1,
      sub_zero]
  · have hΓ1 : Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓ0 : Real.Gamma ((m : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [taylorMonomial_succ_self hΓ1 a,
      taylorMonomial_of_le _ (by omega : a + 1 - 1 ≤ a),
      taylorMonomial_succ_self hΓ0 a, sub_zero]
  · have hk_a : a < k := by omega
    have hk1_a : a < k - 1 := by omega
    set n : ℕ := (k - 1 - a - 1).toNat
    have hn_succ : (k - a - 1).toNat = n + 1 := by omega
    have h1 : taylorMonomial ((m + 1 : ℕ) : ℝ) k a =
        DiscreteFractional.cesaroKernel ((m + 2 : ℕ) : ℝ) (n + 1) := by
      have hm_eq : ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hm_eq, taylorMonomial_eq_cesaroKernel_of_lt hΓm2 hk_a, hn_succ]
    have h2 : taylorMonomial ((m + 1 : ℕ) : ℝ) (k - 1) a =
        DiscreteFractional.cesaroKernel ((m + 2 : ℕ) : ℝ) n := by
      have hm_eq : ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hm_eq, taylorMonomial_eq_cesaroKernel_of_lt hΓm2 hk1_a]
    have h3 : taylorMonomial (m : ℝ) k a =
        DiscreteFractional.cesaroKernel ((m + 1 : ℕ) : ℝ) (n + 1) := by
      have hm_eq : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hm_eq, taylorMonomial_eq_cesaroKernel_of_lt hΓm1 hk_a, hn_succ]
    have hpas := DiscreteFractional.cesaroKernel_succ_succ ((m + 1 : ℕ) : ℝ) n
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at hpas
    rw [h1, h2, h3]
    linarith

/-- Right-multiplication recurrence for `perturbMatrix`: `perturbMatrix M N (i + 2) j =
perturbMatrix M N (i + 1) j * M + perturbMatrix M N (i + 1) (j - 1) * N`. -/
theorem perturbMatrix_succ_succ_right {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (i : ℕ) (j : ℤ),
      perturbMatrix M N (i + 2) j =
        perturbMatrix M N (i + 1) j * M + perturbMatrix M N (i + 1) (j - 1) * N
  | 0, j => by
    rw [perturbMatrix_def_succ_succ]
    change M * perturbMatrix M N 1 j + N * perturbMatrix M N 1 (j - 1) =
      perturbMatrix M N 1 j * M + perturbMatrix M N 1 (j - 1) * N
    by_cases hj0 : j = 0
    · subst hj0
      rw [perturbMatrix_one_zero, perturbMatrix_one_of_ne_zero M N (by omega),
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [perturbMatrix_one_of_ne_zero M N hj0, show (1 : ℤ) - 1 = 0 by rfl,
          perturbMatrix_one_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul]
      · rw [perturbMatrix_one_of_ne_zero M N hj0,
          perturbMatrix_one_of_ne_zero M N (by omega : j - 1 ≠ 0),
          Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  | i + 1, j => by
    have hR1 := perturbMatrix_succ_succ_right M N i j
    have hR2 := perturbMatrix_succ_succ_right M N i (j - 1)
    have hL1 := perturbMatrix_def_succ_succ M N i j
    have hL2 := perturbMatrix_def_succ_succ M N i (j - 1)
    rw [perturbMatrix_def_succ_succ]
    change M * perturbMatrix M N (i + 2) j + N * perturbMatrix M N (i + 2) (j - 1) =
      perturbMatrix M N (i + 2) j * M + perturbMatrix M N (i + 2) (j - 1) * N
    conv_lhs => rw [hR1, hR2]
    conv_rhs => rw [hL1, hL2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel

/-- Left first-order fundamental difference equation for `discreteDPMLTrunc M N 1 1 r` on
`2 - r ≤ k`:
`discreteDPMLTrunc M N 1 1 r k - discreteDPMLTrunc M N 1 1 r (k - 1) =
  M * discreteDPMLTrunc M N 1 1 r k + N * discreteDPMLTrunc M N 1 1 r (k - r)`. -/
theorem discreteDPMLTrunc_one_one_fundamental_left {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {r : ℕ} (hr : 0 < r)
    {k : ℤ} (hk : 2 - (r : ℤ) ≤ k) :
    discreteDPMLTrunc M N 1 1 r k - discreteDPMLTrunc M N 1 1 r (k - 1) =
      M * discreteDPMLTrunc M N 1 1 r k + N * discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) := by
  let P : ℕ := max 1 ((k - 1).toNat / r + 1)
  have hP1 : 1 ≤ P := (P_bound_spec hr (k := k)).1
  have hk_le : k ≤ (P : ℤ) * (r : ℤ) := (P_bound_spec hr (k := k)).2
  have hk1_le : k - 1 ≤ (P : ℤ) * (r : ℤ) := by omega
  let A : ℤ → ℕ → Matrix (Fin n) (Fin n) ℝ := fun s i ↦
    ∑ j ∈ Finset.range (P + 1),
      taylorMonomial (i : ℝ) s (((j : ℤ) - 1) * (r : ℤ)) • perturbMatrix M N (i + 1) (j : ℤ)
  have hsumA : ∀ s : ℤ, Summable (A s) := fun s ↦ by
    simpa [A, one_mul, add_sub_cancel_right] using
      summable_discreteDPML_summand N hM zero_le_one zero_lt_one P r s
  have hD_eq : ∀ s ≤ (P : ℤ) * (r : ℤ), discreteDPMLTrunc M N 1 1 r s = ∑' i : ℕ, A s i :=
    fun s hs ↦ by
      simpa [A, one_mul, add_sub_cancel_right] using
        discreteDPMLTrunc_eq_tsum_sum_range M N 1 1 r hs
  have hA0 : A k 0 - A (k - 1) 0 = 0 := by
    have h0 : ∀ s, A s 0 =
        taylorMonomial (0 : ℝ) s (-(r : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun s ↦ by
      dsimp only [A]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [perturbMatrix_one_of_ne_zero M N (by omega), smul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ P)) h0
    rw [h0 k, h0 (k - 1), taylorMonomial_zero_of_lt (by omega : -(r : ℤ) < k),
      taylorMonomial_zero_of_lt (by omega : -(r : ℤ) < k - 1), sub_self]
  let Bprev : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦
    ∑ l ∈ Finset.range P,
      taylorMonomial (m : ℝ) (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (m + 1) (l : ℤ)
  have hsumB : Summable Bprev := by
    have hPr : P = (P - 1) + 1 := by omega
    refine (summable_discreteDPML_summand N hM zero_le_one zero_lt_one (P - 1) r
      (k - (r : ℤ))).congr fun m ↦ ?_
    dsimp only [Bprev]
    rw [← hPr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_one]
  have hstep : ∀ m : ℕ, A k (m + 1) - A (k - 1) (m + 1) = M * A k m + N * Bprev m := by
    intro m
    dsimp only [A]
    rw [← Finset.sum_sub_distrib]
    have hterm :
        ∑ j ∈ Finset.range (P + 1),
            (taylorMonomial ((m + 1 : ℕ) : ℝ) k (((j : ℤ) - 1) * (r : ℤ)) •
                perturbMatrix M N (m + 1 + 1) (j : ℤ) -
              taylorMonomial ((m + 1 : ℕ) : ℝ) (k - 1) (((j : ℤ) - 1) * (r : ℤ)) •
                perturbMatrix M N (m + 1 + 1) (j : ℤ)) =
          ∑ j ∈ Finset.range (P + 1),
            taylorMonomial (m : ℝ) k (((j : ℤ) - 1) * (r : ℤ)) •
              (M * perturbMatrix M N (m + 1) (j : ℤ) +
                N * perturbMatrix M N (m + 1) ((j : ℤ) - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul, taylorMonomial_natCast_sub_pred m k (((j : ℤ) - 1) * (r : ℤ)),
        perturbMatrix_def_succ_succ]
    rw [hterm]
    simp_rw [smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero,
      perturbMatrix_neg M N (m + 1) (by omega), smul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcast : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
    have harg : (l : ℤ) * (r : ℤ) = (((l : ℤ) - 1) * (r : ℤ)) + (r : ℤ) := by ring
    have hshift := taylorMonomial_shift (m : ℝ) (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) (r : ℤ)
    rw [sub_add_cancel, ← harg] at hshift
    rw [hcast, hshift]
  have hD_prev : discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) = ∑' m : ℕ, Bprev m := by
    have hk_r_le : k - (r : ℤ) ≤ ((P - 1 : ℕ) : ℤ) * (r : ℤ) := by
      rw [Int.ofNat_sub hP1]; push_cast; linarith
    simpa [Bprev, Nat.sub_add_cancel hP1, mul_one, add_sub_cancel_right] using
      discreteDPMLTrunc_eq_tsum_sum_range M N 1 1 r hk_r_le
  rw [hD_eq k hk_le, hD_eq (k - 1) hk1_le, ← (hsumA k).tsum_sub (hsumA (k - 1)),
    ((hsumA k).sub (hsumA (k - 1))).tsum_eq_zero_add, hA0, zero_add,
    show (fun m : ℕ ↦ A k (m + 1) - A (k - 1) (m + 1)) = fun m ↦ M * A k m + N * Bprev m from
      funext hstep,
    Summable.tsum_add ((hsumA k).mul_left M) (hsumB.mul_left N),
    (hsumA k).tsum_mul_left M, hsumB.tsum_mul_left N, ← hD_eq k hk_le, ← hD_prev]

/-- Right first-order fundamental difference equation for `discreteDPMLTrunc M N 1 1 r` on
`2 - r ≤ k`:
`discreteDPMLTrunc M N 1 1 r k - discreteDPMLTrunc M N 1 1 r (k - 1) =
  discreteDPMLTrunc M N 1 1 r k * M + discreteDPMLTrunc M N 1 1 r (k - r) * N`. -/
theorem discreteDPMLTrunc_one_one_fundamental_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {r : ℕ} (hr : 0 < r)
    {k : ℤ} (hk : 2 - (r : ℤ) ≤ k) :
    discreteDPMLTrunc M N 1 1 r k - discreteDPMLTrunc M N 1 1 r (k - 1) =
      discreteDPMLTrunc M N 1 1 r k * M + discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) * N := by
  let P : ℕ := max 1 ((k - 1).toNat / r + 1)
  have hP1 : 1 ≤ P := (P_bound_spec hr (k := k)).1
  have hk_le : k ≤ (P : ℤ) * (r : ℤ) := (P_bound_spec hr (k := k)).2
  have hk1_le : k - 1 ≤ (P : ℤ) * (r : ℤ) := by omega
  let A : ℤ → ℕ → Matrix (Fin n) (Fin n) ℝ := fun s i ↦
    ∑ j ∈ Finset.range (P + 1),
      taylorMonomial (i : ℝ) s (((j : ℤ) - 1) * (r : ℤ)) • perturbMatrix M N (i + 1) (j : ℤ)
  have hsumA : ∀ s : ℤ, Summable (A s) := fun s ↦ by
    simpa [A, one_mul, add_sub_cancel_right] using
      summable_discreteDPML_summand N hM zero_le_one zero_lt_one P r s
  have hD_eq : ∀ s ≤ (P : ℤ) * (r : ℤ), discreteDPMLTrunc M N 1 1 r s = ∑' i : ℕ, A s i :=
    fun s hs ↦ by
      simpa [A, one_mul, add_sub_cancel_right] using
        discreteDPMLTrunc_eq_tsum_sum_range M N 1 1 r hs
  have hA0 : A k 0 - A (k - 1) 0 = 0 := by
    have h0 : ∀ s, A s 0 =
        taylorMonomial (0 : ℝ) s (-(r : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun s ↦ by
      dsimp only [A]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [perturbMatrix_one_of_ne_zero M N (by omega), smul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ P)) h0
    rw [h0 k, h0 (k - 1), taylorMonomial_zero_of_lt (by omega : -(r : ℤ) < k),
      taylorMonomial_zero_of_lt (by omega : -(r : ℤ) < k - 1), sub_self]
  let Bprev : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦
    ∑ l ∈ Finset.range P,
      taylorMonomial (m : ℝ) (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (m + 1) (l : ℤ)
  have hsumB : Summable Bprev := by
    have hPr : P = (P - 1) + 1 := by omega
    refine (summable_discreteDPML_summand N hM zero_le_one zero_lt_one (P - 1) r
      (k - (r : ℤ))).congr fun m ↦ ?_
    dsimp only [Bprev]
    rw [← hPr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_one]
  have hstep : ∀ m : ℕ, A k (m + 1) - A (k - 1) (m + 1) = A k m * M + Bprev m * N := by
    intro m
    dsimp only [A]
    rw [← Finset.sum_sub_distrib]
    have hterm :
        ∑ j ∈ Finset.range (P + 1),
            (taylorMonomial ((m + 1 : ℕ) : ℝ) k (((j : ℤ) - 1) * (r : ℤ)) •
                perturbMatrix M N (m + 1 + 1) (j : ℤ) -
              taylorMonomial ((m + 1 : ℕ) : ℝ) (k - 1) (((j : ℤ) - 1) * (r : ℤ)) •
                perturbMatrix M N (m + 1 + 1) (j : ℤ)) =
          ∑ j ∈ Finset.range (P + 1),
            taylorMonomial (m : ℝ) k (((j : ℤ) - 1) * (r : ℤ)) •
              (perturbMatrix M N (m + 1) (j : ℤ) * M +
                perturbMatrix M N (m + 1) ((j : ℤ) - 1) * N) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul, taylorMonomial_natCast_sub_pred m k (((j : ℤ) - 1) * (r : ℤ)),
        perturbMatrix_succ_succ_right]
    rw [hterm]
    simp_rw [smul_add, Finset.sum_add_distrib, ← smul_mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero,
      perturbMatrix_neg M N (m + 1) (by omega), smul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcast : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
    have harg : (l : ℤ) * (r : ℤ) = (((l : ℤ) - 1) * (r : ℤ)) + (r : ℤ) := by ring
    have hshift := taylorMonomial_shift (m : ℝ) (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) (r : ℤ)
    rw [sub_add_cancel, ← harg] at hshift
    rw [hcast, hshift]
  have hD_prev : discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) = ∑' m : ℕ, Bprev m := by
    have hk_r_le : k - (r : ℤ) ≤ ((P - 1 : ℕ) : ℤ) * (r : ℤ) := by
      rw [Int.ofNat_sub hP1]; push_cast; linarith
    simpa [Bprev, Nat.sub_add_cancel hP1, mul_one, add_sub_cancel_right] using
      discreteDPMLTrunc_eq_tsum_sum_range M N 1 1 r hk_r_le
  rw [hD_eq k hk_le, hD_eq (k - 1) hk1_le, ← (hsumA k).tsum_sub (hsumA (k - 1)),
    ((hsumA k).sub (hsumA (k - 1))).tsum_eq_zero_add, hA0, zero_add,
    show (fun m : ℕ ↦ A k (m + 1) - A (k - 1) (m + 1)) = fun m ↦ A k m * M + Bprev m * N from
      funext hstep,
    Summable.tsum_add ((hsumA k).mul_right M) (hsumB.mul_right N),
    (hsumA k).tsum_mul_right M, hsumB.tsum_mul_right N, ← hD_eq k hk_le, ← hD_prev]

/-- **Integer-order ($\alpha = \beta = 1$, $r = h + 1$) delayed difference solution** matching
Mahmudov (2020): for `gelfandRadius M < 1`, `0 < r` (with `h = r - 1`), `φ : ℤ → Fin n → ℝ`,
and `f : ℤ → Fin n → ℝ`, `discreteDelayedSystemSolutionOneOne` gives the explicit piecewise
variation-of-constants solution on `1 - r ≤ k`. -/
@[expose]
noncomputable def discreteDelayedSystemSolutionOneOne {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (φ f : ℤ → Fin n → ℝ) (k : ℤ) : Fin n → ℝ :=
  if k ≤ 0 then φ k
  else
    discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) *ᵥ φ 0 +
      (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
        discreteDPMLTrunc M N 1 1 r (k - 2 * (r : ℤ) + 1 - s) *ᵥ (N *ᵥ φ s)) +
      nablaInt 0 k (fun s ↦ discreteDPMLTrunc M N 1 1 r (k - (r : ℤ) - (s - 1)) *ᵥ f s)

/-- Definitional unfolding of `discreteDelayedSystemSolutionOneOne`. -/
theorem discreteDelayedSystemSolutionOneOne_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (φ f : ℤ → Fin n → ℝ) (k : ℤ) :
    discreteDelayedSystemSolutionOneOne M N r φ f k =
      if k ≤ 0 then φ k
      else
        discreteDPMLTrunc M N 1 1 r (k - (r : ℤ)) *ᵥ φ 0 +
          (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
            discreteDPMLTrunc M N 1 1 r (k - 2 * (r : ℤ) + 1 - s) *ᵥ (N *ᵥ φ s)) +
          nablaInt 0 k (fun s ↦ discreteDPMLTrunc M N 1 1 r (k - (r : ℤ) - (s - 1)) *ᵥ f s) :=
  rfl

/-- Initial-history property of `discreteDelayedSystemSolutionOneOne` for `k ≤ 0`. -/
theorem discreteDelayedSystem_one_one_initial {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (φ f : ℤ → Fin n → ℝ) {k : ℤ} (hk : k ≤ 0) :
    discreteDelayedSystemSolutionOneOne M N r φ f k = φ k := by
  simp [discreteDelayedSystemSolutionOneOne_def, hk]

private lemma discreteDPMLTrunc_one_one_sub_mul_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {r : ℕ} (hr : 0 < r) (u : ℤ) :
    discreteDPMLTrunc M N 1 1 r u * (1 - M) - discreteDPMLTrunc M N 1 1 r (u - 1) =
      discreteDPMLTrunc M N 1 1 r (u - (r : ℤ)) * N +
        if u = 1 - (r : ℤ) then (1 : Matrix (Fin n) (Fin n) ℝ) else 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  rcases lt_trichotomy u (1 - (r : ℤ)) with hlt | rfl | hgt
  · rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega),
      discreteDPMLTrunc_of_le M N 1 1 r (by omega),
      discreteDPMLTrunc_of_le M N 1 1 r (by omega)]
    simp [show u ≠ 1 - (r : ℤ) by omega]
  · rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - 1 ≤ -(r : ℤ)),
      discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - (r : ℤ) ≤ -(r : ℤ)),
      Matrix.zero_mul, zero_add, sub_zero]
    simp only [↓reduceIte]
    have hinv := discreteDPMLTrunc_succ_neg_r_mul_one_sub N hM zero_le_one zero_lt_one hr
    rw [Matrix.mul_sub, Matrix.mul_one] at hinv
    exact hinv
  · simp only [show u ≠ 1 - (r : ℤ) by omega, ↓reduceIte, add_zero]
    have hfun := discreteDPMLTrunc_one_one_fundamental_right N hM hr (by omega : 2 - (r : ℤ) ≤ u)
    have : discreteDPMLTrunc M N 1 1 r u - discreteDPMLTrunc M N 1 1 r u * M -
        discreteDPMLTrunc M N 1 1 r (u - 1) =
        (discreteDPMLTrunc M N 1 1 r u - discreteDPMLTrunc M N 1 1 r (u - 1)) -
          discreteDPMLTrunc M N 1 1 r u * M := by abel
    rw [this, hfun]
    abel

/-- **Summation-by-parts equivalence** on `1 - r ≤ k` transforming the general-solution structure
evaluated at `α = 1` (with backward difference `φ s - φ (s - 1)` on `s ∈ [2 - r, 0]`) into
`discreteDelayedSystemSolutionOneOne`. -/
theorem discreteDelayedSystem_one_one_formula {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {r : ℕ} (hr : 0 < r)
    (φ f : ℤ → Fin n → ℝ) {k : ℤ} (hk : 1 - (r : ℤ) ≤ k) :
    discreteDPMLTrunc M N 1 1 r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc M N 1 1 r (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) +
        nablaInt 0 k (fun s ↦ discreteDPMLTrunc M N 1 1 r (k - (r : ℤ) - (s - 1)) *ᵥ f s) =
      discreteDelayedSystemSolutionOneOne M N r φ f k := by
  let D : ℤ → Matrix (Fin n) (Fin n) ℝ := discreteDPMLTrunc M N 1 1 r
  let C : ℤ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    if s = 0 then D (k - (r : ℤ) + 1) * (1 - M) else
      D (k - (r : ℤ) - s + 1) * (1 - M) - D (k - (r : ℤ) - s)
  have hsum_by_parts :
      D k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
          (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            D (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) =
        ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, C s *ᵥ φ s := by
    have hD_shift_eq : D k = D (k - (r : ℤ) - (1 - (r : ℤ)) + 1) := by congr 1; ring
    have hsplit_s :
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            D (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) =
          (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, (D (k - (r : ℤ) - s + 1) * (1 - M)) *ᵥ φ s) -
            (∑ s ∈ Finset.Icc (1 - (r : ℤ)) (-1), D (k - (r : ℤ) - s) *ᵥ φ s) := by
      have hterm :
          ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
              D (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s) =
            (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, (D (k - (r : ℤ) - s + 1) * (1 - M)) *ᵥ φ s) -
              (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, D (k - (r : ℤ) - (s - 1)) *ᵥ φ (s - 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mul_sub, Matrix.mul_one,
          Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
        simp only [show k - (r : ℤ) - (s - 1) = k - (r : ℤ) - s + 1 by ring]
        abel
      have hshift :
          (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, D (k - (r : ℤ) - (s - 1)) *ᵥ φ (s - 1)) =
            ∑ s ∈ Finset.Icc (1 - (r : ℤ)) (-1), D (k - (r : ℤ) - s) *ᵥ φ s := by
        refine Finset.sum_bij' (fun s _ ↦ s - 1) (fun s _ ↦ s + 1)
          (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
          (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun s _ ↦ by ring_nf)
      rw [hterm, hshift]
    rw [hsplit_s, Matrix.mulVec_mulVec]
    rcases eq_or_ne r 1 with rfl | hr_ne1
    · have h1 : Finset.Icc (2 - (1 : ℤ)) 0 = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc (1 - (1 : ℤ)) (-1) = ∅ := Finset.Icc_eq_empty (by omega)
      have h3 : Finset.Icc (1 - (1 : ℤ)) 0 = {0} := by decide
      simp only [Nat.cast_one] at h1 h2 h3 ⊢
      rw [h1, h2, h3, Finset.sum_empty, Finset.sum_empty, Finset.sum_singleton, sub_zero, add_zero]
      simp [C, show k - 1 + 1 = k by ring]
    · have hIcc0 : Finset.Icc (1 - (r : ℤ)) 0 = insert 0 (Finset.Icc (1 - (r : ℤ)) (-1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc1 :
          Finset.Icc (1 - (r : ℤ)) 0 = insert (1 - (r : ℤ)) (Finset.Icc (2 - (r : ℤ)) 0) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hA :
          (D k * (1 - M)) *ᵥ φ (1 - (r : ℤ)) +
              ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, (D (k - (r : ℤ) - s + 1) * (1 - M)) *ᵥ φ s =
            ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, (D (k - (r : ℤ) - s + 1) * (1 - M)) *ᵥ φ s := by
        rw [hIcc1, Finset.sum_insert (by simp), hD_shift_eq]
      have hB :
          ∑ s ∈ Finset.Icc (1 - (r : ℤ)) (-1), D (k - (r : ℤ) - s) *ᵥ φ s =
            ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
              (if s = 0 then (0 : Matrix (Fin n) (Fin n) ℝ) else D (k - (r : ℤ) - s)) *ᵥ φ s := by
        rw [hIcc0, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, Matrix.zero_mulVec, zero_add]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_Icc] at hs
        simp only [show s ≠ 0 by omega, ↓reduceIte]
      have hAB :
          (D k * (1 - M)) *ᵥ φ (1 - (r : ℤ)) +
              ((∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0, (D (k - (r : ℤ) - s + 1) * (1 - M)) *ᵥ φ s) -
                ∑ s ∈ Finset.Icc (1 - (r : ℤ)) (-1), D (k - (r : ℤ) - s) *ᵥ φ s) =
            ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, C s *ᵥ φ s := by
        rw [← add_sub_assoc, hA, hB, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [C]
        rw [← Matrix.sub_mulVec]
        split_ifs with hs0
        · subst hs0; simp
        · rfl
      exact hAB
  have hC_eval : ∀ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
      C s =
        (if s = k then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) +
          (if 1 ≤ k ∧ s = 0 then D (k - (r : ℤ)) else 0) +
          (if 1 ≤ k then D (k - 2 * (r : ℤ) + 1 - s) * N else 0) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    have hu_eq : k - (r : ℤ) - s + 1 - (r : ℤ) = k - 2 * (r : ℤ) + 1 - s := by ring
    have hu_pred : k - (r : ℤ) - s + 1 - 1 = k - (r : ℤ) - s := by ring
    have hu_neg : k - (r : ℤ) - s + 1 = 1 - (r : ℤ) ↔ s = k := by omega
    by_cases hs0 : s = 0
    · subst hs0
      dsimp only [C]
      simp only [↓reduceIte]
      have hid := discreteDPMLTrunc_one_one_sub_mul_right N hM hr (k - (r : ℤ) + 1)
      change D (k - (r : ℤ) + 1) * (1 - M) - D (k - (r : ℤ) + 1 - 1) =
          D (k - (r : ℤ) + 1 - (r : ℤ)) * N +
            (if k - (r : ℤ) + 1 = 1 - (r : ℤ) then (1 : Matrix (Fin n) (Fin n) ℝ) else 0)
        at hid
      rw [show k - (r : ℤ) + 1 - 1 = k - (r : ℤ) by ring,
        show k - (r : ℤ) + 1 - (r : ℤ) = k - 2 * (r : ℤ) + 1 by ring] at hid
      rcases lt_trichotomy k 0 with hk0 | rfl | hkpos
      · have hne : (0 : ℤ) ≠ k := by omega
        have hne_u : k - (r : ℤ) + 1 ≠ 1 - (r : ℤ) := by omega
        have hnot1 : ¬ 1 ≤ k := by omega
        simp only [hne_u, ↓reduceIte, add_zero] at hid
        simp only [hne, hnot1, false_and, ↓reduceIte, add_zero]
        have hD1 : D (k - (r : ℤ)) = 0 := discreteDPMLTrunc_of_le M N 1 1 r (by omega)
        have hD2 : D (k - 2 * (r : ℤ) + 1) = 0 :=
          discreteDPMLTrunc_of_le M N 1 1 r (by omega)
        rw [hD1, sub_zero, hD2, Matrix.zero_mul] at hid
        exact hid
      · have heq_u : (0 : ℤ) - (r : ℤ) + 1 = 1 - (r : ℤ) := by ring
        have hnot1 : ¬ (1 : ℤ) ≤ 0 := by omega
        simp only [heq_u, ↓reduceIte, hnot1, false_and, add_zero] at hid ⊢
        have hD1 : D ((0 : ℤ) - (r : ℤ)) = 0 := discreteDPMLTrunc_of_le M N 1 1 r (by omega)
        have hD2 : D ((0 : ℤ) - 2 * (r : ℤ) + 1) = 0 :=
          discreteDPMLTrunc_of_le M N 1 1 r (by omega)
        rw [hD1, sub_zero, hD2, Matrix.zero_mul, zero_add] at hid
        exact hid
      · have hne : (0 : ℤ) ≠ k := by omega
        have hne_u : k - (r : ℤ) + 1 ≠ 1 - (r : ℤ) := by omega
        have h1le : 1 ≤ k := hkpos
        simp only [hne_u, ↓reduceIte, add_zero] at hid
        simp only [hne, h1le, and_self, ↓reduceIte, zero_add]
        have h1 : D (k - (r : ℤ) + 1) * (1 - M) =
            (D (k - (r : ℤ) + 1) * (1 - M) - D (k - (r : ℤ))) + D (k - (r : ℤ)) := by abel
        rw [h1, hid, sub_zero, add_comm]
    · dsimp only [C]
      simp only [hs0, ↓reduceIte]
      have hid := discreteDPMLTrunc_one_one_sub_mul_right N hM hr (k - (r : ℤ) - s + 1)
      rw [hu_pred, hu_eq] at hid
      rcases le_or_gt k 0 with hk0 | hkpos
      · have hnot1 : ¬ 1 ≤ k := by omega
        simp only [hnot1, and_false, ↓reduceIte, add_zero]
        have hD0 : D (k - 2 * (r : ℤ) + 1 - s) = 0 :=
          discreteDPMLTrunc_of_le M N 1 1 r (by omega)
        change D (k - (r : ℤ) - s + 1) * (1 - M) - D (k - (r : ℤ) - s) =
          D (k - 2 * (r : ℤ) + 1 - s) * N + if k - (r : ℤ) - s + 1 = 1 - (r : ℤ) then 1 else 0
          at hid
        rw [hD0, Matrix.zero_mul, zero_add] at hid
        by_cases hsk : s = k
        · subst hsk
          have hu_eq1 : s - (r : ℤ) - s + 1 = 1 - (r : ℤ) := by ring
          simp only [↓reduceIte, hu_eq1] at hid ⊢
          exact hid
        · have hu_ne1 : k - (r : ℤ) - s + 1 ≠ 1 - (r : ℤ) := fun h ↦ hsk (hu_neg.mp h)
          simp only [hsk, hu_ne1, ↓reduceIte] at hid ⊢
          exact hid
      · have h1le : 1 ≤ k := hkpos
        have hsk : s ≠ k := by omega
        have hu_ne1 : k - (r : ℤ) - s + 1 ≠ 1 - (r : ℤ) := by omega
        simp only [hu_ne1, ↓reduceIte, add_zero] at hid
        simp only [hsk, and_false, h1le, ↓reduceIte, zero_add]
        exact hid
  rw [hsum_by_parts, discreteDelayedSystemSolutionOneOne_def]
  have hsum_eval :
      (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, C s *ᵥ φ s) =
        if k ≤ 0 then φ k
        else D (k - (r : ℤ)) *ᵥ φ 0 +
          ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, D (k - 2 * (r : ℤ) + 1 - s) *ᵥ (N *ᵥ φ s) := by
    have hrew :
        (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, C s *ᵥ φ s) =
          (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
            (if s = k then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) *ᵥ φ s) +
          (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
            (if 1 ≤ k ∧ s = 0 then D (k - (r : ℤ)) else 0) *ᵥ φ s) +
          (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
            (if 1 ≤ k then D (k - 2 * (r : ℤ) + 1 - s) * N else 0) *ᵥ φ s) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hC_eval s hs, Matrix.add_mulVec, Matrix.add_mulVec]
    rw [hrew]
    rcases le_or_gt k 0 with hk0 | hkpos
    · simp only [hk0, ↓reduceIte]
      have h1 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if s = k then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) *ᵥ φ s) = φ k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro s _ hsk; simp [hsk]
        · intro hk_not; exfalso; exact hk_not (Finset.mem_Icc.mpr ⟨hk, hk0⟩)
      have h2 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if 1 ≤ k ∧ s = 0 then D (k - (r : ℤ)) else 0) *ᵥ φ s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [show ¬ (1 ≤ k ∧ s = 0) by omega]
      have h3 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if 1 ≤ k then D (k - 2 * (r : ℤ) + 1 - s) * N else 0) *ᵥ φ s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [show ¬ (1 ≤ k) by omega]
      rw [h1, h2, h3, add_zero, add_zero]
    · have h1le : 1 ≤ k := hkpos
      simp only [show ¬ k ≤ 0 by omega, ↓reduceIte]
      have h1 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if s = k then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) *ᵥ φ s) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          simp only [Finset.mem_Icc] at hs
          simp [show s ≠ k by omega]
      have h2 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if 1 ≤ k ∧ s = 0 then D (k - (r : ℤ)) else 0) *ᵥ φ s) = D (k - (r : ℤ)) *ᵥ φ 0 := by
        rw [Finset.sum_eq_single 0]
        · simp [h1le]
        · intro s _ hs0; simp [hs0]
        · intro h0_not; exfalso; exact h0_not (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have h3 : (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
          (if 1 ≤ k then D (k - 2 * (r : ℤ) + 1 - s) * N else 0) *ᵥ φ s) =
          ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, D (k - 2 * (r : ℤ) + 1 - s) *ᵥ (N *ᵥ φ s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [h1le, Matrix.mulVec_mulVec]
      rw [h1, h2, h3, zero_add]
  rw [hsum_eval]
  rcases le_or_gt k 0 with hk0 | hkpos
  · have hnab : nablaInt 0 k (fun s ↦ D (k - (r : ℤ) - (s - 1)) *ᵥ f s) = 0 := by
      rcases eq_or_lt_of_le hk0 with rfl | hlt
      · simp
      · exact nablaInt_eq_zero_of_lt hlt fun s hs _ ↦ by
          change D (k - (r : ℤ) - (s - 1)) *ᵥ f s = 0
          dsimp only [D]
          rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega), Matrix.zero_mulVec]
    simp only [hk0, ↓reduceIte]
    change φ k + nablaInt 0 k (fun s ↦ D (k - (r : ℤ) - (s - 1)) *ᵥ f s) = φ k
    rw [hnab, add_zero]
  · simp only [show ¬ k ≤ 0 by omega, ↓reduceIte]
    rfl

/-- **Difference equation for `discreteDelayedSystemSolutionOneOne`** on `1 ≤ k` (Remark 27,
item 2; implicit backward-difference $\alpha = \beta = 1$ reduction of
`(\ref{sorkoknonhomogeneous2})`): `z k - z (k - 1) = M *ᵥ z k + N *ᵥ z (k - r) + f k`. -/
theorem discreteDelayedSystem_one_one_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {r : ℕ} (hr : 0 < r)
    (φ f : ℤ → Fin n → ℝ) {k : ℤ} (hk : 1 ≤ k) :
    discreteDelayedSystemSolutionOneOne M N r φ f k -
        discreteDelayedSystemSolutionOneOne M N r φ f (k - 1) =
      M *ᵥ discreteDelayedSystemSolutionOneOne M N r φ f k +
        N *ᵥ discreteDelayedSystemSolutionOneOne M N r φ f (k - (r : ℤ)) + f k := by
  let D : ℤ → Matrix (Fin n) (Fin n) ℝ := discreteDPMLTrunc M N 1 1 r
  let z : ℤ → Fin n → ℝ := discreteDelayedSystemSolutionOneOne M N r φ f
  have hz_eq : ∀ u : ℤ, 1 - (r : ℤ) ≤ u →
      z u = D u *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          D (u - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) +
        nablaInt 0 u (fun s ↦ D (u - (r : ℤ) - (s - 1)) *ᵥ f s) :=
    fun u hu ↦ (discreteDelayedSystem_one_one_formula N hM hr φ f hu).symm
  have hfund_step : ∀ (u : ℤ) (v : Fin n → ℝ), 1 - (r : ℤ) ≤ u →
      D u *ᵥ v - D (u - 1) *ᵥ v =
        M *ᵥ (D u *ᵥ v) + N *ᵥ (D (u - (r : ℤ)) *ᵥ v) +
          if u = 1 - (r : ℤ) then v else 0 := by
    intro u v hu
    rw [← Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rcases eq_or_lt_of_le hu with rfl | hgt
    · have hD1 : D (1 - (r : ℤ) - 1) = 0 :=
        discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - 1 ≤ -(r : ℤ))
      have hD2 : D (1 - (r : ℤ) - (r : ℤ)) = 0 :=
        discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - (r : ℤ) ≤ -(r : ℤ))
      rw [hD1, hD2, sub_zero, Matrix.mul_zero, Matrix.zero_mulVec, add_zero]
      simp only [↓reduceIte]
      have h1 : (1 - M) * D (1 - (r : ℤ)) = 1 :=
        one_sub_mul_discreteDPMLTrunc_succ_neg_r N hM zero_le_one zero_lt_one hr
      have h1' : D (1 - (r : ℤ)) - M * D (1 - (r : ℤ)) = 1 := by
        simpa [Matrix.sub_mul, Matrix.one_mul] using h1
      have h1'' : D (1 - (r : ℤ)) = M * D (1 - (r : ℤ)) + 1 := by
        rw [← h1']; abel
      conv_lhs => rw [h1'', Matrix.add_mulVec, Matrix.one_mulVec]
    · simp only [show u ≠ 1 - (r : ℤ) by omega, ↓reduceIte, add_zero]
      have hfun := discreteDPMLTrunc_one_one_fundamental_left N hM hr (by omega : 2 - (r : ℤ) ≤ u)
      change (D u - D (u - 1)) *ᵥ v = _
      rw [hfun, Matrix.add_mulVec]
  have hT1 :
      D k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) - D (k - 1) *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) =
        M *ᵥ (D k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ)))) +
          N *ᵥ (D (k - (r : ℤ)) *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ)))) := by
    have h := hfund_step k ((1 - M) *ᵥ φ (1 - (r : ℤ))) (by omega)
    simpa [show k ≠ 1 - (r : ℤ) by omega] using h
  have hT2 :
      (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          D (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) -
        (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) =
        M *ᵥ (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          D (k - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) +
        N *ᵥ (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ (φ s - φ (s - 1) - M *ᵥ φ s)) := by
    rw [← Finset.sum_sub_distrib, Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have h := hfund_step (k - (r : ℤ) - (s - 1)) (φ s - φ (s - 1) - M *ᵥ φ s) (by omega)
    simp only [show k - (r : ℤ) - (s - 1) ≠ 1 - (r : ℤ) by omega, ↓reduceIte, add_zero,
      show k - (r : ℤ) - (s - 1) - 1 = (k - 1) - (r : ℤ) - (s - 1) by ring,
      show k - (r : ℤ) - (s - 1) - (r : ℤ) = (k - (r : ℤ)) - (r : ℤ) - (s - 1) by ring] at h
    exact h
  have hT3 :
      nablaInt 0 k (fun s ↦ D (k - (r : ℤ) - (s - 1)) *ᵥ f s) -
          nablaInt 0 (k - 1) (fun s ↦ D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ f s) =
        M *ᵥ nablaInt 0 k (fun s ↦ D (k - (r : ℤ) - (s - 1)) *ᵥ f s) +
          N *ᵥ nablaInt 0 (k - (r : ℤ))
            (fun s ↦ D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s) + f k := by
    rw [nablaInt_of_le (by omega : (0 : ℤ) ≤ k)]
    have hk_pred :
        nablaInt 0 (k - 1) (fun s ↦ D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ f s) =
          ∑ s ∈ Finset.Icc 1 (k - 1), D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ f s :=
      nablaInt_of_le (by omega : (0 : ℤ) ≤ k - 1) _
    rw [hk_pred]
    have hIcc : Finset.Icc (0 + 1) k = insert k (Finset.Icc 1 (k - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_not : k ∉ Finset.Icc (1 : ℤ) (k - 1) := by simp
    have hk_self :
        D (k - (r : ℤ) - (k - 1)) *ᵥ f k = M *ᵥ (D (k - (r : ℤ) - (k - 1)) *ᵥ f k) + f k := by
      have h := hfund_step (k - (r : ℤ) - (k - 1)) (f k) (by omega)
      have hD1 : D (1 - (r : ℤ) - 1) = 0 :=
        discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - 1 ≤ -(r : ℤ))
      have hD2 : D (1 - (r : ℤ) - (r : ℤ)) = 0 :=
        discreteDPMLTrunc_of_le M N 1 1 r (by omega : 1 - (r : ℤ) - (r : ℤ) ≤ -(r : ℤ))
      simp only [show k - (r : ℤ) - (k - 1) = 1 - (r : ℤ) by ring, ↓reduceIte] at h ⊢
      rw [hD1, hD2, Matrix.zero_mulVec, Matrix.mulVec_zero, sub_zero, add_zero] at h
      exact h
    have htail_eq :
        (∑ s ∈ Finset.Icc 1 (k - 1),
            (D (k - (r : ℤ) - (s - 1)) *ᵥ f s - D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ f s)) =
          (∑ s ∈ Finset.Icc 1 (k - 1), M *ᵥ (D (k - (r : ℤ) - (s - 1)) *ᵥ f s)) +
            N *ᵥ nablaInt 0 (k - (r : ℤ))
              (fun s ↦ D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s) := by
      have hsum_step :
          (∑ s ∈ Finset.Icc 1 (k - 1),
              (D (k - (r : ℤ) - (s - 1)) *ᵥ f s - D ((k - 1) - (r : ℤ) - (s - 1)) *ᵥ f s)) =
            (∑ s ∈ Finset.Icc 1 (k - 1), M *ᵥ (D (k - (r : ℤ) - (s - 1)) *ᵥ f s)) +
              (∑ s ∈ Finset.Icc 1 (k - 1),
                N *ᵥ (D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_Icc] at hs
        have h := hfund_step (k - (r : ℤ) - (s - 1)) (f s) (by omega)
        simp only [show k - (r : ℤ) - (s - 1) ≠ 1 - (r : ℤ) by omega, ↓reduceIte, add_zero,
          show k - (r : ℤ) - (s - 1) - 1 = (k - 1) - (r : ℤ) - (s - 1) by ring,
          show k - (r : ℤ) - (s - 1) - (r : ℤ) = (k - (r : ℤ)) - (r : ℤ) - (s - 1) by ring] at h
        exact h
      rw [hsum_step]
      congr 1
      rw [← Matrix.mulVec_sum]
      rcases le_or_gt (k - (r : ℤ)) 0 with hle | hpos
      · have hnab : nablaInt 0 (k - (r : ℤ))
            (fun s ↦ D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s) = 0 := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq, nablaInt_self]
          · exact nablaInt_eq_zero_of_lt hlt fun s hs _ ↦ by
              change D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s = 0
              dsimp only [D]
              rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega), Matrix.zero_mulVec]
        rw [hnab]
        congr 1
        exact Finset.sum_eq_zero fun s hs ↦ by
          simp only [Finset.mem_Icc] at hs
          change D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s = 0
          dsimp only [D]
          rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega), Matrix.zero_mulVec]
      · rw [nablaInt_of_le hpos.le, show (0 : ℤ) + 1 = 1 by rfl]
        congr 1
        refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hsn ↦ ?_)).symm
        · simp only [Finset.mem_Icc] at hs ⊢; omega
        · simp only [Finset.mem_Icc] at hs hsn
          change D ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s = 0
          dsimp only [D]
          rw [discreteDPMLTrunc_of_le M N 1 1 r (by omega), Matrix.zero_mulVec]
    rw [hIcc, Finset.sum_insert hk_not, add_sub_assoc, ← Finset.sum_sub_distrib,
      Matrix.mulVec_add, Matrix.mulVec_sum, htail_eq]
    conv_lhs => rw [hk_self]
    abel
  change z k - z (k - 1) = M *ᵥ z k + N *ᵥ z (k - (r : ℤ)) + f k
  rw [hz_eq k (by omega), hz_eq (k - 1) (by omega), hz_eq (k - (r : ℤ)) (by omega)]
  have := congrArg₂ (· + ·) (congrArg₂ (· + ·) hT1 hT2) hT3
  simp only [Matrix.mulVec_add]
  abel_nf at this ⊢
  exact this

/-- **Commutative integer-order ($\alpha = \beta = 1$, $r = h + 1$) reduction** matching the
implicit backward-difference analogue of Dibl\'ik--Khusainov `[iek7, Theorem 3.5]` (Remark 27,
item 3): when `Commute M N` and `1 ≤ k`, every truncated kernel `discreteDPMLTrunc M N 1 1 r u`
inside `discreteDelayedSystemSolutionOneOne` expands by the binomial series
`discreteDPMLTrunc_comm`. -/
theorem discreteDelayedSystem_one_one_comm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Commute M N) (r : ℕ) (hr : 0 < r) (φ f : ℤ → Fin n → ℝ) {k : ℤ} (hk : 1 ≤ k) :
    let p : ℕ := blockIndex r k
    let K : ℤ → Matrix (Fin n) (Fin n) ℝ := fun u ↦
      ∑' i : ℕ, ∑ j ∈ Finset.range (p + 1),
        (taylorMonomial (i : ℝ) u (((j : ℤ) - 1) * (r : ℤ)) * (Nat.choose i j : ℝ)) •
          (M ^ (i - j) * N ^ j)
    discreteDelayedSystemSolutionOneOne M N r φ f k =
      K (k - (r : ℤ)) *ᵥ φ 0 +
        (∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0, K (k - 2 * (r : ℤ) + 1 - s) *ᵥ (N *ᵥ φ s)) +
        nablaInt 0 k (fun s ↦ K (k - (r : ℤ) - (s - 1)) *ᵥ f s) := by
  intro p K
  have hp_le : k ≤ (p : ℤ) * (r : ℤ) := (blockIndex_spec hr hk).2
  have hK_eq : ∀ u : ℤ, u ≤ (p : ℤ) * (r : ℤ) → discreteDPMLTrunc M N 1 1 r u = K u := by
    intro u hu
    simpa [K, mul_one, add_sub_cancel_right] using discreteDPMLTrunc_comm hcomm 1 1 r hu
  rw [discreteDelayedSystemSolutionOneOne_def]
  simp only [show ¬ k ≤ 0 by omega, ↓reduceIte]
  rw [hK_eq (k - (r : ℤ)) (by omega)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    rw [hK_eq (k - 2 * (r : ℤ) + 1 - s) (by omega)]
  · rw [nablaInt_of_le (by omega : (0 : ℤ) ≤ k), nablaInt_of_le (by omega : (0 : ℤ) ≤ k)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    rw [hK_eq (k - (r : ℤ) - (s - 1)) (by omega)]

end IntegerOrderSpecialization

end Papers.arxiv_2401_03299
