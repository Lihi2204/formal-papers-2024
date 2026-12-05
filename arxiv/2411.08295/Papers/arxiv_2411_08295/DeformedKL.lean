module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2411_08295.Defs

import PaperLib.Probability.MarkovChain.WeightedLp
import PaperLib.Probability.MonteCarlo.AnnealedImportance
import Mathlib.Analysis.Convex.Jensen

/-!
# Deformed KL Divergences, Pythagorean Identities, and Entropic Comparisons

Properties of the $Q$-left-deformed and $Q$-right-deformed KL divergences, $f$-divergence
generalizations, the KL-divergence Dobrushin coefficient, and entropic comparisons of Markov
samplers from Sections 2 and 3.1 of Choi–Hird–Wang (`arXiv:2411.08295`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.leftDeformedKLDiv_eq_zero_iff`,
  `Papers.arxiv_2411_08295.rightDeformedKLDiv_eq_zero_iff`,
  `Papers.arxiv_2411_08295.leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint`:
  Proposition 2.2 (`prop:deformKLprop`).
* `Papers.arxiv_2411_08295.leftDeformedKLDiv_pythagorean`,
  `Papers.arxiv_2411_08295.rightDeformedKLDiv_pythagorean`:
  Proposition 2.3 (`prop:basic`).
* `Papers.arxiv_2411_08295.weightedFDiv`, `Papers.arxiv_2411_08295.weightedFDiv_nonneg`,
  `Papers.arxiv_2411_08295.weightedFDiv_mul_log_eq_weightedKLDiv`:
  Remark 2.1 ($f$-divergence generalization).
* `Papers.arxiv_2411_08295.weightedKLDiv_mul_le`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_mul_le`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_convex_le`:
  data processing inequality, submultiplicativity, and convexity of $c_{KL}$.
* `Papers.arxiv_2411_08295.weightedKLDiv_eq_rightDeformedKLDiv`,
  `Papers.arxiv_2411_08295.weightedKLDiv_eq_leftDeformedKLDiv`:
  Proposition 3.1 (`prop:deformKLorigKL`).
* `Papers.arxiv_2411_08295.weightedKLDiv_stationaryProj_eq_all`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_eq_all`,
  `Papers.arxiv_2411_08295.trace_permutedMixture_eq`:
  Proposition 3.2 (`prop:converge`).
* `Papers.arxiv_2411_08295.weightedKLDiv_permutedMixture_stationaryProj_pythagorean`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_permutedMixture_le`:
  Proposition 3.3 (`prop:converge2`).
* `Papers.arxiv_2411_08295.weightedKLDiv_permutedMixture_eq_half_PQ_add_QPstar`:
  Remark 3.1.
* `Papers.arxiv_2411_08295.isLeast_weightedKLDiv_piQMix`,
  `Papers.arxiv_2411_08295.isLeast_klDobrushinCoeff_piQMix`:
  Corollary 3.1 (`cor:optimal1/2`).

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Proposition 2.2 (`prop:deformKLprop`, lines 193–211, proof lines 1597–1610).
* Proposition 2.3 (`prop:basic`, lines 221–227, proof lines 1611–1634).
* Remark 2.1 (lines 228–252).
* Definition 3.1 & properties of $c_{KL}$ (lines 307–318).
* Proposition 3.1 (`prop:deformKLorigKL`, lines 322–331, proof lines 1659–1674).
* Proposition 3.2 (`prop:converge`, lines 335–353, proof lines 1675–1687).
* Proposition 3.3 (`prop:converge2`, lines 357–368, proof lines 1688–1709).
* Remark 3.1 (lines 370–375).
* Corollary 3.1 (`cor:optimal1/2`, lines 390–396).
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal
open Finset Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section AuxiliaryLemmas

variable {S : Type*} [Fintype S]

/-- Finite log-sum inequality: for nonnegative weights `a, b` with `b i = 0 → a i = 0`,
`(∑ a) * log ((∑ a) / (∑ b)) ≤ ∑ a * log (a / b)`. -/
private theorem log_sum_ineq {ι : Type*} (t : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ t, 0 ≤ a i) (hb : ∀ i ∈ t, 0 ≤ b i)
    (hsupp : ∀ i ∈ t, b i = 0 → a i = 0) :
    (∑ i ∈ t, a i) * Real.log ((∑ i ∈ t, a i) / (∑ i ∈ t, b i)) ≤
      ∑ i ∈ t, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ t, a i
  set B := ∑ i ∈ t, b i
  have hA_nn : 0 ≤ A := sum_nonneg ha
  have hB_nn : 0 ≤ B := sum_nonneg hb
  by_cases hA0 : A = 0
  · have hai0 : ∀ i ∈ t, a i = 0 := (sum_eq_zero_iff_of_nonneg ha).mp hA0
    have hsum0 : ∑ i ∈ t, a i * Real.log (a i / b i) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [hai0 i hi]
    rw [hA0, zero_mul, hsum0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hB_pos : 0 < B := by
      by_contra hB_le
      have hB0 : B = 0 := le_antisymm (not_lt.mp hB_le) hB_nn
      have hbi0 : ∀ i ∈ t, b i = 0 := (sum_eq_zero_iff_of_nonneg hb).mp hB0
      have hA_eq0 : A = 0 := sum_eq_zero fun i hi ↦ hsupp i hi (hbi0 i hi)
      exact hA0 hA_eq0
    have hpt : ∀ i ∈ t, a i - (A / B) * b i ≤
        a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
      intro i hi
      by_cases hai : a i = 0
      · rw [hai, zero_mul, zero_mul, sub_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hA_pos.le hB_pos.le) (hb i hi))
      · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbi_ne : b i ≠ 0 := fun h ↦ hai (hsupp i hi h)
        have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) (Ne.symm hbi_ne)
        have hratio_pos : 0 < (A * b i) / (B * a i) :=
          div_pos (mul_pos hA_pos hbi_pos) (mul_pos hB_pos hai_pos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq : Real.log ((A * b i) / (B * a i)) =
            Real.log (A / B) - Real.log (a i / b i) := by
          rw [Real.log_div (mul_pos hA_pos hbi_pos).ne' (mul_pos hB_pos hai_pos).ne',
            Real.log_mul hA_pos.ne' hbi_pos.ne', Real.log_mul hB_pos.ne' hai_pos.ne',
            Real.log_div hA_pos.ne' hB_pos.ne', Real.log_div hai_pos.ne' hbi_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hai_pos.le
        have hrhs : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [hai, hB_pos.ne']
        rw [hrhs] at hmul
        linarith
    have hsum := sum_le_sum hpt
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
    have hcancel : A - A / B * B = 0 := by field_simp [hB_pos.ne']; ring
    rw [hcancel] at hsum
    linarith

/-- Non-negativity of the finite KL sum when `P ≪ L` (Gibbs' inequality). -/
private theorem weightedKLDiv_sum_nonneg {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hsupp : ∀ x y : S, L x y = 0 → P x y = 0) :
    0 ≤ ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / L x y) := by
  refine sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) ?_
  have hrow : ∑ y : S, (P x y - L x y) ≤ ∑ y : S, P x y * Real.log (P x y / L x y) := by
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hP0 : P x y = 0
    · rw [hP0, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hL.nonneg x y)
    · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hP0)
      have hLne : L x y ≠ 0 := fun h ↦ hP0 (hsupp x y h)
      have hLpos : 0 < L x y := lt_of_le_of_ne (hL.nonneg x y) (Ne.symm hLne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hLpos hPpos)
      have hneg : Real.log (L x y / P x y) = -Real.log (P x y / L x y) := by
        rw [Real.log_div hLpos.ne' hPpos.ne', Real.log_div hPpos.ne' hLpos.ne']
        ring
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hPpos.le
      have hrhs : P x y * (L x y / P x y - 1) = L x y - P x y := by
        field_simp [hP0]
      rw [hrhs] at hmul
      linarith
  have hdiff : ∑ y : S, (P x y - L x y) = 0 := by
    rw [sum_sub_distrib, hP.row_sum x, hL.row_sum x, sub_self]
  linarith

/-- Invariance of `weightedKLDiv` under any bijection on `S × S` preserving the weighted edge
masses `π(x) P(x, y)` and `π(x) L(x, y)`. -/
private theorem weightedKLDiv_eq_of_edge_bij {π : S → ℝ} {P L P' L' : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hP' : IsStochasticMatrix P') (hL' : IsStochasticMatrix L')
    (e : S × S ≃ S × S)
    (heP : ∀ p : S × S, π p.1 * P p.1 p.2 = π (e p).1 * P' (e p).1 (e p).2)
    (heL : ∀ p : S × S, π p.1 * L p.1 p.2 = π (e p).1 * L' (e p).1 (e p).2) :
    weightedKLDiv π P L = weightedKLDiv π P' L' := by
  have hsupp_iff : (∀ x y : S, L x y = 0 → P x y = 0) ↔
      (∀ x y : S, L' x y = 0 → P' x y = 0) := by
    constructor
    · intro h x y hL'0
      set p := e.symm (x, y)
      have hp : e p = (x, y) := e.apply_symm_apply (x, y)
      have hLp : π p.1 * L p.1 p.2 = 0 := by rw [heL p, hp, hL'0, mul_zero]
      have hL0 : L p.1 p.2 = 0 := (mul_eq_zero.mp hLp).resolve_left (hπ.ne_zero p.1)
      have hP0 : P p.1 p.2 = 0 := h p.1 p.2 hL0
      have hP'0 : π x * P' x y = 0 := by
        have := heP p
        rw [hp, hP0, mul_zero] at this
        exact this.symm
      exact (mul_eq_zero.mp hP'0).resolve_left (hπ.ne_zero x)
    · intro h x y hL0
      have hL'p : π (e (x, y)).1 * L' (e (x, y)).1 (e (x, y)).2 = 0 := by
        rw [← heL (x, y), hL0, mul_zero]
      have hL'0 : L' (e (x, y)).1 (e (x, y)).2 = 0 :=
        (mul_eq_zero.mp hL'p).resolve_left (hπ.ne_zero _)
      have hP'0 : P' (e (x, y)).1 (e (x, y)).2 = 0 := h _ _ hL'0
      have hP0 : π x * P x y = 0 := by rw [heP (x, y), hP'0, mul_zero]
      exact (mul_eq_zero.mp hP0).resolve_left (hπ.ne_zero x)
  by_cases hsupp : ∀ x y : S, L x y = 0 → P x y = 0
  · have hsupp' : ∀ x y : S, L' x y = 0 → P' x y = 0 := hsupp_iff.mp hsupp
    rw [weightedKLDiv_eq_ofReal_sum hπ hP hL hsupp,
      weightedKLDiv_eq_ofReal_sum hπ hP' hL' hsupp']
    congr 1
    have hrewrite : ∀ (A B : Matrix S S ℝ),
        ∑ x : S, π x * ∑ y : S, A x y * Real.log (A x y / B x y) =
          ∑ p : S × S, (π p.1 * A p.1 p.2) *
            Real.log ((π p.1 * A p.1 p.2) / (π p.1 * B p.1 p.2)) := by
      intro A B
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_div_mul_left _ _ (hπ.ne_zero x), mul_assoc]
    rw [hrewrite P L, hrewrite P' L']
    rw [← Equiv.sum_comp e (fun p : S × S ↦
      (π p.1 * P' p.1 p.2) * Real.log ((π p.1 * P' p.1 p.2) / (π p.1 * L' p.1 p.2)))]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [heP p, heL p]
  · have hsupp' : ¬ ∀ x y : S, L' x y = 0 → P' x y = 0 := fun h ↦ hsupp (hsupp_iff.mpr h)
    rw [weightedKLDiv_eq_top_of_not_supp hπ hP hL hsupp,
      weightedKLDiv_eq_top_of_not_supp hπ hP' hL' hsupp']

/-- Helper: `Q * stationaryProj π = stationaryProj π` for any stochastic `Q`. -/
private lemma mul_stationaryProj_of_stochastic {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    Q * stationaryProj π = stationaryProj π := by
  ext x y
  simp only [Matrix.mul_apply, stationaryProj_apply, ← sum_mul, hQ.row_sum x, one_mul]

/-- Helper: `stationaryProj π * Q = stationaryProj π` for any `π`-stationary `Q`. -/
private lemma stationaryProj_mul_of_stationary {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQstat : IsStationaryMeasure Q π) :
    stationaryProj π * Q = stationaryProj π := by
  ext x y
  simp only [Matrix.mul_apply, stationaryProj_apply]
  rw [isStationaryMeasure_iff] at hQstat
  simpa [Matrix.vecMul, dotProduct] using congrFun hQstat y

/-- Helper: an isometric involution transition matrix is `π`-stationary. -/
private lemma isStationaryMeasure_of_isIsometricInvolution {π : S → ℝ} {Q : Matrix S S ℝ}
    [DecidableEq S] (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) :
    IsStationaryMeasure Q π := by
  obtain ⟨_, hQadj⟩ := (isIsometricInvolution_iff π Q).mp hQ
  exact ((isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos Q).mpr hQadj).isStationaryMeasure hQst

/-- Helper: `weightedAdjoint π (permutedMixture π Q (weightedAdjoint π P)) = permutedMixture π Q P`
for `Q ∈ I(π)`. -/
private lemma weightedAdjoint_permutedMixture_weightedAdjoint {π : S → ℝ} {Q P : Matrix S S ℝ}
    [DecidableEq S] (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) :
    weightedAdjoint π (permutedMixture π Q (weightedAdjoint π P)) = permutedMixture π Q P := by
  obtain ⟨_, hQadj⟩ := (isIsometricInvolution_iff π Q).mp hQ
  rw [permutedMixture_def, permutedMixture_def]
  have hlin : ∀ (c : ℝ) (A B : Matrix S S ℝ),
      weightedAdjoint π (c • (A + B)) = c • (weightedAdjoint π A + weightedAdjoint π B) := by
    intro c A B; ext x y; simp [weightedAdjoint_apply]; ring
  rw [hlin, weightedAdjoint_involutive hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero,
    weightedAdjoint_mul hπ.ne_zero, hQadj, Matrix.mul_assoc]

/-- Helper: for `L ∈ L(π, Q)`, its `ℓ²(π)`-adjoint `L*` also lies in `L(π, Q)`. -/
private lemma isPiQSelfAdjoint_weightedAdjoint {π : S → ℝ} {Q L : Matrix S S ℝ}
    [DecidableEq S] (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hL : IsPiQSelfAdjoint π Q L) :
    IsPiQSelfAdjoint π Q (weightedAdjoint π L) := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  obtain ⟨hLst, hLstat, hLadj⟩ := (isPiQSelfAdjoint_iff π Q L).mp hL
  rw [isPiQSelfAdjoint_iff]
  refine ⟨isStochasticMatrix_weightedAdjoint hLst hLstat hπ.pos,
    isStationaryMeasure_weightedAdjoint hLst hπ.ne_zero, ?_⟩
  rw [weightedAdjoint_involutive hπ.ne_zero, hLadj]
  calc L = (Q * Q) * L * (Q * Q) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Q * L * Q) * Q := by simp [Matrix.mul_assoc]

/-- Helper: `weightedKLDiv` from `stationaryProj π` is always finite when `π` has full support. -/
theorem weightedKLDiv_stationaryProj_ne_top {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) :
    weightedKLDiv π P (stationaryProj π) ≠ ⊤ := by
  have hStatProj : IsStochasticMatrix (stationaryProj π) :=
    ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simpa [stationaryProj_apply] using hπ.sum_eq_one⟩
  have hsupp : ∀ x y : S, stationaryProj π x y = 0 → P x y = 0 := by
    intro x y h0
    rw [stationaryProj_apply] at h0
    exact absurd h0 (hπ.ne_zero y)
  rw [weightedKLDiv_eq_ofReal_sum hπ hP hStatProj hsupp]
  exact ENNReal.ofReal_ne_top

/-- Helper: bisection property `D^π_{KL}(P ‖ L) = D^π_{KL}(P* ‖ L*)` for `P, L ∈ S(π)`. -/
theorem weightedKLDiv_weightedAdjoint {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hL : IsStochasticMatrix L) (hLstat : IsStationaryMeasure L π) :
    weightedKLDiv π P L = weightedKLDiv π (weightedAdjoint π P) (weightedAdjoint π L) := by
  refine weightedKLDiv_eq_of_edge_bij hπ hP hL
    (isStochasticMatrix_weightedAdjoint hP hPstat hπ.pos)
    (isStochasticMatrix_weightedAdjoint hL hLstat hπ.pos)
    (Equiv.prodComm S S) ?_ ?_
  · intro p
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, weightedAdjoint_apply]
    field_simp [hπ.ne_zero p.2]
  · intro p
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, weightedAdjoint_apply]
    field_simp [hπ.ne_zero p.2]

end AuxiliaryLemmas

section Prop22And23

variable {S : Type*} [Fintype S]

/-- Non-negativity of the $Q$-left-deformed KL divergence (Proposition 2.2, `prop:deformKLprop`). -/
theorem leftDeformedKLDiv_nonneg (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    0 ≤ leftDeformedKLDiv π Q P L :=
  bot_le

/-- Non-negativity of the $Q$-right-deformed KL divergence (Proposition 2.2,
`prop:deformKLprop`). -/
theorem rightDeformedKLDiv_nonneg (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    0 ≤ rightDeformedKLDiv π Q P L :=
  bot_le

/-- Proposition 2.2(1) (`prop:deformKLprop`), left-deformed equality characterization:
${}^Q D_{KL}(P \| L) = 0 \iff QP = QL$. -/
theorem leftDeformedKLDiv_eq_zero_iff_mul_eq {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQst : IsStochasticMatrix Q)
    (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    leftDeformedKLDiv π Q P L = 0 ↔ Q * P = Q * L := by
  rw [leftDeformedKLDiv_def,
    weightedKLDiv_eq_zero_iff hπ (IsStochasticMatrix.mul hQst hP) (IsStochasticMatrix.mul hQst hL)]

/-- Proposition 2.2(1) (`prop:deformKLprop`), right-deformed equality characterization:
$D^Q_{KL}(P \| L) = 0 \iff PQ = LQ$. -/
theorem rightDeformedKLDiv_eq_zero_iff_mul_eq {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQst : IsStochasticMatrix Q)
    (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    rightDeformedKLDiv π Q P L = 0 ↔ P * Q = L * Q := by
  rw [rightDeformedKLDiv_def,
    weightedKLDiv_eq_zero_iff hπ (IsStochasticMatrix.mul hP hQst) (IsStochasticMatrix.mul hL hQst)]

variable [DecidableEq S]

/-- Proposition 2.2(1) (`prop:deformKLprop`), left-deformed definiteness:
${}^Q D_{KL}(P \| L) = 0 \iff P = L$ for $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ and
$P, L \in \mathcal{L}$. -/
theorem leftDeformedKLDiv_eq_zero_iff {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    leftDeformedKLDiv π Q P L = 0 ↔ P = L := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  rw [leftDeformedKLDiv_eq_zero_iff_mul_eq hπ hQst hP hL]
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ Q * M) h
    simpa [← Matrix.mul_assoc, hQ2] using hmul
  · rintro rfl; rfl

/-- Proposition 2.2(1) (`prop:deformKLprop`), right-deformed definiteness:
$D^Q_{KL}(P \| L) = 0 \iff P = L$ for $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ and
$P, L \in \mathcal{L}$. -/
theorem rightDeformedKLDiv_eq_zero_iff {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    rightDeformedKLDiv π Q P L = 0 ↔ P = L := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  rw [rightDeformedKLDiv_eq_zero_iff_mul_eq hπ hQst hP hL]
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ M * Q) h
    simpa [Matrix.mul_assoc, hQ2] using hmul
  · rintro rfl; rfl

/-- Proposition 2.2(2) (`prop:deformKLprop`), duality: for $P, L \in \mathcal{S}(\pi)$ and
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$,
${}^Q D_{KL}(P \| L) = D^Q_{KL}(P^* \| L^*)$. -/
theorem leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint {π : S → ℝ}
    {Q P L : Matrix S S ℝ} (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (hQst : IsStochasticMatrix Q) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hL : IsStochasticMatrix L) (hLstat : IsStationaryMeasure L π) :
    leftDeformedKLDiv π Q P L =
      rightDeformedKLDiv π Q (weightedAdjoint π P) (weightedAdjoint π L) := by
  obtain ⟨_, hQadj⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hQstat : IsStationaryMeasure Q π :=
    isStationaryMeasure_of_isIsometricInvolution hπ hQ hQst
  rw [leftDeformedKLDiv_def, rightDeformedKLDiv_def,
    weightedKLDiv_weightedAdjoint hπ (IsStochasticMatrix.mul hQst hP)
      (IsStationaryMeasure.mul hQstat hPstat) (IsStochasticMatrix.mul hQst hL)
      (IsStationaryMeasure.mul hQstat hLstat),
    weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero, hQadj]

omit [DecidableEq S] in
/-- Core Pythagorean identity for additive reversibilization under `weightedKLDiv`: for
$A \in \mathcal{S}(\pi)$ and $B \in \mathcal{L}(\pi)$, letting
$\overline{A} = \frac{1}{2}(A + A^*)$, we have
$D^\pi_{KL}(A \| B) = D^\pi_{KL}(A \| \overline{A}) + D^\pi_{KL}(\overline{A} \| B)$. -/
private theorem weightedKLDiv_pythagorean_addRev {π : S → ℝ} {A B : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hA : IsStochasticMatrix A) (hAstat : IsStationaryMeasure A π)
    (hB : IsStochasticMatrix B) (hBrev : IsReversibleMeasure B π) :
    let Abar : Matrix S S ℝ := (1 / 2 : ℝ) • (A + weightedAdjoint π A)
    weightedKLDiv π A B = weightedKLDiv π A Abar + weightedKLDiv π Abar B := by
  intro Abar
  have hAadj_st : IsStochasticMatrix (weightedAdjoint π A) :=
    isStochasticMatrix_weightedAdjoint hA hAstat hπ.pos
  have hAbar_st : IsStochasticMatrix Abar := by
    have hhalf : (1 / 2 : ℝ) • (A + weightedAdjoint π A) =
        (1 / 2 : ℝ) • A + (1 - (1 / 2 : ℝ)) • weightedAdjoint π A := by
      rw [smul_add]; norm_num
    rw [show Abar = (1 / 2 : ℝ) • A + (1 - (1 / 2 : ℝ)) • weightedAdjoint π A from hhalf]
    exact isStochasticMatrix_convex (by norm_num) (by norm_num) hA hAadj_st
  have hAbar_apply : ∀ x y : S, Abar x y = (1 / 2 : ℝ) * (A x y + (π y / π x) * A y x) := by
    intro x y
    simp only [Abar, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, weightedAdjoint_apply]
  have hAbar_rev : IsReversibleMeasure Abar π := by
    rw [isReversibleMeasure_iff]
    intro x y
    rw [hAbar_apply, hAbar_apply]
    field_simp [hπ.ne_zero x, hπ.ne_zero y]
    ring
  have hA_ac_Abar : ∀ x y : S, Abar x y = 0 → A x y = 0 := by
    intro x y h0
    rw [hAbar_apply] at h0
    have hnn1 : 0 ≤ A x y := hA.nonneg x y
    have hnn2 : 0 ≤ (π y / π x) * A y x :=
      mul_nonneg (div_nonneg (hπ.nonneg y) (hπ.nonneg x)) (hA.nonneg y x)
    linarith
  have hsupp_iff : (∀ x y : S, B x y = 0 → A x y = 0) ↔
      (∀ x y : S, B x y = 0 → Abar x y = 0) := by
    constructor
    · intro h x y hB0
      have hByx0 : B y x = 0 := by
        have hdb := hBrev x y
        rw [hB0, mul_zero] at hdb
        exact (mul_eq_zero.mp hdb.symm).resolve_left (hπ.ne_zero y)
      rw [hAbar_apply, h x y hB0, h y x hByx0]
      ring
    · intro h x y hB0
      exact hA_ac_Abar x y (h x y hB0)
  by_cases hsupp : ∀ x y : S, B x y = 0 → A x y = 0
  · have hsupp' : ∀ x y : S, B x y = 0 → Abar x y = 0 := hsupp_iff.mp hsupp
    rw [weightedKLDiv_eq_ofReal_sum hπ hA hB hsupp,
      weightedKLDiv_eq_ofReal_sum hπ hA hAbar_st hA_ac_Abar,
      weightedKLDiv_eq_ofReal_sum hπ hAbar_st hB hsupp',
      ← ENNReal.ofReal_add (weightedKLDiv_sum_nonneg hπ hA hAbar_st hA_ac_Abar)
        (weightedKLDiv_sum_nonneg hπ hAbar_st hB hsupp')]
    congr 1
    have hsplit : ∑ x : S, π x * ∑ y : S, A x y * Real.log (A x y / B x y) =
        (∑ x : S, π x * ∑ y : S, A x y * Real.log (A x y / Abar x y)) +
        (∑ x : S, π x * ∑ y : S, A x y * Real.log (Abar x y / B x y)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hA0 : A x y = 0
      · simp [hA0]
      · have hApos : 0 < A x y := lt_of_le_of_ne (hA.nonneg x y) (Ne.symm hA0)
        have hAbar_ne : Abar x y ≠ 0 := fun h ↦ hA0 (hA_ac_Abar x y h)
        have hAbar_pos : 0 < Abar x y := lt_of_le_of_ne (hAbar_st.nonneg x y) (Ne.symm hAbar_ne)
        have hB_ne : B x y ≠ 0 := fun h ↦ hA0 (hsupp x y h)
        have hB_pos : 0 < B x y := lt_of_le_of_ne (hB.nonneg x y) (Ne.symm hB_ne)
        have hratio : A x y / B x y = (A x y / Abar x y) * (Abar x y / B x y) := by
          field_simp [hAbar_ne, hB_ne]
        rw [hratio, Real.log_mul (div_pos hApos hAbar_pos).ne' (div_pos hAbar_pos hB_pos).ne']
        ring
    rw [hsplit]
    congr 1
    have hcsym : ∀ x y : S, Real.log (Abar x y / B x y) = Real.log (Abar y x / B y x) := by
      intro x y
      congr 1
      by_cases hB0 : B x y = 0
      · have hByx0 : B y x = 0 := by
          have hdb := hBrev x y
          rw [hB0, mul_zero] at hdb
          exact (mul_eq_zero.mp hdb.symm).resolve_left (hπ.ne_zero y)
        rw [hB0, hByx0, div_zero, div_zero]
      · have hByx_ne : B y x ≠ 0 := by
          intro h
          have hdb := hBrev x y
          rw [h, mul_zero] at hdb
          exact hB0 ((mul_eq_zero.mp hdb).resolve_left (hπ.ne_zero x))
        have h1 : π x * Abar x y = π y * Abar y x := hAbar_rev x y
        have h2 : π x * B x y = π y * B y x := hBrev x y
        have hmul_eq : Abar x y * B y x = Abar y x * B x y := by
          have h3 : (π x * Abar x y) * (π y * B y x) = (π y * Abar y x) * (π x * B x y) := by
            rw [h1, h2]
          have hne : π x * π y ≠ 0 := mul_ne_zero (hπ.ne_zero x) (hπ.ne_zero y)
          apply mul_left_cancel₀ hne
          linarith
        exact (div_eq_div_iff hB0 hByx_ne).mpr hmul_eq
    have hadj_sum :
        ∑ x : S, π x * ∑ y : S, weightedAdjoint π A x y * Real.log (Abar x y / B x y) =
        ∑ x : S, π x * ∑ y : S, A x y * Real.log (Abar x y / B x y) := by
      simp_rw [mul_sum]
      calc ∑ x : S, ∑ y : S, π x * (weightedAdjoint π A x y * Real.log (Abar x y / B x y))
          = ∑ x : S, ∑ y : S, π y * (A y x * Real.log (Abar y x / B y x)) := by
              refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
              rw [weightedAdjoint_apply, hcsym x y]
              field_simp [hπ.ne_zero x]
        _ = ∑ y : S, ∑ x : S, π y * (A y x * Real.log (Abar y x / B y x)) := sum_comm
    have havg :
        ∑ x : S, π x * ∑ y : S, Abar x y * Real.log (Abar x y / B x y) =
        (1 / 2 : ℝ) * (∑ x : S, π x * ∑ y : S, A x y * Real.log (Abar x y / B x y)) +
        (1 / 2 : ℝ) * (∑ x : S, π x * ∑ y : S,
          weightedAdjoint π A x y * Real.log (Abar x y / B x y)) := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, ← sum_add_distrib, ← mul_assoc, mul_comm (1 / 2 : ℝ) (π x), mul_assoc,
        mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [Abar, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [havg, hadj_sum]
    ring
  · have hnsupp' : ¬ ∀ x y : S, B x y = 0 → Abar x y = 0 := fun h ↦ hsupp (hsupp_iff.mpr h)
    rw [weightedKLDiv_eq_top_of_not_supp hπ hA hB hsupp,
      weightedKLDiv_eq_top_of_not_supp hπ hAbar_st hB hnsupp', add_top]

/-- Proposition 2.3 (`prop:basic`), Equation \eqref{eq:QPyth}: Pythagorean identity for the
$Q$-left-deformed KL divergence. For $P \in \mathcal{S}(\pi)$,
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, and $L \in \mathcal{L}(\pi, Q)$,
${}^Q D_{KL}(P \| L) = {}^Q D_{KL}(P \| \overline{P}(Q)) + {}^Q D_{KL}(\overline{P}(Q) \| L)$. -/
theorem leftDeformedKLDiv_pythagorean {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hL : IsPiQSelfAdjoint π Q L) :
    leftDeformedKLDiv π Q P L =
      leftDeformedKLDiv π Q P (permutedMixture π Q P) +
      leftDeformedKLDiv π Q (permutedMixture π Q P) L := by
  obtain ⟨hQ2, hQadj⟩ := (isIsometricInvolution_iff π Q).mp hQ
  obtain ⟨hLst, _, hLadj⟩ := (isPiQSelfAdjoint_iff π Q L).mp hL
  have hQstat : IsStationaryMeasure Q π :=
    isStationaryMeasure_of_isIsometricInvolution hπ hQ hQst
  have hQP_st : IsStochasticMatrix (Q * P) := IsStochasticMatrix.mul hQst hP
  have hQP_stat : IsStationaryMeasure (Q * P) π := IsStationaryMeasure.mul hQstat hPstat
  have hQL_st : IsStochasticMatrix (Q * L) := IsStochasticMatrix.mul hQst hLst
  have hQL_rev : IsReversibleMeasure (Q * L) π := by
    rw [isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos, weightedAdjoint_mul hπ.ne_zero,
      hLadj, hQadj]
    calc Q * L * Q * Q = Q * L * (Q * Q) := by simp [Matrix.mul_assoc]
      _ = Q * L := by rw [hQ2, Matrix.mul_one]
  have hQM : Q * permutedMixture π Q P = (1 / 2 : ℝ) • (Q * P + weightedAdjoint π (Q * P)) := by
    rw [permutedMixture_def, Matrix.mul_smul, Matrix.mul_add, weightedAdjoint_mul hπ.ne_zero, hQadj]
    congr 1; congr 1
    calc Q * (Q * weightedAdjoint π P * Q) = (Q * Q) * weightedAdjoint π P * Q := by
          simp [Matrix.mul_assoc]
      _ = weightedAdjoint π P * Q := by rw [hQ2, Matrix.one_mul]
  rw [leftDeformedKLDiv_def, leftDeformedKLDiv_def, leftDeformedKLDiv_def, hQM]
  exact weightedKLDiv_pythagorean_addRev hπ hQP_st hQP_stat hQL_st hQL_rev

/-- Proposition 2.3 (`prop:basic`), Equation \eqref{eq:PythQ}: Pythagorean identity for the
$Q$-right-deformed KL divergence. For $P \in \mathcal{S}(\pi)$,
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, and $L \in \mathcal{L}(\pi, Q)$,
$D^Q_{KL}(P \| L) = D^Q_{KL}(P \| \overline{P}(Q)) + D^Q_{KL}(\overline{P}(Q) \| L)$. -/
theorem rightDeformedKLDiv_pythagorean {π : S → ℝ} {Q P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hL : IsPiQSelfAdjoint π Q L) :
    rightDeformedKLDiv π Q P L =
      rightDeformedKLDiv π Q P (permutedMixture π Q P) +
      rightDeformedKLDiv π Q (permutedMixture π Q P) L := by
  have hPadj_st : IsStochasticMatrix (weightedAdjoint π P) :=
    isStochasticMatrix_weightedAdjoint hP hPstat hπ.pos
  have hPadj_stat : IsStationaryMeasure (weightedAdjoint π P) π :=
    isStationaryMeasure_weightedAdjoint hP hπ.ne_zero
  have hLadj : IsPiQSelfAdjoint π Q (weightedAdjoint π L) :=
    isPiQSelfAdjoint_weightedAdjoint hπ hQ hL
  obtain ⟨hLadj_st, hLadj_stat, _⟩ := (isPiQSelfAdjoint_iff π Q _).mp hLadj
  have hM_adj := weightedAdjoint_permutedMixture_weightedAdjoint hπ hQ (P := P)
  have hM_piq := isPiQSelfAdjoint_permutedMixture hπ hPadj_st hPadj_stat hQ hQst
  obtain ⟨hM_st, hM_stat, _⟩ := (isPiQSelfAdjoint_iff π Q _).mp hM_piq
  have h1 := leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint hπ hQ hQst hPadj_st
    hPadj_stat hLadj_st hLadj_stat
  have h2 := leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint hπ hQ hQst hPadj_st
    hPadj_stat hM_st hM_stat
  have h3 := leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint hπ hQ hQst hM_st
    hM_stat hLadj_st hLadj_stat
  rw [weightedAdjoint_involutive hπ.ne_zero, weightedAdjoint_involutive hπ.ne_zero] at h1
  rw [weightedAdjoint_involutive hπ.ne_zero, hM_adj] at h2
  rw [hM_adj, weightedAdjoint_involutive hπ.ne_zero] at h3
  rw [← h1, ← h2, ← h3]
  exact leftDeformedKLDiv_pythagorean hπ hPadj_st hPadj_stat hQ hQst hLadj

end Prop22And23

section FDivergence

variable {S : Type*} [Fintype S]

/-- Remark 2.1: the $\pi$-weighted $f$-divergence from $L$ to $P$ (for $P \ll L$),
$D^\pi_f(P \| L) := \sum_{x, y} \pi(x) L(x, y) f(P(x, y) / L(x, y))$ with zero terms omitted. -/
noncomputable def weightedFDiv (f : ℝ → ℝ) (π : S → ℝ) (P L : Matrix S S ℝ) : ℝ :=
  ∑ x : S, ∑ y : S, if L x y = 0 then 0 else π x * L x y * f (P x y / L x y)

lemma weightedFDiv_def (f : ℝ → ℝ) (π : S → ℝ) (P L : Matrix S S ℝ) :
    weightedFDiv f π P L =
      ∑ x : S, ∑ y : S, if L x y = 0 then 0 else π x * L x y * f (P x y / L x y) := by rfl

/-- Remark 2.1: $Q$-left-deformed $f$-divergence ${}^Q D_f(P \| L) := D^\pi_f(QP \| QL)$. -/
noncomputable def leftDeformedFDiv (f : ℝ → ℝ) (π : S → ℝ) (Q P L : Matrix S S ℝ) : ℝ :=
  weightedFDiv f π (Q * P) (Q * L)

lemma leftDeformedFDiv_def (f : ℝ → ℝ) (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    leftDeformedFDiv f π Q P L = weightedFDiv f π (Q * P) (Q * L) := by rfl

/-- Remark 2.1: $Q$-right-deformed $f$-divergence $D^Q_f(P \| L) := D^\pi_f(PQ \| LQ)$. -/
noncomputable def rightDeformedFDiv (f : ℝ → ℝ) (π : S → ℝ) (Q P L : Matrix S S ℝ) : ℝ :=
  weightedFDiv f π (P * Q) (L * Q)

lemma rightDeformedFDiv_def (f : ℝ → ℝ) (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    rightDeformedFDiv f π Q P L = weightedFDiv f π (P * Q) (L * Q) := by rfl

/-- Remark 2.1: for $f(t) = t \ln t$ and $P \ll L$, the $\pi$-weighted $f$-divergence recovers
the $\pi$-weighted KL divergence $D^\pi_{KL}(P \| L)$. -/
theorem weightedFDiv_mul_log_eq_weightedKLDiv {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hsupp : ∀ x y : S, L x y = 0 → P x y = 0) :
    ENNReal.ofReal (weightedFDiv (fun t ↦ t * Real.log t) π P L) = weightedKLDiv π P L := by
  rw [weightedKLDiv_eq_ofReal_sum hπ hP hL hsupp, weightedFDiv_def]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with hL0
  · rw [hsupp x y hL0, zero_mul, mul_zero]
  · field_simp [hL0]

/-- Remark 2.1: non-negativity of $D^\pi_f(P \| L)$ via Jensen's inequality for convex
$f : [0, \infty) \to \mathbb{R}$ with $f(1) = 0$ and $P \ll L$. -/
theorem weightedFDiv_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) (hf1 : f 1 = 0)
    {π : S → ℝ} {P L : Matrix S S ℝ} (hπ : FullSupportProbDist π)
    (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hsupp : ∀ x y : S, L x y = 0 → P x y = 0) :
    0 ≤ weightedFDiv f π P L := by
  classical
  set I : Finset (S × S) := univ.filter fun p : S × S ↦ L p.1 p.2 ≠ 0
  set w : S × S → ℝ := fun p ↦ π p.1 * L p.1 p.2
  set z : S × S → ℝ := fun p ↦ P p.1 p.2 / L p.1 p.2
  have hw_nn : ∀ p ∈ I, 0 ≤ w p := fun p _ ↦ mul_nonneg (hπ.nonneg p.1) (hL.nonneg p.1 p.2)
  have hw_sum : ∑ p ∈ I, w p = 1 := by
    have h1 : ∑ p ∈ I, w p = ∑ p : S × S, w p := by
      refine sum_subset (subset_univ I) fun p _ hpI ↦ ?_
      simp only [I, mem_filter, mem_univ, true_and, not_not] at hpI
      simp [w, hpI]
    rw [h1, Fintype.sum_prod_type]
    simp_rw [w, ← mul_sum, hL.row_sum, mul_one]
    exact hπ.sum_eq_one
  have hz_mem : ∀ p ∈ I, z p ∈ Set.Ici (0 : ℝ) := fun p _ ↦
    div_nonneg (hP.nonneg p.1 p.2) (hL.nonneg p.1 p.2)
  have hwz_sum : ∑ p ∈ I, w p • z p = 1 := by
    have hterm : ∀ p ∈ I, w p • z p = π p.1 * P p.1 p.2 := by
      intro p hp
      simp only [I, mem_filter, mem_univ, true_and] at hp
      simp only [w, z, smul_eq_mul]
      field_simp [hp]
    rw [sum_congr rfl hterm]
    have h1 : ∑ p ∈ I, π p.1 * P p.1 p.2 = ∑ p : S × S, π p.1 * P p.1 p.2 := by
      refine sum_subset (subset_univ I) fun p _ hpI ↦ ?_
      simp only [I, mem_filter, mem_univ, true_and, not_not] at hpI
      rw [hsupp p.1 p.2 hpI, mul_zero]
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← mul_sum, hP.row_sum, mul_one]
    exact hπ.sum_eq_one
  have hjensen := hf.map_sum_le hw_nn hw_sum hz_mem
  rw [hwz_sum, hf1] at hjensen
  have hEq : weightedFDiv f π P L = ∑ p ∈ I, w p • f (z p) := by
    rw [weightedFDiv_def, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases hL0 : L x y = 0
    · simp [hL0]
    · simp [hL0, w, z, smul_eq_mul]
  rw [hEq]
  exact hjensen

end FDivergence

section KLDobrushin

variable {S : Type*} [Fintype S]

/-- Data processing inequality for the $\pi$-weighted KL divergence: for any stochastic matrices
$M, N, P \in \mathcal{L}$, $D^\pi_{KL}(MP \| NP) \le D^\pi_{KL}(M \| N)$. -/
theorem weightedKLDiv_mul_le {π : S → ℝ} {M N P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hP : IsStochasticMatrix P) :
    weightedKLDiv π (M * P) (N * P) ≤ weightedKLDiv π M N := by
  by_cases hsupp : ∀ x y : S, N x y = 0 → M x y = 0
  · have hsupp_mul : ∀ x z : S, (N * P) x z = 0 → (M * P) x z = 0 := by
      intro x z h0
      rw [Matrix.mul_apply] at h0 ⊢
      have hterm0 := (sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hN.nonneg x y) (hP.nonneg y z)).mp h0
      refine sum_eq_zero fun y hy ↦ ?_
      rcases mul_eq_zero.mp (hterm0 y hy) with hN0 | hP0
      · rw [hsupp x y hN0, zero_mul]
      · rw [hP0, mul_zero]
    rw [weightedKLDiv_eq_ofReal_sum hπ (IsStochasticMatrix.mul hM hP)
        (IsStochasticMatrix.mul hN hP) hsupp_mul,
      weightedKLDiv_eq_ofReal_sum hπ hM hN hsupp]
    refine ENNReal.ofReal_le_ofReal
      (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg x))
    have hrow : ∑ z : S, (M * P) x z * Real.log ((M * P) x z / (N * P) x z) ≤
        ∑ z : S, ∑ y : S, (M x y * P y z) * Real.log (M x y / N x y) := by
      refine sum_le_sum fun z _ ↦ ?_
      have hls := log_sum_ineq (univ : Finset S)
        (a := fun y ↦ M x y * P y z) (b := fun y ↦ N x y * P y z)
        (fun y _ ↦ mul_nonneg (hM.nonneg x y) (hP.nonneg y z))
        (fun y _ ↦ mul_nonneg (hN.nonneg x y) (hP.nonneg y z))
        (fun y _ h0 ↦ by
          rcases mul_eq_zero.mp h0 with hN0 | hP0
          · rw [hsupp x y hN0, zero_mul]
          · rw [hP0, mul_zero])
      rw [← Matrix.mul_apply, ← Matrix.mul_apply] at hls
      refine hls.trans_eq (sum_congr rfl fun y _ ↦ ?_)
      by_cases hP0 : P y z = 0
      · simp [hP0]
      · rw [mul_div_mul_right _ _ hP0]
    refine hrow.trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    have hfac : ∑ z : S, M x y * P y z * Real.log (M x y / N x y) =
        (∑ z : S, P y z) * (M x y * Real.log (M x y / N x y)) := by
      rw [sum_mul]
      refine sum_congr rfl fun z _ ↦ by ring
    rw [hfac, hP.row_sum y, one_mul]
  · rw [weightedKLDiv_eq_top_of_not_supp hπ hM hN hsupp]
    exact le_top

/-- Joint convexity of the $\pi$-weighted KL divergence on stochastic matrices: for
$\alpha \in [0, 1]$ and $M_1, M_2, N_1, N_2 \in \mathcal{L}$,
$D^\pi_{KL}(\alpha M_1 + (1-\alpha) M_2 \| \alpha N_1 + (1-\alpha) N_2) \le
\alpha D^\pi_{KL}(M_1 \| N_1) + (1-\alpha) D^\pi_{KL}(M_2 \| N_2)$. -/
theorem weightedKLDiv_convex_le {π : S → ℝ} {M₁ M₂ N₁ N₂ : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hN₁ : IsStochasticMatrix N₁) (hN₂ : IsStochasticMatrix N₂) :
    weightedKLDiv π (α • M₁ + (1 - α) • M₂) (α • N₁ + (1 - α) • N₂) ≤
      ENNReal.ofReal α * weightedKLDiv π M₁ N₁ +
      ENNReal.ofReal (1 - α) * weightedKLDiv π M₂ N₂ := by
  by_cases hαeq0 : α = 0
  · subst hαeq0; simp
  by_cases hαeq1 : α = 1
  · subst hαeq1; simp
  have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαeq0)
  have h1αpos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 hαeq1)
  by_cases hsupp1 : ∀ x y : S, N₁ x y = 0 → M₁ x y = 0
  · by_cases hsupp2 : ∀ x y : S, N₂ x y = 0 → M₂ x y = 0
    · have hsupp_mix : ∀ x y : S,
          (α • N₁ + (1 - α) • N₂) x y = 0 → (α • M₁ + (1 - α) • M₂) x y = 0 := by
        intro x y h0
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
        have ht1 : 0 ≤ α * N₁ x y := mul_nonneg hα0 (hN₁.nonneg x y)
        have ht2 : 0 ≤ (1 - α) * N₂ x y := mul_nonneg h1αpos.le (hN₂.nonneg x y)
        have hN10 : N₁ x y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hαpos.ne'
        have hN20 : N₂ x y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h1αpos.ne'
        rw [hsupp1 x y hN10, hsupp2 x y hN20]
        ring
      have hMmix := isStochasticMatrix_convex hα0 hα1 hM₁ hM₂
      have hNmix := isStochasticMatrix_convex hα0 hα1 hN₁ hN₂
      rw [weightedKLDiv_eq_ofReal_sum hπ hMmix hNmix hsupp_mix,
        weightedKLDiv_eq_ofReal_sum hπ hM₁ hN₁ hsupp1,
        weightedKLDiv_eq_ofReal_sum hπ hM₂ hN₂ hsupp2,
        ← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul h1αpos.le,
        ← ENNReal.ofReal_add (mul_nonneg hα0 (weightedKLDiv_sum_nonneg hπ hM₁ hN₁ hsupp1))
          (mul_nonneg h1αpos.le (weightedKLDiv_sum_nonneg hπ hM₂ hN₂ hsupp2))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ ↦ ?_
      have hrhs_x :
          α * (π x * ∑ y : S, M₁ x y * Real.log (M₁ x y / N₁ x y)) +
          (1 - α) * (π x * ∑ y : S, M₂ x y * Real.log (M₂ x y / N₂ x y)) =
          π x * ∑ y : S, (α * (M₁ x y * Real.log (M₁ x y / N₁ x y)) +
            (1 - α) * (M₂ x y * Real.log (M₂ x y / N₂ x y))) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
      rw [hrhs_x]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (hπ.nonneg x)
      have hls := log_sum_ineq (univ : Finset Bool)
        (a := fun b : Bool ↦ if b then α * M₁ x y else (1 - α) * M₂ x y)
        (b := fun b : Bool ↦ if b then α * N₁ x y else (1 - α) * N₂ x y)
        (fun b _ ↦ by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          [exact mul_nonneg h1αpos.le (hM₂.nonneg x y); exact mul_nonneg hα0 (hM₁.nonneg x y)])
        (fun b _ ↦ by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          [exact mul_nonneg h1αpos.le (hN₂.nonneg x y); exact mul_nonneg hα0 (hN₁.nonneg x y)])
        (fun b _ h0 ↦ by
          cases b
          · simp only [↓reduceIte, Bool.false_eq_true] at h0 ⊢
            rw [hsupp2 x y ((mul_eq_zero.mp h0).resolve_left h1αpos.ne'), mul_zero]
          · simp only [↓reduceIte] at h0 ⊢
            rw [hsupp1 x y ((mul_eq_zero.mp h0).resolve_left hαpos.ne'), mul_zero])
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hls
      rw [mul_div_mul_left _ _ hαpos.ne', mul_div_mul_left _ _ h1αpos.ne'] at hls
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hls
    · rw [weightedKLDiv_eq_top_of_not_supp hπ hM₂ hN₂ hsupp2,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1αpos).ne', add_top]
      exact le_top
  · rw [weightedKLDiv_eq_top_of_not_supp hπ hM₁ hN₁ hsupp1,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hαpos).ne', top_add]
    exact le_top

/-- Non-negativity of the KL-divergence Dobrushin coefficient: $0 \le c_{KL}(P)$. -/
theorem klDobrushinCoeff_nonneg (π : S → ℝ) (P : Matrix S S ℝ) :
    0 ≤ klDobrushinCoeff π P := by
  rw [klDobrushinCoeff_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

/-- Helper: every ratio in the defining set of `klDobrushinCoeff π P` is bounded above by `1`. -/
private theorem klDobrushinCoeff_mem_le_one {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) :
    ∀ r ∈ {r : ℝ | ∃ M N : Matrix S S ℝ,
      IsStochasticMatrix M ∧ IsStationaryMeasure M π ∧
      IsStochasticMatrix N ∧ IsStationaryMeasure N π ∧
      M ≠ N ∧ weightedKLDiv π M N ≠ ⊤ ∧
      r = (weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N).toReal}, r ≤ 1 := by
  rintro r ⟨M, N, hM, _, hN, _, hMN, hfin, rfl⟩
  have hle : weightedKLDiv π (M * P) (N * P) ≤ weightedKLDiv π M N :=
    weightedKLDiv_mul_le hπ hM hN hP
  have hdiv : weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hle)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiv)

/-- Upper bound for the KL-divergence Dobrushin coefficient: $c_{KL}(P) \le 1$ for
$P \in \mathcal{L}$. -/
theorem klDobrushinCoeff_le_one {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) :
    klDobrushinCoeff π P ≤ 1 := by
  rw [klDobrushinCoeff_def]
  exact Real.sSup_le (klDobrushinCoeff_mem_le_one hπ hP) zero_le_one

/-- Contraction inequality for the KL-divergence Dobrushin coefficient: for
$M, N \in \mathcal{S}(\pi)$ with $D^\pi_{KL}(M \| N) < \infty$ and $P \in \mathcal{L}$,
$D^\pi_{KL}(MP \| NP) \le c_{KL}(P) D^\pi_{KL}(M \| N)$. -/
theorem weightedKLDiv_mul_le_klDobrushinCoeff_mul {π : S → ℝ} {P M N : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hM : IsStochasticMatrix M) (hMstat : IsStationaryMeasure M π)
    (hN : IsStochasticMatrix N) (hNstat : IsStationaryMeasure N π)
    (hfin : weightedKLDiv π M N ≠ ⊤) :
    (weightedKLDiv π (M * P) (N * P)).toReal ≤
      klDobrushinCoeff π P * (weightedKLDiv π M N).toReal := by
  by_cases hMN : M = N
  · subst hMN
    rw [(weightedKLDiv_eq_zero_iff hπ (IsStochasticMatrix.mul hM hP)
      (IsStochasticMatrix.mul hM hP)).mpr rfl,
      (weightedKLDiv_eq_zero_iff hπ hM hM).mpr rfl]
    simp
  · have hne0 : weightedKLDiv π M N ≠ 0 := by
      intro h0
      exact hMN ((weightedKLDiv_eq_zero_iff hπ hM hN).mp h0)
    have hpos : 0 < (weightedKLDiv π M N).toReal := ENNReal.toReal_pos hne0 hfin
    have hbdd : BddAbove {r : ℝ | ∃ M' N' : Matrix S S ℝ,
        IsStochasticMatrix M' ∧ IsStationaryMeasure M' π ∧
        IsStochasticMatrix N' ∧ IsStationaryMeasure N' π ∧
        M' ≠ N' ∧ weightedKLDiv π M' N' ≠ ⊤ ∧
        r = (weightedKLDiv π (M' * P) (N' * P) / weightedKLDiv π M' N').toReal} :=
      ⟨1, klDobrushinCoeff_mem_le_one hπ hP⟩
    have hmem : (weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N).toReal ∈
        {r : ℝ | ∃ M' N' : Matrix S S ℝ,
          IsStochasticMatrix M' ∧ IsStationaryMeasure M' π ∧
          IsStochasticMatrix N' ∧ IsStationaryMeasure N' π ∧
          M' ≠ N' ∧ weightedKLDiv π M' N' ≠ ⊤ ∧
          r = (weightedKLDiv π (M' * P) (N' * P) / weightedKLDiv π M' N').toReal} :=
      ⟨M, N, hM, hMstat, hN, hNstat, hMN, hfin, rfl⟩
    have hle : (weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N).toReal ≤
        klDobrushinCoeff π P := by
      rw [klDobrushinCoeff_def]
      exact le_csSup hbdd hmem
    rw [ENNReal.toReal_div] at hle
    exact (div_le_iff₀ hpos).mp hle

/-- Iterated contraction bound (Section 3.1, after Definition 3.1): for $P \in \mathcal{S}(\pi)$
and $n \ge 1$, $D^\pi_{KL}(P^n \| \Pi) \le c_{KL}(P)^{n-1} D^\pi_{KL}(P \| \Pi)$. -/
theorem weightedKLDiv_pow_stationaryProj_le [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    {n : ℕ} (hn : 1 ≤ n) :
    (weightedKLDiv π (P ^ n) (stationaryProj π)).toReal ≤
      klDobrushinCoeff π P ^ (n - 1) * (weightedKLDiv π P (stationaryProj π)).toReal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hStatProj_st : IsStochasticMatrix (stationaryProj π) :=
      ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simpa [stationaryProj_apply] using hπ.sum_eq_one⟩
    have hStatProj_stat : IsStationaryMeasure (stationaryProj π) π := by
      rw [isStationaryMeasure_iff]
      ext y
      simp only [Matrix.vecMul, dotProduct, stationaryProj_apply, ← sum_mul, hπ.sum_eq_one,
        one_mul]
    have hpow_eq : P ^ (1 + (k + 1)) = P ^ (1 + k) * P := by
      rw [← Nat.add_assoc, pow_succ]
    have hStatProj_eq : stationaryProj π * P = stationaryProj π :=
      stationaryProj_mul_of_stationary hPstat
    have hstep := weightedKLDiv_mul_le_klDobrushinCoeff_mul hπ hP (hP.pow (1 + k))
      (hPstat.pow (1 + k)) hStatProj_st hStatProj_stat
      (weightedKLDiv_stationaryProj_ne_top hπ (hP.pow (1 + k)))
    rw [hStatProj_eq] at hstep
    rw [hpow_eq]
    calc (weightedKLDiv π (P ^ (1 + k) * P) (stationaryProj π)).toReal
        ≤ klDobrushinCoeff π P * (weightedKLDiv π (P ^ (1 + k)) (stationaryProj π)).toReal := hstep
      _ ≤ klDobrushinCoeff π P *
            (klDobrushinCoeff π P ^ k * (weightedKLDiv π P (stationaryProj π)).toReal) :=
          mul_le_mul_of_nonneg_left ih (klDobrushinCoeff_nonneg π P)
      _ = klDobrushinCoeff π P ^ (k + 1) * (weightedKLDiv π P (stationaryProj π)).toReal := by
          rw [pow_succ']; ring

/-- Submultiplicativity of the KL-divergence Dobrushin coefficient:
$c_{KL}(P_1 P_2) \le c_{KL}(P_1) c_{KL}(P_2)$ for $P_1 \in \mathcal{S}(\pi)$ and
$P_2 \in \mathcal{L}$. -/
theorem klDobrushinCoeff_mul_le {π : S → ℝ} {P₁ P₂ : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP₁ : IsStochasticMatrix P₁) (hP₁stat : IsStationaryMeasure P₁ π)
    (hP₂ : IsStochasticMatrix P₂) :
    klDobrushinCoeff π (P₁ * P₂) ≤ klDobrushinCoeff π P₁ * klDobrushinCoeff π P₂ := by
  rw [klDobrushinCoeff_def]
  refine Real.sSup_le ?_ (mul_nonneg (klDobrushinCoeff_nonneg π P₁) (klDobrushinCoeff_nonneg π P₂))
  rintro r ⟨M, N, hM, hMstat, hN, hNstat, hMN, hfin, rfl⟩
  have hne0 : weightedKLDiv π M N ≠ 0 := fun h0 ↦ hMN ((weightedKLDiv_eq_zero_iff hπ hM hN).mp h0)
  have hpos : 0 < (weightedKLDiv π M N).toReal := ENNReal.toReal_pos hne0 hfin
  have hfin1 : weightedKLDiv π (M * P₁) (N * P₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (weightedKLDiv_mul_le hπ hM hN hP₁)
  have hstep1 := weightedKLDiv_mul_le_klDobrushinCoeff_mul hπ hP₁ hM hMstat hN hNstat hfin
  have hstep2 := weightedKLDiv_mul_le_klDobrushinCoeff_mul hπ hP₂
    (IsStochasticMatrix.mul hM hP₁) (IsStationaryMeasure.mul hMstat hP₁stat)
    (IsStochasticMatrix.mul hN hP₁) (IsStationaryMeasure.mul hNstat hP₁stat) hfin1
  rw [ENNReal.toReal_div, div_le_iff₀ hpos, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  calc (weightedKLDiv π (M * P₁ * P₂) (N * P₁ * P₂)).toReal
      ≤ klDobrushinCoeff π P₂ * (weightedKLDiv π (M * P₁) (N * P₁)).toReal := hstep2
    _ ≤ klDobrushinCoeff π P₂ * (klDobrushinCoeff π P₁ * (weightedKLDiv π M N).toReal) :=
        mul_le_mul_of_nonneg_left hstep1 (klDobrushinCoeff_nonneg π P₂)
    _ = klDobrushinCoeff π P₁ * klDobrushinCoeff π P₂ * (weightedKLDiv π M N).toReal := by ring

/-- Convexity of the KL-divergence Dobrushin coefficient: for $\alpha \in [0, 1]$ and
$P_1, P_2 \in \mathcal{L}$,
$c_{KL}(\alpha P_1 + (1-\alpha) P_2) \le \alpha c_{KL}(P_1) + (1-\alpha) c_{KL}(P_2)$. -/
theorem klDobrushinCoeff_convex_le {π : S → ℝ} {P₁ P₂ : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    klDobrushinCoeff π (α • P₁ + (1 - α) • P₂) ≤
      α * klDobrushinCoeff π P₁ + (1 - α) * klDobrushinCoeff π P₂ := by
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  rw [klDobrushinCoeff_def]
  refine Real.sSup_le ?_ (add_nonneg (mul_nonneg hα0 (klDobrushinCoeff_nonneg π P₁))
    (mul_nonneg h1α0 (klDobrushinCoeff_nonneg π P₂)))
  rintro r ⟨M, N, hM, hMstat, hN, hNstat, hMN, hfin, rfl⟩
  have hne0 : weightedKLDiv π M N ≠ 0 := fun h0 ↦ hMN ((weightedKLDiv_eq_zero_iff hπ hM hN).mp h0)
  have hpos : 0 < (weightedKLDiv π M N).toReal := ENNReal.toReal_pos hne0 hfin
  have hfin1 : weightedKLDiv π (M * P₁) (N * P₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (weightedKLDiv_mul_le hπ hM hN hP₁)
  have hfin2 : weightedKLDiv π (M * P₂) (N * P₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (weightedKLDiv_mul_le hπ hM hN hP₂)
  have hconv := weightedKLDiv_convex_le hπ hα0 hα1
    (IsStochasticMatrix.mul hM hP₁) (IsStochasticMatrix.mul hM hP₂)
    (IsStochasticMatrix.mul hN hP₁) (IsStochasticMatrix.mul hN hP₂)
  rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_smul,
    ← Matrix.mul_smul, ← Matrix.mul_add] at hconv
  have hrhs_ne_top :
      ENNReal.ofReal α * weightedKLDiv π (M * P₁) (N * P₁) +
      ENNReal.ofReal (1 - α) * weightedKLDiv π (M * P₂) (N * P₂) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hconv
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0,
    ENNReal.toReal_ofReal h1α0] at htoReal
  have h1 := weightedKLDiv_mul_le_klDobrushinCoeff_mul hπ hP₁ hM hMstat hN hNstat hfin
  have h2 := weightedKLDiv_mul_le_klDobrushinCoeff_mul hπ hP₂ hM hMstat hN hNstat hfin
  rw [ENNReal.toReal_div, div_le_iff₀ hpos]
  calc (weightedKLDiv π (M * (α • P₁ + (1 - α) • P₂)) (N * (α • P₁ + (1 - α) • P₂))).toReal
      ≤ α * (weightedKLDiv π (M * P₁) (N * P₁)).toReal +
          (1 - α) * (weightedKLDiv π (M * P₂) (N * P₂)).toReal := htoReal
    _ ≤ α * (klDobrushinCoeff π P₁ * (weightedKLDiv π M N).toReal) +
          (1 - α) * (klDobrushinCoeff π P₂ * (weightedKLDiv π M N).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hα0) (mul_le_mul_of_nonneg_left h2 h1α0)
    _ = (α * klDobrushinCoeff π P₁ + (1 - α) * klDobrushinCoeff π P₂) *
          (weightedKLDiv π M N).toReal := by ring

end KLDobrushin

section Section31

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Proposition 3.1 (`prop:deformKLorigKL`), right-deformed identity: for
$\pi \in \mathcal{P}(S)$, $M, N \in \mathcal{L}$, and $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$,
$D^\pi_{KL}(M \| N) = D^Q_{KL}(M \| N)$. -/
theorem weightedKLDiv_eq_rightDeformedKLDiv {π : S → ℝ} {Q M N : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N) :
    weightedKLDiv π M N = rightDeformedKLDiv π Q M N := by
  obtain ⟨ψ, _, rfl⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q).mp ⟨hQ, hQst⟩
  rw [rightDeformedKLDiv_def]
  refine weightedKLDiv_eq_of_edge_bij hπ hM hN
    (IsStochasticMatrix.mul hM hQst) (IsStochasticMatrix.mul hN hQst)
    (Equiv.prodCongr (Equiv.refl S) ψ) ?_ ?_
  · intro p
    simp [mul_permMatrix_apply]
  · intro p
    simp [mul_permMatrix_apply]

/-- Proposition 3.1 (`prop:deformKLorigKL`), left-deformed identity: for
$\pi \in \mathcal{P}(S)$, $M, N \in \mathcal{L}$, and $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$,
$D^\pi_{KL}(M \| N) = {}^Q D_{KL}(M \| N)$. -/
theorem weightedKLDiv_eq_leftDeformedKLDiv {π : S → ℝ} {Q M N : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N) :
    weightedKLDiv π M N = leftDeformedKLDiv π Q M N := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    (isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q).mp ⟨hQ, hQst⟩
  obtain ⟨hinv, hπψ⟩ := (isEquiProbInvolution_iff π ψ).mp hψ
  rw [leftDeformedKLDiv_def]
  refine weightedKLDiv_eq_of_edge_bij hπ hM hN
    (IsStochasticMatrix.mul hQst hM) (IsStochasticMatrix.mul hQst hN)
    (Equiv.prodCongr ψ (Equiv.refl S)) ?_ ?_
  · intro p
    simp [permMatrix_mul_apply, hinv, ← hπψ]
  · intro p
    simp [permMatrix_mul_apply, hinv, ← hπψ]

/-- Proposition 3.2 (`prop:converge`), Equation \eqref{eq:compare}: one-step contraction measured
by $D^\pi_{KL}$ agrees for $P, PQ, QP, QPQ$. -/
theorem weightedKLDiv_stationaryProj_eq_all {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    weightedKLDiv π P (stationaryProj π) = weightedKLDiv π (P * Q) (stationaryProj π) ∧
    weightedKLDiv π (P * Q) (stationaryProj π) = weightedKLDiv π (Q * P) (stationaryProj π) ∧
    weightedKLDiv π (Q * P) (stationaryProj π) =
      weightedKLDiv π (Q * P * Q) (stationaryProj π) := by
  have hQstat : IsStationaryMeasure Q π :=
    isStationaryMeasure_of_isIsometricInvolution hπ hQ hQst
  have hStatProj_st : IsStochasticMatrix (stationaryProj π) :=
    ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simpa [stationaryProj_apply] using hπ.sum_eq_one⟩
  have h1 : weightedKLDiv π P (stationaryProj π) = weightedKLDiv π (P * Q) (stationaryProj π) := by
    rw [weightedKLDiv_eq_rightDeformedKLDiv hπ hQ hQst hP hStatProj_st, rightDeformedKLDiv_def,
      stationaryProj_mul_of_stationary hQstat]
  have h2 : weightedKLDiv π P (stationaryProj π) = weightedKLDiv π (Q * P) (stationaryProj π) := by
    rw [weightedKLDiv_eq_leftDeformedKLDiv hπ hQ hQst hP hStatProj_st, leftDeformedKLDiv_def,
      mul_stationaryProj_of_stochastic hQst]
  have h3 : weightedKLDiv π (Q * P) (stationaryProj π) =
      weightedKLDiv π (Q * P * Q) (stationaryProj π) := by
    rw [weightedKLDiv_eq_rightDeformedKLDiv hπ hQ hQst (IsStochasticMatrix.mul hQst hP)
        hStatProj_st,
      rightDeformedKLDiv_def, stationaryProj_mul_of_stationary hQstat]
  exact ⟨h1, h1.symm.trans h2, h3⟩

/-- Proposition 3.2 (`prop:converge`), Equation \eqref{eq:compare3}: the KL-divergence Dobrushin
coefficient agrees for $P, PQ, QP, QPQ$. -/
theorem klDobrushinCoeff_eq_all {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    klDobrushinCoeff π P = klDobrushinCoeff π (P * Q) ∧
    klDobrushinCoeff π (P * Q) = klDobrushinCoeff π (Q * P) ∧
    klDobrushinCoeff π (Q * P) = klDobrushinCoeff π (Q * P * Q) := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hQstat : IsStationaryMeasure Q π :=
    isStationaryMeasure_of_isIsometricInvolution hπ hQ hQst
  have hQle : klDobrushinCoeff π Q ≤ 1 := klDobrushinCoeff_le_one hπ hQst
  have hright : ∀ A : Matrix S S ℝ, IsStochasticMatrix A → IsStationaryMeasure A π →
      klDobrushinCoeff π A = klDobrushinCoeff π (A * Q) := by
    intro A hA hAstat
    apply le_antisymm
    · calc klDobrushinCoeff π A
          = klDobrushinCoeff π (A * Q * Q) := by rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]
        _ ≤ klDobrushinCoeff π (A * Q) * klDobrushinCoeff π Q :=
            klDobrushinCoeff_mul_le hπ (IsStochasticMatrix.mul hA hQst)
              (IsStationaryMeasure.mul hAstat hQstat) hQst
        _ ≤ klDobrushinCoeff π (A * Q) * 1 :=
            mul_le_mul_of_nonneg_left hQle (klDobrushinCoeff_nonneg π (A * Q))
        _ = klDobrushinCoeff π (A * Q) := mul_one _
    · calc klDobrushinCoeff π (A * Q)
          ≤ klDobrushinCoeff π A * klDobrushinCoeff π Q :=
            klDobrushinCoeff_mul_le hπ hA hAstat hQst
        _ ≤ klDobrushinCoeff π A * 1 :=
            mul_le_mul_of_nonneg_left hQle (klDobrushinCoeff_nonneg π A)
        _ = klDobrushinCoeff π A := mul_one _
  have hleft : klDobrushinCoeff π P = klDobrushinCoeff π (Q * P) := by
    apply le_antisymm
    · calc klDobrushinCoeff π P
          = klDobrushinCoeff π (Q * (Q * P)) := by rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul]
        _ ≤ klDobrushinCoeff π Q * klDobrushinCoeff π (Q * P) :=
            klDobrushinCoeff_mul_le hπ hQst hQstat (IsStochasticMatrix.mul hQst hP)
        _ ≤ 1 * klDobrushinCoeff π (Q * P) :=
            mul_le_mul_of_nonneg_right hQle (klDobrushinCoeff_nonneg π (Q * P))
        _ = klDobrushinCoeff π (Q * P) := one_mul _
    · calc klDobrushinCoeff π (Q * P)
          ≤ klDobrushinCoeff π Q * klDobrushinCoeff π P :=
            klDobrushinCoeff_mul_le hπ hQst hQstat hP
        _ ≤ 1 * klDobrushinCoeff π P :=
            mul_le_mul_of_nonneg_right hQle (klDobrushinCoeff_nonneg π P)
        _ = klDobrushinCoeff π P := one_mul _
  have h1 := hright P hP hPstat
  have h3 := hright (Q * P) (IsStochasticMatrix.mul hQst hP) (IsStationaryMeasure.mul hQstat hPstat)
  exact ⟨h1, h1.symm.trans hleft, h3⟩

/-- Proposition 3.2 (`prop:converge`), Equation \eqref{eq:compare4}: the projection
$\overline{P}(Q)$ is trace-preserving, $\mathrm{Tr}(P) = \mathrm{Tr}(Q P^* Q) =
\mathrm{Tr}(\overline{P}(Q))$. -/
theorem trace_permutedMixture_eq {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) :
    P.trace = (Q * weightedAdjoint π P * Q).trace ∧
    (Q * weightedAdjoint π P * Q).trace = (permutedMixture π Q P).trace := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hadj_tr : (weightedAdjoint π P).trace = P.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, weightedAdjoint_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [div_self (hπ.ne_zero x), one_mul]
  have hconj : (Q * weightedAdjoint π P * Q).trace = P.trace := by
    calc (Q * weightedAdjoint π P * Q).trace
        = (Q * (weightedAdjoint π P * Q)).trace := by rw [Matrix.mul_assoc]
      _ = (weightedAdjoint π P * Q * Q).trace := Matrix.trace_mul_comm _ _
      _ = (weightedAdjoint π P * (Q * Q)).trace := by rw [Matrix.mul_assoc]
      _ = (weightedAdjoint π P).trace := by rw [hQ2, Matrix.mul_one]
      _ = P.trace := hadj_tr
  have hmix : (permutedMixture π Q P).trace = P.trace := by
    rw [permutedMixture_def, Matrix.trace_smul, Matrix.trace_add, hconj, smul_eq_mul]
    ring
  exact ⟨hconj.symm, hconj.trans hmix.symm⟩

/-- Proposition 3.3 (`prop:converge2`), Pythagorean identity at $\Pi$:
$D^\pi_{KL}(\overline{P}(Q) \| \Pi) \le D^\pi_{KL}(P \| \overline{P}(Q)) +
D^\pi_{KL}(\overline{P}(Q) \| \Pi) = D^\pi_{KL}(P \| \Pi)$, with equality iff
$P \in \mathcal{L}(\pi, Q)$. -/
theorem weightedKLDiv_permutedMixture_stationaryProj_pythagorean {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) ≤
      weightedKLDiv π P (permutedMixture π Q P) +
      weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) ∧
    weightedKLDiv π P (permutedMixture π Q P) +
      weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) =
      weightedKLDiv π P (stationaryProj π) ∧
    (weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) =
      weightedKLDiv π P (stationaryProj π) ↔ IsPiQSelfAdjoint π Q P) := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hStatProj_piq : IsPiQSelfAdjoint π Q (stationaryProj π) :=
    isPiQSelfAdjoint_stationaryProj hπ hQ hQst
  obtain ⟨hStatProj_st, _, _⟩ := (isPiQSelfAdjoint_iff π Q _).mp hStatProj_piq
  have hM_piq : IsPiQSelfAdjoint π Q (permutedMixture π Q P) :=
    isPiQSelfAdjoint_permutedMixture hπ hP hPstat hQ hQst
  obtain ⟨hM_st, _, _⟩ := (isPiQSelfAdjoint_iff π Q _).mp hM_piq
  have hpyth : weightedKLDiv π P (permutedMixture π Q P) +
      weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) =
      weightedKLDiv π P (stationaryProj π) := by
    rw [weightedKLDiv_eq_rightDeformedKLDiv hπ hQ hQst hP hM_st,
      weightedKLDiv_eq_rightDeformedKLDiv hπ hQ hQst hM_st hStatProj_st,
      weightedKLDiv_eq_rightDeformedKLDiv hπ hQ hQst hP hStatProj_st]
    exact (rightDeformedKLDiv_pythagorean hπ hP hPstat hQ hQst hStatProj_piq).symm
  refine ⟨le_add_self, hpyth, ?_⟩
  rw [← hpyth]
  have hfin : weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) ≠ ⊤ :=
    weightedKLDiv_stationaryProj_ne_top hπ hM_st
  constructor
  · intro heq
    have h0 : weightedKLDiv π P (permutedMixture π Q P) = 0 :=
      (ENNReal.add_left_inj hfin).mp (by simpa [zero_add] using heq.symm)
    have hPeq : P = permutedMixture π Q P :=
      (weightedKLDiv_eq_zero_iff hπ hP hM_st).mp h0
    rwa [hPeq]
  · intro hPpiq
    obtain ⟨_, _, hPadj⟩ := (isPiQSelfAdjoint_iff π Q P).mp hPpiq
    have hPeq : permutedMixture π Q P = P := by
      rw [permutedMixture_def, hPadj]
      have hQconj : Q * (Q * P * Q) * Q = P := by
        calc Q * (Q * P * Q) * Q = (Q * Q) * P * (Q * Q) := by simp [Matrix.mul_assoc]
          _ = P := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
      rw [hQconj]
      ext x y
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hPeq, (weightedKLDiv_eq_zero_iff hπ hP hP).mpr rfl, zero_add]

/-- Proposition 3.3 (`prop:converge2`), Dobrushin monotonicity for $\pi$-reversible $P$:
$c_{KL}(\overline{P}(Q)) \le c_{KL}(P)$. -/
theorem klDobrushinCoeff_permutedMixture_le {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    klDobrushinCoeff π (permutedMixture π Q P) ≤ klDobrushinCoeff π P := by
  have hPstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
  have hQPQ_st : IsStochasticMatrix (Q * P * Q) :=
    IsStochasticMatrix.mul (IsStochasticMatrix.mul hQst hP) hQst
  have hmix : permutedMixture π Q P =
      (1 / 2 : ℝ) • P + (1 - (1 / 2 : ℝ)) • (Q * P * Q) := by
    rw [← piQMix_def, piQMix_half_eq_permutedMixture hπ.pos hrev]
  have hconv := klDobrushinCoeff_convex_le hπ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hP hQPQ_st
  rw [← hmix] at hconv
  have hEq := klDobrushinCoeff_eq_all hπ hP hPstat hQ hQst
  have hQPQ_eq : klDobrushinCoeff π (Q * P * Q) = klDobrushinCoeff π P :=
    (hEq.1.trans (hEq.2.1.trans hEq.2.2)).symm
  rw [hQPQ_eq] at hconv
  linarith

/-- Remark 3.1: $D^\pi_{KL}(\overline{P}(Q) \| \Pi) =
D^\pi_{KL}(\frac{1}{2}(PQ + Q P^*) \| \Pi)$. -/
theorem weightedKLDiv_permutedMixture_eq_half_PQ_add_QPstar {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) =
      weightedKLDiv π ((1 / 2 : ℝ) • (P * Q + Q * weightedAdjoint π P)) (stationaryProj π) := by
  obtain ⟨hQ2, _⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hM_piq := isPiQSelfAdjoint_permutedMixture hπ hP hPstat hQ hQst
  obtain ⟨hM_st, _, _⟩ := (isPiQSelfAdjoint_iff π Q _).mp hM_piq
  have h1 := (weightedKLDiv_stationaryProj_eq_all hπ hM_st hQ hQst).1
  rw [h1]
  congr 1
  rw [permutedMixture_def, Matrix.smul_mul, Matrix.add_mul]
  congr 1; congr 1
  calc Q * weightedAdjoint π P * Q * Q = Q * weightedAdjoint π P * (Q * Q) := by
        simp [Matrix.mul_assoc]
    _ = Q * weightedAdjoint π P := by rw [hQ2, Matrix.mul_one]

/-- Helper: for $\pi$-reversible $P$, $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, and
$\alpha \in [0, 1]$, the mixture $\overline{P}_\alpha(Q)$ is stochastic and $\pi$-reversible. -/
private lemma isStochastic_and_reversible_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (piQMix α Q P) ∧ IsReversibleMeasure (piQMix α Q P) π := by
  obtain ⟨_, hQadj⟩ := (isIsometricInvolution_iff π Q).mp hQ
  have hQPQ_st : IsStochasticMatrix (Q * P * Q) :=
    IsStochasticMatrix.mul (IsStochasticMatrix.mul hQst hP) hQst
  refine ⟨?_, ?_⟩
  · rw [piQMix_def]
    exact isStochasticMatrix_convex hα.1 hα.2 hP hQPQ_st
  · rw [isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos]
    have hPadj : weightedAdjoint π P = P :=
      (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hrev
    have hQPQ_adj : weightedAdjoint π (Q * P * Q) = Q * P * Q := by
      rw [weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero, hPadj, hQadj,
        Matrix.mul_assoc]
    ext x y
    have h1 := congrFun (congrFun hPadj x) y
    have h2 := congrFun (congrFun hQPQ_adj x) y
    simp only [weightedAdjoint_apply, piQMix_apply] at h1 h2 ⊢
    calc π y / π x * (α * P y x + (1 - α) * (Q * P * Q) y x)
        = α * (π y / π x * P y x) + (1 - α) * (π y / π x * (Q * P * Q) y x) := by ring
      _ = α * P x y + (1 - α) * (Q * P * Q) x y := by rw [h1, h2]

/-- Corollary 3.1 (`cor:optimal1/2`), KL optimality: for $P \in \mathcal{L}(\pi)$,
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, and $\alpha \in [0, 1]$,
$D^\pi_{KL}(\overline{P}(Q) \| \Pi) \le D^\pi_{KL}(\overline{P}_\alpha(Q) \| \Pi)$. -/
theorem weightedKLDiv_permutedMixture_le_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    weightedKLDiv π (permutedMixture π Q P) (stationaryProj π) ≤
      weightedKLDiv π (piQMix α Q P) (stationaryProj π) := by
  have ⟨hMix_st, hMix_rev⟩ := isStochastic_and_reversible_piQMix hπ hP hrev hQ hQst hα
  have hpyth := weightedKLDiv_permutedMixture_stationaryProj_pythagorean hπ hMix_st
    (hMix_rev.isStationaryMeasure hMix_st) hQ hQst
  have hle : weightedKLDiv π (permutedMixture π Q (piQMix α Q P)) (stationaryProj π) ≤
      weightedKLDiv π (piQMix α Q P) (stationaryProj π) := hpyth.1.trans_eq hpyth.2.1
  rwa [permutedMixture_piQMix hπ hrev hQ α] at hle

/-- Corollary 3.1 (`cor:optimal1/2`), KL minimum attainment at $\alpha = 1/2$. -/
theorem isLeast_weightedKLDiv_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsLeast
      ((fun α : ℝ ↦ weightedKLDiv π (piQMix α Q P) (stationaryProj π)) '' Set.Icc (0 : ℝ) 1)
      (weightedKLDiv π (permutedMixture π Q P) (stationaryProj π)) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [piQMix_half_eq_permutedMixture hπ.pos hrev]
  · rintro _ ⟨α, hα, rfl⟩
    exact weightedKLDiv_permutedMixture_le_piQMix hπ hP hrev hQ hQst hα

/-- Corollary 3.1 (`cor:optimal1/2`), Dobrushin optimality: for $P \in \mathcal{L}(\pi)$,
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, and $\alpha \in [0, 1]$,
$c_{KL}(\overline{P}(Q)) \le c_{KL}(\overline{P}_\alpha(Q))$. -/
theorem klDobrushinCoeff_permutedMixture_le_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ} {α : ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    klDobrushinCoeff π (permutedMixture π Q P) ≤ klDobrushinCoeff π (piQMix α Q P) := by
  have ⟨hMix_st, hMix_rev⟩ := isStochastic_and_reversible_piQMix hπ hP hrev hQ hQst hα
  have hle := klDobrushinCoeff_permutedMixture_le hπ hMix_st hMix_rev hQ hQst
  rwa [permutedMixture_piQMix hπ hrev hQ α] at hle

/-- Corollary 3.1 (`cor:optimal1/2`), Dobrushin minimum attainment at $\alpha = 1/2$. -/
theorem isLeast_klDobrushinCoeff_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsLeast
      ((fun α : ℝ ↦ klDobrushinCoeff π (piQMix α Q P)) '' Set.Icc (0 : ℝ) 1)
      (klDobrushinCoeff π (permutedMixture π Q P)) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [piQMix_half_eq_permutedMixture hπ.pos hrev]
  · rintro _ ⟨α, hα, rfl⟩
    exact klDobrushinCoeff_permutedMixture_le_piQMix hπ hP hrev hQ hQst hα

end Section31

end Papers.arxiv_2411_08295
