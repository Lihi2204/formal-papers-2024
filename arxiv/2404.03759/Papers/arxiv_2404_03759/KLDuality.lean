module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v1),
   https://arxiv.org/abs/2404.03759v1, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_03759.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner KL-Regularized Variational Duality and Gibbs Stationarity

Formalization of the Kullback–Leibler variational duality, Lagrangian stationarity, and upstream
`entropicRisk` / `gibbsPosterior` bridges from Section 4 (`L288–360`) of *Localized Distributional
Robustness in Submodular Multi-Task Subset Selection* (`arXiv:2404.03759v1`).

## Main declarations

* **Gibbs well-posedness and outer atom identity**: `gibbsPartition_pos`, `gibbsDist_nonneg`,
  `sum_gibbsDist`, `isProbDist_gibbsDist`, `gibbsDist_absolutelyContinuous`,
  `gibbsDist_eq_zero_iff`, `gibbsDist_pos_iff`, `robustAtomSum_eq_one_sub`,
  `robustAtomSum_nonneg_of_nonneg`, `robustAtomSum_lt_one`, `robustObj_eq_outerLogFn`.
* **Inner KL variational duality**: `klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv`,
  `robustObj_le_klInnerObj`, `klInnerObj_gibbsDist`, `isLeast_klInnerObj`,
  `klInnerObj_eq_robustObj_iff`, `existsUnique_gibbsDist_minimizer`.
* **Upstream measure-theoretic bridges**: `robustObj_eq_neg_entropicRisk`,
  `gibbsDist_toPMF_toMeasure_eq_gibbsPosterior`,
  `klInnerObj_eq_lam_mul_toReal_klDiv_add_integral`.
* **Inner Lagrangian KKT stationarity**: `klInnerLagrangian_eq_klInnerObj_of_sum_eq_one`,
  `lam_add_optMu_eq`, `klInnerLagrangian_gibbsDist`, `hasDerivAt_klInnerLagrangian_update`,
  `hasDerivAt_klInnerLagrangian_update_gibbsDist`, `robustObj_le_klInnerLagrangian`,
  `klInnerLagrangian_eq_robustObj_iff`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v1`):
  Section 4, `\eqref{eq:novel-objective}`–`\eqref{eq:novel-clean}` (`L288–360`) and
  `\eqref{eq:optmalPi}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for support-boundary errata in
subsequent limit/fixed-point statements).
-/

public section

namespace Papers.arxiv_2404_03759

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Private helper lemmas for finite KL divergence -/

section PrivateHelpers

private lemma klTerm_sub_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ (if a = 0 then 0 else a * Real.log (a / b)) - (a - b) := by
  split_ifs with ha0
  · linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlog := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos ha_pos hb)) ha_pos.le
    rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hlog
    linarith

private lemma klTerm_sub_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (if a = 0 then 0 else a * Real.log (a / b)) - (a - b) = 0 ↔ a = b := by
  constructor
  · intro h
    split_ifs at h with ha0
    · linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_contra hne
      have hinv_ne : b / a ≠ 1 := fun heq ↦ hne ((div_eq_one_iff_eq ha_pos.ne').mp heq).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hinv_ne
      rw [← inv_div a b, Real.log_inv, inv_div] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt ha_pos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hmul
      linarith
  · rintro rfl
    simp [hb.ne']

/-- Relative entropy `finKlDiv P Q` vanishes if and only if `P = Q` (assuming `P ≪ Q`). -/
theorem finKlDiv_eq_zero_iff {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ i, Q i = 0 → P i = 0) :
    finKlDiv P Q = 0 ↔ P = Q := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ by subst h; exact finKlDiv_self P⟩
  let d : ι → ℝ := fun i ↦
    (if P i = 0 then 0 else P i * Real.log (P i / Q i)) - (P i - Q i)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    by_cases hQi : 0 < Q i
    · exact klTerm_sub_nonneg (hP.nonneg i) hQi
    · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
      simp [d, hPQ i hQi0, hQi0]
  have hd_sum : ∑ i : ι, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← finKlDiv_apply, hkl, hP.sum_eq_one, hQ.sum_eq_one,
      sub_self]
  ext i
  have hdi : d i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd_nn j)).mp hd_sum i (Finset.mem_univ i)
  by_cases hQi : 0 < Q i
  · exact (klTerm_sub_eq_zero_iff (hP.nonneg i) hQi).mp hdi
  · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
    rw [hPQ i hQi0, hQi0]

end PrivateHelpers

/-! ### Well-posedness of Gibbs distribution and outer composition -/

section GibbsWellPosedness

variable {ι E : Type*}

/-- Under any reference probability distribution `Q`, the exponential Gibbs partition sum
`∑ j, Q j * exp (-f j S / lam)` is strictly positive for every `lam : ℝ`. -/
theorem gibbsPartition_pos [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    0 < ∑ j : ι, Q j * Real.exp (-f j S / lam) := by
  obtain ⟨j₀, hj₀⟩ := hQ.exists_pos
  have hterm : 0 < Q j₀ * Real.exp (-f j₀ S / lam) := mul_pos hj₀ (Real.exp_pos _)
  have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ Q j * Real.exp (-f j S / lam) := fun j _ ↦
    mul_nonneg (hQ.nonneg j) (Real.exp_pos _).le
  exact hterm.trans_le (Finset.single_le_sum hnn (Finset.mem_univ j₀))

/-- Every coordinate of `gibbsDist f Q lam S` is nonnegative when `Q` is a probability
distribution. -/
theorem gibbsDist_nonneg [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) (i : ι) :
    0 ≤ gibbsDist f Q lam S i := by
  rw [gibbsDist_apply]
  exact div_nonneg (mul_nonneg (hQ.nonneg i) (Real.exp_pos _).le)
    (gibbsPartition_pos f hQ lam S).le

/-- The coordinates of `gibbsDist f Q lam S` sum to `1` whenever `Q` is a probability
distribution. -/
theorem sum_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    ∑ i : ι, gibbsDist f Q lam S i = 1 := by
  simp_rw [gibbsDist_apply, ← Finset.sum_div]
  exact div_self (gibbsPartition_pos f hQ lam S).ne'

/-- For any reference probability distribution `Q`, the closed-form Gibbs distribution
`gibbsDist f Q lam S` is itself a probability distribution. -/
theorem isProbDist_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    IsProbDist (gibbsDist f Q lam S) :=
  isProbDist_iff.mpr ⟨gibbsDist_nonneg f hQ lam S, sum_gibbsDist f hQ lam S⟩

/-- Absolute continuity of `gibbsDist`: if `Q i = 0`, then `gibbsDist f Q lam S i = 0`. -/
theorem gibbsDist_absolutelyContinuous [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) {i : ι} (hQi : Q i = 0) :
    gibbsDist f Q lam S i = 0 := by
  rw [gibbsDist_apply, hQi, zero_mul, zero_div]

/-- Support preservation: `gibbsDist f Q lam S i = 0` if and only if `Q i = 0`. -/
theorem gibbsDist_eq_zero_iff [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) (i : ι) :
    gibbsDist f Q lam S i = 0 ↔ Q i = 0 := by
  rw [gibbsDist_apply, div_eq_zero_iff, mul_eq_zero]
  simp [(gibbsPartition_pos f hQ lam S).ne', Real.exp_ne_zero _]

/-- Strict positivity equivalence: `0 < gibbsDist f Q lam S i` if and only if `0 < Q i`. -/
theorem gibbsDist_pos_iff [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) (i : ι) :
    0 < gibbsDist f Q lam S i ↔ 0 < Q i := by
  constructor
  · intro h
    by_contra hle
    have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hle) (hQ.nonneg i)
    rw [gibbsDist_absolutelyContinuous f Q lam S hQi0] at h
    exact lt_irrefl 0 h
  · intro hQi
    rw [gibbsDist_apply]
    exact div_pos (mul_pos hQi (Real.exp_pos _)) (gibbsPartition_pos f hQ lam S)

/-- When `Q` sums to `1`, `robustAtomSum f Q lam S = 1 - ∑ i, Q i * exp (-f i S / lam)`. -/
theorem robustAtomSum_eq_one_sub [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (lam : ℝ) (S : Finset E) :
    robustAtomSum f Q lam S = 1 - ∑ i : ι, Q i * Real.exp (-f i S / lam) := by
  rw [robustAtomSum_apply]
  have hsub : (fun i : ι ↦ Q i * (1 - Real.exp (-f i S / lam))) =
      fun i : ι ↦ Q i - Q i * Real.exp (-f i S / lam) := by
    ext i
    ring
  rw [hsub, Finset.sum_sub_distrib, hQ.sum_eq_one]

/-- When all task values `f i S` are nonnegative, `Q ≥ 0`, and `0 < lam`,
`0 ≤ robustAtomSum f Q lam S`. -/
theorem robustAtomSum_nonneg_of_nonneg [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ}
    (hQ : ∀ i : ι, 0 ≤ Q i) {lam : ℝ} (hlam : 0 < lam) {S : Finset E}
    (hf : ∀ i : ι, 0 ≤ f i S) :
    0 ≤ robustAtomSum f Q lam S := by
  rw [robustAtomSum_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ i) ?_
  have harg : -f i S / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf i)) hlam.le
  linarith [Real.exp_le_one_iff.mpr harg]

/-- For every probability distribution `Q` and `lam : ℝ`, `robustAtomSum f Q lam S < 1`. -/
theorem robustAtomSum_lt_one [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    robustAtomSum f Q lam S < 1 := by
  rw [robustAtomSum_eq_one_sub f hQ lam S]
  linarith [gibbsPartition_pos f hQ lam S]

/-- Decomposition identity expressing the dualized objective `robustObj` as the outer logarithm
composition `outerLogFn lam (robustAtomSum f Q lam S)`. -/
theorem robustObj_eq_outerLogFn [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (lam : ℝ) (S : Finset E) :
    robustObj f Q lam S = outerLogFn lam (robustAtomSum f Q lam S) := by
  rw [robustObj_apply, outerLogFn_apply, robustAtomSum_eq_one_sub f hQ lam S, sub_sub_cancel]

end GibbsWellPosedness

/-! ### Inner KL-regularized duality, entropic risk bridge, and Lagrangian stationarity -/

section InnerVariationalDuality

variable {ι E : Type*}

/-- Ratio representation of `gibbsDist f Q lam S i / Q i` when `Q i ≠ 0`. -/
theorem gibbsDist_div_ref [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam : ℝ)
    (S : Finset E) {i : ι} (hQi : Q i ≠ 0) :
    gibbsDist f Q lam S i / Q i =
      Real.exp (-f i S / lam) / ∑ j : ι, Q j * Real.exp (-f j S / lam) := by
  rw [gibbsDist_apply, div_div, mul_comm (∑ j : ι, Q j * Real.exp (-f j S / lam)) (Q i),
    ← div_div, mul_div_cancel_left₀ _ hQi]

private lemma klInnerLagrangian_sub_robustObj_eq [Fintype ι] {f : ι → Finset E → ℝ}
    {Q P : ι → ℝ} (hQ : IsProbDist Q) (hP_nn : ∀ i : ι, 0 ≤ P i)
    (hPQ : ∀ i : ι, Q i = 0 → P i = 0) {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    klInnerLagrangian f Q P lam (-lam - robustObj f Q lam S) S - robustObj f Q lam S =
      lam * ∑ i : ι, ((if P i = 0 then 0 else P i * Real.log (P i / gibbsDist f Q lam S i)) -
        (P i - gibbsDist f Q lam S i)) := by
  set Z : ℝ := ∑ j : ι, Q j * Real.exp (-f j S / lam)
  have hZ_pos : 0 < Z := gibbsPartition_pos f hQ lam S
  have hterm : ∀ i : ι,
      P i * f i S + lam * (if P i = 0 then 0 else P i * Real.log (P i / Q i)) +
        (-lam + lam * Real.log Z) * P i + lam * gibbsDist f Q lam S i =
        lam * ((if P i = 0 then 0 else P i * Real.log (P i / gibbsDist f Q lam S i)) -
          (P i - gibbsDist f Q lam S i)) := fun i ↦ by
    split_ifs with hPi
    · simp [hPi]
    · have hPi_pos : 0 < P i := lt_of_le_of_ne (hP_nn i) (Ne.symm hPi)
      have hQi_pos : 0 < Q i := lt_of_le_of_ne (hQ.nonneg i) (Ne.symm fun h ↦ hPi (hPQ i h))
      have hPstar_pos : 0 < gibbsDist f Q lam S i := (gibbsDist_pos_iff f hQ lam S i).mpr hQi_pos
      have hdiv : P i / gibbsDist f Q lam S i =
          (P i / Q i) / (gibbsDist f Q lam S i / Q i) := by
        field_simp [hQi_pos.ne']
      rw [hdiv, Real.log_div (div_ne_zero hPi_pos.ne' hQi_pos.ne')
          (div_ne_zero hPstar_pos.ne' hQi_pos.ne'),
        gibbsDist_div_ref f Q lam S hQi_pos.ne',
        Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
      have hmul : lam * (P i * (-f i S / lam)) = -(P i * f i S) := by
        rw [neg_div, mul_neg, mul_neg, mul_left_comm, mul_div_cancel₀ _ hlam, mul_comm]
      simp only [mul_sub]
      rw [hmul]
      ring
  rw [klInnerLagrangian_apply, finKlDiv_apply, robustObj_apply]
  have hkl_mul : lam * ∑ i : ι, (if P i = 0 then 0 else P i * Real.log (P i / Q i)) =
      ∑ i : ι, lam * (if P i = 0 then 0 else P i * Real.log (P i / Q i)) :=
    Finset.mul_sum _ _ _
  have hmu_eq : -lam - -lam * Real.log Z = -lam + lam * Real.log Z := by ring
  have hmu_sum : (-lam + lam * Real.log Z) * ∑ i : ι, P i =
      ∑ i : ι, (-lam + lam * Real.log Z) * P i := Finset.mul_sum _ _ _
  have hrest : -(-lam + lam * Real.log Z) - -lam * Real.log Z =
      lam * ∑ i : ι, gibbsDist f Q lam S i := by
    rw [sum_gibbsDist f hQ lam S, mul_one]
    ring
  rw [hmu_eq, hkl_mul, hmu_sum]
  calc (∑ i : ι, P i * f i S) +
        (∑ i : ι, lam * (if P i = 0 then 0 else P i * Real.log (P i / Q i))) +
        (∑ i : ι, (-lam + lam * Real.log Z) * P i) - (-lam + lam * Real.log Z) -
        -lam * Real.log Z
      = ((∑ i : ι, P i * f i S) +
          (∑ i : ι, lam * (if P i = 0 then 0 else P i * Real.log (P i / Q i))) +
          (∑ i : ι, (-lam + lam * Real.log Z) * P i)) +
          lam * ∑ i : ι, gibbsDist f Q lam S i := by
        rw [← hrest]; ring
    _ = ∑ i : ι, (P i * f i S + lam * (if P i = 0 then 0 else P i * Real.log (P i / Q i)) +
          (-lam + lam * Real.log Z) * P i + lam * gibbsDist f Q lam S i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ = lam * ∑ i : ι, ((if P i = 0 then 0 else P i * Real.log (P i / gibbsDist f Q lam S i)) -
          (P i - gibbsDist f Q lam S i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- **Exact finite Bregman–KL variational identity**: for any probability distribution `P`
absolutely continuous with respect to `Q` and `lam ≠ 0`, the inner KL-regularized gap
`klInnerObj f Q P lam S - robustObj f Q lam S` equals `lam * finKlDiv P (gibbsDist f Q lam S)`.
-/
theorem klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv [Fintype ι]
    {f : ι → Finset E → ℝ} {Q P : ι → ℝ} (hQ : IsProbDist Q) (hP : IsProbDist P)
    (hPQ : ∀ i : ι, Q i = 0 → P i = 0) {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    klInnerObj f Q P lam S - robustObj f Q lam S = lam * finKlDiv P (gibbsDist f Q lam S) := by
  have hgap := klInnerLagrangian_sub_robustObj_eq (f := f) hQ hP.nonneg hPQ hlam S
  rw [klInnerLagrangian_apply, hP.sum_eq_one, mul_one, add_sub_cancel_right,
    ← klInnerObj_apply] at hgap
  rw [hgap]
  congr 1
  simp only [Finset.sum_sub_distrib, ← finKlDiv_apply, hP.sum_eq_one,
    sum_gibbsDist f hQ lam S, sub_self, sub_zero]

/-- **Inner KL variational lower bound**: for `0 < lam` and every `P` with `IsProbDist P` and
`Q i = 0 → P i = 0`, `robustObj f Q lam S ≤ klInnerObj f Q P lam S`. -/
theorem robustObj_le_klInnerObj [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) (hP : IsProbDist P) (hPQ : ∀ i : ι, Q i = 0 → P i = 0)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    robustObj f Q lam S ≤ klInnerObj f Q P lam S := by
  have hgap := klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv (f := f) hQ hP hPQ hlam.ne' S
  have hkl_nn : 0 ≤ finKlDiv P (gibbsDist f Q lam S) :=
    finKlDiv_nonneg hP (isProbDist_gibbsDist f hQ lam S) fun i hi ↦
      hPQ i ((gibbsDist_eq_zero_iff f hQ lam S i).mp hi)
  linarith [mul_nonneg hlam.le hkl_nn]

/-- **Attainment at the Gibbs optimizer**: `klInnerObj f Q (gibbsDist f Q lam S) lam S` equals
`robustObj f Q lam S` whenever `lam ≠ 0`. -/
theorem klInnerObj_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    klInnerObj f Q (gibbsDist f Q lam S) lam S = robustObj f Q lam S := by
  have hgap := klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv (f := f) hQ
    (isProbDist_gibbsDist f hQ lam S) (fun i ↦ gibbsDist_absolutelyContinuous f Q lam S) hlam S
  rw [finKlDiv_self, mul_zero] at hgap
  linarith

/-- **Variational `IsLeast` characterization**: `robustObj f Q lam S` is the least value of
`klInnerObj f Q P lam S` over all probability distributions `P` absolutely continuous with
respect to `Q`. -/
theorem isLeast_klInnerObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    IsLeast
      ((fun P : ι → ℝ ↦ klInnerObj f Q P lam S) ''
        {P : ι → ℝ | IsProbDist P ∧ ∀ i : ι, Q i = 0 → P i = 0})
      (robustObj f Q lam S) := by
  refine ⟨⟨gibbsDist f Q lam S, ⟨isProbDist_gibbsDist f hQ lam S, fun i ↦
    gibbsDist_absolutelyContinuous f Q lam S⟩, klInnerObj_gibbsDist f hQ hlam.ne' S⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, hPQ⟩, rfl⟩
  exact robustObj_le_klInnerObj hQ hP hPQ hlam S

/-- **Equality characterization**: for `0 < lam` and `P` absolutely continuous with respect to `Q`,
`klInnerObj f Q P lam S = robustObj f Q lam S` if and only if `P = gibbsDist f Q lam S`. -/
theorem klInnerObj_eq_robustObj_iff [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) (hP : IsProbDist P) (hPQ : ∀ i : ι, Q i = 0 → P i = 0)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    klInnerObj f Q P lam S = robustObj f Q lam S ↔ P = gibbsDist f Q lam S := by
  constructor
  · intro heq
    have hgap := klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv (f := f) hQ hP hPQ hlam.ne' S
    rw [heq, sub_self, eq_comm, mul_eq_zero] at hgap
    exact (finKlDiv_eq_zero_iff hP (isProbDist_gibbsDist f hQ lam S) fun i hi ↦
      hPQ i ((gibbsDist_eq_zero_iff f hQ lam S i).mp hi)).mp (hgap.resolve_left hlam.ne')
  · rintro rfl
    exact klInnerObj_gibbsDist f hQ hlam.ne' S

/-- **Existence and uniqueness of the inner KL-regularized minimizer**: `gibbsDist f Q lam S` is
the unique probability distribution `P` absolutely continuous with respect to `Q` attaining
`robustObj f Q lam S`. -/
theorem existsUnique_gibbsDist_minimizer [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    ∃! P : ι → ℝ, IsProbDist P ∧ (∀ i : ι, Q i = 0 → P i = 0) ∧
      klInnerObj f Q P lam S = robustObj f Q lam S := by
  refine ⟨gibbsDist f Q lam S, ⟨isProbDist_gibbsDist f hQ lam S,
    fun i ↦ gibbsDist_absolutelyContinuous f Q lam S,
    klInnerObj_gibbsDist f hQ hlam.ne' S⟩, ?_⟩
  rintro P ⟨hP, hPQ, heq⟩
  exact (klInnerObj_eq_robustObj_iff hQ hP hPQ hlam S).mp heq

/-- **Entropic risk bridge**: `robustObj f Q lam S` coincides with the negated entropic risk
`-entropicRisk hQ.toPMF.toMeasure lam⁻¹ (fun i ↦ -f i S)`. -/
theorem robustObj_eq_neg_entropicRisk [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) (lam : ℝ) (S : Finset E) :
    robustObj f Q lam S =
      -entropicRisk hQ.toPMF.toMeasure lam⁻¹ (fun i ↦ -f i S) := by
  let _ : IsProbabilityMeasure hQ.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hQ.toPMF
  rw [robustObj_apply, entropicRisk_apply, inv_inv, integral_fintype Integrable.of_finite]
  have hint :
      ∑ i : ι, hQ.toPMF.toMeasure.real {i} • Real.exp (lam⁻¹ * -f i S) =
        ∑ i : ι, Q i * Real.exp (-f i S / lam) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), hQ.toReal_toPMF_apply,
      smul_eq_mul, neg_div, div_eq_inv_mul, mul_neg]
  rw [hint, neg_mul]

/-- **Gibbs posterior measure bridge**: the measure induced by `gibbsDist f Q lam S` coincides
with `gibbsPosterior hQ.toPMF.toMeasure (fun i ↦ f i S / lam)`. -/
theorem gibbsDist_toPMF_toMeasure_eq_gibbsPosterior [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    (isProbDist_gibbsDist f hQ lam S).toPMF.toMeasure =
      gibbsPosterior hQ.toPMF.toMeasure (fun i ↦ f i S / lam) := by
  let _ : IsProbabilityMeasure hQ.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hQ.toPMF
  have hZ :
      gibbsPartition hQ.toPMF.toMeasure (fun i ↦ f i S / lam) =
        ∑ j : ι, Q j * Real.exp (-f j S / lam) := by
    rw [gibbsPartition_eq_integral, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j), hQ.toReal_toPMF_apply,
      smul_eq_mul, neg_div]
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), IsProbDist.toPMF_apply,
    gibbsPosterior_apply _ _ (measurableSet_singleton i), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), IsProbDist.toPMF_apply,
    gibbsDensity_apply, hZ, gibbsDist_apply, mul_comm (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (hQ.nonneg i)]
  congr 1
  rw [neg_div]
  ring

/-- **Gibbs variational objective bridge**: `klInnerObj f Q P lam S` equals `lam` times the
measure-theoretic variational objective `(klDiv μ γ).toReal + ∫ i, (f i S / lam) ∂μ`. -/
theorem klInnerObj_eq_lam_mul_toReal_klDiv_add_integral [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) (hP : IsProbDist P) (hPQ : ∀ i : ι, Q i = 0 → P i = 0)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    klInnerObj f Q P lam S =
      lam * ((klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure).toReal +
        ∫ i, (f i S / lam) ∂hP.toPMF.toMeasure) := by
  classical
  let μ := hP.toPMF.toMeasure
  let γ := hQ.toPMF.toMeasure
  let _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure hP.toPMF
  let _ : IsProbabilityMeasure γ := PMF.toMeasure.isProbabilityMeasure hQ.toPMF
  have hac : μ ≪ γ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [PMF.toMeasure_apply_fintype] at hs ⊢
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · have hle : hQ.toPMF i ≤ ∑ j : ι, s.indicator hQ.toPMF j := by
        simpa [hi] using Finset.single_le_sum (f := fun j : ι ↦ s.indicator hQ.toPMF j)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
      have hQi0 : Q i = 0 := by
        have hto : (hQ.toPMF i).toReal = 0 := by simp [le_antisymm (hle.trans_eq hs) bot_le]
        rwa [hQ.toReal_toPMF_apply] at hto
      simp [hi, hPQ i hQi0]
    · simp [hi]
  have hllr : ∫ i, llr μ γ i ∂μ = finKlDiv P Q := by
    rw [integral_fintype Integrable.of_finite, finKlDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμi : μ.real {i} = P i := by
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), hP.toReal_toPMF_apply]
    rw [hμi, smul_eq_mul]
    split_ifs with hPi
    · simp [hPi]
    · have hQi_pos : 0 < Q i := lt_of_le_of_ne (hQ.nonneg i) (Ne.symm fun h ↦ hPi (hPQ i h))
      have hset := Measure.setLIntegral_rnDeriv hac {i}
      rw [lintegral_singleton] at hset
      have hrn_real : (μ.rnDeriv γ i).toReal * Q i = P i := by
        have hr := congrArg ENNReal.toReal hset
        rw [ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
          PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
          hQ.toReal_toPMF_apply, hP.toReal_toPMF_apply] at hr
        exact hr
      have hrn_eq : (μ.rnDeriv γ i).toReal = P i / Q i :=
        eq_div_of_mul_eq hQi_pos.ne' hrn_real
      rw [llr, hrn_eq]
  have hkl : (klDiv μ γ).toReal = finKlDiv P Q := by
    rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, probReal_univ, probReal_univ,
      hllr, add_sub_cancel_right, ENNReal.toReal_ofReal (finKlDiv_nonneg hP hQ hPQ)]
  have hint : ∫ i, (f i S / lam) ∂μ = (∑ i : ι, P i * f i S) / lam := by
    rw [integral_fintype Integrable.of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), hP.toReal_toPMF_apply,
      smul_eq_mul, mul_div_assoc]
  rw [hkl, hint, mul_add, mul_div_cancel₀ _ hlam.ne', klInnerObj_apply, add_comm]

/-- On unit-sum vectors `∑ i, P i = 1`, the inner Lagrangian equals `klInnerObj` for any
multiplier `mu : ℝ`. -/
theorem klInnerLagrangian_eq_klInnerObj_of_sum_eq_one [Fintype ι]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) {P : ι → ℝ} (hP : ∑ i : ι, P i = 1)
    (lam mu : ℝ) (S : Finset E) :
    klInnerLagrangian f Q P lam mu S = klInnerObj f Q P lam S := by
  rw [klInnerLagrangian_apply, klInnerObj_apply, hP, mul_one, add_sub_cancel_right]

/-- Algebraic multiplier identity: for `mu := -lam - robustObj f Q lam S`,
`lam + mu = lam * Real.log (∑ i, Q i * Real.exp (-f i S / lam))`. -/
theorem lam_add_optMu_eq [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam : ℝ)
    (S : Finset E) :
    lam + (-lam - robustObj f Q lam S) =
      lam * Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) := by
  rw [robustObj_apply]
  ring

/-- Evaluating the inner Lagrangian at `gibbsDist f Q lam S` gives `robustObj f Q lam S` for every
multiplier `mu : ℝ` when `lam ≠ 0`. -/
theorem klInnerLagrangian_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) (S : Finset E) :
    klInnerLagrangian f Q (gibbsDist f Q lam S) lam mu S = robustObj f Q lam S := by
  rw [klInnerLagrangian_eq_klInnerObj_of_sum_eq_one f Q (sum_gibbsDist f hQ lam S) lam mu S,
    klInnerObj_gibbsDist f hQ hlam S]

/-- **Partial derivative of the inner Lagrangian** with respect to coordinate `P i` at any
strictly positive point `P i > 0` with `Q i > 0`. -/
theorem hasDerivAt_klInnerLagrangian_update [Fintype ι] [DecidableEq ι]
    (f : ι → Finset E → ℝ) {Q P : ι → ℝ} {i : ι} (hQi : 0 < Q i) (hPi : 0 < P i)
    (lam mu : ℝ) (S : Finset E) :
    HasDerivAt (fun x : ℝ ↦ klInnerLagrangian f Q (Function.update P i x) lam mu S)
      (f i S + lam * Real.log (P i / Q i) + lam + mu) (P i) := by
  let restSum : ℝ :=
    (∑ j ∈ Finset.univ.erase i, P j * f j S) +
      lam * ∑ j ∈ Finset.univ.erase i, (if P j = 0 then 0 else P j * Real.log (P j / Q j)) +
      mu * (∑ j ∈ Finset.univ.erase i, P j) - mu
  let g : ℝ → ℝ := fun x ↦ x * f i S + lam * (x * Real.log (x / Q i)) + mu * x + restSum
  have hlog_deriv := ((hasDerivAt_id' (P i)).div_const (Q i)).log (div_ne_zero hPi.ne' hQi.ne')
  have hmul_log := (hasDerivAt_id' (P i)).mul hlog_deriv
  have hg_deriv : HasDerivAt g (f i S + lam * Real.log (P i / Q i) + lam + mu) (P i) := by
    have h1 := ((hasDerivAt_id' (P i)).mul_const (f i S)).add (hmul_log.const_mul lam)
    have h2 := (h1.add ((hasDerivAt_id' (P i)).const_mul mu)).add_const restSum
    refine h2.congr_deriv ?_
    have hcancel : P i * (1 / Q i / (P i / Q i)) = 1 := by field_simp [hPi.ne', hQi.ne']
    rw [hcancel]
    ring
  refine hg_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hPi) fun x hx ↦ ?_)
  dsimp only
  have hsplit_f : ∑ j : ι, Function.update P i x j * f j S =
      x * f i S + ∑ j ∈ Finset.univ.erase i, P j * f j S := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hsplit_kl : finKlDiv (Function.update P i x) Q =
      x * Real.log (x / Q i) +
        ∑ j ∈ Finset.univ.erase i, if P j = 0 then 0 else P j * Real.log (P j / Q j) := by
    rw [finKlDiv_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, ite_eq_right hx.ne']
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hsplit_sum : ∑ j : ι, Function.update P i x j = x + ∑ j ∈ Finset.univ.erase i, P j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [klInnerLagrangian_apply, hsplit_f, hsplit_kl, hsplit_sum]
  dsimp only [g, restSum]
  ring

/-- **First-order stationarity of the Gibbs optimizer**: at `P* = gibbsDist f Q lam S` and
`mu* = -lam - robustObj f Q lam S`, the partial derivative of `klInnerLagrangian` with respect to
every supported coordinate `Q i > 0` vanishes identically. -/
theorem hasDerivAt_klInnerLagrangian_update_gibbsDist [Fintype ι] [DecidableEq ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) {i : ι} (hQi : 0 < Q i)
    {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    HasDerivAt
      (fun x : ℝ ↦ klInnerLagrangian f Q (Function.update (gibbsDist f Q lam S) i x)
        lam (-lam - robustObj f Q lam S) S)
      0 (gibbsDist f Q lam S i) := by
  have hPstar_pos : 0 < gibbsDist f Q lam S i := (gibbsDist_pos_iff f hQ lam S i).mpr hQi
  have hder := hasDerivAt_klInnerLagrangian_update f hQi hPstar_pos lam
    (-lam - robustObj f Q lam S) S
  refine hder.congr_deriv ?_
  have hZ_pos : 0 < ∑ j : ι, Q j * Real.exp (-f j S / lam) := gibbsPartition_pos f hQ lam S
  rw [gibbsDist_div_ref f Q lam S hQi.ne', Real.log_div (Real.exp_ne_zero _) hZ_pos.ne',
    Real.log_exp, robustObj_apply]
  have hmul : lam * (-f i S / lam) = -f i S := mul_div_cancel₀ _ hlam
  linarith [show lam * (-f i S / lam - Real.log (∑ j : ι, Q j * Real.exp (-f j S / lam))) =
    lam * (-f i S / lam) - lam * Real.log (∑ j : ι, Q j * Real.exp (-f j S / lam)) by ring]

/-- **Unconstrained-sum Lagrangian optimality**: at `mu* = -lam - robustObj f Q lam S`,
`robustObj f Q lam S ≤ klInnerLagrangian f Q P lam mu* S` for every nonnegative vector `P` with
`Q i = 0 → P i = 0` (without requiring `∑ i, P i = 1`). -/
theorem robustObj_le_klInnerLagrangian [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) (hP_nn : ∀ i : ι, 0 ≤ P i) (hPQ : ∀ i : ι, Q i = 0 → P i = 0)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    robustObj f Q lam S ≤ klInnerLagrangian f Q P lam (-lam - robustObj f Q lam S) S := by
  have hdiff := klInnerLagrangian_sub_robustObj_eq (f := f) hQ hP_nn hPQ hlam.ne' S
  have hsum_nn : 0 ≤ ∑ i : ι,
      ((if P i = 0 then 0 else P i * Real.log (P i / gibbsDist f Q lam S i)) -
        (P i - gibbsDist f Q lam S i)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hQi : 0 < Q i
    · exact klTerm_sub_nonneg (hP_nn i) ((gibbsDist_pos_iff f hQ lam S i).mpr hQi)
    · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
      rw [hPQ i hQi0, gibbsDist_absolutelyContinuous f Q lam S hQi0]
      simp
  linarith [mul_nonneg hlam.le hsum_nn]

/-- **Unconstrained-sum Lagrangian uniqueness**: among nonnegative vectors `P` with
`Q i = 0 → P i = 0`, `klInnerLagrangian f Q P lam (-lam - robustObj f Q lam S) S` attains
`robustObj f Q lam S` if and only if `P = gibbsDist f Q lam S`. -/
theorem klInnerLagrangian_eq_robustObj_iff [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) (hP_nn : ∀ i : ι, 0 ≤ P i) (hPQ : ∀ i : ι, Q i = 0 → P i = 0)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    klInnerLagrangian f Q P lam (-lam - robustObj f Q lam S) S = robustObj f Q lam S ↔
      P = gibbsDist f Q lam S := by
  constructor
  · intro heq
    set d : ι → ℝ := fun i ↦
      (if P i = 0 then 0 else P i * Real.log (P i / gibbsDist f Q lam S i)) -
        (P i - gibbsDist f Q lam S i)
    have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
      by_cases hQi : 0 < Q i
      · exact klTerm_sub_nonneg (hP_nn i) ((gibbsDist_pos_iff f hQ lam S i).mpr hQi)
      · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
        dsimp only [d]
        rw [hPQ i hQi0, gibbsDist_absolutelyContinuous f Q lam S hQi0]
        simp
    have hdiff := klInnerLagrangian_sub_robustObj_eq (f := f) hQ hP_nn hPQ hlam.ne' S
    rw [heq, sub_self, eq_comm, mul_eq_zero] at hdiff
    have hsum0 : ∑ i : ι, d i = 0 := hdiff.resolve_left hlam.ne'
    ext i
    have hdi : d i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd_nn j)).mp hsum0 i (Finset.mem_univ i)
    by_cases hQi : 0 < Q i
    · exact (klTerm_sub_eq_zero_iff (hP_nn i) ((gibbsDist_pos_iff f hQ lam S i).mpr hQi)).mp hdi
    · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
      rw [hPQ i hQi0, gibbsDist_absolutelyContinuous f Q lam S hQi0]
  · rintro rfl
    exact klInnerLagrangian_gibbsDist f hQ hlam.ne' _ S

end InnerVariationalDuality

end Papers.arxiv_2404_03759
