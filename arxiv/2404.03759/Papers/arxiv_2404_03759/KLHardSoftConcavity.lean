module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v3),
   https://arxiv.org/abs/2404.03759v3, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality
public import Papers.arxiv_2404_03759.KLAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hard- vs. Soft-Constrained KL Weak Duality, Derivatives, and Concavity

Formalization of weak duality for the hard-constrained KL ambiguity set, derivatives of
`robustObj` and `hardKlDualObj` (`\eqref{eq:therelation}`), strict monotonicity of
`λ ↦ robustObj` and strict antimonotonicity of `λ ↦ D_KL(P*(λ) ‖ Q)`, and concavity of
`G̃(S, λ)` (`\eqref{eq:isconcave}`) from Section 4 (`L571–613`) of *Localized Distributional
Robustness in Submodular Multi-Task Subset Selection* (`arXiv:2404.03759v3`).

## Main declarations

* `hardKlLagrangian_le_sum_mul`, `hardKlDualObj_le_sum_mul`, `hardKlDualObj_le_hardKlInnerInf`.
* `hardKlDualDeriv_eq_sub_finKlDiv`, `hasDerivAt_robustObj`, `hasDerivAt_hardKlDualObj`,
  `hasDerivAt_hardKlDualObj_neg_deriv`.
* `monotoneOn_robustObj_lam`, `strictMonoOn_robustObj_lam`, `antitoneOn_finKlDiv_gibbsDist`,
  `strictAntiOn_finKlDiv_gibbsDist`, `concaveOn_robustObj_lam`, `concaveOn_hardKlDualObj`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v3`):
  Section 4 (`\eqref{eq:trueLagrange}`–`\eqref{eq:therelation}`, `L571–613`).

## Formalization Notes

* `\eqref{eq:therelation}` (`main.tex:598`): `hardKlDualDeriv f Q R S lam` equals
  `R - D_KL(P*(λ) ‖ Q) = -∂_λ G̃(S, λ)`.
-/

public section

namespace Papers.arxiv_2404_03759

open Filter ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### Hard- vs. soft-constrained weak duality, derivatives, and concavity -/

section HardSoftDualityAndConcavity

variable {ι E : Type*}

/-- For every `P ∈ finKlAmbiguitySet Q R` and `0 ≤ lam`, the hard KL Lagrangian is bounded above
by the primal expectation `∑ i, P i * f i S`. -/
theorem hardKlLagrangian_le_sum_mul [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    {R : ℝ} (hP : P ∈ finKlAmbiguitySet Q R) {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset E) :
    hardKlLagrangian f Q P lam R S ≤ ∑ i : ι, P i * f i S := by
  rw [mem_finKlAmbiguitySet_iff] at hP
  rw [hardKlLagrangian_apply, klInnerObj_apply]
  linarith [mul_le_mul_of_nonneg_left hP.2.2 hlam]

/-- Pointwise weak duality: for `0 < lam` and `P ∈ finKlAmbiguitySet Q R`,
`hardKlDualObj f Q R S lam ≤ ∑ i, P i * f i S`. -/
theorem hardKlDualObj_le_sum_mul [Fintype ι] {f : ι → Finset E → ℝ} {Q P : ι → ℝ}
    (hQ : IsProbDist Q) {R : ℝ} (hP : P ∈ finKlAmbiguitySet Q R) {lam : ℝ} (hlam : 0 < lam)
    (S : Finset E) :
    hardKlDualObj f Q R S lam ≤ ∑ i : ι, P i * f i S := by
  have hmem := mem_finKlAmbiguitySet_iff.mp hP
  have h1 := robustObj_le_klInnerObj (f := f) hQ hmem.1 hmem.2.1 hlam S
  have h2 := hardKlLagrangian_le_sum_mul (f := f) hP hlam.le S
  rw [hardKlDualObj_apply]
  rw [hardKlLagrangian_apply] at h2
  linarith

/-- **Weak duality** for the hard-constrained KL inner problem: for `0 ≤ R` and `0 < lam`,
`hardKlDualObj f Q R S lam ≤ hardKlInnerInf f Q R S`. -/
theorem hardKlDualObj_le_hardKlInnerInf [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    hardKlDualObj f Q R S lam ≤ hardKlInnerInf f Q R S := by
  rw [hardKlInnerInf_def]
  refine le_csInf ⟨∑ i : ι, Q i * f i S, Q, self_mem_finKlAmbiguitySet hQ hR, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hardKlDualObj_le_sum_mul hQ hP hlam S

/-- Algebraic identity relating the stationarity residual `hardKlDualDeriv f Q R S lam` to the
relative entropy `finKlDiv (gibbsDist f Q lam S) Q`:
`hardKlDualDeriv f Q R S lam = R - finKlDiv (gibbsDist f Q lam S) Q`. -/
theorem hardKlDualDeriv_eq_sub_finKlDiv [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (R : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    hardKlDualDeriv f Q R S lam = R - finKlDiv (gibbsDist f Q lam S) Q := by
  set Z : ℝ := ∑ j : ι, Q j * Real.exp (-f j S / lam)
  have hZ_pos : 0 < Z := gibbsPartition_pos f hQ lam S
  have hkl :
      finKlDiv (gibbsDist f Q lam S) Q =
        -(∑ i : ι, Q i * Real.exp (-f i S / lam) * f i S) / (lam * Z) - Real.log Z := by
    rw [finKlDiv_apply]
    have hlog_Z : Real.log Z = ∑ i : ι, gibbsDist f Q lam S i * Real.log Z := by
      rw [← Finset.sum_mul, sum_gibbsDist f hQ lam S, one_mul]
    have hterm : ∀ i : ι,
        (if gibbsDist f Q lam S i = 0 then 0
          else gibbsDist f Q lam S i * Real.log (gibbsDist f Q lam S i / Q i)) =
          -(Q i * Real.exp (-f i S / lam) * f i S) / (lam * Z) -
            gibbsDist f Q lam S i * Real.log Z := fun i ↦ by
      split_ifs with hPi0
      · have hQi0 : Q i = 0 := (gibbsDist_eq_zero_iff f hQ lam S i).mp hPi0
        simp [hQi0]
      · have hQi_pos : 0 < Q i :=
          lt_of_le_of_ne (hQ.nonneg i) (Ne.symm fun h ↦
            hPi0 ((gibbsDist_eq_zero_iff f hQ lam S i).mpr h))
        rw [gibbsDist_div_ref f Q lam S hQi_pos.ne',
          Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp, gibbsDist_apply]
        change (Q i * Real.exp (-f i S / lam) / Z) * (-f i S / lam - Real.log Z) =
          -(Q i * Real.exp (-f i S / lam) * f i S) / (lam * Z) -
            (Q i * Real.exp (-f i S / lam) / Z) * Real.log Z
        field_simp [hlam, hZ_pos.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← hlog_Z]
    congr 1
    rw [Finset.sum_neg_distrib, neg_div]
  rw [hardKlDualDeriv_def]
  change (∑ i : ι, Q i * Real.exp (-f i S / lam) * f i S) / (lam * Z) + Real.log Z + R =
    R - finKlDiv (gibbsDist f Q lam S) Q
  rw [hkl]
  ring

/-- **Derivative of `robustObj` with respect to `λ`**: for `lam ≠ 0`,
`HasDerivAt (fun lam ↦ robustObj f Q lam S) (finKlDiv (gibbsDist f Q lam S) Q) lam`. -/
theorem hasDerivAt_robustObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    {lam : ℝ} (hlam : lam ≠ 0) (S : Finset E) :
    HasDerivAt (fun l : ℝ ↦ robustObj f Q l S) (finKlDiv (gibbsDist f Q lam S) Q) lam := by
  let Z : ℝ → ℝ := fun l ↦ ∑ j : ι, Q j * Real.exp (-f j S / l)
  have hZ_pos : 0 < Z lam := gibbsPartition_pos f hQ lam S
  have hZ_deriv :
      HasDerivAt Z (∑ j : ι, Q j * (Real.exp (-f j S / lam) * (-f j S * -(lam ^ 2)⁻¹))) lam := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have harg : HasDerivAt (fun l : ℝ ↦ -f j S / l) (-f j S * -(lam ^ 2)⁻¹) lam := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hlam).const_mul (-f j S)
    exact harg.exp.const_mul (Q j)
  have hprod := (hasDerivAt_neg lam).mul (hZ_deriv.log hZ_pos.ne')
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ ?_)).congr_deriv ?_
  · simp [Z, robustObj_apply]
  · have hnum :
        (-lam) * (∑ j : ι, Q j * (Real.exp (-f j S / lam) * (-f j S * -(lam ^ 2)⁻¹))) =
          -(∑ j : ι, Q j * Real.exp (-f j S / lam) * f j S) / lam := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlam_sq : lam * (lam ^ 2)⁻¹ = lam⁻¹ := by
        rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
      calc (-lam) * (Q j * (Real.exp (-f j S / lam) * (-f j S * -(lam ^ 2)⁻¹)))
          = -(Q j * Real.exp (-f j S / lam) * f j S) * (lam * (lam ^ 2)⁻¹) := by ring
        _ = -(Q j * Real.exp (-f j S / lam) * f j S) / lam := by
          rw [hlam_sq]; ring
    have hderiv_eq :
        -1 * Real.log (Z lam) +
            (-lam) * ((∑ j : ι, Q j * (Real.exp (-f j S / lam) * (-f j S * -(lam ^ 2)⁻¹))) /
              Z lam) =
          -hardKlDualDeriv f Q 0 S lam := by
      rw [hardKlDualDeriv_def]
      change -1 * Real.log (Z lam) +
          (-lam) * ((∑ j : ι, Q j * (Real.exp (-f j S / lam) * (-f j S * -(lam ^ 2)⁻¹))) /
            Z lam) =
        -((∑ j : ι, Q j * Real.exp (-f j S / lam) * f j S) / (lam * Z lam) + Real.log (Z lam) + 0)
      rw [← mul_div_assoc, hnum, div_div]
      ring
    rw [hderiv_eq, hardKlDualDeriv_eq_sub_finKlDiv f hQ 0 hlam S, zero_sub, neg_neg]

/-- **Derivative of `hardKlDualObj` with respect to `λ`**: for `lam ≠ 0`,
`HasDerivAt (hardKlDualObj f Q R S) (finKlDiv (gibbsDist f Q lam S) Q - R) lam`. -/
theorem hasDerivAt_hardKlDualObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (R : ℝ) (S : Finset E) {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (hardKlDualObj f Q R S) (finKlDiv (gibbsDist f Q lam S) Q - R) lam := by
  have h := (hasDerivAt_robustObj f hQ hlam S).sub ((hasDerivAt_id' lam).mul_const R)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun l ↦ by
    simp [hardKlDualObj_apply])).congr_deriv (by ring)

/-- Derivative of `hardKlDualObj` expressed via the negative stationarity residual
`-hardKlDualDeriv f Q R S lam`. -/
theorem hasDerivAt_hardKlDualObj_neg_deriv [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (R : ℝ) (S : Finset E) {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (hardKlDualObj f Q R S) (-hardKlDualDeriv f Q R S lam) lam := by
  rw [hardKlDualDeriv_eq_sub_finKlDiv f hQ R hlam S, neg_sub]
  exact hasDerivAt_hardKlDualObj f hQ R S hlam

/-- `λ ↦ robustObj f Q lam S` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_robustObj_lam [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    MonotoneOn (fun lam : ℝ ↦ robustObj f Q lam S) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun lam ↦ finKlDiv (gibbsDist f Q lam S) Q) ?_ ?_ ?_
  · exact fun lam hlam ↦
      (hasDerivAt_robustObj f hQ (ne_of_gt hlam) S).continuousAt.continuousWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    exact (hasDerivAt_robustObj f hQ hlam.ne' S).hasDerivWithinAt
  · intro lam _
    exact finKlDiv_nonneg (isProbDist_gibbsDist f hQ lam S) hQ
      fun i ↦ gibbsDist_absolutelyContinuous f Q lam S

/-- When `f · S` is non-constant on `{i | 0 < Q i}`, `λ ↦ robustObj f Q lam S` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_robustObj_lam [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E)
    (hnc : ∃ i j : ι, 0 < Q i ∧ 0 < Q j ∧ f i S ≠ f j S) :
    StrictMonoOn (fun lam : ℝ ↦ robustObj f Q lam S) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f' := fun lam ↦ finKlDiv (gibbsDist f Q lam S) Q) ?_ ?_ ?_
  · exact fun lam hlam ↦
      (hasDerivAt_robustObj f hQ (ne_of_gt hlam) S).continuousAt.continuousWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    exact (hasDerivAt_robustObj f hQ hlam.ne' S).hasDerivWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    have hnn := finKlDiv_nonneg (isProbDist_gibbsDist f hQ lam S) hQ
      fun i ↦ gibbsDist_absolutelyContinuous f Q lam S
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    obtain ⟨i, j, hi, hj, hne⟩ := hnc
    exact hne (((finKlDiv_gibbsDist_eq_zero_iff hQ hlam S).mp heq.symm) i j hi hj)

/-- **KL divergence monotonicity**: `λ ↦ finKlDiv (gibbsDist f Q lam S) Q` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_finKlDiv_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    AntitoneOn (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · set P₁ := gibbsDist f Q lam₁ S
    set P₂ := gibbsDist f Q lam₂ S
    have h1 := robustObj_le_klInnerObj (f := f) hQ (isProbDist_gibbsDist f hQ lam₂ S)
      (fun i ↦ gibbsDist_absolutelyContinuous f Q lam₂ S) hlam₁ S
    rw [← klInnerObj_gibbsDist f hQ hlam₁.ne' S] at h1
    have h2 := robustObj_le_klInnerObj (f := f) hQ (isProbDist_gibbsDist f hQ lam₁ S)
      (fun i ↦ gibbsDist_absolutelyContinuous f Q lam₁ S) hlam₂ S
    rw [← klInnerObj_gibbsDist f hQ hlam₂.ne' S] at h2
    rw [klInnerObj_apply, klInnerObj_apply] at h1 h2
    have hdiff : 0 ≤ (lam₂ - lam₁) * (finKlDiv P₁ Q - finKlDiv P₂ Q) := by linarith
    have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlt
    nlinarith

/-- **Strict KL divergence monotonicity**: whenever `f · S` is non-constant on `{i | 0 < Q i}`,
`λ ↦ finKlDiv (gibbsDist f Q lam S) Q` is strictly antitone (hence injective) on `(0, ∞)`. -/
theorem strictAntiOn_finKlDiv_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E)
    (hnc : ∃ i j : ι, 0 < Q i ∧ 0 < Q j ∧ f i S ≠ f j S) :
    StrictAntiOn (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  set P₁ := gibbsDist f Q lam₁ S
  set P₂ := gibbsDist f Q lam₂ S
  have hP₁ := isProbDist_gibbsDist f hQ lam₁ S
  have hP₂ := isProbDist_gibbsDist f hQ lam₂ S
  have hPQ₁ : ∀ i, Q i = 0 → P₁ i = 0 := fun i ↦ gibbsDist_absolutelyContinuous f Q lam₁ S
  have hPQ₂ : ∀ i, Q i = 0 → P₂ i = 0 := fun i ↦ gibbsDist_absolutelyContinuous f Q lam₂ S
  have hP_ne : P₁ ≠ P₂ := by
    intro heq
    obtain ⟨i, j, hi, hj, hne⟩ := hnc
    have hrat_eq : ∀ lam : ℝ,
        gibbsDist f Q lam S i / gibbsDist f Q lam S j =
          (Q i / Q j) * Real.exp ((-f i S + f j S) / lam) := fun lam ↦ by
      rw [gibbsDist_apply, gibbsDist_apply]
      have hZne : ∑ k : ι, Q k * Real.exp (-f k S / lam) ≠ 0 :=
        (gibbsPartition_pos f hQ lam S).ne'
      rw [div_div_div_cancel_right₀ hZne, mul_div_mul_comm, ← Real.exp_sub]
      congr 2
      ring
    have h12 : gibbsDist f Q lam₁ S i / gibbsDist f Q lam₁ S j =
        gibbsDist f Q lam₂ S i / gibbsDist f Q lam₂ S j := by
      exact congrArg₂ (· / ·) (congrFun heq i) (congrFun heq j)
    rw [hrat_eq lam₁, hrat_eq lam₂] at h12
    have hexp := Real.exp_injective (mul_left_cancel₀ (div_ne_zero hi.ne' hj.ne') h12)
    have hmul : (-f i S + f j S) * (lam₁⁻¹ - lam₂⁻¹) = 0 := by
      have hsub : (-f i S + f j S) / lam₁ = (-f i S + f j S) / lam₂ := hexp
      rw [div_eq_mul_inv, div_eq_mul_inv] at hsub
      linarith
    rcases mul_eq_zero.mp hmul with hf0 | hinv0
    · exact hne (by linarith)
    · exact hlt.ne (inv_injective (sub_eq_zero.mp hinv0))
  have hlt1 : klInnerObj f Q P₁ lam₁ S < klInnerObj f Q P₂ lam₁ S := by
    have hle := robustObj_le_klInnerObj (f := f) hQ hP₂ hPQ₂ hlam₁ S
    rw [← klInnerObj_gibbsDist f hQ hlam₁.ne' S] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hP_ne.symm ?_
    rw [klInnerObj_gibbsDist f hQ hlam₁.ne' S] at heq
    exact (klInnerObj_eq_robustObj_iff hQ hP₂ hPQ₂ hlam₁ S).mp heq.symm
  have hlt2 : klInnerObj f Q P₂ lam₂ S < klInnerObj f Q P₁ lam₂ S := by
    have hle := robustObj_le_klInnerObj (f := f) hQ hP₁ hPQ₁ hlam₂ S
    rw [← klInnerObj_gibbsDist f hQ hlam₂.ne' S] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hP_ne ?_
    rw [klInnerObj_gibbsDist f hQ hlam₂.ne' S] at heq
    exact (klInnerObj_eq_robustObj_iff hQ hP₁ hPQ₁ hlam₂ S).mp heq.symm
  rw [klInnerObj_apply, klInnerObj_apply] at hlt1 hlt2
  have hdiff : 0 < (lam₂ - lam₁) * (finKlDiv P₁ Q - finKlDiv P₂ Q) := by linarith
  have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlt
  have hsub : 0 < finKlDiv P₁ Q - finKlDiv P₂ Q := by
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.mp hle)]
  linarith

/-- **Concavity of `robustObj` in `λ`**: `lam ↦ robustObj f Q lam S` is concave on `(0, ∞)`. -/
theorem concaveOn_robustObj_lam [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (S : Finset E) :
    ConcaveOn ℝ (Set.Ioi 0) (fun lam : ℝ ↦ robustObj f Q lam S) := by
  refine ⟨convex_Ioi 0, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  set lam : ℝ := a • lam₁ + b • lam₂
  have hlam_pos : 0 < lam := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [lam, hb1] using hlam₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hlam₁) (mul_nonneg hb hlam₂.le)
  set P := gibbsDist f Q lam S
  have hP := isProbDist_gibbsDist f hQ lam S
  have hPQ : ∀ i, Q i = 0 → P i = 0 := fun i ↦ gibbsDist_absolutelyContinuous f Q lam S
  have h1 := robustObj_le_klInnerObj (f := f) hQ hP hPQ hlam₁ S
  have h2 := robustObj_le_klInnerObj (f := f) hQ hP hPQ hlam₂ S
  have hmid := (klInnerObj_gibbsDist f hQ hlam_pos.ne' S).symm
  rw [klInnerObj_apply] at h1 h2 hmid
  have hlin : a • robustObj f Q lam₁ S + b • robustObj f Q lam₂ S ≤
      a * klInnerObj f Q P lam₁ S + b * klInnerObj f Q P lam₂ S := by
    rw [klInnerObj_apply, klInnerObj_apply, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  refine hlin.trans_eq ?_
  dsimp only
  rw [klInnerObj_apply, klInnerObj_apply, hmid]
  simp only [lam, smul_eq_mul]
  calc a * ((∑ i, P i * f i S) + lam₁ * finKlDiv P Q) +
        b * ((∑ i, P i * f i S) + lam₂ * finKlDiv P Q)
      = (a + b) * (∑ i, P i * f i S) + (a * lam₁ + b * lam₂) * finKlDiv P Q := by ring
    _ = (∑ i, P i * f i S) + (a * lam₁ + b * lam₂) * finKlDiv P Q := by rw [hab, one_mul]

/-- **Concavity of the hard-constrained dual objective**: `hardKlDualObj f Q R S` is concave on
`(0, ∞)` (`\eqref{eq:isconcave}`). -/
theorem concaveOn_hardKlDualObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (R : ℝ) (S : Finset E) :
    ConcaveOn ℝ (Set.Ioi 0) (hardKlDualObj f Q R S) := by
  refine ⟨convex_Ioi 0, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  have h := (concaveOn_robustObj_lam f hQ S).2 hlam₁ hlam₂ ha hb hab
  simp only [hardKlDualObj_apply, smul_eq_mul] at h ⊢
  nlinarith

end HardSoftDualityAndConcavity

end Papers.arxiv_2404_03759
