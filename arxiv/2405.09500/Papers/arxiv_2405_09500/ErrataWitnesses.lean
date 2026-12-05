module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Larry G. Epstein and Kaushil Patel,
   "Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved",
   arXiv:2405.09500 (v1), https://arxiv.org/abs/2405.09500. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09500.MainTheorem

import Mathlib.Tactic.Linarith

/-!
# Source Discrepancy Witnesses

This module constructs an explicit finite counterexample demonstrating the boundary discrepancy
between Equation `\eqref{R-nbhd}` in Section 2.2 (lines 469–473) and Theorem `\ref{thm-main}` in
Section 2.3 (lines 546–591) of Larry G. Epstein and Kaushil Patel, *"Identifying Heterogeneous
Decision Rules From Choices When Menus Are Unobserved"* (`arXiv:2405.09500v1`):

- Equation `\eqref{R-nbhd}` defines the total-variation neighborhood with a **strict** inequality
  $\delta_d(p_d, P_d) < \varepsilon$ (`strictVariationNbhdSet`).
- Theorem `\ref{thm-main}` characterizes rationalizability via the core of the
  variation-neighborhood capacity $\nu_d(K) = \max\{P_d(K \cap C_d) - \varepsilon, 0\}$
  ($C_d \not\subseteq K$), whose core is the **closed** total-variation neighborhood
  $\delta_d(p_d, P_d) \le \varepsilon$ (`variationNbhdSet`).
- On $X = \mathrm{Fin}\,2$ with focal uniform distribution $P_0 = (1/2, 1/2)$ and radius
  $\varepsilon = 1/4 > 0$, the distribution $\lambda = (3/4, 1/4)$ satisfies the Theorem
  `\ref{thm-main}` linear inequalities and is rationalized by $Q = (1)$ under the closed core
  `variationNbhdSet`, yet fails rationalizability under the literal strict inequality
  `strictVariationNbhdSet`. Moreover, `strictVariationNbhdSet P₀ (1 / 4)` cannot equal the core of
  any finite capacity on $X$.

## Main declarations

- `strictVariationNbhd_not_rationalizable_counterexample`

## Source correspondence

- Equation `\eqref{R-nbhd}` (Section 2.2, lines 469–473) vs. Theorem `\ref{thm-main}`
  (Section 2.3, lines 546–591): `strictVariationNbhd_not_rationalizable_counterexample`.

## Formalization Notes

- Documents the strict (`< ε`) vs. closed (`≤ ε`) total-variation neighborhood discrepancy in
  `\eqref{R-nbhd}` and Theorem `\ref{thm-main}`; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_09500

/-- Counterexample showing that the literal strict total-variation neighborhood in `\eqref{R-nbhd}`
(`δ_d(p_d, P_d) < ε`) does not coincide with the core of the variation-neighborhood capacity in
Theorem `\ref{thm-main}`: on `X = Fin 2` with `P₀ = (1/2, 1/2)`, `ε = 1/4 > 0`, and
`emp = (3/4, 1/4)`, the point-mass prior `Q = ![1]` satisfies the linear inequalities of Theorem
`\ref{thm-main}` and rationalizes `emp` under the closed neighborhood `variationNbhdSet`, yet
`emp ∉ strictVariationNbhdSet P₀ (1 / 4)` and `Q` fails to rationalize `emp` under
`strictVariationNbhdSet`. -/
theorem strictVariationNbhd_not_rationalizable_counterexample :
    let 𝒜 : Finset (Finset (Fin 2)) := {{0}, {1}}
    let d : Fin 1 → ↥𝒜 → Fin 2 := fun _ A ↦ if (0 : Fin 2) ∈ A.1 then 0 else 1
    let P₀ : ∀ i : Fin 1, ↥(choiceSet 𝒜 (d i)) → ℝ := fun _ _ ↦ 1 / 2
    let emp : Fin 2 → ℝ := binaryPrior (3 / 4)
    let Q : Fin 1 → ℝ := fun _ ↦ 1
    𝒜.Nonempty ∧
      (∀ i, IsProbDist (P₀ i)) ∧
      IsProbDist emp ∧
      IsProbDist Q ∧
      (∀ K : Finset (Fin 2),
        ∑ i : Fin 1, Q i *
            (if choiceSet 𝒜 (d i) ⊆ K then 1
              else max ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a) - 1 / 4) 0) ≤
          ∑ a ∈ K, emp a) ∧
      Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) (1 / 4)) emp Q ∧
      ¬ Rationalizes 𝒜 d (fun i ↦ strictVariationNbhdSet (P₀ i) (1 / 4)) emp Q ∧
      ∀ ν : FiniteCapacity ↥(choiceSet 𝒜 (d 0)),
        strictVariationNbhdSet (P₀ 0) (1 / 4) ≠ capacityCore ν := by
  intro 𝒜 d P₀ emp Q
  have h𝒜 : 𝒜.Nonempty := ⟨{0}, by decide⟩
  have hC : choiceSet 𝒜 (d 0) = Finset.univ := by
    ext x
    rw [mem_choiceSet_iff]
    fin_cases x
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨⟨{0}, by decide⟩, by simp [d]⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨⟨{1}, by decide⟩, by simp [d]⟩⟩
  have hP₀ : ∀ i : Fin 1, IsProbDist (P₀ i) := by
    intro i
    fin_cases i
    refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [P₀], ?_⟩
    rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 0)) (P₀ 0)]
    conv_lhs => arg 1; rw [hC]
    rw [Fin.sum_univ_two, extendProbDist_of_mem _ (hC ▸ Finset.mem_univ 0),
      extendProbDist_of_mem _ (hC ▸ Finset.mem_univ 1)]
    norm_num [P₀]
  have hemp : IsProbDist emp := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ : IsProbDist Q := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [Q], by simp [Q]⟩
  have hm0 : (0 : Fin 2) ∈ choiceSet 𝒜 (d 0) := hC ▸ Finset.mem_univ 0
  have hm1 : (1 : Fin 2) ∈ choiceSet 𝒜 (d 0) := hC ▸ Finset.mem_univ 1
  let pSub : ↥(choiceSet 𝒜 (d 0)) → ℝ := fun c ↦ emp c.1
  have hpSub_prob : IsProbDist pSub := by
    refine isProbDist_iff.mpr ⟨fun c ↦ hemp.nonneg c.1, ?_⟩
    rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 0)) pSub]
    conv_lhs => arg 1; rw [hC]
    rw [Fin.sum_univ_two, extendProbDist_of_mem _ hm0, extendProbDist_of_mem _ hm1]
    dsimp only [pSub, emp]
    rw [binaryPrior_zero, binaryPrior_one]
    ring
  have htv : finsetTvDist pSub (P₀ 0) ≤ 1 / 4 := by
    rw [finsetTvDist_le_iff]
    intro K
    have hsub_eq : (∑ c ∈ K, pSub c) - ∑ c ∈ K, P₀ 0 c =
        (∑ a ∈ K.map ⟨Subtype.val, Subtype.val_injective⟩, emp a) -
          ∑ a ∈ K.map ⟨Subtype.val, Subtype.val_injective⟩,
            extendProbDist (choiceSet 𝒜 (d 0)) (P₀ 0) a := by
      rw [Finset.sum_map, Finset.sum_map]
      refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun c _ ↦ ?_)
      exact (extendProbDist_of_mem (P₀ 0) c.2).symm
    rw [hsub_eq]
    obtain ⟨S, hS_eq⟩ :
        ∃ S : Finset (Fin 2), K.map ⟨Subtype.val, Subtype.val_injective⟩ = S := ⟨_, rfl⟩
    rw [hS_eq]
    have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
      clear hS_eq
      revert S
      decide
    rcases hS with rfl | rfl | rfl | rfl
    · simp
    · rw [Finset.sum_singleton, Finset.sum_singleton, extendProbDist_of_mem _ hm0]
      dsimp only [emp, P₀]
      rw [binaryPrior_zero]
      norm_num
    · rw [Finset.sum_singleton, Finset.sum_singleton, extendProbDist_of_mem _ hm1]
      dsimp only [emp, P₀]
      rw [binaryPrior_one]
      norm_num
    · have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
      rw [huniv, Fin.sum_univ_two, Fin.sum_univ_two,
        extendProbDist_of_mem _ hm0, extendProbDist_of_mem _ hm1]
      dsimp only [emp, P₀]
      rw [binaryPrior_zero, binaryPrior_one]
      norm_num
  have hRatClosed : Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) (1 / 4)) emp Q := by
    refine ⟨hQ, fun i ↦ Subsingleton.elim i (0 : Fin 1) ▸ pSub, fun i ↦ ?_, fun a ↦ ?_⟩
    · fin_cases i
      exact mem_variationNbhdSet_iff.mpr ⟨hpSub_prob, htv⟩
    · rw [Fin.sum_univ_one]
      have ha : a ∈ choiceSet 𝒜 (d 0) := hC ▸ Finset.mem_univ a
      rw [extendProbDist_of_mem _ ha]
      simp [Q, pSub]
  have hIneq :=
    ((rationalizes_variationNbhd_iff h𝒜 d hP₀ (by norm_num) hemp Q).mp hRatClosed).2
  have hNotStrict : ¬ Rationalizes 𝒜 d (fun i ↦ strictVariationNbhdSet (P₀ i) (1 / 4)) emp Q := by
    rintro ⟨_, ρ, hρ, hlam⟩
    have h0 := hlam 0
    rw [Fin.sum_univ_one, extendProbDist_of_mem _ hm0] at h0
    simp only [Q, one_mul] at h0
    have hlt_strict := (mem_strictVariationNbhdSet_iff.mp (hρ 0)).2
    have hge : (1 / 4 : ℝ) ≤ finsetTvDist (ρ 0) (P₀ 0) := by
      have hsup := Finset.le_sup'
        (s := (Finset.univ : Finset (Finset ↥(choiceSet 𝒜 (d 0)))))
        (f := fun K : Finset ↥(choiceSet 𝒜 (d 0)) ↦ |∑ x ∈ K, ρ 0 x - ∑ x ∈ K, P₀ 0 x|)
        (Finset.mem_univ ({⟨0, hm0⟩} : Finset ↥(choiceSet 𝒜 (d 0))))
      rw [Finset.sum_singleton, Finset.sum_singleton, ← h0] at hsup
      dsimp only [emp, P₀] at hsup
      rw [binaryPrior_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 2)] at hsup
      linarith [finsetTvDist_def (ρ 0) (P₀ 0)]
    linarith
  have hNotCore : ∀ ν : FiniteCapacity ↥(choiceSet 𝒜 (d 0)),
      strictVariationNbhdSet (P₀ 0) (1 / 4) ≠ capacityCore ν := by
    intro ν hEq
    have hpSub_in_closed : pSub ∈ variationNbhdSet (P₀ 0) (1 / 4) :=
      mem_variationNbhdSet_iff.mpr ⟨hpSub_prob, htv⟩
    rw [← capacityCore_variationNbhdCapacity (hP₀ 0) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      at hpSub_in_closed
    have hν_le : ∀ K : Finset ↥(choiceSet 𝒜 (d 0)),
        ν K ≤ variationNbhdCapacity (hP₀ 0) (by norm_num : (0 : ℝ) ≤ 1 / 4) K := by
      intro K
      have hinf :=
        (isConvexCapacity_variationNbhdCapacity (hP₀ 0)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)).sInf_capacityCore_sum_eq K
      rw [capacityCore_variationNbhdCapacity] at hinf
      rw [← hinf]
      have hne_set :
          {r : ℝ | ∃ p ∈ variationNbhdSet (P₀ 0) (1 / 4), r = ∑ x ∈ K, p x}.Nonempty :=
        ⟨∑ x ∈ K, P₀ 0 x, P₀ 0,
          mem_variationNbhdSet_iff.mpr ⟨hP₀ 0, by rw [finsetTvDist_self]; norm_num⟩, rfl⟩
      refine le_csInf hne_set ?_
      rintro r ⟨p, hp, rfl⟩
      have hopen : ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          let p' : ↥(choiceSet 𝒜 (d 0)) → ℝ := fun c ↦ (1 - ε') * p c + ε' * P₀ 0 c
          p' ∈ strictVariationNbhdSet (P₀ 0) (1 / 4) := by
        intro ε' hε0 hε1 p'
        refine mem_strictVariationNbhdSet_iff.mpr ⟨?_, ?_⟩
        · refine isProbDist_iff.mpr ⟨fun c ↦ add_nonneg
            (mul_nonneg (sub_nonneg.mpr hε1.le) ((mem_variationNbhdSet_iff.mp hp).1.nonneg c))
            (mul_nonneg hε0.le ((hP₀ 0).nonneg c)), ?_⟩
          simp only [p', Finset.sum_add_distrib, ← Finset.mul_sum,
            (mem_variationNbhdSet_iff.mp hp).1.sum_eq_one, (hP₀ 0).sum_eq_one, mul_one,
            sub_add_cancel]
        · have hbound : ∀ S : Finset ↥(choiceSet 𝒜 (d 0)),
              |∑ c ∈ S, p' c - ∑ c ∈ S, P₀ 0 c| ≤ (1 - ε') * (1 / 4) := by
            intro S
            have hdiff : (∑ c ∈ S, p' c) - ∑ c ∈ S, P₀ 0 c =
                (1 - ε') * ((∑ c ∈ S, p c) - ∑ c ∈ S, P₀ 0 c) := by
              simp only [p', Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
            rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1.le)]
            exact mul_le_mul_of_nonneg_left
              ((finsetTvDist_le_iff p (P₀ 0) (1 / 4)).mp (mem_variationNbhdSet_iff.mp hp).2 S)
              (sub_nonneg.mpr hε1.le)
          have hsup_le : finsetTvDist p' (P₀ 0) ≤ (1 - ε') * (1 / 4) :=
            (finsetTvDist_le_iff p' (P₀ 0) ((1 - ε') * (1 / 4))).mpr hbound
          nlinarith
      have hlim : ν K ≤ ∑ x ∈ K, p x := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε' : ℝ := min (1 / 2) (δ / 2)
        have hε0 : 0 < ε' := lt_min (by norm_num) (half_pos hδ)
        have hε1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hp'_in : (fun c ↦ (1 - ε') * p c + ε' * P₀ 0 c) ∈ capacityCore ν := by
          rw [← hEq]
          exact hopen ε' hε0 hε1
        have hdom := (mem_capacityCore_iff.mp hp'_in).2 K
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hdom
        have hpK : ∑ x ∈ K, p x ≤ 1 :=
          (mem_variationNbhdSet_iff.mp hp).1.sum_eq_one ▸
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
              fun x _ _ ↦ (mem_variationNbhdSet_iff.mp hp).1.nonneg x
        have hp0K : ∑ x ∈ K, P₀ 0 x ≤ 1 :=
          (hP₀ 0).sum_eq_one ▸
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
              fun x _ _ ↦ (hP₀ 0).nonneg x
        have hε_le : ε' ≤ δ / 2 := min_le_right _ _
        have hpK0 : 0 ≤ ∑ x ∈ K, p x :=
          Finset.sum_nonneg fun x _ ↦ (mem_variationNbhdSet_iff.mp hp).1.nonneg x
        nlinarith
      exact hlim
    have hpSub_in_ν : pSub ∈ capacityCore ν := by
      rw [mem_capacityCore_iff] at hpSub_in_closed ⊢
      exact ⟨hpSub_in_closed.1, fun K ↦ (hν_le K).trans (hpSub_in_closed.2 K)⟩
    rw [← hEq] at hpSub_in_ν
    have hlt := (mem_strictVariationNbhdSet_iff.mp hpSub_in_ν).2
    have hge : (1 / 4 : ℝ) ≤ finsetTvDist pSub (P₀ 0) := by
      have hsup := Finset.le_sup'
        (fun K : Finset ↥(choiceSet 𝒜 (d 0)) ↦ |∑ x ∈ K, pSub x - ∑ x ∈ K, P₀ 0 x|)
        (Finset.mem_univ ({⟨0, hm0⟩} : Finset ↥(choiceSet 𝒜 (d 0))))
      rw [Finset.sum_singleton, Finset.sum_singleton] at hsup
      dsimp only [pSub, emp, P₀] at hsup
      rw [binaryPrior_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 2)] at hsup
      linarith [finsetTvDist_def pSub (P₀ 0)]
    linarith
  exact ⟨h𝒜, hP₀, hemp, hQ, hIneq, hRatClosed, hNotStrict, hNotCore⟩

end Papers.arxiv_2405_09500
