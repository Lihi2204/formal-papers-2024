module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import Papers.arxiv_2407_14445.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2407_14445.GeneralizedLimit
import Papers.arxiv_2407_14445.LeftCEIndex
import Papers.arxiv_2407_14445.LeftCERandomness

/-!
# Left-c.e. Limit Theorems of Kučera–Slaman and Barmpalias–Lewis-Pye

This module formalizes the Section 1 left-c.e. results of Ivan Titov, "Extending the Limit Theorem
of Barmpalias and Lewis-Pye to all reals" (`arXiv:2407.14445`), proved under standard Lean
axioms as consequences of the generalized Limit Theorem (`blp_generalized`), the rational/index
equivalence (`limitTheorem_index_iff_rational`), and the left-c.e. Martin-Löf randomness
infrastructure (`LeftCERandomness.lean`):

- **Index Form of the Barmpalias–Lewis-Pye Limit Theorem**:
  for strict unit-interval left-c.e. approximations (`blp_leftCE_index_unit`) and for arbitrary
  left-c.e. approximations of arbitrary left-computable reals (`blp_leftCE_index`), including the
  zero-limit characterization `d = 0 ↔ ¬ IsRealMartinLofRandom α` and an $\Omega$-like
  non-vacuity witness (`exists_blp_leftCE_index_nontrivial`).
- **Rational Form of the Barmpalias–Lewis-Pye Limit Theorem**:
  for left-computable reals in `[0, 1)` (`blp_leftCE_rational`) and an $\Omega$-like non-vacuity
  witness (`exists_blp_leftCE_rational_nontrivial`).
- **Kučera–Slaman–Miller Lemma**: strict upper boundedness of
  `(α - a_n) / (β - b_n)` for arbitrary left-c.e. approximations `a ↗ α` and `b ↗ β` when `β` is
  Martin-Löf random (`kucera_slaman_leftCE_unit`, `kucera_slaman_leftCE`).

## Main declarations

- `blp_leftCE_index_unit`, `blp_leftCE_index`, `exists_blp_leftCE_index_nontrivial`.
- `blp_leftCE_rational`, `exists_blp_leftCE_rational_nontrivial`.
- `kucera_slaman_leftCE_unit`, `kucera_slaman_leftCE`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`), Section 1:
  - `\label{BLP-LEFT-CE-index-form}` (`main.tex` lines 227–234): `blp_leftCE_index_unit`,
    `blp_leftCE_index`, `exists_blp_leftCE_index_nontrivial`.
  - `\label{BLP-LEFT-CE-rational-form}` (`main.tex` lines 238–245): `blp_leftCE_rational`,
    `exists_blp_leftCE_rational_nontrivial`.
  - `\label{KS-LEFT-CE}` (`main.tex` lines 217–223): `kucera_slaman_leftCE_unit`,
    `kucera_slaman_leftCE`.

## Formalization Notes

None for the theorems proved here. For general left-c.e. reals `α, β ∈ ℝ`, constant
approximations `b_n = β` cannot occur when `β` is Martin-Löf random because `β` is irrational
(`isLeftCEApprox_lt_of_irrational`), whereas rational `α` allows `a_n = α` eventually while
preserving `β - b_n > 0` and `(α - a_n) / (β - b_n) = 0`.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability

/-! ### Barmpalias–Lewis-Pye Limit Theorem on left-c.e. reals -/

section LeftCELimitTheorem

private lemma isLeftCEApprox_of_isStrictUnit {a : ℕ → ℚ} {α : ℝ}
    (ha : IsStrictUnitLeftCEApprox a α) : IsLeftCEApprox a α :=
  let ⟨hc, hm, _, ht⟩ := isStrictUnitLeftCEApprox_iff.mp ha
  isLeftCEApprox_iff.mpr ⟨hc, hm, ht⟩

private lemma blp_leftCE_index_unit_aux {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ a b : ℕ → ℚ,
      IsStrictUnitLeftCEApprox a α → IsStrictUnitLeftCEApprox b β →
      Filter.Tendsto (fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))) Filter.atTop (nhds d) := by
  obtain ⟨d, hd0, hd_rat⟩ := blp_generalized ⟨hα.1.le, hα.2⟩ ⟨hβ.1.le, hβ.2⟩ hβ_rand
  exact ⟨d, hd0, (limitTheorem_index_iff_rational hα hβ hβ_lce).mpr hd_rat⟩

/-- **Index form of the Barmpalias–Lewis-Pye Limit Theorem (unit interval)**: for any
left-computable reals `α, β ∈ (0, 1)` with `IsRealMartinLofRandom β`, there exists `d ≥ 0` such
that `(α - a n) / (β - b n) → d` for all strict unit-interval left-c.e. approximations `a ↗ α` and
`b ↗ β`, and `d = 0 ↔ ¬ IsRealMartinLofRandom α`. -/
theorem blp_leftCE_index_unit {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) :
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α → IsStrictUnitLeftCEApprox b β →
        Filter.Tendsto (fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))) Filter.atTop (nhds d)) ∧
      (d = 0 ↔ ¬ IsRealMartinLofRandom α) := by
  obtain ⟨d, hd0, hd_idx⟩ := blp_leftCE_index_unit_aux hα hβ hβ_lce hβ_rand
  refine ⟨d, hd0, hd_idx, ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hα hα_lce
  obtain ⟨b₀, hb₀⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hβ hβ_lce
  refine tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom
    (isLeftCEApprox_of_isStrictUnit ha₀) (isLeftCEApprox_of_isStrictUnit hb₀) hβ_rand
    (hd_idx a₀ b₀ ha₀ hb₀) fun hα_rand ↦ ?_
  obtain ⟨d', _, hd'_idx⟩ := blp_leftCE_index_unit_aux hβ hα hα_lce hα_rand
  exact ⟨d', hd'_idx b₀ a₀ hb₀ ha₀⟩

/-- **Index form of the Barmpalias–Lewis-Pye Limit Theorem**: for every left-computable real `α`
and every Martin-Löf random left-computable real `β`, there exists `d ≥ 0` such that
`(α - a n) / (β - b n) → d` for all left-c.e. approximations `a ↗ α` and `b ↗ β`, and
`d = 0 ↔ ¬ IsRealMartinLofRandom α`. -/
theorem blp_leftCE_index {α β : ℝ}
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) :
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ a b : ℕ → ℚ, IsLeftCEApprox a α → IsLeftCEApprox b β →
        Filter.Tendsto (fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))) Filter.atTop (nhds d)) ∧
      (d = 0 ↔ ¬ IsRealMartinLofRandom α) := by
  obtain ⟨pα, hpα⟩ := exists_rat_lt α
  obtain ⟨pβ, hpβ⟩ := exists_rat_lt β
  obtain ⟨K, hK_gt⟩ := exists_rat_gt (max (α - (pα : ℝ)) (β - (pβ : ℝ)))
  have hα_pos : 0 < α - (pα : ℝ) := sub_pos.mpr hpα
  have hβ_pos : 0 < β - (pβ : ℝ) := sub_pos.mpr hpβ
  have hK_real : 0 < (K : ℝ) := hα_pos.trans_le ((le_max_left _ _).trans hK_gt.le)
  have hK : 0 < K := Rat.cast_pos.mp hK_real
  let α' : ℝ := (α - (pα : ℝ)) / (K : ℝ)
  let β' : ℝ := (β - (pβ : ℝ)) / (K : ℝ)
  have hα'_Ioo : α' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα_pos hK_real, (div_lt_one hK_real).mpr ((le_max_left _ _).trans_lt hK_gt)⟩
  have hβ'_Ioo : β' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hβ_pos hK_real, (div_lt_one hK_real).mpr ((le_max_right _ _).trans_lt hK_gt)⟩
  have hα'_lce : IsLeftComputableReal α' := by
    have hEq : α' = ((K⁻¹ : ℚ) : ℝ) * (α + ((-pα : ℚ) : ℝ)) := by
      simp only [α', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq]
    exact (isLeftComputableReal_ratCast K⁻¹).mul_of_nonneg
      (hα_lce.add (isLeftComputableReal_ratCast (-pα)))
      (Rat.cast_nonneg.mpr (inv_pos.mpr hK).le) (by push_cast; linarith [hpα])
  have hβ'_lce : IsLeftComputableReal β' := by
    have hEq : β' = ((K⁻¹ : ℚ) : ℝ) * (β + ((-pβ : ℚ) : ℝ)) := by
      simp only [β', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq]
    exact (isLeftComputableReal_ratCast K⁻¹).mul_of_nonneg
      (hβ_lce.add (isLeftComputableReal_ratCast (-pβ)))
      (Rat.cast_nonneg.mpr (inv_pos.mpr hK).le) (by push_cast; linarith [hpβ])
  have hα'_rand_iff : IsRealMartinLofRandom α' ↔ IsRealMartinLofRandom α := by
    have hEq : α' = ((K⁻¹ : ℚ) : ℝ) * (α + ((-pα : ℚ) : ℝ)) := by
      simp only [α', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq, isRealMartinLofRandom_mul_rat_pos_iff (inv_pos.mpr hK),
      isRealMartinLofRandom_add_rat_iff]
  have hβ'_rand : IsRealMartinLofRandom β' := by
    have hEq : β' = ((K⁻¹ : ℚ) : ℝ) * (β + ((-pβ : ℚ) : ℝ)) := by
      simp only [β', Rat.cast_inv, Rat.cast_neg]; ring
    rw [hEq, isRealMartinLofRandom_mul_rat_pos_iff (inv_pos.mpr hK),
      isRealMartinLofRandom_add_rat_iff]
    exact hβ_rand
  obtain ⟨d, hd0, hd_unit, hd_zero⟩ :=
    blp_leftCE_index_unit hα'_Ioo hβ'_Ioo hα'_lce hβ'_lce hβ'_rand
  refine ⟨d, hd0, fun a b ha hb ↦ ?_, hd_zero.trans (not_congr hα'_rand_iff)⟩
  obtain ⟨ha_comp, ha_mono, ha_tend⟩ := isLeftCEApprox_iff.mp ha
  obtain ⟨hb_comp, hb_mono, hb_tend⟩ := isLeftCEApprox_iff.mp hb
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := isLeftCEApprox_lt_of_irrational hb hβ_rand.irrational
  obtain ⟨N₁, hN₁⟩ := (hb_tend.eventually (lt_mem_nhds hpβ)).exists_forall_of_atTop
  rcases isLeftCEApprox_lt_or_eventually_eq ha with ha_lt | ⟨N₂, hα_eq, hconst⟩
  · obtain ⟨N₃, hN₃⟩ := (ha_tend.eventually (lt_mem_nhds hpα)).exists_forall_of_atTop
    let N : ℕ := max N₁ N₃
    let a' : ℕ → ℚ := fun n ↦ (a (n + N) - pα) / K
    let b' : ℕ → ℚ := fun n ↦ (b (n + N) - pβ) / K
    have ha'_comp : Computable a' :=
      computable_rat_div.comp
        (computable_rat_sub.comp
          (ha_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)))
          (Computable.const pα))
        (Computable.const K)
    have hb'_comp : Computable b' :=
      computable_rat_div.comp
        (computable_rat_sub.comp
          (hb_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)))
          (Computable.const pβ))
        (Computable.const K)
    have ha'_strict : IsStrictUnitLeftCEApprox a' α' := by
      refine isStrictUnitLeftCEApprox_iff.mpr ⟨ha'_comp, fun _ _ hmn ↦ ?_, fun n ↦ ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right
          (sub_le_sub_right (ha_mono (Nat.add_le_add_right hmn N)) pα) hK.le
      · have hpα_le : pα ≤ a (n + N) :=
          Rat.cast_le.mp (hN₃ (n + N) ((le_max_right N₁ N₃).trans (Nat.le_add_left N n))).le
        exact div_nonneg (sub_nonneg.mpr hpα_le) hK.le
      · simp only [a', α', Rat.cast_div, Rat.cast_sub]
        exact div_lt_div_of_pos_right (sub_lt_sub_right (ha_lt (n + N)) (pα : ℝ)) hK_real
      · simpa only [a', α', Function.comp_def, Rat.cast_div, Rat.cast_sub] using
          ((ha_tend.comp (Filter.tendsto_add_atTop_nat N)).sub tendsto_const_nhds).div_const
            (K : ℝ)
    have hb'_strict : IsStrictUnitLeftCEApprox b' β' := by
      refine isStrictUnitLeftCEApprox_iff.mpr ⟨hb'_comp, fun _ _ hmn ↦ ?_, fun n ↦ ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right
          (sub_le_sub_right (hb_mono (Nat.add_le_add_right hmn N)) pβ) hK.le
      · have hpβ_le : pβ ≤ b (n + N) :=
          Rat.cast_le.mp (hN₁ (n + N) ((le_max_left N₁ N₃).trans (Nat.le_add_left N n))).le
        exact div_nonneg (sub_nonneg.mpr hpβ_le) hK.le
      · simp only [b', β', Rat.cast_div, Rat.cast_sub]
        exact div_lt_div_of_pos_right (sub_lt_sub_right (hb_lt (n + N)) (pβ : ℝ)) hK_real
      · simpa only [b', β', Function.comp_def, Rat.cast_div, Rat.cast_sub] using
          ((hb_tend.comp (Filter.tendsto_add_atTop_nat N)).sub tendsto_const_nhds).div_const
            (K : ℝ)
    have hshift :
        Filter.Tendsto (fun n ↦ (α - (a (n + N) : ℝ)) / (β - (b (n + N) : ℝ)))
          Filter.atTop (nhds d) := by
      have hEq : (fun n : ℕ ↦ (α' - (a' n : ℝ)) / (β' - (b' n : ℝ))) =
          fun n ↦ (α - (a (n + N) : ℝ)) / (β - (b (n + N) : ℝ)) := by
        ext n
        have hKne : (K : ℝ) ≠ 0 := hK_real.ne'
        dsimp only [α', β', a', b']
        push_cast
        field_simp
        ring
      exact hEq ▸ hd_unit a' b' ha'_strict hb'_strict
    exact (Filter.tendsto_add_atTop_iff_nat N).mp hshift
  · have hα_not : ¬ IsRealMartinLofRandom α := fun hrand ↦ hrand.irrational ⟨a N₂, hα_eq.symm⟩
    have hd_zero_eq : d = 0 := hd_zero.mpr (mt hα'_rand_iff.mp hα_not)
    rw [hd_zero_eq]
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (α - (a n : ℝ)) / (β - (b n : ℝ)))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      refine (Filter.eventually_ge_atTop N₂).mono fun n hn ↦ ?_
      have han : (a n : ℝ) = α := by rw [hconst n hn, ← hα_eq]
      simp [han]
    exact hzero

/-- **Rational form of the Barmpalias–Lewis-Pye Limit Theorem**: for any left-computable reals
`α, β ∈ [0, 1)` with `IsRealMartinLofRandom β`, there exists `d ≥ 0` such that every nondecreasing
translation function `g` from `β` to `α` satisfies `(α - g(q)) / (β - q) → d` along
`ratLeftFilter β`, and `d = 0 ↔ ¬ IsRealMartinLofRandom α`. -/
theorem blp_leftCE_rational {α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) :
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α →
        Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
          (ratLeftFilter β) (nhds d)) ∧
      (d = 0 ↔ ¬ IsRealMartinLofRandom α) := by
  have hnot0 : ¬ IsRealMartinLofRandom (0 : ℝ) := by
    simpa using not_isRealMartinLofRandom_rat 0
  have hβ_ne0 : β ≠ 0 := fun h ↦ hnot0 (h ▸ hβ_rand)
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hβ.1 hβ_ne0.symm, hβ.2⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · refine ⟨0, le_rfl, fun g hg ↦ ?_, ⟨fun _ ↦ hnot0, fun _ ↦ rfl⟩⟩
    exact False.elim (lt_irrefl 0 (isMonotoneTranslationFn_iff.mp hg).1.pos_right)
  · have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα.2⟩
    obtain ⟨d, hd0, hd_idx, hd_zero⟩ :=
      blp_leftCE_index_unit hα_Ioo hβ_Ioo hα_lce hβ_lce hβ_rand
    exact ⟨d, hd0, (limitTheorem_index_iff_rational hα_Ioo hβ_Ioo hβ_lce).mp hd_idx, hd_zero⟩

/-- **Kučera–Slaman–Miller Lemma (unit interval)**: any strict unit-interval left-c.e.
approximations `a ↗ α` and `b ↗ β` of left-computable reals `α, β ∈ (0, 1)` with
`IsRealMartinLofRandom β` satisfy `∃ c : ℝ, ∀ n, (α - a n) / (β - b n) < c`. -/
theorem kucera_slaman_leftCE_unit {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) {a b : ℕ → ℚ}
    (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β) :
    ∃ c : ℝ, ∀ n : ℕ, (α - (a n : ℝ)) / (β - (b n : ℝ)) < c := by
  obtain ⟨d, _, hd_idx, _⟩ := blp_leftCE_index_unit hα hβ hα_lce hβ_lce hβ_rand
  have htend := hd_idx a b ha hb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let q : ℕ → ℝ := fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ q
  refine ⟨max (d + 1) M + 1, fun n ↦ ?_⟩
  rcases lt_or_ge n (N + 1) with hn | hn
  · have hq_le : q n ≤ M := Finset.le_sup' q (Finset.mem_range.mpr hn)
    linarith [le_max_right (d + 1) M]
  · have hdist := hN n (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [le_max_left (d + 1) M]

/-- **Kučera–Slaman–Miller Lemma**: for any left-computable real `α`, any Martin-Löf random
left-computable real `β`, and any left-c.e. approximations `a ↗ α` and `b ↗ β`, there exists
`c : ℝ` such that `(α - a n) / (β - b n) < c` for all `n : ℕ`. -/
theorem kucera_slaman_leftCE {α β : ℝ}
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hβ_rand : IsRealMartinLofRandom β) {a b : ℕ → ℚ}
    (ha : IsLeftCEApprox a α) (hb : IsLeftCEApprox b β) :
    ∃ c : ℝ, ∀ n : ℕ, (α - (a n : ℝ)) / (β - (b n : ℝ)) < c := by
  obtain ⟨d, _, hd_idx, _⟩ := blp_leftCE_index hα_lce hβ_lce hβ_rand
  have htend := hd_idx a b ha hb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let q : ℕ → ℝ := fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ q
  refine ⟨max (d + 1) M + 1, fun n ↦ ?_⟩
  rcases lt_or_ge n (N + 1) with hn | hn
  · have hq_le : q n ≤ M := Finset.le_sup' q (Finset.mem_range.mpr hn)
    linarith [le_max_right (d + 1) M]
  · have hdist := hN n (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [le_max_left (d + 1) M]

/-- Non-vacuity witness for `blp_leftCE_index`: using an $\Omega$-like Martin-Löf random
left-computable real $\beta \in (0, 1)$, taking $\alpha = \beta$ produces `d = 1 > 0` for arbitrary
left-c.e. approximations `a, b ↗ β`, while taking `α = 1 / 2` produces `d = 0` (`¬ MLR (1/2)`). -/
theorem exists_blp_leftCE_index_nontrivial :
    ∃ (β : ℝ) (a b : ℕ → ℚ) (d₁ d₀ : ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ IsLeftComputableReal β ∧ IsRealMartinLofRandom β ∧
      IsLeftCEApprox a β ∧ IsLeftCEApprox b (1 / 2 : ℝ) ∧
      (∀ u v : ℕ → ℚ, IsLeftCEApprox u β → IsLeftCEApprox v β →
        Filter.Tendsto (fun n ↦ (β - (u n : ℝ)) / (β - (v n : ℝ))) Filter.atTop (nhds d₁)) ∧
      d₁ = 1 ∧ 0 < d₁ ∧
      (∀ u v : ℕ → ℚ, IsLeftCEApprox u (1 / 2 : ℝ) → IsLeftCEApprox v β →
        Filter.Tendsto (fun n ↦ ((1 / 2 : ℝ) - (u n : ℝ)) / (β - (v n : ℝ)))
          Filter.atTop (nhds d₀)) ∧
      d₀ = 0 := by
  obtain ⟨β, hβ_Ioo, hβ_lce, hβ_rand⟩ :=
    exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo
  obtain ⟨a, ha_strict⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hβ_Ioo hβ_lce
  have ha : IsLeftCEApprox a β := isLeftCEApprox_of_isStrictUnit ha_strict
  let b : ℕ → ℚ := fun _ ↦ 1 / 2
  have hb : IsLeftCEApprox b (1 / 2 : ℝ) :=
    isLeftCEApprox_iff.mpr ⟨Computable.const _, monotone_const, by simp [b]⟩
  obtain ⟨d₁, _, hd₁_idx, _⟩ := blp_leftCE_index hβ_lce hβ_lce hβ_rand
  have hones : (fun n : ℕ ↦ (β - (a n : ℝ)) / (β - (a n : ℝ))) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hlt := isLeftCEApprox_lt_of_irrational ha hβ_rand.irrational n
    exact div_self (sub_ne_zero.mpr hlt.ne')
  have hd₁_eq : d₁ = 1 :=
    tendsto_nhds_unique (hd₁_idx a a ha ha) (hones ▸ tendsto_const_nhds)
  have hhalf_lce : IsLeftComputableReal (1 / 2 : ℝ) := by
    simpa using isLeftComputableReal_ratCast (1 / 2 : ℚ)
  obtain ⟨d₀, _, hd₀_idx, hd₀_zero⟩ := blp_leftCE_index hhalf_lce hβ_lce hβ_rand
  have hhalf_not : ¬ IsRealMartinLofRandom (1 / 2 : ℝ) := by
    simpa using not_isRealMartinLofRandom_rat (1 / 2 : ℚ)
  exact ⟨β, a, b, d₁, d₀, hβ_Ioo, hβ_lce, hβ_rand, ha, hb, hd₁_idx, hd₁_eq, by linarith,
    hd₀_idx, hd₀_zero.mpr hhalf_not⟩

/-- Non-vacuity witness for `blp_leftCE_rational`: using an $\Omega$-like Martin-Löf random
left-computable real $\beta \in (0, 1)$, taking $\alpha = \beta$ produces `d = 1 > 0` for all
nondecreasing translation functions `g` from `β` to `β`, while taking `α = 1 / 2` yields `d = 0`. -/
theorem exists_blp_leftCE_rational_nontrivial :
    ∃ (β : ℝ) (g : ℚ →. ℚ) (d₁ d₀ : ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ IsLeftComputableReal β ∧ IsRealMartinLofRandom β ∧
      IsMonotoneTranslationFn g β β ∧
      (∀ f : ℚ →. ℚ, IsMonotoneTranslationFn f β β →
        Filter.Tendsto (fun q : ℚ ↦ (β - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
          (ratLeftFilter β) (nhds d₁)) ∧
      d₁ = 1 ∧ 0 < d₁ ∧
      (∀ f : ℚ →. ℚ, IsMonotoneTranslationFn f β (1 / 2 : ℝ) →
        Filter.Tendsto (fun q : ℚ ↦ ((1 / 2 : ℝ) - (partRatVal f q : ℝ)) / (β - (q : ℝ)))
          (ratLeftFilter β) (nhds d₀)) ∧
      d₀ = 0 := by
  obtain ⟨β, hβ_Ioo, hβ_lce, hβ_rand⟩ :=
    exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo
  let gOpt : ℚ → Option ℚ := fun q ↦ cond (decide (0 ≤ q) && decide (q < 1)) (some q) none
  let g : ℚ →. ℚ := fun q ↦ (gOpt q : Part ℚ)
  have hg_comp : Computable gOpt :=
    Computable.cond
      (computable_bool_and
        (computable_decide_rat_le (Computable.const 0) Computable.id)
        (computable_decide_rat_lt Computable.id (Computable.const 1)))
      (Computable.option_some.comp Computable.id)
      (Computable.const none)
  have hg_part : Partrec g := hg_comp.ofOption
  have hg_spec : ∀ q : ℚ, (∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ (g q).get h = q) ∧
      (0 ≤ q → q < 1 → (g q).Dom) := fun q ↦ ⟨fun h ↦ by
        dsimp only [g, gOpt] at h ⊢
        by_cases h0 : 0 ≤ q <;> by_cases h1 : q < 1 <;> simp [h0, h1] at h ⊢,
      fun h0 h1 ↦ by dsimp only [g, gOpt]; simp [h0, h1]⟩
  have hcast : Filter.Tendsto (Rat.cast : ℚ → ℝ) (ratLeftFilter β) (nhds β) := by
    rw [ratLeftFilter_def]
    exact (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mono_left Filter.tendsto_comap
  have hg_eq_id : (fun q : ℚ ↦ (partRatVal g q : ℝ)) =ᶠ[ratLeftFilter β] fun q : ℚ ↦ (q : ℝ) := by
    refine eventually_ratLeftFilter_iff.mpr ⟨0, hβ_Ioo.1, fun q hq0 hqβ ↦ ?_⟩
    have hdom : (g q).Dom := (hg_spec q).2 (Rat.cast_nonneg.mp hq0.le)
      (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
    dsimp only
    rw [partRatVal_eq_get hdom, ((hg_spec q).1 hdom).2.2]
  have hg_trans : IsTranslationFn g β β := by
    refine isTranslationFn_iff.mpr ⟨hβ_Ioo.1, hg_part, fun q h ↦ ?_, fun q hq0 hqβ ↦ ?_, ?_⟩
    · obtain ⟨h0, h1, hval⟩ := (hg_spec q).1 h
      exact ⟨h0, h1, hval.symm ▸ h0, hval.symm ▸ h1⟩
    · have hdom :=
        (hg_spec q).2 hq0 (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
      exact ⟨hdom, by rwa [((hg_spec q).1 hdom).2.2]⟩
    · exact hcast.congr' hg_eq_id.symm
  have hg_mono : IsMonotoneTranslationFn g β β := by
    refine isMonotoneTranslationFn_iff.mpr ⟨hg_trans, fun p q hp hq hpq ↦ ?_⟩
    rwa [((hg_spec p).1 hp).2.2, ((hg_spec q).1 hq).2.2]
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_Ioo.1.le, hβ_Ioo.2⟩
  obtain ⟨d₁, _, hd₁_rat, _⟩ := blp_leftCE_rational hβ_Ico hβ_Ico hβ_lce hβ_lce hβ_rand
  have hquot_one : Filter.Tendsto (fun q : ℚ ↦ (β - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
      (ratLeftFilter β) (nhds 1) := by
    have heq1 : (fun q : ℚ ↦ (β - (partRatVal g q : ℝ)) / (β - (q : ℝ))) =ᶠ[ratLeftFilter β]
        fun _ ↦ (1 : ℝ) := by
      refine eventually_ratLeftFilter_iff.mpr ⟨0, hβ_Ioo.1, fun q hq0 hqβ ↦ ?_⟩
      have hdom : (g q).Dom := (hg_spec q).2 (Rat.cast_nonneg.mp hq0.le)
        (Rat.cast_lt.mp (hqβ.trans (by simpa using hβ_Ioo.2 : β < ((1 : ℚ) : ℝ))))
      dsimp only
      rw [partRatVal_eq_get hdom, ((hg_spec q).1 hdom).2.2]
      exact div_self (sub_ne_zero.mpr hqβ.ne')
    exact tendsto_const_nhds.congr' heq1.symm
  have _ : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  have hd₁_eq : d₁ = 1 := tendsto_nhds_unique (hd₁_rat g hg_mono) hquot_one
  have hhalf_lce : IsLeftComputableReal (1 / 2 : ℝ) := by
    simpa using isLeftComputableReal_ratCast (1 / 2 : ℚ)
  obtain ⟨d₀, _, hd₀_rat, hd₀_zero⟩ :=
    blp_leftCE_rational ⟨by norm_num, by norm_num⟩ hβ_Ico hhalf_lce hβ_lce hβ_rand
  have hhalf_not : ¬ IsRealMartinLofRandom (1 / 2 : ℝ) := by
    simpa using not_isRealMartinLofRandom_rat (1 / 2 : ℚ)
  exact ⟨β, g, d₁, d₀, hβ_Ioo, hβ_lce, hβ_rand, hg_mono, hd₁_rat, hd₁_eq, by linarith,
    hd₀_rat, hd₀_zero.mpr hhalf_not⟩

end LeftCELimitTheorem

end Papers.arxiv_2407_14445
