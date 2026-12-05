module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Lemmas

/-!
# Weak Submodularity and Marginal-Sum Bounds

This module develops weak-submodular set-function definitions, submodularity equivalences, and
marginal-return sum upper bounds on finite ground sets (`main.tex`,
`arXiv:2404.03740v2`).

## Main declarations

* `Papers.arxiv_2404_03740.isSubmodular_iff_ssubset_univ_marginalReturn_ge`
* `Papers.arxiv_2404_03740.weakSubmodularTriples`, `Papers.arxiv_2404_03740.ewsc`,
  `Papers.arxiv_2404_03740.IsWeakSubmodular`, `Papers.arxiv_2404_03740.weakSubmodularityConst`,
  `Papers.arxiv_2404_03740.isWeakSubmodular_iff_exists_bound`,
  `Papers.arxiv_2404_03740.isWeakSubmodular_iff_zero_imp`,
  `Papers.arxiv_2404_03740.isSubmodular_iff_isWeakSubmodular_and_wsc_le_one`
* `Papers.arxiv_2404_03740.IsWeakSubmodular.sub_le_weakSubmodularityConst_mul_sum_sdiff`,
  `Papers.arxiv_2404_03740.IsWeakSubmodular.sub_le_mul_sum_sdiff`,
  `Papers.arxiv_2404_03740.IsWeakSubmodular.union_sub_le_mul_sum_sdiff`,
  `Papers.arxiv_2404_03740.sub_le_wsc_mul_sum_sdiff_of_ssubset`

## Source correspondence

Formalizes Section 3 (`main.tex:170–275`, `arXiv:2404.03740v2`): `\label{def:submod}`, and
`\label{eq:prop_1}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03740

open scoped ENNReal

/-! ### Proper-subset diminishing returns characterization of submodularity -/

section SubmodularProperSubset
variable {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- On a finite ground set `E`, a set function `f : Finset E → K` into a partially ordered abelian
group is submodular if and only if `marginalReturn f j T ≤ marginalReturn f j S` holds for all
subsets `S ⊆ T ⊂ Finset.univ` and elements `j ∈ Finset.univ \ T`. -/
theorem isSubmodular_iff_ssubset_univ_marginalReturn_ge {f : Finset E → K} :
    TauCeti.IsSubmodular f ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → T ⊂ Finset.univ → ∀ ⦃j : E⦄, j ∈ Finset.univ \ T →
        marginalReturn f j T ≤ marginalReturn f j S := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  refine ⟨fun h S T hST _ j hj ↦ h hST (Finset.mem_sdiff.mp hj).2, fun h S T hST j hj ↦ ?_⟩
  have hTuniv : T ⊂ Finset.univ :=
    (Finset.subset_univ T).ssubset_of_ne fun heq ↦ hj (heq ▸ Finset.mem_univ j)
  exact h hST hTuniv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

end SubmodularProperSubset

/-! ### Weak submodularity and the weak-submodularity constant -/

section WeakSubmodularity

/-- The finite index set of triples `(S, T, j)` satisfying `S ⊆ T ⊂ Finset.univ` and
`j ∈ Finset.univ \ T`, over which marginal-return ratios are evaluated. -/
def weakSubmodularTriples (E : Type*) [Fintype E] [DecidableEq E] :
    Finset (Finset E × Finset E × E) :=
  ((Finset.univ : Finset E).powerset ×ˢ
      ((Finset.univ : Finset E).powerset ×ˢ (Finset.univ : Finset E))).filter
    fun p ↦ p.1 ⊆ p.2.1 ∧ p.2.1 ⊂ Finset.univ ∧ p.2.2 ∈ Finset.univ \ p.2.1

/-- Definitional formula for `weakSubmodularTriples`. -/
theorem weakSubmodularTriples_def (E : Type*) [Fintype E] [DecidableEq E] :
    weakSubmodularTriples E =
      ((Finset.univ : Finset E).powerset ×ˢ
          ((Finset.univ : Finset E).powerset ×ˢ (Finset.univ : Finset E))).filter
        fun p ↦ p.1 ⊆ p.2.1 ∧ p.2.1 ⊂ Finset.univ ∧ p.2.2 ∈ Finset.univ \ p.2.1 := rfl

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A triple `p = (S, T, j)` belongs to `weakSubmodularTriples E` if and only if `S ⊆ T` and
`j ∉ T`. -/
@[simp, grind =] theorem mem_weakSubmodularTriples_iff {p : Finset E × Finset E × E} :
    p ∈ weakSubmodularTriples E ↔ p.1 ⊆ p.2.1 ∧ p.2.2 ∉ p.2.1 := by
  rw [weakSubmodularTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  refine ⟨fun ⟨_, hST, _, hj⟩ ↦ ⟨hST, (Finset.mem_sdiff.mp hj).2⟩, fun ⟨hST, hj⟩ ↦ ?_⟩
  refine ⟨⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_univ _⟩, hST, ?_,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact (Finset.subset_univ p.2.1).ssubset_of_ne fun heq ↦ hj (heq ▸ Finset.mem_univ p.2.2)

/-- `weakSubmodularTriples E` is nonempty if and only if the ground set `E` is nonempty. -/
theorem weakSubmodularTriples_nonempty_iff :
    (weakSubmodularTriples E).Nonempty ↔ Nonempty E :=
  ⟨fun ⟨p, _⟩ ↦ ⟨p.2.2⟩, fun ⟨j⟩ ↦ ⟨(∅, ∅, j), by simp⟩⟩

/-- Extended weak-submodularity constant in `ℝ≥0∞`: the supremum over `(S, T, j)` in
`weakSubmodularTriples E` of `ENNReal.ofReal (marginalReturn f j T) /
ENNReal.ofReal (marginalReturn f j S)`, so `0 / 0 = 0` whereas positive-over-zero ratios equal
`⊤`. -/
noncomputable def ewsc (f : Finset E → ℝ) : ℝ≥0∞ :=
  (weakSubmodularTriples E).sup fun p ↦
    ENNReal.ofReal (marginalReturn f p.2.2 p.2.1) / ENNReal.ofReal (marginalReturn f p.2.2 p.1)

/-- Definitional formula for `ewsc`. -/
theorem ewsc_def (f : Finset E → ℝ) :
    ewsc f = (weakSubmodularTriples E).sup fun p ↦
      ENNReal.ofReal (marginalReturn f p.2.2 p.2.1) /
        ENNReal.ofReal (marginalReturn f p.2.2 p.1) := rfl

/-- A set function `f : Finset E → ℝ` is *weak submodular* if it is monotone with respect to subset
inclusion and its extended weak-submodularity constant `ewsc f` is finite. -/
def IsWeakSubmodular (f : Finset E → ℝ) : Prop :=
  Monotone f ∧ ewsc f < ⊤

/-- Definitional equality for `IsWeakSubmodular`. -/
theorem isWeakSubmodular_def (f : Finset E → ℝ) :
    IsWeakSubmodular f = (Monotone f ∧ ewsc f < ⊤) := rfl

/-- Characterization of `IsWeakSubmodular` as monotonicity together with finiteness of `ewsc f`. -/
@[simp, grind =] theorem isWeakSubmodular_iff {f : Finset E → ℝ} :
    IsWeakSubmodular f ↔ Monotone f ∧ ewsc f < ⊤ := Iff.rfl

/-- Real-valued weak-submodularity constant `w_f = (ewsc f).toReal` of a set function
`f : Finset E → ℝ`. -/
noncomputable def weakSubmodularityConst (f : Finset E → ℝ) : ℝ :=
  (ewsc f).toReal

/-- Definitional formula for `weakSubmodularityConst`. -/
theorem weakSubmodularityConst_def (f : Finset E → ℝ) :
    weakSubmodularityConst f = (ewsc f).toReal := rfl

/-- The weak-submodularity constant of any set function is nonnegative. -/
theorem weakSubmodularityConst_nonneg (f : Finset E → ℝ) :
    0 ≤ weakSubmodularityConst f :=
  ENNReal.toReal_nonneg

private lemma ewsc_le_ofReal_of_bound {f : Finset E → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃j : E⦄, j ∉ T →
      marginalReturn f j T ≤ w * marginalReturn f j S) :
    ewsc f ≤ ENNReal.ofReal w := by
  rw [ewsc_def]
  refine Finset.sup_le fun p hp ↦ ?_
  obtain ⟨hST, hj⟩ := mem_weakSubmodularTriples_iff.mp hp
  have hle := h hST hj
  by_cases hpos : 0 < marginalReturn f p.2.2 p.1
  · rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hw]
    exact ENNReal.ofReal_le_ofReal hle
  · push Not at hpos
    have hT : marginalReturn f p.2.2 p.2.1 ≤ 0 :=
      hle.trans (mul_nonpos_of_nonneg_of_nonpos hw hpos)
    simp [ENNReal.ofReal_eq_zero.mpr hT]

private lemma marginalReturn_le_toReal_ewsc_mul {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hfin : ewsc f < ⊤) {S T : Finset E} (hST : S ⊆ T) {j : E} (hj : j ∉ T) :
    marginalReturn f j T ≤ (ewsc f).toReal * marginalReturn f j S := by
  have hp : (S, T, j) ∈ weakSubmodularTriples E := mem_weakSubmodularTriples_iff.mpr ⟨hST, hj⟩
  have hsup : ENNReal.ofReal (marginalReturn f j T) / ENNReal.ofReal (marginalReturn f j S) ≤
      ewsc f := Finset.le_sup (f := fun p : Finset E × Finset E × E ↦
        ENNReal.ofReal (marginalReturn f p.2.2 p.2.1) /
          ENNReal.ofReal (marginalReturn f p.2.2 p.1)) hp
  have hS0 : 0 ≤ marginalReturn f j S := hf_mono.marginalReturn_nonneg j S
  rcases hS0.eq_or_lt with hSeq | hSpos
  · rw [← hSeq, mul_zero]
    by_contra! hTpos
    rw [← hSeq, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hTpos).ne', top_le_iff] at hsup
    exact hfin.ne hsup
  · have hmul : ENNReal.ofReal (marginalReturn f j T) ≤
        ewsc f * ENNReal.ofReal (marginalReturn f j S) :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hSpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hsup
    have heq : ewsc f * ENNReal.ofReal (marginalReturn f j S) =
        ENNReal.ofReal ((ewsc f).toReal * marginalReturn f j S) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
    rw [heq] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hS0)).mp hmul

/-- A set function `f : Finset E → ℝ` is weak submodular if and only if it is monotone and admits a
nonnegative constant `w` bounding marginal-return growth across all `S ⊆ T` and `j ∉ T`. -/
theorem isWeakSubmodular_iff_exists_bound {f : Finset E → ℝ} :
    IsWeakSubmodular f ↔
      Monotone f ∧ ∃ w : ℝ, 0 ≤ w ∧
        ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃j : E⦄, j ∉ T →
          marginalReturn f j T ≤ w * marginalReturn f j S := by
  rw [isWeakSubmodular_iff]
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hf, (ewsc f).toReal, ENNReal.toReal_nonneg,
    fun S T hST j hj ↦ marginalReturn_le_toReal_ewsc_mul hf hfin hST hj⟩, ?_⟩
  rintro ⟨hf, w, hw, h⟩
  exact ⟨hf, (ewsc_le_ofReal_of_bound hw h).trans_lt ENNReal.ofReal_lt_top⟩

/-- On a finite ground set `E`, a set function `f : Finset E → ℝ` is weak submodular if and only if
it is monotone and zero marginal return at `S` propagates to zero marginal return at every superset
`T ⊇ S` not containing `j`. -/
theorem isWeakSubmodular_iff_zero_imp {f : Finset E → ℝ} :
    IsWeakSubmodular f ↔
      Monotone f ∧ ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃j : E⦄, j ∉ T →
        marginalReturn f j S = 0 → marginalReturn f j T = 0 := by
  rw [isWeakSubmodular_iff]
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hf, fun S T hST j hj h0 ↦ ?_⟩, fun ⟨hf, h0⟩ ↦ ⟨hf, ?_⟩⟩
  · have hle := marginalReturn_le_toReal_ewsc_mul hf hfin hST hj
    rw [h0, mul_zero] at hle
    exact le_antisymm hle (hf.marginalReturn_nonneg j T)
  · rw [ewsc_def, Finset.sup_lt_iff bot_lt_top]
    intro p hp
    obtain ⟨hST, hj⟩ := mem_weakSubmodularTriples_iff.mp hp
    have hS0 : 0 ≤ marginalReturn f p.2.2 p.1 := hf.marginalReturn_nonneg p.2.2 p.1
    rcases hS0.eq_or_lt with hSeq | hSpos
    · rw [h0 hST hj hSeq.symm, ENNReal.ofReal_zero, ENNReal.zero_div]
      exact ENNReal.zero_lt_top
    · exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hSpos).ne'

namespace IsWeakSubmodular

/-- Every weak-submodular set function is monotone. -/
theorem monotone {f : Finset E → ℝ} (hf : IsWeakSubmodular f) : Monotone f := hf.1

/-- Every weak-submodular set function has finite extended weak-submodularity constant. -/
theorem ewsc_lt_top {f : Finset E → ℝ} (hf : IsWeakSubmodular f) : ewsc f < ⊤ := hf.2

/-- Every weak-submodular set function has nonnegative marginal returns everywhere. -/
theorem marginalReturn_nonneg {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (j : E)
    (S : Finset E) : 0 ≤ marginalReturn f j S :=
  hf.monotone.marginalReturn_nonneg j S

/-- Fundamental marginal-return bound for a weak-submodular set function: for `S ⊆ T` and `j ∉ T`,
`marginalReturn f j T ≤ weakSubmodularityConst f * marginalReturn f j S`. -/
theorem marginalReturn_le_weakSubmodularityConst_mul {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    {S T : Finset E} (hST : S ⊆ T) {j : E} (hj : j ∉ T) :
    marginalReturn f j T ≤ weakSubmodularityConst f * marginalReturn f j S :=
  marginalReturn_le_toReal_ewsc_mul hf.monotone hf.ewsc_lt_top hST hj

/-- If `weakSubmodularityConst f ≤ w`, then `marginalReturn f j T ≤ w * marginalReturn f j S` for
all `S ⊆ T` and `j ∉ T`. -/
theorem marginalReturn_le_mul_of_le {f : Finset E → ℝ} (hf : IsWeakSubmodular f) {w : ℝ}
    (hw : weakSubmodularityConst f ≤ w) {S T : Finset E} (hST : S ⊆ T) {j : E} (hj : j ∉ T) :
    marginalReturn f j T ≤ w * marginalReturn f j S :=
  (hf.marginalReturn_le_weakSubmodularityConst_mul hST hj).trans
    (mul_le_mul_of_nonneg_right hw (hf.marginalReturn_nonneg j S))

/-- Any nonnegative upper bound `w` on marginal-return ratios across all `S ⊆ T` and `j ∉ T` bounds
`weakSubmodularityConst f` from above. -/
theorem weakSubmodularityConst_le {f : Finset E → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃j : E⦄, j ∉ T →
      marginalReturn f j T ≤ w * marginalReturn f j S) :
    weakSubmodularityConst f ≤ w := by
  rw [weakSubmodularityConst_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ewsc_le_ofReal_of_bound hw h)).trans_eq
    (ENNReal.toReal_ofReal hw)

/-- For a weak-submodular function on a ground set with `(weakSubmodularTriples E).Nonempty`,
`weakSubmodularityConst f` agrees with the finite real supremum of `marginalReturn f j T /
marginalReturn f j S` over `weakSubmodularTriples E` (where `0 / 0 = 0` in `ℝ`). -/
theorem weakSubmodularityConst_eq_sup_div {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    (hne : (weakSubmodularTriples E).Nonempty) :
    weakSubmodularityConst f =
      (weakSubmodularTriples E).sup' hne
        (fun p ↦ marginalReturn f p.2.2 p.2.1 / marginalReturn f p.2.2 p.1) := by
  let g : Finset E × Finset E × E → ℝ :=
    fun p ↦ marginalReturn f p.2.2 p.2.1 / marginalReturn f p.2.2 p.1
  have hcongr : ∀ p ∈ weakSubmodularTriples E,
      ENNReal.ofReal (marginalReturn f p.2.2 p.2.1) /
        ENNReal.ofReal (marginalReturn f p.2.2 p.1) = ENNReal.ofReal (g p) := by
    intro p hp
    obtain ⟨hST, hj⟩ := mem_weakSubmodularTriples_iff.mp hp
    have hS0 : 0 ≤ marginalReturn f p.2.2 p.1 := hf.marginalReturn_nonneg p.2.2 p.1
    rcases hS0.eq_or_lt with hSeq | hSpos
    · have hT0 : marginalReturn f p.2.2 p.2.1 = 0 :=
        (isWeakSubmodular_iff_zero_imp.mp hf).2 hST hj hSeq.symm
      simp [g, ← hSeq, hT0]
    · exact (ENNReal.ofReal_div_of_pos hSpos).symm
  have hsup_eq : ewsc f = ENNReal.ofReal ((weakSubmodularTriples E).sup' hne g) := by
    rw [ewsc_def, Finset.sup_congr rfl hcongr]
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun p hp ↦ ENNReal.ofReal_le_ofReal (Finset.le_sup' g hp)
    · obtain ⟨p₀, hp₀, heq₀⟩ := Finset.exists_mem_eq_sup' hne g
      rw [heq₀]
      exact Finset.le_sup (f := fun p ↦ ENNReal.ofReal (g p)) hp₀
  have hsup_nonneg : 0 ≤ (weakSubmodularTriples E).sup' hne g := by
    obtain ⟨p₀, hp₀⟩ := hne
    exact (div_nonneg (hf.marginalReturn_nonneg _ _) (hf.marginalReturn_nonneg _ _)).trans
      (Finset.le_sup' g hp₀)
  rw [weakSubmodularityConst_def, hsup_eq, ENNReal.toReal_ofReal hsup_nonneg]

/-- Any weak-submodular function possessing at least one strictly positive marginal return satisfies
`1 ≤ weakSubmodularityConst f`. -/
theorem one_le_weakSubmodularityConst {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    (hpos : ∃ S : Finset E, ∃ j ∉ S, 0 < marginalReturn f j S) :
    1 ≤ weakSubmodularityConst f := by
  obtain ⟨S, j, hj, hmg⟩ := hpos
  have hp : (S, S, j) ∈ weakSubmodularTriples E :=
    mem_weakSubmodularTriples_iff.mpr ⟨Finset.Subset.refl S, hj⟩
  rw [hf.weakSubmodularityConst_eq_sup_div ⟨(S, S, j), hp⟩]
  exact (div_self hmg.ne').symm.trans_le
    (Finset.le_sup' (fun p : Finset E × Finset E × E ↦
      marginalReturn f p.2.2 p.2.1 / marginalReturn f p.2.2 p.1) hp)

end IsWeakSubmodular

/-- Every monotone submodular set function on a finite ground set is weak submodular. -/
theorem IsWeakSubmodular.of_isSubmodular {f : Finset E → ℝ} (hf_sub : TauCeti.IsSubmodular f)
    (hf_mono : Monotone f) : IsWeakSubmodular f :=
  isWeakSubmodular_iff_exists_bound.mpr ⟨hf_mono, 1, zero_le_one, fun _ _ hST _ hj ↦ by
    simpa only [one_mul] using hf_sub.marginalReturn_le_of_subset hST hj⟩

/-- Every submodular set function on a finite ground set has `weakSubmodularityConst f ≤ 1`. -/
theorem weakSubmodularityConst_le_one_of_isSubmodular {f : Finset E → ℝ}
    (hf_sub : TauCeti.IsSubmodular f) :
    weakSubmodularityConst f ≤ 1 :=
  IsWeakSubmodular.weakSubmodularityConst_le zero_le_one fun _ _ hST _ hj ↦ by
    simpa only [one_mul] using hf_sub.marginalReturn_le_of_subset hST hj

/-- Every monotone submodular set function with at least one strictly positive marginal return has
`weakSubmodularityConst f = 1`. -/
theorem weakSubmodularityConst_eq_one_of_isSubmodular {f : Finset E → ℝ}
    (hf_sub : TauCeti.IsSubmodular f) (hf_mono : Monotone f)
    (hpos : ∃ S : Finset E, ∃ j ∉ S, 0 < marginalReturn f j S) :
    weakSubmodularityConst f = 1 :=
  le_antisymm (weakSubmodularityConst_le_one_of_isSubmodular hf_sub)
    ((IsWeakSubmodular.of_isSubmodular hf_sub hf_mono).one_le_weakSubmodularityConst hpos)

/-- For a monotone set function `f : Finset E → ℝ`, submodularity is equivalent to weak
submodularity with weak-submodularity constant at most `1`. -/
theorem isSubmodular_iff_isWeakSubmodular_and_wsc_le_one {f : Finset E → ℝ} (hf : Monotone f) :
    TauCeti.IsSubmodular f ↔ IsWeakSubmodular f ∧ weakSubmodularityConst f ≤ 1 := by
  refine ⟨fun hsub ↦ ⟨IsWeakSubmodular.of_isSubmodular hsub hf,
    weakSubmodularityConst_le_one_of_isSubmodular hsub⟩, ?_⟩
  rintro ⟨hws, hw1⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST j hj
  simpa only [one_mul] using hws.marginalReturn_le_mul_of_le hw1 hST hj

/-- Every real-valued polymatroid rank function on a finite ground set is weak submodular. -/
theorem IsWeakSubmodular.of_isPolymatroidFn {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    IsWeakSubmodular f :=
  IsWeakSubmodular.of_isSubmodular hf.submodular hf.monotone

/-- Every real-valued polymatroid rank function on a finite ground set has
`weakSubmodularityConst f ≤ 1`. -/
theorem weakSubmodularityConst_le_one_of_isPolymatroidFn {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) :
    weakSubmodularityConst f ≤ 1 :=
  weakSubmodularityConst_le_one_of_isSubmodular hf.submodular

/-! ### Marginal-sum upper bounds for weak-submodular set functions -/

namespace IsWeakSubmodular

/-- For a weak-submodular set function `f` and subsets `S ⊆ T`, the increment `f T - f S` is at
most `weakSubmodularityConst f` times the sum of marginal returns `marginalReturn f j S` over
`j ∈ T \ S`. -/
theorem sub_le_weakSubmodularityConst_mul_sum_sdiff {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    {S T : Finset E} (hST : S ⊆ T) :
    f T - f S ≤ weakSubmodularityConst f * ∑ j ∈ T \ S, marginalReturn f j S := by
  have haux : ∀ D : Finset E, Disjoint S D →
      f (S ∪ D) - f S ≤ weakSubmodularityConst f * ∑ j ∈ D, marginalReturn f j S := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert j D' hjD ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      have hjSD : j ∉ S ∪ D' := by simp [hdisj.1, hjD]
      have hstep : f (insert j (S ∪ D')) - f (S ∪ D') ≤
          weakSubmodularityConst f * marginalReturn f j S := by
        rw [← marginalReturn_def]
        exact hf.marginalReturn_le_weakSubmodularityConst_mul Finset.subset_union_left hjSD
      have hsum := add_le_add hstep (ih hdisj.2)
      rw [sub_add_sub_cancel, ← Finset.union_insert] at hsum
      simpa only [Finset.sum_insert hjD, mul_add] using hsum
  simpa only [Finset.union_sdiff_of_subset hST] using haux (T \ S) Finset.disjoint_sdiff

/-- If `weakSubmodularityConst f ≤ w` and `S ⊆ T`, then
`f T - f S ≤ w * ∑ j ∈ T \ S, marginalReturn f j S`. -/
theorem sub_le_mul_sum_sdiff {f : Finset E → ℝ} (hf : IsWeakSubmodular f) {w : ℝ}
    (hw : weakSubmodularityConst f ≤ w) {S T : Finset E} (hST : S ⊆ T) :
    f T - f S ≤ w * ∑ j ∈ T \ S, marginalReturn f j S :=
  (hf.sub_le_weakSubmodularityConst_mul_sum_sdiff hST).trans
    (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun j _ ↦ hf.marginalReturn_nonneg j S))

/-- Union form of the marginal-return sum bound with `weakSubmodularityConst f`: for arbitrary
finite subsets `S` and `U`,
`f (S ∪ U) - f S ≤ weakSubmodularityConst f * ∑ j ∈ U \ S, marginalReturn f j S`. -/
theorem union_sub_le_weakSubmodularityConst_mul_sum_sdiff {f : Finset E → ℝ}
    (hf : IsWeakSubmodular f) (S U : Finset E) :
    f (S ∪ U) - f S ≤ weakSubmodularityConst f * ∑ j ∈ U \ S, marginalReturn f j S := by
  have hsdiff : (S ∪ U) \ S = U \ S := by ext x; simp
  have h := hf.sub_le_weakSubmodularityConst_mul_sum_sdiff
    (Finset.subset_union_left (s₁ := S) (s₂ := U))
  rwa [hsdiff] at h

/-- Union form of the marginal-return sum bound for any upper bound `weakSubmodularityConst f ≤ w`:
`f (S ∪ U) - f S ≤ w * ∑ j ∈ U \ S, marginalReturn f j S`. -/
theorem union_sub_le_mul_sum_sdiff {f : Finset E → ℝ} (hf : IsWeakSubmodular f) {w : ℝ}
    (hw : weakSubmodularityConst f ≤ w) (S U : Finset E) :
    f (S ∪ U) - f S ≤ w * ∑ j ∈ U \ S, marginalReturn f j S := by
  have hsdiff : (S ∪ U) \ S = U \ S := by ext x; simp
  have h := hf.sub_le_mul_sum_sdiff hw (Finset.subset_union_left (s₁ := S) (s₂ := U))
  rwa [hsdiff] at h

/-- For a normalized (`f ∅ = 0`) weak-submodular set function `f`, every subset `S` satisfies
`f S ≤ weakSubmodularityConst f * ∑ j ∈ S, f {j}`. -/
theorem le_weakSubmodularityConst_mul_sum_singleton {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hf : IsWeakSubmodular f) (S : Finset E) :
    f S ≤ weakSubmodularityConst f * ∑ j ∈ S, f {j} := by
  have h := hf.sub_le_weakSubmodularityConst_mul_sum_sdiff (Finset.empty_subset S)
  rw [hf0, sub_zero, Finset.sdiff_empty] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ marginalReturn_empty_of_map_empty hf0 j

end IsWeakSubmodular

/-- Strict-subset marginal-return sum bound for weak-submodular set functions: whenever `S ⊂ T`,
`f T - f S ≤ weakSubmodularityConst f * ∑ j ∈ T \ S, marginalReturn f j S`. -/
theorem sub_le_wsc_mul_sum_sdiff_of_ssubset {f : Finset E → ℝ} (hf : IsWeakSubmodular f)
    {S T : Finset E} (hST : S ⊂ T) :
    f T - f S ≤ weakSubmodularityConst f * ∑ j ∈ T \ S, marginalReturn f j S :=
  hf.sub_le_weakSubmodularityConst_mul_sum_sdiff hST.subset

end WeakSubmodularity

end Papers.arxiv_2404_03740

end
