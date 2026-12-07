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
public import Papers.arxiv_2404_03759.DecompositionAndApprox

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Submodularity Preservation and Saturate with Preference

Formalization of weak-submodularity properties (`main.tex:120–165, 535–568`) and `Saturate with
Preference` (`alg:ssa-w-pref`, `main.tex:206–229`) in *Localized Distributional Robustness in
Submodular Multi-Task Subset Selection* (`arXiv:2404.03759v3`), reusing canonical carriers and
theorems from `PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity` and
`PaperLib.Optimization.Combinatorial.SubmodularCover`.

## Main declarations

* **Canonical set-function & WSC bridges (`L120–165`)**:
  `contractSetFn_eq_union_sub`, `contractSetFn_singleton`,
  `isNormalizedSetFn_monotone_nonneg`, `wsc_le_one_iff_marginalReturn`,
  `wsc_univ_le_one_iff_isSubmodular`, `isWeakSubmodular_univ_iff_isWeaklySubmodular`,
  `wsc_eq_ofReal_weakSubmodularityConstant`, `wsc_toReal_eq_weakSubmodularityConstant`.
* **Weak-submodularity preservation (`L535–568`)**:
  `marginalReturn_robustObj_eq_zero_imp`, `isWeakSubmodular_robustObj`.
* **Saturate with Preference (`\label{alg:ssa-w-pref}`, `L206–229`)**:
  `saturateTruncObj_eq_sumTruncateSetFn`, `saturateTruncObj_add_eq_sumTruncateSetFn`,
  `isPolymatroidFn_sumTruncateSetFn_saturate`, `monotone_saturateTruncObj`,
  `isSubmodular_saturateTruncObj`, `saturateTruncObj_le`, `saturateTruncObj_eq_iff`,
  `greedyCoverSet_saturateTruncObj_spec`, `greedyCoverSet_saturateTruncObj_card_le`,
  `saturateStep_width`, `saturateStep_accepts_of_wolsey`, `saturateWithPref_invariant`,
  `saturateWithPref_active_width`, `exists_saturateWithPref_witness_fin_two`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v3`):
  Section 2 (`L120–165`), Section 3 (`alg:ssa-w-pref`, `L206–229`), and Section 4 (`L535–568`).

## Formalization Notes

* Algorithm 1 (`main.tex:216`) prints `(k_M - k_m)/2` instead of `(k_M + k_m)/2`; formalized here
  via `saturateMidpoint` and `Optimization.greedyCoverSet` (see `ErrataAndCounterexamples.lean`
  for `saturateWrongMidpoint` counterexamples).
-/

public section

open scoped BigOperators ENNReal
open ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

/-! ### Normalization, weak-submodularity bridges, and preservation (`L120–165, 535–568`) -/

section WeakSubmodularityPreservation

/-- Subset marginal return `Δ_f(S | T) = f (T ∪ S) - f T` (Definition 1, `main.tex:121`) agrees
with `Optimization.contractSetFn f T S`. -/
theorem contractSetFn_eq_union_sub {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (S T : Finset E) :
    contractSetFn f T S = f (T ∪ S) - f T := by
  rw [contractSetFn_def, Finset.union_comm]

/-- Singleton specialization of `Optimization.contractSetFn` equals `Optimization.marginalReturn`
(`main.tex:122`). -/
theorem contractSetFn_singleton {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (e : E) (T : Finset E) :
    contractSetFn f T {e} = marginalReturn f e T := by
  rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]

/-- A normalized monotone nondecreasing set function is nonnegative on all finite subsets
(`main.tex:151`). -/
theorem isNormalizedSetFn_monotone_nonneg {E : Type*} {f : Finset E → ℝ}
    (hf0 : IsNormalizedSetFn f) (hf_mono : Monotone f) (S : Finset E) :
    0 ≤ f S :=
  hf0 ▸ hf_mono (Finset.empty_subset S)

/-- For a monotone set function `f`, `wsc f D ≤ 1` holds if and only if marginal returns are
antitone across all triples `(S, T, e)` with `S ⊆ T ⊆ D` and `e ∈ D \ T`. -/
theorem wsc_le_one_iff_marginalReturn {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : Monotone f) (D : Finset E) :
    wsc f D ≤ 1 ↔
      ∀ {S T : Finset E} {e : E},
        S ⊆ D → T ⊆ D → S ⊆ T → e ∈ D → e ∉ T →
          marginalReturn f e T ≤ marginalReturn f e S := by
  rw [wsc_le_iff]
  refine ⟨fun h S T e hSD hTD hST heD heT ↦ ?_, fun h S T e hSD hTD hST heD heT ↦ ?_⟩
  · have hdiv := h hSD hTD hST heD heT
    have ha_nn : 0 ≤ marginalReturn f e T := hf.marginalReturn_nonneg e T
    have hb_nn : 0 ≤ marginalReturn f e S := hf.marginalReturn_nonneg e S
    by_cases hb0 : marginalReturn f e S = 0
    · have hof_b : ENNReal.ofReal (marginalReturn f e S) = 0 := by simp [hb0]
      rw [hof_b] at hdiv
      by_cases ha0 : marginalReturn f e T = 0
      · linarith
      · have ha_pos : 0 < marginalReturn f e T := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have htop : ENNReal.ofReal (marginalReturn f e T) / 0 = ⊤ :=
          ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha_pos).ne'
        rw [htop] at hdiv
        exact absurd hdiv (not_le_of_gt ENNReal.one_lt_top)
    · have hb_pos : 0 < marginalReturn f e S := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hof_pos : 0 < ENNReal.ofReal (marginalReturn f e S) := ENNReal.ofReal_pos.mpr hb_pos
      have hle : ENNReal.ofReal (marginalReturn f e T) ≤ ENNReal.ofReal (marginalReturn f e S) := by
        rwa [ENNReal.div_le_iff hof_pos.ne' ENNReal.ofReal_ne_top, one_mul] at hdiv
      exact (ENNReal.ofReal_le_ofReal_iff hb_nn).mp hle
  · have ha_nn : 0 ≤ marginalReturn f e T := hf.marginalReturn_nonneg e T
    have hb_nn : 0 ≤ marginalReturn f e S := hf.marginalReturn_nonneg e S
    have hle := h hSD hTD hST heD heT
    by_cases hb0 : marginalReturn f e S = 0
    · have ha0 : marginalReturn f e T = 0 := le_antisymm (hle.trans_eq hb0) ha_nn
      simp [ha0, hb0]
    · have hb_pos : 0 < marginalReturn f e S := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hof_pos : 0 < ENNReal.ofReal (marginalReturn f e S) := ENNReal.ofReal_pos.mpr hb_pos
      rw [ENNReal.div_le_iff hof_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      exact ENNReal.ofReal_le_ofReal hle

/-- A monotone set function `f : Finset E → ℝ` is submodular if and only if
`wsc f Finset.univ ≤ 1` (`main.tex:160`). -/
theorem wsc_univ_le_one_iff_isSubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) :
    wsc f Finset.univ ≤ 1 ↔ TauCeti.IsSubmodular f := by
  rw [wsc_le_one_iff_marginalReturn hf, isSubmodular_iff_marginalReturn_antitone]
  exact ⟨fun h S T hST e heT ↦ h (Finset.subset_univ _) (Finset.subset_univ _) hST
      (Finset.mem_univ _) heT,
    fun h S T e _ _ hST _ heT ↦ h hST heT⟩

/-- On a finite ground set, the paper's `ℝ≥0∞`-valued weak-submodularity predicate
`IsWeakSubmodular f Finset.univ` is equivalent to `Optimization.IsWeaklySubmodular f`. -/
theorem isWeakSubmodular_univ_iff_isWeaklySubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} :
    IsWeakSubmodular f Finset.univ ↔ Optimization.IsWeaklySubmodular f := by
  rw [isWeakSubmodular_iff, Optimization.isWeaklySubmodular_iff]
  constructor
  · rintro ⟨hf_mono, hwsc⟩
    refine ⟨hf_mono, max 1 (wsc f Finset.univ).toReal, by positivity, fun X Y i hXY hiY ↦ ?_⟩
    set c : ℝ := max 1 (wsc f Finset.univ).toReal
    have hc_pos : 0 < c := by positivity
    have hle_c : wsc f Finset.univ ≤ ENNReal.ofReal c := by
      calc
        wsc f Finset.univ = ENNReal.ofReal (wsc f Finset.univ).toReal :=
          (ENNReal.ofReal_toReal hwsc.ne).symm
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    rw [wsc_le_iff] at hle_c
    have htri := hle_c (Finset.subset_univ X) (Finset.subset_univ Y) hXY (Finset.mem_univ i) hiY
    have ha_nn : 0 ≤ marginalReturn f i Y := hf_mono.marginalReturn_nonneg i Y
    have hb_nn : 0 ≤ marginalReturn f i X := hf_mono.marginalReturn_nonneg i X
    by_cases hb0 : marginalReturn f i X = 0
    · have hof_b : ENNReal.ofReal (marginalReturn f i X) = 0 := by simp [hb0]
      rw [hof_b] at htri
      by_cases ha0 : marginalReturn f i Y = 0
      · rw [ha0, hb0, mul_zero]
      · have ha_pos : 0 < marginalReturn f i Y := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have htop : ENNReal.ofReal (marginalReturn f i Y) / 0 = ⊤ :=
          ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha_pos).ne'
        rw [htop] at htri
        exact absurd htri (not_le_of_gt ENNReal.ofReal_lt_top)
    · have hb_pos : 0 < marginalReturn f i X := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hof_pos : 0 < ENNReal.ofReal (marginalReturn f i X) := ENNReal.ofReal_pos.mpr hb_pos
      rw [ENNReal.div_le_iff hof_pos.ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hc_pos.le]
        at htri
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le hb_nn)).mp htri
  · rintro ⟨hf_mono, c, hc_pos, hbound⟩
    refine ⟨hf_mono, ?_⟩
    have hwsc_le : wsc f Finset.univ ≤ ENNReal.ofReal c := by
      rw [wsc_le_iff]
      intro S T e _ _ hST _ heT
      have hle := hbound S T e hST heT
      have ha_nn : 0 ≤ marginalReturn f e T := hf_mono.marginalReturn_nonneg e T
      have hb_nn : 0 ≤ marginalReturn f e S := hf_mono.marginalReturn_nonneg e S
      by_cases hb0 : marginalReturn f e S = 0
      · have ha0 : marginalReturn f e T = 0 := by
          have ha_le0 : marginalReturn f e T ≤ 0 := by simpa [hb0] using hle
          exact le_antisymm ha_le0 ha_nn
        simp [ha0, hb0]
      · have hb_pos : 0 < marginalReturn f e S := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        have hof_pos : 0 < ENNReal.ofReal (marginalReturn f e S) := ENNReal.ofReal_pos.mpr hb_pos
        rw [ENNReal.div_le_iff hof_pos.ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hc_pos.le]
        exact ENNReal.ofReal_le_ofReal hle
    exact hwsc_le.trans_lt ENNReal.ofReal_lt_top

/-- When `IsWeakSubmodular f D` holds on a pool with nonempty `Optimization.weakSubmodularTriples D`
(for example, whenever `D.Nonempty`), `wsc f D` agrees exactly with `ENNReal.ofReal` of
`Optimization.weakSubmodularityConstant f D`. -/
theorem wsc_eq_ofReal_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {D : Finset E} (hf : IsWeakSubmodular f D)
    (hne : (weakSubmodularTriples D).Nonempty) :
    wsc f D = ENNReal.ofReal (weakSubmodularityConstant f D) := by
  have hterm : ∀ t ∈ weakSubmodularTriples D,
      ENNReal.ofReal (marginalReturn f t.2.2 t.2.1) /
          ENNReal.ofReal (marginalReturn f t.2.2 t.1) =
        ENNReal.ofReal (marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1) := by
    intro t ht
    have ha_nn : 0 ≤ marginalReturn f t.2.2 t.2.1 := hf.1.marginalReturn_nonneg t.2.2 t.2.1
    have hb_nn : 0 ≤ marginalReturn f t.2.2 t.1 := hf.1.marginalReturn_nonneg t.2.2 t.1
    by_cases hb0 : marginalReturn f t.2.2 t.1 = 0
    · have htri_lt : ENNReal.ofReal (marginalReturn f t.2.2 t.2.1) /
          ENNReal.ofReal (marginalReturn f t.2.2 t.1) < ⊤ := by
        have hsup := Finset.le_sup (f := fun x : Finset E × Finset E × E ↦
          ENNReal.ofReal (marginalReturn f x.2.2 x.2.1) /
            ENNReal.ofReal (marginalReturn f x.2.2 x.1)) ht
        exact lt_of_le_of_lt (hsup.trans_eq (wsc_def f D).symm) hf.2
      have ha0 : marginalReturn f t.2.2 t.2.1 = 0 := by
        by_contra hane
        have ha_pos : 0 < marginalReturn f t.2.2 t.2.1 := lt_of_le_of_ne ha_nn (Ne.symm hane)
        have htop : ENNReal.ofReal (marginalReturn f t.2.2 t.2.1) /
            ENNReal.ofReal (marginalReturn f t.2.2 t.1) = ⊤ := by
          rw [hb0, ENNReal.ofReal_zero]
          exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha_pos).ne'
        rw [htop] at htri_lt
        exact lt_irrefl ⊤ htri_lt
      simp [ha0, hb0]
    · have hb_pos : 0 < marginalReturn f t.2.2 t.1 := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      exact (ENNReal.ofReal_div_of_pos hb_pos).symm
  have hwsc_eq : wsc f D = (weakSubmodularTriples D).sup
      (fun t ↦ ENNReal.ofReal (marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1)) := by
    rw [wsc_def]
    exact Finset.sup_congr rfl hterm
  have hc_eq : weakSubmodularityConstant f D = (weakSubmodularTriples D).sup' hne
      (fun t ↦ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1) := by
    simp [weakSubmodularityConstant_def, hne]
  refine le_antisymm ?_ ?_
  · rw [hwsc_eq, Finset.sup_le_iff]
    intro t ht
    rw [hc_eq]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup'
      (fun t ↦ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1) ht)
  · have hle_real : weakSubmodularityConstant f D ≤ (wsc f D).toReal := by
      rw [hc_eq, Finset.sup'_le_iff]
      intro t ht
      have hmem : ENNReal.ofReal (marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1) ≤
          wsc f D := by
        rw [hwsc_eq]
        exact Finset.le_sup
          (f := fun x : Finset E × Finset E × E ↦
            ENNReal.ofReal (marginalReturn f x.2.2 x.2.1 / marginalReturn f x.2.2 x.1))
          ht
      exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).mp hmem
    calc
      ENNReal.ofReal (weakSubmodularityConstant f D) ≤ ENNReal.ofReal (wsc f D).toReal :=
        ENNReal.ofReal_le_ofReal hle_real
      _ = wsc f D := ENNReal.ofReal_toReal hf.2.ne

/-- Real `.toReal` bridge matching `wsc f D` and `Optimization.weakSubmodularityConstant f D`
whenever `IsWeakSubmodular f D` and `D.Nonempty`. -/
theorem wsc_toReal_eq_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {D : Finset E} (hf : IsWeakSubmodular f D) (hD : D.Nonempty) :
    (wsc f D).toReal = weakSubmodularityConstant f D := by
  have hne := weakSubmodularTriples_nonempty_of_nonempty hD
  have hnn : 0 ≤ weakSubmodularityConstant f D := by
    have ⟨t, ht⟩ := hne
    have ht_nn : 0 ≤ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1 :=
      div_nonneg (hf.1.marginalReturn_nonneg _ _) (hf.1.marginalReturn_nonneg _ _)
    simp only [weakSubmodularityConstant_def, hne, ↓reduceDIte]
    exact ht_nn.trans (Finset.le_sup'
      (fun x : Finset E × Finset E × E ↦
        marginalReturn f x.2.2 x.2.1 / marginalReturn f x.2.2 x.1)
      ht)
  rw [wsc_eq_ofReal_weakSubmodularityConstant hf hne, ENNReal.toReal_ofReal hnn]

/-- If `marginalReturn (robustObj f Q lam) e S = 0`, then for every component `i` with `Q i ≠ 0`,
`marginalReturn (f i) e S = 0`. -/
theorem marginalReturn_robustObj_eq_zero_imp {ι E : Type*} [Fintype ι] [DecidableEq E]
    {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam)
    (hf_mono : ∀ i, Monotone (f i)) {e : E} {S : Finset E}
    (hmr : marginalReturn (robustObj f Q lam) e S = 0) :
    ∀ i : ι, Q i ≠ 0 → marginalReturn (f i) e S = 0 := by
  have hlog : Real.log (∑ i : ι, Q i * Real.exp (-f i (insert e S) / lam)) =
      Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) := by
    have hGe : robustObj f Q lam (insert e S) = robustObj f Q lam S := by
      rw [marginalReturn_def] at hmr
      linarith
    rw [robustObj_def, robustObj_def] at hGe
    exact mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') hGe
  have hsum_eq : ∑ i : ι, Q i * Real.exp (-f i (insert e S) / lam) =
      ∑ i : ι, Q i * Real.exp (-f i S / lam) :=
    Real.log_injOn_pos (gibbsPartition_pos f hQ lam _) (gibbsPartition_pos f hQ lam _) hlog
  have hdiff_zero :
      ∑ i : ι, Q i * (Real.exp (-f i S / lam) - Real.exp (-f i (insert e S) / lam)) = 0 := by
    have h1 :
        ∑ i : ι, Q i * (Real.exp (-f i S / lam) - Real.exp (-f i (insert e S) / lam)) =
          (∑ i : ι, Q i * Real.exp (-f i S / lam)) -
            ∑ i : ι, Q i * Real.exp (-f i (insert e S) / lam) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ Q i * (Real.exp (-f i S / lam) - Real.exp (-f i (insert e S) / lam)) := fun i _ ↦ by
    refine mul_nonneg (hQ.nonneg i) ?_
    have harg : -f i (insert e S) / lam ≤ -f i S / lam :=
      div_le_div_of_nonneg_right (neg_le_neg (hf_mono i (Finset.subset_insert e S))) hlam.le
    linarith [Real.exp_le_exp.mpr harg]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
  intro i hiQ
  have hi0 := hterm_zero i (Finset.mem_univ i)
  have hexp_eq : Real.exp (-f i (insert e S) / lam) = Real.exp (-f i S / lam) := by
    rcases mul_eq_zero.mp hi0 with hQi | hdiff
    · exact absurd hQi hiQ
    · linarith
  have harg_eq : -f i (insert e S) / lam = -f i S / lam := Real.exp_injective hexp_eq
  have hf_eq : f i (insert e S) = f i S := by
    have hneg := mul_right_cancel₀ (inv_ne_zero hlam.ne') (by simpa [div_eq_mul_inv] using harg_eq)
    linarith
  rw [marginalReturn_def, hf_eq, sub_self]

/-- **Weak submodularity preservation (`main.tex:535–568`)**:
if `IsProbDist Q`, `0 < lam`, and every component `f i` is weak submodular on `D`, then
`robustObj f Q lam` is also weak submodular on `D`. -/
theorem isWeakSubmodular_robustObj {ι E : Type*} [DecidableEq E] [Fintype ι]
    {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam)
    {D : Finset E} (hf : ∀ i, IsWeakSubmodular (f i) D) :
    IsWeakSubmodular (robustObj f Q lam) D := by
  have hf_mono : ∀ i, Monotone (f i) := fun i ↦ (hf i).1
  have hG_mono : Monotone (robustObj f Q lam) := monotone_robustObj hQ hf_mono hlam
  refine ⟨hG_mono, ?_⟩
  rw [wsc_def, Finset.sup_lt_iff (bot_lt_top : (0 : ℝ≥0∞) < ⊤)]
  rintro ⟨S, T, e⟩ hx
  rcases mem_weakSubmodularTriples_iff.mp hx with ⟨hST, hTD, he⟩
  rcases Finset.mem_sdiff.mp he with ⟨heD, heT⟩
  dsimp only
  have hden_nn : 0 ≤ marginalReturn (robustObj f Q lam) e S := hG_mono.marginalReturn_nonneg e S
  by_cases hden0 : marginalReturn (robustObj f Q lam) e S = 0
  · have hfi_zero : ∀ i : ι, Q i ≠ 0 → marginalReturn (f i) e S = 0 :=
      marginalReturn_robustObj_eq_zero_imp hQ hlam hf_mono hden0
    have hfi_T_zero : ∀ i : ι, Q i ≠ 0 → f i (insert e T) = f i T := fun i hiQ ↦ by
      have hwsc_i : wsc (f i) D < ⊤ := (hf i).2
      rw [wsc_def, Finset.sup_lt_iff (bot_lt_top : (0 : ℝ≥0∞) < ⊤)] at hwsc_i
      have htri := hwsc_i (S, T, e)
        (mem_weakSubmodularTriples_iff.mpr ⟨hST, hTD, Finset.mem_sdiff.mpr ⟨heD, heT⟩⟩)
      dsimp only at htri
      rw [hfi_zero i hiQ, ENNReal.ofReal_zero] at htri
      have hnum0 : ENNReal.ofReal (marginalReturn (f i) e T) = 0 := by
        by_contra hne0
        rw [ENNReal.div_zero hne0] at htri
        exact lt_irrefl ⊤ htri
      have hmr_le : marginalReturn (f i) e T ≤ 0 := ENNReal.ofReal_eq_zero.mp hnum0
      have hmr_nn : 0 ≤ marginalReturn (f i) e T := (hf_mono i).marginalReturn_nonneg e T
      have hmr0 : marginalReturn (f i) e T = 0 := le_antisymm hmr_le hmr_nn
      rw [marginalReturn_def] at hmr0
      linarith
    have hZT : ∑ i : ι, Q i * Real.exp (-f i (insert e T) / lam) =
        ∑ i : ι, Q i * Real.exp (-f i T / lam) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiQ : Q i = 0
      · simp [hiQ]
      · rw [hfi_T_zero i hiQ]
    have hnum_zero : marginalReturn (robustObj f Q lam) e T = 0 := by
      rw [marginalReturn_def, robustObj_def, robustObj_def, hZT, sub_self]
    simp [hnum_zero, hden0]
  · have hden_pos : 0 < marginalReturn (robustObj f Q lam) e S :=
      lt_of_le_of_ne hden_nn (Ne.symm hden0)
    exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hden_pos).ne'

end WeakSubmodularityPreservation

/-! ### Saturate with Preference (`\label{alg:ssa-w-pref}`, `L206–229`) -/

section SaturateWithPref

/-- Expresses `saturateTruncObj f Q lam k X` directly as a uniform `Optimization.sumTruncateSetFn`
over the shifted task objectives `X ↦ f i X - lam * Q i`. -/
theorem saturateTruncObj_eq_sumTruncateSetFn {ι E : Type*} [Fintype ι]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X =
      sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun i Y ↦ f i Y - lam * Q i) (fun _ : ι ↦ k) X := by
  rw [saturateTruncObj_def, sumTruncateSetFn_def, Finset.mul_sum]

/-- Shifts `saturateTruncObj f Q lam k X` by the constant `lam / n` (assuming `IsProbDist Q`) to
obtain the nonnegative-threshold polymatroid cover objective
`Optimization.sumTruncateSetFn Finset.univ (fun _ ↦ n⁻¹) f (fun i ↦ k + lam * Q i) X`. -/
theorem saturateTruncObj_add_eq_sumTruncateSetFn {ι E : Type*} [Fintype ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X + lam / (Fintype.card ι : ℝ) =
      sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
        (fun i ↦ k + lam * Q i) X := by
  have hshift : ∀ i : ι, min (f i X - lam * Q i) k = min (f i X) (k + lam * Q i) - lam * Q i :=
    fun i ↦ by
      rcases le_total (f i X - lam * Q i) k with h | h
      · have h' : f i X ≤ k + lam * Q i := by linarith
        rw [min_eq_left h, min_eq_left h']
      · have h' : k + lam * Q i ≤ f i X := by linarith
        rw [min_eq_right h, min_eq_right h']
        ring
  rw [saturateTruncObj_def, sumTruncateSetFn_def]
  simp_rw [hshift]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hQ.sum_eq_one, mul_one, mul_sub, Finset.mul_sum,
    div_eq_mul_inv]
  ring

/-- The shifted truncated sum `sumTruncateSetFn univ (fun _ ↦ n⁻¹) f (fun i ↦ k + lam * Q i)`
is an `IsPolymatroidFn` whenever each `f i` is a polymatroid function and `Q_i, lam, k ≥ 0`. -/
theorem isPolymatroidFn_sumTruncateSetFn_saturate {ι E : Type*} [Fintype ι] [DecidableEq E]
    {f : ι → Finset E → ℝ} (hf_poly : ∀ i, IsPolymatroidFn (f i))
    {Q : ι → ℝ} (hQ_nn : ∀ i, 0 ≤ Q i) {lam k : ℝ} (hlam : 0 ≤ lam) (hk : 0 ≤ k) :
    IsPolymatroidFn (sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
      (fun i ↦ k + lam * Q i)) :=
  isPolymatroidFn_sumTruncateSetFn Finset.univ _ f _ fun i _ ↦
    ⟨by positivity, hf_poly i, add_nonneg hk (mul_nonneg hlam (hQ_nn i))⟩

/-- `saturateTruncObj f Q lam k` is monotone whenever every `f i` is monotone, via
`Optimization.monotone_truncateSetFn`. -/
theorem monotone_saturateTruncObj {ι E : Type*} [Fintype ι] {f : ι → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) (Q : ι → ℝ) (lam k : ℝ) :
    Monotone (saturateTruncObj f Q lam k) := by
  intro A B hAB
  rw [saturateTruncObj_def, saturateTruncObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hmono_i : Monotone (fun X ↦ f i X - lam * Q i) :=
    fun X Y hXY ↦ sub_le_sub_right (hf_mono i hXY) (lam * Q i)
  exact monotone_truncateSetFn hmono_i k hAB

/-- `saturateTruncObj f Q lam k` is submodular whenever every `f i` is monotone and submodular,
via `Optimization.isSubmodular_truncateSetFn`. -/
theorem isSubmodular_saturateTruncObj {ι E : Type*} [Fintype ι] [DecidableEq E]
    {f : ι → Finset E → ℝ} (hf_mono : ∀ i, Monotone (f i))
    (hf_sub : ∀ i, TauCeti.IsSubmodular (f i)) (Q : ι → ℝ) (lam k : ℝ) :
    TauCeti.IsSubmodular (saturateTruncObj f Q lam k) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  rw [saturateTruncObj_def, saturateTruncObj_def, saturateTruncObj_def, saturateTruncObj_def,
    ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmono_i : Monotone (fun X ↦ f i X - lam * Q i) :=
    fun X Y hXY ↦ sub_le_sub_right (hf_mono i hXY) (lam * Q i)
  have hsub_i : TauCeti.IsSubmodular (fun X ↦ f i X - lam * Q i) := by
    rw [TauCeti.isSubmodular_def]
    intro X Y
    linarith [(hf_sub i).apply X Y]
  exact (isSubmodular_truncateSetFn hsub_i hmono_i k).apply A B

/-- For nonempty task index type `ι`, `saturateTruncObj f Q lam k X ≤ k`, via
`Optimization.sumTruncateSetFn_le`. -/
theorem saturateTruncObj_le {ι E : Type*} [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    (Q : ι → ℝ) (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X ≤ k := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [saturateTruncObj_eq_sumTruncateSetFn]
  refine (sumTruncateSetFn_le Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (fun i Y ↦ f i Y - lam * Q i) (fun _ : ι ↦ k) (fun _ _ ↦ by positivity) X).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-- When `ι` is nonempty, `saturateTruncObj f Q lam k X = k` if and only if
`k ≤ f i X - lam * Q i` for every task `i : ι`, via `Optimization.sumTruncateSetFn_eq_iff`. -/
theorem saturateTruncObj_eq_iff {ι E : Type*} [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    (Q : ι → ℝ) (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X = k ↔ ∀ i : ι, k ≤ f i X - lam * Q i := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_k : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * k = k := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  rw [saturateTruncObj_eq_sumTruncateSetFn, ← hsum_k]
  simpa using sumTruncateSetFn_eq_iff Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (fun i Y ↦ f i Y - lam * Q i) (fun _ : ι ↦ k) (fun _ _ ↦ inv_pos.mpr hcard_pos) X

private lemma isGreedyCoverRun_shift_const {E : Type*} [DecidableEq E]
    (ψ φ : Finset E → ℝ) (c : ℝ) (hshift : ∀ X, ψ X = φ X + c) (p : E → ℝ) (Γ : ℝ)
    {xs : List E} (hrun : IsGreedyCoverRun φ p Γ xs) :
    IsGreedyCoverRun ψ p (Γ + c) xs := by
  rw [isGreedyCoverRun_iff] at hrun ⊢
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rw [hshift]; linarith [hrun.1 j hj]
  · have hstep := hrun.2.1 j hj
    rw [isGreedyCoverStep_iff] at hstep ⊢
    refine ⟨hstep.1, fun y hy ↦ ?_⟩
    have hmr : ∀ z, marginalReturn ψ z (greedyPrefix xs j) =
        marginalReturn φ z (greedyPrefix xs j) := fun z ↦ by
      rw [marginalReturn_def, marginalReturn_def, hshift, hshift]
      ring
    rw [hmr y, hmr xs[j]]
    exact hstep.2 y hy
  · rw [hshift]; linarith [hrun.2.2]

private lemma sumTruncateSetFn_saturate_le_target {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) (lam k : ℝ) (X : Finset E) :
    sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
        (fun i ↦ k + lam * Q i) X ≤
      k + lam / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (sumTruncateSetFn_le Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
    (fun i ↦ k + lam * Q i) (fun _ _ ↦ by positivity) X).trans_eq ?_
  calc
    ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * (k + lam * Q i)
        = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (k + lam * Q i) := by rw [← Finset.mul_sum]
    _ = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * k + lam * ∑ i : ι, Q i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
    _ = k + lam / (Fintype.card ι : ℝ) := by
          rw [hQ.sum_eq_one, mul_one]
          field_simp [hcard_pos.ne']

/-- Whenever `k ≤ min_i (f i Finset.univ - lam * Q i)`, the constructive greedy partial-cover set
`Optimization.greedyCoverSet (saturateTruncObj f Q lam k) (fun _ ↦ 1) k` (Line 7 of Algorithm 1)
achieves `saturateTruncObj f Q lam k S_hat = k` and `k ≤ f i S_hat - lam * Q i` for all `i`. -/
theorem greedyCoverSet_saturateTruncObj_spec {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    [DecidableEq E] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam k : ℝ)
    (hk : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i) :
    let S_hat := greedyCoverSet (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k
    saturateTruncObj f Q lam k S_hat = k ∧ ∀ i : ι, k ≤ f i S_hat - lam * Q i := by
  intro S_hat
  have huniv : k ≤ saturateTruncObj f Q lam k Finset.univ :=
    ((saturateTruncObj_eq_iff f Q lam k Finset.univ).mpr hk).ge
  have hcov : k ≤ saturateTruncObj f Q lam k S_hat := cover_le_greedyCoverSet huniv
  have heq : saturateTruncObj f Q lam k S_hat = k :=
    le_antisymm (saturateTruncObj_le f Q lam k S_hat) hcov
  exact ⟨heq, (saturateTruncObj_eq_iff f Q lam k S_hat).mp heq⟩

/-- For any polymatroid family `f`, `IsProbDist Q`, `0 < lam`, and `0 ≤ k` below the full-ground
minimum `min_i (f i Finset.univ - lam * Q i)`, the constructive greedy cover list on
`saturateTruncObj f Q lam k` has strictly positive length. -/
theorem length_pos_greedyCoverList_saturateTruncObj {ι E : Type*} [Fintype ι] [Nonempty ι]
    [Fintype E] [DecidableEq E] {f : ι → Finset E → ℝ} (hf_poly : ∀ i, IsPolymatroidFn (f i))
    {Q : ι → ℝ} (hQ : IsProbDist Q) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (hk_le : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i) :
    0 < (greedyCoverList (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k).length := by
  set h_trunc := sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
    (fun i ↦ k + lam * Q i)
  set Γ := k + lam / (Fintype.card ι : ℝ)
  have hf_trunc : IsPolymatroidFn h_trunc :=
    isPolymatroidFn_sumTruncateSetFn_saturate hf_poly hQ.nonneg hlam.le hk
  have h_trunc_eq : truncateSetFn h_trunc Γ = h_trunc := by
    ext X
    exact truncateSetFn_eq_self_of_le (sumTruncateSetFn_saturate_le_target f hQ lam k X)
  have huniv : k ≤ saturateTruncObj f Q lam k Finset.univ :=
    ((saturateTruncObj_eq_iff f Q lam k Finset.univ).mpr hk_le).ge
  have hrun_sat := isGreedyCoverRun_greedyCoverList (p := fun _ : E ↦ (1 : ℝ)) huniv
  have hrun : IsGreedyCoverRun (truncateSetFn h_trunc Γ) (fun _ : E ↦ (1 : ℝ)) Γ
      (greedyCoverList (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k) := by
    rw [h_trunc_eq]
    exact isGreedyCoverRun_shift_const h_trunc (saturateTruncObj f Q lam k)
      (lam / (Fintype.card ι : ℝ))
      (fun X ↦ (saturateTruncObj_add_eq_sumTruncateSetFn f hQ lam k X).symm) _ k hrun_sat
  have hΓ_pos : 0 < Γ :=
    add_pos_of_nonneg_of_pos hk (div_pos hlam (Nat.cast_pos.mpr Fintype.card_pos))
  exact length_pos_of_isGreedyCoverRun
    (truncateSetFn_empty_of_nonneg hf_trunc.map_empty hΓ_pos.le) hΓ_pos hrun

/-- **Wolsey bicriteria cardinality bound for Algorithm 1 Line 7**:
for any polymatroid family `f`, `IsProbDist Q`, `0 < lam`, `0 ≤ k`, and any feasible cover
`S_opt` (`∀ i, k ≤ f i S_opt - lam * Q i`), the constructive greedy cover set
`Optimization.greedyCoverSet (saturateTruncObj f Q lam k) (fun _ ↦ 1) k` satisfies
`|S_hat| ≤ (1 + log ((k + lam / n) / Δ_min)) * |S_opt|`, via
`Optimization.wolsey_greedy_cover_cost_le`. -/
theorem greedyCoverSet_saturateTruncObj_card_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [Fintype E] [DecidableEq E] {f : ι → Finset E → ℝ} (hf_poly : ∀ i, IsPolymatroidFn (f i))
    {Q : ι → ℝ} (hQ : IsProbDist Q) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    {S_opt : Finset E} (hopt : ∀ i : ι, k ≤ f i S_opt - lam * Q i) :
    let xs := greedyCoverList (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k
    have hk_univ : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i := fun i ↦
      (hopt i).trans (sub_le_sub_right ((hf_poly i).monotone (Finset.subset_univ S_opt)) _)
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, length_pos_greedyCoverList_saturateTruncObj hf_poly hQ hlam hk hk_univ⟩,
        Finset.mem_univ _⟩
    let Δ_min := Finset.univ.inf' hlen fun j : Fin xs.length ↦
      marginalReturn (saturateTruncObj f Q lam k) xs[j] (greedyPrefix xs j)
    ((greedyCoverSet (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k).card : ℝ) ≤
      (1 + Real.log ((k + lam / (Fintype.card ι : ℝ)) / Δ_min)) * (S_opt.card : ℝ) := by
  intro xs hk_univ hlen Δ_min
  set h_trunc := sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
    (fun i ↦ k + lam * Q i)
  set Γ := k + lam / (Fintype.card ι : ℝ)
  have hf_trunc : IsPolymatroidFn h_trunc :=
    isPolymatroidFn_sumTruncateSetFn_saturate hf_poly hQ.nonneg hlam.le hk
  have h_trunc_eq : truncateSetFn h_trunc Γ = h_trunc := by
    ext X
    exact truncateSetFn_eq_self_of_le (sumTruncateSetFn_saturate_le_target f hQ lam k X)
  have hopt_trunc : Γ ≤ h_trunc S_opt := by
    change Γ ≤ sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
      (fun i ↦ k + lam * Q i) S_opt
    rw [← saturateTruncObj_add_eq_sumTruncateSetFn f hQ lam k S_opt,
      (saturateTruncObj_eq_iff f Q lam k S_opt).mpr hopt]
  have huniv : k ≤ saturateTruncObj f Q lam k Finset.univ :=
    ((saturateTruncObj_eq_iff f Q lam k Finset.univ).mpr hk_univ).ge
  have hrun_sat := isGreedyCoverRun_greedyCoverList (p := fun _ : E ↦ (1 : ℝ)) huniv
  have hrun : IsGreedyCoverRun (truncateSetFn h_trunc Γ) (fun _ : E ↦ (1 : ℝ)) Γ xs := by
    rw [h_trunc_eq]
    exact isGreedyCoverRun_shift_const h_trunc (saturateTruncObj f Q lam k)
      (lam / (Fintype.card ι : ℝ))
      (fun X ↦ (saturateTruncObj_add_eq_sumTruncateSetFn f hQ lam k X).symm) _ k hrun_sat
  have hΓ_pos : 0 < Γ :=
    add_pos_of_nonneg_of_pos hk (div_pos hlam (Nat.cast_pos.mpr Fintype.card_pos))
  have hwolsey := wolsey_greedy_cover_cost_le hf_trunc (fun _ : E ↦ zero_lt_one) hΓ_pos hrun
    hopt_trunc
  dsimp only at hwolsey
  have hmr_congr : ∀ j : Fin xs.length,
      marginalReturn (truncateSetFn h_trunc Γ) xs[j] (greedyPrefix xs j) =
        marginalReturn (saturateTruncObj f Q lam k) xs[j] (greedyPrefix xs j) := fun j ↦ by
    rw [h_trunc_eq, marginalReturn_def, marginalReturn_def]
    change sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
        (fun i ↦ k + lam * Q i) (insert xs[j] (greedyPrefix xs j)) -
      sumTruncateSetFn Finset.univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) f
        (fun i ↦ k + lam * Q i) (greedyPrefix xs j) = _
    rw [← saturateTruncObj_add_eq_sumTruncateSetFn f hQ lam k (insert xs[j] (greedyPrefix xs j)),
      ← saturateTruncObj_add_eq_sumTruncateSetFn f hQ lam k (greedyPrefix xs j)]
    ring
  have hΔ_eq : Finset.univ.inf'
      (⟨⟨0, length_pos_of_isGreedyCoverRun
        (truncateSetFn_empty_of_nonneg hf_trunc.map_empty hΓ_pos.le) hΓ_pos hrun⟩,
        Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin xs.length)).Nonempty)
      (fun j : Fin xs.length ↦
        marginalReturn (truncateSetFn h_trunc Γ) xs[j] (greedyPrefix xs j)) = Δ_min := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact (Finset.inf'_le (fun m : Fin xs.length ↦
        marginalReturn (truncateSetFn h_trunc Γ) xs[m] (greedyPrefix xs m))
        (Finset.mem_univ j)).trans_eq (hmr_congr j)
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact (Finset.inf'_le (fun m : Fin xs.length ↦
        marginalReturn (saturateTruncObj f Q lam k) xs[m] (greedyPrefix xs m))
        (Finset.mem_univ j)).trans_eq (hmr_congr j).symm
  rw [hΔ_eq] at hwolsey
  simpa [greedyCoverSet_def, Finset.sum_const, nsmul_eq_mul, mul_one] using hwolsey

/-- A single binary-search step `saturateStep` halves the interval width `st.2.1 - st.1`. -/
theorem saturateStep_width {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) (st : ℝ × ℝ × Finset E) :
    (saturateStep f Q lam cardCap st).2.1 - (saturateStep f Q lam cardCap st).1 =
      (st.2.1 - st.1) / 2 := by
  rw [saturateStep_def, saturateMidpoint_def]
  dsimp only
  split_ifs <;> ring

/-- **Wolsey acceptance criterion for `saturateStep`**: if midpoint
`k = saturateMidpoint st.1 st.2.1` satisfies `0 ≤ k` and admits a feasible cover `S_opt`
(`∀ i, k ≤ f i S_opt - lam * Q i`) whose Wolsey bicriteria cardinality bound is at most
`cardCap`, then `saturateStep` accepts `k` and updates `(st.1, st.2.1, st.2.2)` to
`(k, st.2.1, S_hat)`. -/
theorem saturateStep_accepts_of_wolsey {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    [DecidableEq E] {f : ι → Finset E → ℝ} (hf_poly : ∀ i, IsPolymatroidFn (f i))
    {Q : ι → ℝ} (hQ : IsProbDist Q) {lam cardCap : ℝ} (hlam : 0 < lam)
    {st : ℝ × ℝ × Finset E} (hst_nn : 0 ≤ saturateMidpoint st.1 st.2.1)
    {S_opt : Finset E} (hopt : ∀ i : ι, saturateMidpoint st.1 st.2.1 ≤ f i S_opt - lam * Q i)
    (hcap :
      let k := saturateMidpoint st.1 st.2.1
      let xs := greedyCoverList (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k
      have hk_univ : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i := fun i ↦
        (hopt i).trans (sub_le_sub_right ((hf_poly i).monotone (Finset.subset_univ S_opt)) _)
      let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
        ⟨⟨0, length_pos_greedyCoverList_saturateTruncObj hf_poly hQ hlam hst_nn hk_univ⟩,
          Finset.mem_univ _⟩
      let Δ_min := Finset.univ.inf' hlen
        (fun j : Fin xs.length ↦
          marginalReturn (saturateTruncObj f Q lam k) xs[j] (greedyPrefix xs j))
      (1 + Real.log ((k + lam / (Fintype.card ι : ℝ)) / Δ_min)) * (S_opt.card : ℝ) ≤ cardCap) :
    saturateStep f Q lam cardCap st =
      (saturateMidpoint st.1 st.2.1, st.2.1,
        greedyCoverSet (saturateTruncObj f Q lam (saturateMidpoint st.1 st.2.1))
          (fun _ : E ↦ (1 : ℝ)) (saturateMidpoint st.1 st.2.1)) := by
  have hwolsey :=
    (greedyCoverSet_saturateTruncObj_card_le hf_poly hQ hlam hst_nn hopt).trans hcap
  rw [saturateStep_def]
  dsimp only
  simp only [not_lt.mpr hwolsey, ↓reduceIte]

private def saturateInvPred {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) (st₀ st : ℝ × ℝ × Finset E) : Prop :=
  (0 ≤ st.1 ∧ st.1 ≤ st.2.1 ∧ st.2.1 ≤ st₀.2.1) ∧
  (Monotone (saturateTruncObj f Q lam st.1) ∧
    TauCeti.IsSubmodular (saturateTruncObj f Q lam st.1)) ∧
  ((st.2.2 = ∅ ∧ st.1 = 0) ∨
    ((∀ i : ι, st.1 ≤ f i st.2.2 - lam * Q i) ∧ (st.2.2.card : ℝ) ≤ cardCap ∧
      st.2.2 =
        greedyCoverSet (saturateTruncObj f Q lam st.1) (fun _ : E ↦ (1 : ℝ)) st.1 ∧
      (∀ S_opt : Finset E, (∀ i : ι, st.1 ≤ f i S_opt - lam * Q i) →
        let xs := greedyCoverList (saturateTruncObj f Q lam st.1) (fun _ : E ↦ (1 : ℝ)) st.1
        ∃ hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty,
          (st.2.2.card : ℝ) ≤
            (1 + Real.log ((st.1 + lam / (Fintype.card ι : ℝ)) /
              Finset.univ.inf' hlen (fun j : Fin xs.length ↦
                marginalReturn (saturateTruncObj f Q lam st.1) xs[j] (greedyPrefix xs j)))) *
              (S_opt.card : ℝ))))

/-- **Soundness invariant of repaired `saturateWithPref` (Algorithm 1)**:
when every task `f i` is a polymatroid function (`IsPolymatroidFn`), `IsProbDist Q`, `0 < lam`, and
`0 ≤ min_i (f i Finset.univ - lam * Q i)`, at every iteration `n` the state
`st = saturateWithPref f Q lam cardCap n` satisfies:
1. `0 ≤ st.1 ≤ st.2.1 ≤ st₀.2.1` and `saturateTruncObj f Q lam st.1` is monotone and submodular,
2. either `(st.2.2 = ∅ ∧ st.1 = 0)` or `st.2.2 = greedyCoverSet (saturateTruncObj f Q lam st.1)
   (fun _ ↦ 1) st.1`, `(∀ i, st.1 ≤ f i st.2.2 - lam * Q i)`, `(st.2.2.card : ℝ) ≤ cardCap`,
   and Wolsey's logarithmic cardinality bound holds against every feasible `S_opt`,
3. either the width has halved `n` times (`st.2.1 - st.1 ≤ (st₀.2.1 - st₀.1) / 2 ^ n`) or the
   stopping criterion `st.2.1 - st.1 < (Fintype.card ι : ℝ)⁻¹` has already been reached. -/
theorem saturateWithPref_invariant {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    [DecidableEq E] {f : ι → Finset E → ℝ} (hf_poly : ∀ i, IsPolymatroidFn (f i))
    {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (cardCap : ℝ)
    (h_init : ∀ i : ι, lam * Q i ≤ f i Finset.univ) :
    ∀ n : ℕ,
      let st := saturateWithPref f Q lam cardCap n
      let st₀ := saturateWithPref f Q lam cardCap 0
      (0 ≤ st.1 ∧ st.1 ≤ st.2.1 ∧ st.2.1 ≤ st₀.2.1) ∧
      (Monotone (saturateTruncObj f Q lam st.1) ∧
        TauCeti.IsSubmodular (saturateTruncObj f Q lam st.1)) ∧
      ((st.2.2 = ∅ ∧ st.1 = 0) ∨
        ((∀ i : ι, st.1 ≤ f i st.2.2 - lam * Q i) ∧ (st.2.2.card : ℝ) ≤ cardCap ∧
          st.2.2 =
            greedyCoverSet (saturateTruncObj f Q lam st.1) (fun _ : E ↦ (1 : ℝ)) st.1 ∧
          (∀ S_opt : Finset E, (∀ i : ι, st.1 ≤ f i S_opt - lam * Q i) →
            let xs :=
              greedyCoverList (saturateTruncObj f Q lam st.1) (fun _ : E ↦ (1 : ℝ)) st.1
            ∃ hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty,
              (st.2.2.card : ℝ) ≤
                (1 + Real.log ((st.1 + lam / (Fintype.card ι : ℝ)) /
                  Finset.univ.inf' hlen (fun j : Fin xs.length ↦
                    marginalReturn (saturateTruncObj f Q lam st.1) xs[j] (greedyPrefix xs j)))) *
                  (S_opt.card : ℝ)))) ∧
      (st.2.1 - st.1 ≤ (st₀.2.1 - st₀.1) / 2 ^ n ∨
        st.2.1 - st.1 < (Fintype.card ι : ℝ)⁻¹) := by
  intro n
  set st₀ := saturateWithPref f Q lam cardCap 0
  have hst₀_eq : st₀.2.1 =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i Finset.univ - lam * Q i := by
    rw [show st₀ = saturateWithPref f Q lam cardCap 0 from rfl, saturateWithPref_zero]
  suffices h :
      saturateInvPred f Q lam cardCap st₀ (saturateWithPref f Q lam cardCap n) ∧
      ((saturateWithPref f Q lam cardCap n).2.1 - (saturateWithPref f Q lam cardCap n).1 ≤
          (st₀.2.1 - st₀.1) / 2 ^ n ∨
        (saturateWithPref f Q lam cardCap n).2.1 - (saturateWithPref f Q lam cardCap n).1 <
          (Fintype.card ι : ℝ)⁻¹) from
    ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  induction n with
  | zero =>
    have hinf_nn :
        0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i Finset.univ - lam * Q i := by
      rw [Finset.le_inf'_iff]
      intro i _
      linarith [h_init i]
    refine ⟨?_, Or.inl (by simp [st₀])⟩
    rw [saturateWithPref_zero]
    exact ⟨⟨le_rfl, hinf_nn, le_rfl⟩,
      ⟨monotone_saturateTruncObj (fun i ↦ (hf_poly i).monotone) Q lam 0,
        isSubmodular_saturateTruncObj (fun i ↦ (hf_poly i).monotone)
          (fun i ↦ (hf_poly i).submodular) Q lam 0⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    rcases ih with ⟨⟨⟨hm1, hm12, hm2⟩, htrunc_props, hsat⟩, hwidth⟩
    set st := saturateWithPref f Q lam cardCap m
    rw [saturateWithPref_succ]
    dsimp only
    split_ifs with hge
    · have hwidth_le : st.2.1 - st.1 ≤ (st₀.2.1 - st₀.1) / 2 ^ m := by
        rcases hwidth with hle | hlt
        · exact hle
        · exact absurd hlt (not_lt_of_ge hge)
      let k := saturateMidpoint st.1 st.2.1
      have hk_eq : k = (st.1 + st.2.1) / 2 := saturateMidpoint_def _ _
      have hk_nn : 0 ≤ k := hm1.trans (by rw [hk_eq]; linarith)
      have hk_lo : st.1 ≤ k := by rw [hk_eq]; linarith
      have hk_hi : k ≤ st.2.1 := by rw [hk_eq]; linarith
      have hk_le_univ : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i := fun i ↦
        (hk_hi.trans hm2).trans (by
          rw [hst₀_eq]
          exact Finset.inf'_le (fun j ↦ f j Finset.univ - lam * Q j) (Finset.mem_univ i))
      have hdiv_pow : (st.2.1 - st.1) / 2 ≤ (st₀.2.1 - st₀.1) / 2 ^ (m + 1) := by
        calc
          (st.2.1 - st.1) / 2 ≤ ((st₀.2.1 - st₀.1) / 2 ^ m) / 2 := by linarith
          _ = (st₀.2.1 - st₀.1) / 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [saturateStep_def]
      dsimp only
      split_ifs with hcard
      · refine ⟨⟨⟨hm1, hk_lo, hk_hi.trans hm2⟩, htrunc_props, hsat⟩, Or.inl ?_⟩
        change k - st.1 ≤ (st₀.2.1 - st₀.1) / 2 ^ (m + 1)
        linarith [hk_eq]
      · push Not at hcard
        have hspec := (greedyCoverSet_saturateTruncObj_spec f Q lam k hk_le_univ).2
        have hsub : TauCeti.IsSubmodular (saturateTruncObj f Q lam k) :=
          isSubmodular_saturateTruncObj (fun i ↦ (hf_poly i).monotone)
            (fun i ↦ (hf_poly i).submodular) Q lam k
        have hmono : Monotone (saturateTruncObj f Q lam k) :=
          monotone_saturateTruncObj (fun i ↦ (hf_poly i).monotone) Q lam k
        refine ⟨⟨⟨hk_nn, hk_hi, hm2⟩, ⟨hmono, hsub⟩,
          Or.inr ⟨hspec, hcard, rfl, fun S_opt hopt ↦ ?_⟩⟩, Or.inl ?_⟩
        · have hk_univ' : ∀ i : ι, k ≤ f i Finset.univ - lam * Q i := fun i ↦
            (hopt i).trans (sub_le_sub_right ((hf_poly i).monotone (Finset.subset_univ S_opt)) _)
          refine ⟨⟨⟨0, length_pos_greedyCoverList_saturateTruncObj hf_poly hQ hlam hk_nn hk_univ'⟩,
            Finset.mem_univ _⟩, ?_⟩
          exact greedyCoverSet_saturateTruncObj_card_le hf_poly hQ hlam hk_nn hopt
        · change st.2.1 - k ≤ (st₀.2.1 - st₀.1) / 2 ^ (m + 1)
          linarith [hk_eq]
    · push Not at hge
      exact ⟨⟨⟨hm1, hm12, hm2⟩, htrunc_props, hsat⟩, Or.inr hge⟩

/-- While the stopping criterion has not yet triggered at steps `< n`, `saturateWithPref` halves
the interval width exactly at every step. -/
theorem saturateWithPref_active_width {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    [DecidableEq E] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) {n : ℕ}
    (hact : ∀ j < n,
      (saturateWithPref f Q lam cardCap j).2.1 -
        (saturateWithPref f Q lam cardCap j).1 ≥ ((Fintype.card ι : ℝ)⁻¹)) :
    (saturateWithPref f Q lam cardCap n).2.1 -
        (saturateWithPref f Q lam cardCap n).1 =
      ((saturateWithPref f Q lam cardCap 0).2.1 -
        (saturateWithPref f Q lam cardCap 0).1) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hact j (Nat.lt_succ_of_lt hj))
    rw [saturateWithPref_succ]
    dsimp only
    rw [ite_eq_left (hact m (Nat.lt_succ_self m)), saturateStep_width, hm, pow_succ]
    ring

/-- **Joint non-vacuity witness for `saturateWithPref_invariant` and
`saturateWithPref_active_width`**: constructs two polymatroid tasks on `Fin 2`, asymmetric prior
`Q = ![1/4, 3/4]`, `lam = 1`, and `cardCap = 1` using the constructive
`Optimization.greedyCoverSet` subroutine (zero external oracle), verifying all assumptions jointly,
3 active bisection iterations (`j < 3`), and termination at `(9/16, 27/32, {1})` with nonempty
feasible cover `{1}` satisfying `(st.2.2.card : ℝ) ≤ 1`, `∀ i, st.1 ≤ f i st.2.2 - 1 * Q i`, and
`st.2.1 - st.1 < 1/2`. -/
theorem exists_saturateWithPref_witness_fin_two :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ),
      (∀ i, IsPolymatroidFn (f i)) ∧ IsProbDist Q ∧ Q 0 ≠ Q 1 ∧
      (∀ i, 1 * Q i ≤ f i Finset.univ) ∧
      (∀ j < 3,
        (saturateWithPref f Q 1 1 j).2.1 -
          (saturateWithPref f Q 1 1 j).1 ≥ ((Fintype.card (Fin 2) : ℝ)⁻¹)) ∧
      let st := saturateWithPref f Q 1 1 3
      st.2.2.Nonempty ∧ (st.2.2.card : ℝ) ≤ 1 ∧ (∀ i, st.1 ≤ f i st.2.2 - 1 * Q i) ∧
        st.2.1 - st.1 < ((Fintype.card (Fin 2) : ℝ)⁻¹) := by
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun i S ↦ ∑ e ∈ S, if e = i then (2 : ℝ) else 1
  let Q : Fin 2 → ℝ := binaryPrior (1 / 4)
  have hf_poly : ∀ i, IsPolymatroidFn (f i) := fun i ↦
    isPolymatroidFn_finsetSum fun e ↦ by split_ifs <;> norm_num
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ0 : Q 0 = 1 / 4 := binaryPrior_zero (1 / 4)
  have hQ1 : Q 1 = 3 / 4 := by
    rw [show Q = binaryPrior (1 / 4) from rfl, binaryPrior_one]
    norm_num
  have hQ_ne : Q 0 ≠ Q 1 := by rw [hQ0, hQ1]; norm_num
  have hf_univ : ∀ i : Fin 2, f i Finset.univ = 3 := fun i ↦ by
    dsimp [f]; rw [Fin.sum_univ_two]; fin_cases i <;> norm_num
  have h_init : ∀ i : Fin 2, 1 * Q i ≤ f i Finset.univ := fun i ↦ by
    rw [hf_univ]; fin_cases i <;> simp [hQ0, hQ1] <;> norm_num
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i Finset.univ - 1 * Q i) =
      9 / 4 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (fun i : Fin 2 ↦ f i Finset.univ - 1 * Q i)
        (Finset.mem_univ (1 : Fin 2))).trans_eq (by rw [hf_univ 1, hQ1]; norm_num)
    · rw [hf_univ i]; fin_cases i <;> simp [hQ0, hQ1] <;> norm_num
  have hobj0 : ∀ k : ℝ, 0 ≤ k → saturateTruncObj f Q 1 k ∅ = -(1 / 2) := fun k hk ↦ by
    rw [saturateTruncObj_def, Fin.sum_univ_two]
    have h0 : f 0 ∅ = 0 := (hf_poly 0).map_empty
    have h1 : f 1 ∅ = 0 := (hf_poly 1).map_empty
    rw [h0, h1, hQ0, hQ1]
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul, zero_sub,
      min_eq_left (by linarith : -(1 / 4 : ℝ) ≤ k),
      min_eq_left (by linarith : -(3 / 4 : ℝ) ≤ k)]
    norm_num
  have hobj_s0 : ∀ k : ℝ, saturateTruncObj f Q 1 k {0} =
      (min (7 / 4) k + min (1 / 4) k) / 2 := fun k ↦ by
    rw [saturateTruncObj_def, Fin.sum_univ_two]
    have h0 : f 0 {0} = 2 := by simp [f]
    have h1 : f 1 {0} = 1 := by simp [f]
    rw [h0, h1, hQ0, hQ1]
    norm_num
    ring
  have hobj_s1 : ∀ k : ℝ, saturateTruncObj f Q 1 k {1} =
      (min (3 / 4) k + min (5 / 4) k) / 2 := fun k ↦ by
    rw [saturateTruncObj_def, Fin.sum_univ_two]
    have h0 : f 0 {1} = 1 := by simp [f]
    have h1 : f 1 {1} = 2 := by simp [f]
    rw [h0, h1, hQ0, hQ1]
    norm_num
    ring
  have hgpc_gt : ∀ k : ℝ, 3 / 4 < k → k ≤ 9 / 4 →
      greedyCoverSet (saturateTruncObj f Q 1 k) (fun _ : Fin 2 ↦ (1 : ℝ)) k = Finset.univ := by
    intro k hk_lo hk_hi
    let S_hat := greedyCoverSet (saturateTruncObj f Q 1 k) (fun _ : Fin 2 ↦ (1 : ℝ)) k
    have huniv : k ≤ saturateTruncObj f Q 1 k Finset.univ :=
      ((saturateTruncObj_eq_iff f Q 1 k Finset.univ).mpr fun i ↦ by
        rw [hf_univ i]; fin_cases i <;> simp [hQ0, hQ1] <;> linarith).ge
    have hcov : k ≤ saturateTruncObj f Q 1 k S_hat := cover_le_greedyCoverSet huniv
    have hne0 : S_hat ≠ ∅ := fun h ↦ by
      rw [h, hobj0 k (by linarith)] at hcov
      linarith
    have hne_s0 : S_hat ≠ {0} := fun h ↦ by
      rw [h, hobj_s0 k] at hcov
      linarith [min_le_right (7 / 4 : ℝ) k, min_le_left (1 / 4 : ℝ) k]
    have hne_s1 : S_hat ≠ {1} := fun h ↦ by
      rw [h, hobj_s1 k] at hcov
      linarith [min_le_left (3 / 4 : ℝ) k, min_le_right (5 / 4 : ℝ) k]
    have hcard_ge : S_hat.card ≥ 2 := by
      by_contra hlt
      have hle1 : S_hat.card ≤ 1 := Nat.le_of_not_lt hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact hne0 (Finset.card_eq_zero.mp h0)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha] at hne_s0 hne_s1
        fin_cases a
        · exact hne_s0 rfl
        · exact hne_s1 rfl
    have hcard_le : S_hat.card ≤ (Finset.univ : Finset (Fin 2)).card :=
      Finset.card_le_univ S_hat
    exact Finset.eq_univ_of_card S_hat (le_antisymm hcard_le (by simpa using hcard_ge))
  have hgpc_9_16 : greedyCoverSet (saturateTruncObj f Q 1 (9 / 16))
      (fun _ : Fin 2 ↦ (1 : ℝ)) (9 / 16) = {1} := by
    let φ := saturateTruncObj f Q 1 (9 / 16)
    let xs := greedyCoverList φ (fun _ : Fin 2 ↦ (1 : ℝ)) (9 / 16)
    have hφ0 : φ ∅ = -(1 / 2) := hobj0 (9 / 16) (by norm_num)
    have hφ_s0 : φ {0} = 13 / 32 := by
      change saturateTruncObj f Q 1 (9 / 16) {0} = 13 / 32
      rw [hobj_s0]; norm_num
    have hφ_s1 : φ {1} = 9 / 16 := by
      change saturateTruncObj f Q 1 (9 / 16) {1} = 9 / 16
      rw [hobj_s1]; norm_num
    have huniv : (9 / 16 : ℝ) ≤ φ Finset.univ :=
      ((saturateTruncObj_eq_iff f Q 1 (9 / 16) Finset.univ).mpr fun i ↦ by
        rw [hf_univ i]; fin_cases i <;> simp [hQ0, hQ1] <;> norm_num).ge
    have hrun : IsGreedyCoverRun φ (fun _ : Fin 2 ↦ (1 : ℝ)) (9 / 16) xs :=
      isGreedyCoverRun_greedyCoverList huniv
    have hxs_pos : 0 < xs.length := by
      by_contra hlen
      have hnil : xs = [] :=
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_not_gt hlen))
      have hcov := hrun.cover_le
      rw [hnil, List.toFinset_nil, hφ0] at hcov
      norm_num at hcov
    have hstep0 : IsGreedyCoverStep φ (fun _ : Fin 2 ↦ (1 : ℝ)) (greedyPrefix xs 0) xs[0] :=
      hrun.step hxs_pos
    rw [greedyPrefix_zero] at hstep0
    have hx0_eq : xs[0] = 1 := by
      by_contra hx1
      have hx0 : xs[0] = 0 := Fin.ext (by
        have := xs[0].isLt
        have : xs[0].1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
        omega)
      have hmax1 := hstep0.ratio_le (Finset.notMem_empty 1)
      simp only [hx0, marginalReturn_def, insert_empty_eq, div_one] at hmax1
      rw [hφ_s1, hφ_s0, hφ0] at hmax1
      norm_num at hmax1
    have hxs_le : xs.length ≤ 1 := by
      by_contra hgt
      have h1 : 1 < xs.length := Nat.lt_of_not_ge hgt
      have hlt := hrun.prefix_lt h1
      rw [greedyPrefix_succ xs hxs_pos, greedyPrefix_zero, hx0_eq, insert_empty_eq, hφ_s1] at hlt
      exact lt_irrefl _ hlt
    have hxs_len : xs.length = 1 := le_antisymm hxs_le hxs_pos
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hxs_len
    have ha1 : a = 1 := by simpa [ha] using hx0_eq
    rw [greedyCoverSet_def]
    change xs.toFinset = {1}
    rw [ha, ha1, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  have hst0 : saturateWithPref f Q 1 1 0 = (0, 9 / 4, ∅) := by
    rw [saturateWithPref_zero, hinf]
  have hst1 : saturateWithPref f Q 1 1 1 = (0, 9 / 8, ∅) := by
    rw [saturateWithPref_succ, hst0, ite_eq_left (by norm_num), saturateStep_def,
      saturateMidpoint_def]
    norm_num [hgpc_gt (9 / 8) (by norm_num) (by norm_num)]
  have hst2 : saturateWithPref f Q 1 1 2 = (9 / 16, 9 / 8, {1}) := by
    rw [saturateWithPref_succ, hst1, ite_eq_left (by norm_num), saturateStep_def,
      saturateMidpoint_def]
    norm_num [hgpc_9_16]
  have hst3 : saturateWithPref f Q 1 1 3 = (9 / 16, 27 / 32, {1}) := by
    rw [saturateWithPref_succ, hst2, ite_eq_left (by norm_num), saturateStep_def,
      saturateMidpoint_def]
    norm_num [hgpc_gt (27 / 32) (by norm_num) (by norm_num)]
  have hact : ∀ j < 3,
      (saturateWithPref f Q 1 1 j).2.1 -
        (saturateWithPref f Q 1 1 j).1 ≥ ((Fintype.card (Fin 2) : ℝ)⁻¹) := by
    intro j hj
    interval_cases j <;> simp [hst0, hst1, hst2] <;> norm_num
  refine ⟨f, Q, hf_poly, hQ, hQ_ne, h_init, hact, ?_⟩
  rw [hst3]
  refine ⟨Finset.singleton_nonempty 1, by norm_num, fun i ↦ ?_, by norm_num⟩
  fin_cases i
  · change 9 / 16 ≤ f 0 {1} - 1 * Q 0
    have h0 : f 0 {1} = 1 := by simp [f]
    rw [h0, hQ0]; norm_num
  · change 9 / 16 ≤ f 1 {1} - 1 * Q 1
    have h1 : f 1 {1} = 2 := by simp [f]
    rw [h1, hQ1]; norm_num

end SaturateWithPref

end Papers.arxiv_2404_03759
