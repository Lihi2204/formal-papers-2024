module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.BoxDimEquiv
public import Papers.arxiv_2401_08479.CircleExcursion
public import Papers.arxiv_2401_08479.HolderTimeChange

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fixed-Cardinality $p$-Variations and the Zig-Zag Lemma

This module formalizes Sections 3.1–3.3 of Gröger and Troscheit (*On continuum real trees of
circle maps and their graphs*, `arXiv:2401.08479`), establishing monotonicity and threshold
properties of `circlePVariation`, compactness and attainment for the fixed-cardinality
$M$-partition variation $V_M^p(f)$, and the Zig-Zag Lemma.

## Main declarations

- `Papers.arxiv_2401_08479.circlePVariation_le_rpow_of_le`,
  `Papers.arxiv_2401_08479.circlePVariation_eq_top_of_le`,
  `Papers.arxiv_2401_08479.circlePVariation_lt_top_of_le`,
  `Papers.arxiv_2401_08479.circlePVariation_antitoneOn_of_osc_le_one`,
  `Papers.arxiv_2401_08479.circlePVariation_eq_top_of_lt_variationIndex`,
  `Papers.arxiv_2401_08479.circlePVariation_lt_top_of_variationIndex_lt`:
  exponent monotonicity and threshold properties of `circlePVariation` and `variationIndex`.
- `Papers.arxiv_2401_08479.maxPartitionPVariation`,
  `Papers.arxiv_2401_08479.IsMaxPartitionPVariation`,
  `Papers.arxiv_2401_08479.exists_isMaxPartitionPVariation`:
  fixed-cardinality $M$-partition $p$-variation $V_M^p(f)$ and attainment of the maximum by
  compactness of $[0, 1]^M$.
- `Papers.arxiv_2401_08479.exists_zigzag_maxPartition`:
  Lemma 3.2, constructing a strictly increasing sequence of cardinalities
  $M_n \ge 2$ and $(M_n, p)$-variation maximal partitions whose values alternate strictly and
  realize tree distances
  $d_{\widetilde{f}}(x_i, x_{i+1}) = |\widetilde{f}(x_i) - \widetilde{f}(x_{i+1})|$.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 3):
  - Fixed-cardinality $M$-partition variation $V_M^p(f)$ and $(M, p)$-variation maximality
    (lines 700–726): `maxPartitionPVariation`, `IsMaxPartitionPVariation`.
  - Lemma 3.2 (`\label{thm:zigzag}`, lines 728–810): `exists_zigzag_maxPartition`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Monotonicity and Threshold Properties of `circlePVariation` and `variationIndex` -/

/-- Exponent comparison for `circlePVariation`: for `0 < p ≤ q`,
`circlePVariation q f ≤ circlePVariation p f ^ (q / p)`. -/
theorem circlePVariation_le_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (f : C(UnitAddCircle, ℝ)) :
    circlePVariation q f ≤ circlePVariation p f ^ (q / p) := by
  rw [circlePVariation_def, circlePVariation_def]
  exact ePVariationOn_le_rpow_of_le hp hpq (circleExcursion f) (Icc 0 1)

/-- If `0 < p ≤ q` and `circlePVariation q f = ⊤`, then `circlePVariation p f = ⊤`. -/
theorem circlePVariation_eq_top_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {f : C(UnitAddCircle, ℝ)} (hq : circlePVariation q f = ⊤) :
    circlePVariation p f = ⊤ := by
  by_contra hne
  have hlt := ENNReal.rpow_lt_top_of_nonneg (div_nonneg (hp.le.trans hpq) hp.le) hne
  exact hlt.ne (top_unique (hq ▸ circlePVariation_le_rpow_of_le hp hpq f))

/-- If `0 < p ≤ q` and `circlePVariation p f < ⊤`, then `circlePVariation q f < ⊤`. -/
theorem circlePVariation_lt_top_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {f : C(UnitAddCircle, ℝ)} (hp_fin : circlePVariation p f < ⊤) :
    circlePVariation q f < ⊤ := by
  rw [lt_top_iff_ne_top] at hp_fin ⊢
  intro hq
  exact hp_fin (circlePVariation_eq_top_of_le hp hpq hq)

/-- If `circleExcursion f` has oscillation at most `1` on `[0, 1]`, then `p ↦ circlePVariation p f`
is antitone on `[0, ∞)`. -/
theorem circlePVariation_antitoneOn_of_osc_le_one {f : C(UnitAddCircle, ℝ)}
    (hosc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (circleExcursion f s) (circleExcursion f t) ≤ 1) :
    AntitoneOn (fun p ↦ circlePVariation p f) (Ici 0) := by
  intro p hp q _ hpq
  have hed : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      edist (circleExcursion f x) (circleExcursion f y) ≤ 1 := fun x hx y hy ↦ by
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal (hosc x hx y hy)).trans_eq ENNReal.ofReal_one
  dsimp only
  rw [circlePVariation_def, circlePVariation_def]
  simpa using ePVariationOn_le_mul_of_edist_le hp hpq hed

/-- If $f$ has infinite $1$-variation (`circlePVariation 1 f = ⊤`), then `1 ≤ variationIndex f`. -/
theorem one_le_variationIndex_of_circlePVariation_one_eq_top {f : C(UnitAddCircle, ℝ)}
    (h1 : circlePVariation 1 f = ⊤) :
    1 ≤ variationIndex f := by
  rw [variationIndex_def]
  exact le_sSup ⟨le_rfl, ENNReal.one_ne_top, by simpa using h1⟩

/-- If $f$ has finite $1$-variation (`circlePVariation 1 f < ⊤`), then `variationIndex f = 0`. -/
theorem variationIndex_eq_zero_of_circlePVariation_one_lt_top {f : C(UnitAddCircle, ℝ)}
    (h1 : circlePVariation 1 f < ⊤) :
    variationIndex f = 0 := by
  rw [variationIndex_def]
  have hempty : {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ circlePVariation p.toReal f = ⊤} = ∅ := by
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp_top hp_var
    have hp1' : (1 : ℝ) ≤ p.toReal := by simpa using (ENNReal.toReal_mono hp_top hp1)
    exact (circlePVariation_lt_top_of_le zero_lt_one hp1' h1).ne hp_var
  rw [hempty, sSup_empty, bot_eq_zero]

/-- For `1 ≤ p`, if `ENNReal.ofReal p < variationIndex f`, then `circlePVariation p f = ⊤`. -/
theorem circlePVariation_eq_top_of_lt_variationIndex {f : C(UnitAddCircle, ℝ)} {p : ℝ}
    (hp1 : 1 ≤ p) (hp_lt : ENNReal.ofReal p < variationIndex f) :
    circlePVariation p f = ⊤ := by
  rw [variationIndex_def] at hp_lt
  obtain ⟨q, ⟨hq1, hq_top, hq_var⟩, hpq⟩ := lt_sSup_iff.mp hp_lt
  have hle : p ≤ q.toReal := by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    rw [← ENNReal.ofReal_toReal hq_top] at hpq
    exact ((ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hpq).le
  exact circlePVariation_eq_top_of_le (zero_lt_one.trans_le hp1) hle hq_var

/-- For `1 ≤ p`, if `variationIndex f < ENNReal.ofReal p`, then `circlePVariation p f < ⊤`. -/
theorem circlePVariation_lt_top_of_variationIndex_lt {f : C(UnitAddCircle, ℝ)} {p : ℝ}
    (hp1 : 1 ≤ p) (hp_gt : variationIndex f < ENNReal.ofReal p) :
    circlePVariation p f < ⊤ := by
  rw [variationIndex_def] at hp_gt
  rw [lt_top_iff_ne_top]
  intro htop
  exact hp_gt.not_ge (le_sSup ⟨ENNReal.one_le_ofReal.mpr hp1, ENNReal.ofReal_ne_top,
    by rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)]⟩)

/-! ### 2. Fixed-Cardinality $M$-Partition Variation $V_M^p(f)$ -/

/-- The $p$-variation sum $\sum_{i=1}^{M-1} |\widetilde{f}(x_i) - \widetilde{f}(x_{i+1})|^p$
along an $M$-tuple `x : Fin M → Icc (0 : ℝ) 1`. -/
@[expose] noncomputable def partitionVariationSum (M : ℕ) (p : ℝ) (f : C(UnitAddCircle, ℝ))
    (x : Fin M → Icc (0 : ℝ) 1) : ℝ :=
  ∑ i : Fin (M - 1),
    |circleExcursion f (x ⟨i.1, by omega⟩).1 - circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p

/-- Definitional unfolding of `partitionVariationSum`. -/
theorem partitionVariationSum_def (M : ℕ) (p : ℝ) (f : C(UnitAddCircle, ℝ))
    (x : Fin M → Icc (0 : ℝ) 1) :
    partitionVariationSum M p f x =
      ∑ i : Fin (M - 1),
        |circleExcursion f (x ⟨i.1, by omega⟩).1 -
          circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p :=
  rfl

/-- The maximal $M$-partition $p$-variation $V_M^p(f)$ over monotone $M$-tuples in $[0, 1]$. -/
@[expose] noncomputable def maxPartitionPVariation (M : ℕ) (p : ℝ)
    (f : C(UnitAddCircle, ℝ)) : ℝ :=
  sSup (partitionVariationSum M p f '' {x : Fin M → Icc (0 : ℝ) 1 | Monotone x})

/-- Definitional unfolding of `maxPartitionPVariation`. -/
theorem maxPartitionPVariation_def (M : ℕ) (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    maxPartitionPVariation M p f =
      sSup (partitionVariationSum M p f '' {x : Fin M → Icc (0 : ℝ) 1 | Monotone x}) :=
  rfl

/-- Predicate stating that `x : Fin M → Icc (0 : ℝ) 1` is an $(M, p)$-variation maximal
partition for $f$. -/
@[expose] def IsMaxPartitionPVariation (M : ℕ) (p : ℝ) (f : C(UnitAddCircle, ℝ))
    (x : Fin M → Icc (0 : ℝ) 1) : Prop :=
  Monotone x ∧ partitionVariationSum M p f x = maxPartitionPVariation M p f

/-- Definitional unfolding of `IsMaxPartitionPVariation`. -/
theorem isMaxPartitionPVariation_def (M : ℕ) (p : ℝ) (f : C(UnitAddCircle, ℝ))
    (x : Fin M → Icc (0 : ℝ) 1) :
    IsMaxPartitionPVariation M p f x =
      (Monotone x ∧ partitionVariationSum M p f x = maxPartitionPVariation M p f) :=
  rfl

/-- Logical characterization of `IsMaxPartitionPVariation`. -/
@[simp, grind =]
theorem isMaxPartitionPVariation_iff {M : ℕ} {p : ℝ} {f : C(UnitAddCircle, ℝ)}
    {x : Fin M → Icc (0 : ℝ) 1} :
    IsMaxPartitionPVariation M p f x ↔
      Monotone x ∧ partitionVariationSum M p f x = maxPartitionPVariation M p f :=
  Iff.rfl

private lemma continuous_partitionVariationSum (M : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (f : C(UnitAddCircle, ℝ)) :
    Continuous (partitionVariationSum M p f) := by
  unfold partitionVariationSum
  have hg : Continuous (circleExcursion f) := continuous_circleExcursion f
  refine Finset.induction_on (Finset.univ : Finset (Fin (M - 1))) continuous_const
    fun i s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  have h1 : Continuous fun x : Fin M → Icc (0 : ℝ) 1 ↦
      circleExcursion f (x ⟨i.1, by omega⟩).1 :=
    hg.comp (continuous_subtype_val.comp (continuous_apply _))
  have h2 : Continuous fun x : Fin M → Icc (0 : ℝ) 1 ↦
      circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 :=
    hg.comp (continuous_subtype_val.comp (continuous_apply _))
  exact ((h1.sub h2).abs.rpow_const fun _ ↦ Or.inr hp).add ih

private lemma isCompact_monotone_Icc (M : ℕ) :
    IsCompact {x : Fin M → Icc (0 : ℝ) 1 | Monotone x} := by
  have heq : {x : Fin M → Icc (0 : ℝ) 1 | Monotone x} =
      ⋂ (i : Fin M) (j : Fin M) (_ : i ≤ j), {x : Fin M → Icc (0 : ℝ) 1 | x i ≤ x j} := by
    ext x; simp [Monotone]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)).isCompact

private lemma nonempty_monotone_Icc (M : ℕ) :
    {x : Fin M → Icc (0 : ℝ) 1 | Monotone x}.Nonempty :=
  ⟨fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩, fun _ _ _ ↦ le_rfl⟩

/-- Compactness of $[0, 1]^M$ guarantees the existence of an $(M, p)$-variation maximal partition
whenever `0 ≤ p` (in particular `1 ≤ p`). -/
theorem exists_isMaxPartitionPVariation (M : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (f : C(UnitAddCircle, ℝ)) :
    ∃ x : Fin M → Icc (0 : ℝ) 1, IsMaxPartitionPVariation M p f x := by
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_monotone_Icc M).exists_isMaxOn
    (nonempty_monotone_Icc M) (continuous_partitionVariationSum M hp f).continuousOn
  exact ⟨x, hx_mem, le_antisymm
    (le_csSup ((isCompact_monotone_Icc M).image
      (continuous_partitionVariationSum M hp f)).bddAbove ⟨x, hx_mem, rfl⟩)
    (csSup_le ((nonempty_monotone_Icc M).image _) fun _ ⟨_, hy_mem, hy_eq⟩ ↦
      hy_eq ▸ hx_max hy_mem)⟩

/-- Every `maxPartitionPVariation M p f` is nonnegative when `0 ≤ p`. -/
theorem maxPartitionPVariation_nonneg (M : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (f : C(UnitAddCircle, ℝ)) :
    0 ≤ maxPartitionPVariation M p f := by
  obtain ⟨x, _, hxmax⟩ := exists_isMaxPartitionPVariation M hp f
  rw [← hxmax, partitionVariationSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- If `Monotone x`, then `partitionVariationSum M p f x ≤ maxPartitionPVariation M p f`. -/
theorem partitionVariationSum_le_maxPartitionPVariation {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {f : C(UnitAddCircle, ℝ)} {x : Fin M → Icc (0 : ℝ) 1} (hx : Monotone x) :
    partitionVariationSum M p f x ≤ maxPartitionPVariation M p f :=
  le_csSup ((isCompact_monotone_Icc M).image
    (continuous_partitionVariationSum M hp f)).bddAbove ⟨x, hx, rfl⟩

/-- `maxPartitionPVariation M p f` is monotone in the cardinality `M` when `0 < p`. -/
theorem maxPartitionPVariation_mono {p : ℝ} (hp : 0 < p) (f : C(UnitAddCircle, ℝ)) :
    Monotone (fun M ↦ maxPartitionPVariation M p f) := by
  refine monotone_nat_of_le_succ fun M ↦ ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain ⟨_, _, hz⟩ := exists_isMaxPartitionPVariation 0 hp.le f
    rw [← hz, partitionVariationSum_def, Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i]
    exact maxPartitionPVariation_nonneg 1 hp.le f
  · obtain ⟨x, hx_mono, hx_eq⟩ := exists_isMaxPartitionPVariation M hp.le f
    let y : Fin (M + 1) → Icc (0 : ℝ) 1 := fun i ↦
      if hi : i.1 < M then x ⟨i.1, hi⟩ else x ⟨M - 1, by omega⟩
    have hy_mono : Monotone y := by
      intro i j hij; dsimp only [y]; split_ifs with hi hj hj
      · exact hx_mono hij
      · exact hx_mono (show (⟨i.1, hi⟩ : Fin M) ≤ ⟨M - 1, by omega⟩ by simp; omega)
      · omega
      · exact le_rfl
    have hsum : partitionVariationSum (M + 1) p f y = partitionVariationSum M p f x := by
      rw [partitionVariationSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (M + 1 - 1) ↦ i.1 < M - 1)]
      have hlast : (Finset.univ.filter fun i : Fin (M + 1 - 1) ↦ ¬ i.1 < M - 1) =
          {⟨M - 1, by omega⟩} := by ext i; simp [Fin.ext_iff]; omega
      rw [hlast, Finset.sum_singleton]
      have hzero : |circleExcursion f (y ⟨M - 1, by omega⟩).1 -
          circleExcursion f (y ⟨M - 1 + 1, by omega⟩).1| ^ p = 0 := by
        have hyl : (y ⟨M - 1, by omega⟩).1 = (x ⟨M - 1, by omega⟩).1 := by
          dsimp [y]; split_ifs with h <;> congr 1
        have hyr : (y ⟨M - 1 + 1, by omega⟩).1 = (x ⟨M - 1, by omega⟩).1 := by
          dsimp [y]; split_ifs with h <;> [omega; rfl]
        rw [hyl, hyr, sub_self, abs_zero, Real.zero_rpow hp.ne']
      rw [hzero, add_zero, partitionVariationSum_def]
      refine Finset.sum_bij (fun (i : Fin (M + 1 - 1)) (hi : i ∈ Finset.univ.filter
          (fun i : Fin (M + 1 - 1) ↦ i.1 < M - 1)) ↦
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (M - 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hij ↦ Fin.ext (Fin.mk.inj hij))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩,
          by ext; rfl⟩)
        fun i hi ↦ ?_
      have hi' : i.1 < M - 1 := (Finset.mem_filter.mp hi).2
      have hyl : (y ⟨i.1, by omega⟩).1 = (x ⟨i.1, by omega⟩).1 := by
        dsimp [y]; split_ifs with h <;> [rfl; omega]
      have hyr : (y ⟨i.1 + 1, by omega⟩).1 = (x ⟨i.1 + 1, by omega⟩).1 := by
        dsimp [y]; split_ifs with h <;> [rfl; omega]
      rw [hyl, hyr]
    rw [← hx_eq, ← hsum]
    exact partitionVariationSum_le_maxPartitionPVariation hp.le hy_mono

private lemma ofReal_partitionVariationSum_le_circlePVariation {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {f : C(UnitAddCircle, ℝ)} {x : Fin M → Icc (0 : ℝ) 1} (hx : Monotone x) :
    ENNReal.ofReal (partitionVariationSum M p f x) ≤ circlePVariation p f := by
  rcases Nat.lt_or_ge M 2 with hM2 | hM2
  · have hzero : partitionVariationSum M p f x = 0 := by
      rw [partitionVariationSum_def]
      exact Finset.sum_eq_zero fun i _ ↦ by have := i.2; omega
    simp [hzero]
  · let u : ℕ → ℝ := fun k ↦ (x ⟨min k (M - 1), by omega⟩).1
    have hu_mono : Monotone u := fun a b hab ↦ Subtype.coe_le_coe.mpr
      (hx (show (⟨min a (M - 1), by omega⟩ : Fin M) ≤ ⟨min b (M - 1), by omega⟩ by
        simp [min_le_min_right _ hab]))
    have hsum_eq : partitionVariationSum M p f x =
        ∑ i ∈ Finset.range (M - 1),
          dist (circleExcursion f (u (i + 1))) (circleExcursion f (u i)) ^ p := by
      rw [partitionVariationSum_def, ← Fin.sum_univ_eq_sum_range (fun j ↦
        dist (circleExcursion f (u (j + 1))) (circleExcursion f (u j)) ^ p)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < M - 1 := i.2
      have hui : u i.1 = (x ⟨i.1, by omega⟩).1 := by
        dsimp [u]; congr 2; ext; dsimp; exact Nat.min_eq_left (by omega)
      have hui1 : u (i.1 + 1) = (x ⟨i.1 + 1, by omega⟩).1 := by
        dsimp [u]; congr 2; ext; dsimp; exact Nat.min_eq_left (by omega)
      rw [hui, hui1, Real.dist_eq, abs_sub_comm]
    rw [circlePVariation_def, hsum_eq,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le
      (ePVariationOn.sum_le hu_mono fun k ↦ (x ⟨min k (M - 1), by omega⟩).2)
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]

/-- For every `M : ℕ` and `0 ≤ p`,
`ENNReal.ofReal (maxPartitionPVariation M p f) ≤ circlePVariation p f`. -/
theorem ofReal_maxPartitionPVariation_le_circlePVariation (M : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (f : C(UnitAddCircle, ℝ)) :
    ENNReal.ofReal (maxPartitionPVariation M p f) ≤ circlePVariation p f := by
  obtain ⟨x, hx_mono, hx_eq⟩ := exists_isMaxPartitionPVariation M hp f
  rw [← hx_eq]
  exact ofReal_partitionVariationSum_le_circlePVariation hp hx_mono

/-- As $M \to \infty$, `ENNReal.ofReal (maxPartitionPVariation M p f)` converges to
`circlePVariation p f` for every `0 < p`. -/
theorem tendsto_ofReal_maxPartitionPVariation {p : ℝ} (hp : 0 < p) (f : C(UnitAddCircle, ℝ)) :
    Tendsto (fun M ↦ ENNReal.ofReal (maxPartitionPVariation M p f)) atTop
      (𝓝 (circlePVariation p f)) := by
  have hmono : Monotone (fun M ↦ ENNReal.ofReal (maxPartitionPVariation M p f)) :=
    fun _ _ hab ↦ ENNReal.ofReal_le_ofReal (maxPartitionPVariation_mono hp f hab)
  rw [show circlePVariation p f = ⨆ M, ENNReal.ofReal (maxPartitionPVariation M p f) from ?_]
  · exact tendsto_atTop_iSup hmono
  · refine le_antisymm ?_
      (iSup_le fun M ↦ ofReal_maxPartitionPVariation_le_circlePVariation M hp.le f)
    rw [circlePVariation_def, ePVariationOn_def]
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    let x : Fin (n + 1) → Icc (0 : ℝ) 1 := fun i ↦ ⟨u i.1, hus i.1⟩
    have hx_mono : Monotone x := fun i j hij ↦ Subtype.coe_le_coe.mpr (hu hij)
    have hsum_eq : (∑ i ∈ Finset.range n,
          edist (circleExcursion f (u (i + 1))) (circleExcursion f (u i)) ^ p) =
        ENNReal.ofReal (partitionVariationSum (n + 1) p f x) := by
      rw [partitionVariationSum_def, ← Fin.sum_univ_eq_sum_range (fun j ↦
        edist (circleExcursion f (u (j + 1))) (circleExcursion f (u j)) ^ p),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p]
      have hcast : ∀ m : ℕ, ∑ i : Fin m,
          edist (circleExcursion f (u (i.1 + 1))) (circleExcursion f (u i.1)) ^ p =
          ∑ i : Fin m, ENNReal.ofReal
            (|circleExcursion f (u i.1) - circleExcursion f (u (i.1 + 1))| ^ p) := by
        intro m; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq, abs_sub_comm,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      rw [hcast n]; rfl
    rw [hsum_eq]
    exact (ENNReal.ofReal_le_ofReal
      (partitionVariationSum_le_maxPartitionPVariation hp.le hx_mono)).trans
      (le_iSup (fun M ↦ ENNReal.ofReal (maxPartitionPVariation M p f)) (n + 1))

/-- If $f \in C(\mathbb{S}^1)$ is non-constant, `0 < p`, and `2 ≤ M`, then
`0 < maxPartitionPVariation M p f`. -/
theorem maxPartitionPVariation_pos_of_nontrivial {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 2 ≤ M) :
    0 < maxPartitionPVariation M p f := by
  obtain ⟨s, hs, t, ht, hst⟩ := (nontrivial_circleExcursion_iff f).mp hf
  have hne : s ≠ t := fun h ↦ hst (by rw [h])
  wlog hst_lt : s < t generalizing s t
  · exact this t ht s hs hst.symm hne.symm (lt_of_le_of_ne (not_lt.mp hst_lt) hne.symm)
  let x : Fin M → Icc (0 : ℝ) 1 := fun i ↦ if i.1 = 0 then ⟨s, hs⟩ else ⟨t, ht⟩
  have hx_mono : Monotone x := by
    intro i j hij; dsimp only [x]; split_ifs with hi hj hj
    · exact le_rfl
    · exact Subtype.coe_le_coe.mp hst_lt.le
    · omega
    · exact le_rfl
  have hsum : partitionVariationSum M p f x = |circleExcursion f s - circleExcursion f t| ^ p := by
    rw [partitionVariationSum_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (M - 1) ↦ i.1 = 0)]
    have h0 : (Finset.univ.filter fun i : Fin (M - 1) ↦ i.1 = 0) = {⟨0, by omega⟩} := by
      ext i; simp [Fin.ext_iff]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (M - 1) ↦ ¬ i.1 = 0),
        |circleExcursion f (x ⟨i.1, by omega⟩).1 -
          circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hxl : (x ⟨i.1, by omega⟩).1 = t := by dsimp [x]; simp [hi0]
      have hxr : (x ⟨i.1 + 1, by omega⟩).1 = t := by simp [x]
      rw [hxl, hxr, sub_self, abs_zero, Real.zero_rpow hp.ne']
    rw [h0, Finset.sum_singleton, hrest, add_zero]
    have hx0 : (x ⟨0, by omega⟩).1 = s := by simp [x]
    have hx1 : (x ⟨0 + 1, by omega⟩).1 = t := by simp [x]
    rw [hx0, hx1]
  exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hst)) p).trans_le
    (hsum ▸ partitionVariationSum_le_maxPartitionPVariation hp.le hx_mono)

/-! ### 3. Lemma 3.2: Existence of Zig-Zag Maximizing Partitions -/

private lemma rpow_add_le_add_rpow_of_one_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [Real.zero_rpow hp_pos.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [Real.zero_rpow hp_pos.ne']
  let c := a + b; have hc_pos : 0 < c := add_pos ha_pos hb_pos
  have ha_pow : (a / c) ^ p ≤ a / c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hc_pos)
      ((div_le_one hc_pos).mpr (le_add_of_nonneg_right hb)) hp
  have hb_pow : (b / c) ^ p ≤ b / c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hc_pos)
      ((div_le_one hc_pos).mpr (le_add_of_nonneg_left ha)) hp
  have hsum_div : (a / c) ^ p + (b / c) ^ p ≤ 1 := by
    calc (a / c) ^ p + (b / c) ^ p ≤ a / c + b / c := add_le_add ha_pow hb_pow
      _ = (a + b) / c := (add_div a b c).symm
      _ = 1 := div_self hc_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hsum_div (Real.rpow_pos_of_pos hc_pos p).le
  rw [add_mul, one_mul, ← Real.mul_rpow (div_nonneg ha hc_pos.le) hc_pos.le,
    ← Real.mul_rpow (div_nonneg hb hc_pos.le) hc_pos.le,
    div_mul_cancel₀ a hc_pos.ne', div_mul_cancel₀ b hc_pos.ne'] at hmul
  exact hmul

private def deleteFin {α : Type*} {M : ℕ} (k : Fin M) (x : Fin M → α) : Fin (M - 1) → α :=
  fun i ↦ if hi : i.1 < k.1 then x ⟨i.1, by omega⟩ else x ⟨i.1 + 1, by omega⟩

private lemma monotone_deleteFin {α : Type*} [Preorder α] {M : ℕ} (k : Fin M) {x : Fin M → α}
    (hx : Monotone x) :
    Monotone (deleteFin k x) := by
  intro i j hij; dsimp only [deleteFin]; split_ifs with hi hj hj
  · exact hx hij
  · exact hx (show (⟨i.1, by omega⟩ : Fin M) ≤ ⟨j.1 + 1, by omega⟩ by simp; omega)
  · omega
  · exact hx (show (⟨i.1 + 1, by omega⟩ : Fin M) ≤ ⟨j.1 + 1, by omega⟩ by simp; omega)

private lemma partitionVariationSum_deleteFin_zero {M : ℕ} (hM : 2 ≤ M) (p : ℝ)
    (f : C(UnitAddCircle, ℝ)) (x : Fin M → Icc (0 : ℝ) 1) :
    partitionVariationSum (M - 1) p f (deleteFin ⟨0, by omega⟩ x) +
        |circleExcursion f (x ⟨0, by omega⟩).1 - circleExcursion f (x ⟨1, by omega⟩).1| ^ p =
      partitionVariationSum M p f x := by
  rw [partitionVariationSum_def, partitionVariationSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (M - 1) ↦ i.1 = 0)]
  have h0 : (Finset.univ.filter fun i : Fin (M - 1) ↦ i.1 = 0) = {⟨0, by omega⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [h0, Finset.sum_singleton, add_comm]; congr 1
  refine Finset.sum_bij
    (fun (i : Fin (M - 1 - 1)) _ ↦ (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (M - 1)))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero i.1⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega))
    (fun b hb ↦ by
      have := b.2; have : b.1 ≠ 0 := (Finset.mem_filter.mp hb).2
      exact ⟨⟨b.1 - 1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
    (fun i _ ↦ by dsimp [deleteFin])

private lemma partitionVariationSum_deleteFin_middle {M : ℕ} {k : ℕ} (hk0 : 0 < k)
    (hkM : k + 1 < M) (p : ℝ) (f : C(UnitAddCircle, ℝ)) (x : Fin M → Icc (0 : ℝ) 1) :
    partitionVariationSum (M - 1) p f (deleteFin ⟨k, by omega⟩ x) +
        (|circleExcursion f (x ⟨k - 1, by omega⟩).1 - circleExcursion f (x ⟨k, by omega⟩).1| ^ p +
          |circleExcursion f (x ⟨k, by omega⟩).1 -
            circleExcursion f (x ⟨k + 1, by omega⟩).1| ^ p) =
      partitionVariationSum M p f x +
        |circleExcursion f (x ⟨k - 1, by omega⟩).1 -
          circleExcursion f (x ⟨k + 1, by omega⟩).1| ^ p := by
  let g := circleExcursion f
  let termDel (i : Fin (M - 1 - 1)) : ℝ :=
    |g (deleteFin ⟨k, by omega⟩ x ⟨i.1, by omega⟩).1 -
      g (deleteFin ⟨k, by omega⟩ x ⟨i.1 + 1, by omega⟩).1| ^ p
  let termOrig (j : Fin (M - 1)) : ℝ :=
    |g (x ⟨j.1, by omega⟩).1 - g (x ⟨j.1 + 1, by omega⟩).1| ^ p
  change ∑ i : Fin (M - 1 - 1), termDel i +
      (|g (x ⟨k - 1, by omega⟩).1 - g (x ⟨k, by omega⟩).1| ^ p +
        |g (x ⟨k, by omega⟩).1 - g (x ⟨k + 1, by omega⟩).1| ^ p) =
    ∑ j : Fin (M - 1), termOrig j +
      |g (x ⟨k - 1, by omega⟩).1 - g (x ⟨k + 1, by omega⟩).1| ^ p
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (M - 1 - 1) ↦ i.1 = k - 1),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (M - 1) ↦ j.1 = k - 1 ∨ j.1 = k)]
  have hdel_single : (Finset.univ.filter fun i : Fin (M - 1 - 1) ↦ i.1 = k - 1) =
      {⟨k - 1, by omega⟩} := by ext i; simp [Fin.ext_iff]
  have horig_pair : (Finset.univ.filter fun j : Fin (M - 1) ↦ j.1 = k - 1 ∨ j.1 = k) =
      {⟨k - 1, by omega⟩, ⟨k, by omega⟩} := by ext j; simp [Fin.ext_iff]
  rw [hdel_single, Finset.sum_singleton, horig_pair,
    Finset.sum_pair (by simp [Fin.ext_iff]; omega)]
  have hbridge : termDel ⟨k - 1, by omega⟩ =
      |g (x ⟨k - 1, by omega⟩).1 - g (x ⟨k + 1, by omega⟩).1| ^ p := by
    dsimp only [termDel, deleteFin]
    split_ifs with h1 h2
    · omega
    · have hk1 : (⟨k - 1 + 1 + 1, by omega⟩ : Fin M) = ⟨k + 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hk1]
    · omega
    · omega
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (M - 1 - 1) ↦ ¬ i.1 = k - 1), termDel i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M - 1) ↦ ¬ (j.1 = k - 1 ∨ j.1 = k)), termOrig j := by
    refine Finset.sum_bij (fun (i : Fin (M - 1 - 1)) _ ↦
      (⟨if i.1 < k - 1 then i.1 else i.1 + 1, by
        have := i.2; split_ifs <;> omega⟩ : Fin (M - 1))) ?_ ?_ ?_ ?_
    · intro i hi; have := i.2; have : i.1 ≠ k - 1 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only; split_ifs <;> omega
    · intro i _ j _ hij; have hval := Fin.mk.inj hij; ext; split_ifs at hval <;> omega
    · intro j hj; have := j.2; have := (Finset.mem_filter.mp hj).2
      refine ⟨⟨if j.1 < k - 1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; split_ifs <;> omega⟩, ?_⟩
      ext; dsimp; split_ifs <;> omega
    · intro i hi; have := i.2; have : i.1 ≠ k - 1 := (Finset.mem_filter.mp hi).2
      dsimp only [termDel, termOrig, deleteFin]
      have hl : (if h : i.1 < k then x ⟨i.1, by omega⟩ else x ⟨i.1 + 1, by omega⟩).1 =
          (x ⟨if i.1 < k - 1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩).1 := by
        split_ifs <;> [rfl; omega; omega; rfl]
      have hr : (if h : i.1 + 1 < k then x ⟨i.1 + 1, by omega⟩
          else x ⟨i.1 + 1 + 1, by omega⟩).1 =
          (x ⟨(if i.1 < k - 1 then i.1 else i.1 + 1) + 1, by split_ifs <;> omega⟩).1 := by
        split_ifs <;> [rfl; omega; omega; congr 2]
      rw [hl, hr]
  rw [hbridge, hrest]; dsimp only [termOrig]
  have hk_idx : (⟨k - 1 + 1, by omega⟩ : Fin M) = ⟨k, by omega⟩ := by ext; dsimp; omega
  rw [hk_idx]; ring

private lemma not_isMaxPartitionPVariation_of_deleteFin_ge {M : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : C(UnitAddCircle, ℝ)} {x : Fin M → Icc (0 : ℝ) 1}
    (hmin : ∀ k < M, maxPartitionPVariation k p f < maxPartitionPVariation M p f)
    (hmax : IsMaxPartitionPVariation M p f x) (k : Fin M) (hkM : 0 < M)
    (hle : partitionVariationSum M p f x ≤ partitionVariationSum (M - 1) p f (deleteFin k x)) :
    False := by
  have hcontra : maxPartitionPVariation M p f ≤ maxPartitionPVariation (M - 1) p f := by
    rw [← hmax.2]
    exact hle.trans (partitionVariationSum_le_maxPartitionPVariation (zero_le_one.trans hp)
      (monotone_deleteFin k hmax.1))
  exact (hmin (M - 1) (by omega)).not_ge hcontra

private lemma partitionVariationSum_le_deleteFin_of_step_zero {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp : 1 ≤ p) (f : C(UnitAddCircle, ℝ)) (x : Fin M → Icc (0 : ℝ) 1) (i : Fin (M - 1))
    (hzero : |circleExcursion f (x ⟨i.1, by omega⟩).1 -
      circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p = 0) :
    partitionVariationSum M p f x ≤
      partitionVariationSum (M - 1) p f (deleteFin ⟨i.1, by omega⟩ x) := by
  have hi_lt : i.1 < M - 1 := i.2; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hval_eq : circleExcursion f (x ⟨i.1, by omega⟩).1 =
      circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 := by
    have h1 : |circleExcursion f (x ⟨i.1, by omega⟩).1 -
        circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne' hzero
    exact sub_eq_zero.mp (abs_eq_zero.mp h1)
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi0
  · have hdel := partitionVariationSum_deleteFin_zero hM p f x
    have hk_eq : (⟨i.1, by omega⟩ : Fin M) = ⟨0, by omega⟩ := by ext; exact hi0
    have h1_eq : (⟨i.1 + 1, by omega⟩ : Fin M) = ⟨1, by omega⟩ := by ext; dsimp; omega
    rw [hk_eq, h1_eq] at hzero; rw [hk_eq]; linarith
  · have hdel := partitionVariationSum_deleteFin_middle hi0 (by omega : i.1 + 1 < M) p f x
    rw [hval_eq, sub_self, abs_zero, Real.zero_rpow hp_pos.ne'] at hdel; linarith

private lemma strictMono_of_strict_card_max {M : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : C(UnitAddCircle, ℝ)} {x : Fin M → Icc (0 : ℝ) 1}
    (hmin : ∀ k < M, maxPartitionPVariation k p f < maxPartitionPVariation M p f)
    (hmax : IsMaxPartitionPVariation M p f x) :
    StrictMono x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine hmax.1.strictMono_of_injective fun i j hij ↦ ?_
  by_contra hne
  wlog hij_lt : i.1 < j.1 generalizing i j
  · have hi2 := i.2; have hj2 := j.2; have hval := Fin.val_ne_of_ne hne
    exact this j i hij.symm (fun h ↦ hne h.symm) (by omega)
  have hi2 := i.2; have hj2 := j.2; have hM : 2 ≤ M := by omega
  have hxi_eq : x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ :=
    le_antisymm (hmax.1 (show (⟨i.1, by omega⟩ : Fin M) ≤ ⟨i.1 + 1, by omega⟩ by
        change i.1 ≤ i.1 + 1; omega))
      (hij ▸ hmax.1 (show (⟨i.1 + 1, by omega⟩ : Fin M) ≤ j by change i.1 + 1 ≤ j.1; omega))
  have hzero : |circleExcursion f (x ⟨i.1, by omega⟩).1 -
      circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p = 0 := by
    rw [hxi_eq, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
  exact not_isMaxPartitionPVariation_of_deleteFin_ge hp hmin hmax ⟨i.1, by omega⟩ (by omega)
    (partitionVariationSum_le_deleteFin_of_step_zero hM hp f x ⟨i.1, by omega⟩ hzero)

private lemma zigzag_step_ne_of_strict_card_max {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : 1 ≤ p)
    {x : Fin M → Icc (0 : ℝ) 1}
    (hmin : ∀ k < M, maxPartitionPVariation k p f < maxPartitionPVariation M p f)
    (hmax : IsMaxPartitionPVariation M p f x) (i : Fin (M - 1)) :
    circleExcursion f (x ⟨i.1, by omega⟩).1 ≠ circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 := by
  intro heq; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hzero : |circleExcursion f (x ⟨i.1, by omega⟩).1 -
      circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| ^ p = 0 := by
    rw [heq, sub_self, abs_zero, Real.zero_rpow hp_pos.ne']
  rcases eq_or_lt_of_le hM with rfl | hM3
  · have := i.2; have hi0 : i.1 = 0 := by omega
    have hsum0 : partitionVariationSum 2 p f x = 0 := by
      rw [partitionVariationSum_def,
        show (Finset.univ : Finset (Fin (2 - 1))) = {⟨0, by omega⟩} from by
          ext j; simp [Fin.ext_iff], Finset.sum_singleton]
      have h0 : (⟨i.1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := by ext; exact hi0
      have h1 : (⟨i.1 + 1, by omega⟩ : Fin 2) = ⟨0 + 1, by omega⟩ := by ext; dsimp; omega
      rw [← h0, ← h1]; exact hzero
    linarith [maxPartitionPVariation_pos_of_nontrivial hf hp_pos (le_rfl : 2 ≤ 2), hmax.2]
  · exact not_isMaxPartitionPVariation_of_deleteFin_ge hp hmin hmax ⟨i.1, by omega⟩ (by omega)
      (partitionVariationSum_le_deleteFin_of_step_zero hM hp f x i hzero)

private lemma zigzag_alternating_of_strict_card_max {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : 1 ≤ p)
    {x : Fin M → Icc (0 : ℝ) 1}
    (hmin : ∀ k < M, maxPartitionPVariation k p f < maxPartitionPVariation M p f)
    (hmax : IsMaxPartitionPVariation M p f x) (i : Fin (M - 2)) :
    (circleExcursion f (x ⟨i.1, by omega⟩).1 < circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 ∧
        circleExcursion f (x ⟨i.1 + 2, by omega⟩).1 <
          circleExcursion f (x ⟨i.1 + 1, by omega⟩).1) ∨
      (circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 < circleExcursion f (x ⟨i.1, by omega⟩).1 ∧
        circleExcursion f (x ⟨i.1 + 1, by omega⟩).1 <
          circleExcursion f (x ⟨i.1 + 2, by omega⟩).1) := by
  have hi_lt : i.1 < M - 2 := i.2; let g := circleExcursion f
  have hne1 : g (x ⟨i.1, by omega⟩).1 ≠ g (x ⟨i.1 + 1, by omega⟩).1 :=
    zigzag_step_ne_of_strict_card_max hf hM hp hmin hmax ⟨i.1, by omega⟩
  have hne2 : g (x ⟨i.1 + 1, by omega⟩).1 ≠ g (x ⟨i.1 + 2, by omega⟩).1 := by
    simpa [Nat.add_assoc] using
      zigzag_step_ne_of_strict_card_max hf hM hp hmin hmax ⟨i.1 + 1, by omega⟩
  let k : Fin M := ⟨i.1 + 1, by omega⟩
  have hdel_mid : partitionVariationSum (M - 1) p f (deleteFin k x) +
      (|g (x ⟨i.1, by omega⟩).1 - g (x ⟨i.1 + 1, by omega⟩).1| ^ p +
        |g (x ⟨i.1 + 1, by omega⟩).1 - g (x ⟨i.1 + 2, by omega⟩).1| ^ p) =
      partitionVariationSum M p f x +
        |g (x ⟨i.1, by omega⟩).1 - g (x ⟨i.1 + 2, by omega⟩).1| ^ p := by
    have hdel := partitionVariationSum_deleteFin_middle (by simp [k] : 0 < k.1)
      (by simp [k]; omega : k.1 + 1 < M) p f x
    have hk_m1 : (⟨k.1 - 1, by omega⟩ : Fin M) = ⟨i.1, by omega⟩ := by
      ext; change k.1 - 1 = i.1; dsimp only [k]; omega
    have hk_p1 : (⟨k.1 + 1, by dsimp only [k]; omega⟩ : Fin M) = ⟨i.1 + 2, by omega⟩ := by
      ext; dsimp only [k]
    rwa [hk_m1, hk_p1] at hdel
  rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
  · exfalso
    have hpow := rpow_add_le_add_rpow_of_one_le (sub_pos.mpr h1).le (sub_pos.mpr h2).le hp
    rw [abs_of_neg (sub_neg.mpr h1), neg_sub, abs_of_neg (sub_neg.mpr h2), neg_sub,
      abs_of_neg (sub_neg.mpr (h1.trans h2)), neg_sub] at hdel_mid
    have hadd : g (x ⟨i.1 + 2, by omega⟩).1 - g (x ⟨i.1, by omega⟩).1 =
        (g (x ⟨i.1 + 1, by omega⟩).1 - g (x ⟨i.1, by omega⟩).1) +
          (g (x ⟨i.1 + 2, by omega⟩).1 - g (x ⟨i.1 + 1, by omega⟩).1) := by ring
    rw [hadd] at hdel_mid
    exact not_isMaxPartitionPVariation_of_deleteFin_ge hp hmin hmax k (by omega) (by linarith)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exfalso
    have hpow := rpow_add_le_add_rpow_of_one_le (sub_pos.mpr h1).le (sub_pos.mpr h2).le hp
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2),
      abs_of_pos (sub_pos.mpr (h2.trans h1))] at hdel_mid
    have hadd : g (x ⟨i.1, by omega⟩).1 - g (x ⟨i.1 + 2, by omega⟩).1 =
        (g (x ⟨i.1, by omega⟩).1 - g (x ⟨i.1 + 1, by omega⟩).1) +
          (g (x ⟨i.1 + 1, by omega⟩).1 - g (x ⟨i.1 + 2, by omega⟩).1) := by ring
    rw [hadd] at hdel_mid
    exact not_isMaxPartitionPVariation_of_deleteFin_ge hp hmin hmax k (by omega) (by linarith)

private lemma partitionVariationSum_lt_update {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (f : C(UnitAddCircle, ℝ)) (x : Fin M → Icc (0 : ℝ) 1) (k : Fin M) (z : Icc (0 : ℝ) 1)
    (hleft : ∀ hk : 0 < k.1,
      |circleExcursion f (x ⟨k.1 - 1, by omega⟩).1 - circleExcursion f (x k).1| ^ p <
      |circleExcursion f (x ⟨k.1 - 1, by omega⟩).1 - circleExcursion f z.1| ^ p)
    (hright : ∀ hk : k.1 + 1 < M,
      |circleExcursion f (x k).1 - circleExcursion f (x ⟨k.1 + 1, by omega⟩).1| ^ p <
      |circleExcursion f z.1 - circleExcursion f (x ⟨k.1 + 1, by omega⟩).1| ^ p) :
    partitionVariationSum M p f x < partitionVariationSum M p f (Function.update x k z) := by
  rw [partitionVariationSum_def, partitionVariationSum_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
  · have := i.2
    by_cases h1 : (⟨i.1, by omega⟩ : Fin M) = k
    · have h1v : i.1 = k.1 := congrArg Fin.val h1
      have h2 : (⟨i.1 + 1, by omega⟩ : Fin M) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at *; omega
      rw [h1, Function.update_self, Function.update_of_ne h2,
        show (⟨i.1 + 1, by omega⟩ : Fin M) = ⟨k.1 + 1, by omega⟩ from by ext; dsimp; omega]
      exact (hright (by omega)).le
    · by_cases h2 : (⟨i.1 + 1, by omega⟩ : Fin M) = k
      · have h2v : i.1 + 1 = k.1 := congrArg Fin.val h2
        rw [Function.update_of_ne h1, h2, Function.update_self,
          show (⟨i.1, by omega⟩ : Fin M) = ⟨k.1 - 1, by omega⟩ from by ext; dsimp; omega]
        exact (hleft (by omega)).le
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · have := k.2
    rcases eq_or_lt_of_le (show k.1 ≤ M - 1 by omega) with hk_last | hk_lt
    · refine ⟨⟨M - 2, by omega⟩, Finset.mem_univ _, ?_⟩
      have h1_ne : (⟨M - 2, by omega⟩ : Fin M) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at *; omega
      dsimp only; rw [Function.update_of_ne h1_ne,
        show (⟨M - 2 + 1, by omega⟩ : Fin M) = k from by ext; dsimp; omega,
        Function.update_self, show (⟨M - 2, by omega⟩ : Fin M) = ⟨k.1 - 1, by omega⟩ from by
          ext; dsimp; omega]
      exact hleft (by omega)
    · refine ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, ?_⟩
      have h2_ne : (⟨k.1 + 1, by omega⟩ : Fin M) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at *; omega
      dsimp only; rw [show (⟨k.1, by omega⟩ : Fin M) = k from rfl,
        Function.update_self, Function.update_of_ne h2_ne]
      exact hright (by omega)

private lemma monotone_update_of_between {M : ℕ} {x : Fin M → Icc (0 : ℝ) 1} (hx : Monotone x)
    (k : Fin M) (z : Icc (0 : ℝ) 1)
    (hleft : ∀ (hk : 0 < k.1), x ⟨k.1 - 1, by omega⟩ ≤ z)
    (hright : ∀ (hk : k.1 + 1 < M), z ≤ x ⟨k.1 + 1, by omega⟩) :
    Monotone (Function.update x k z) := by
  intro i j hij
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · simp
  · simp only [Function.update_self, Function.update_of_ne hkj.symm]
    have := j.2; have hlt : k.1 < j.1 := lt_of_le_of_ne hij (Fin.val_ne_of_ne hkj)
    exact (hright (by omega)).trans (hx (show (⟨k.1 + 1, by omega⟩ : Fin M) ≤ j by
      change k.1 + 1 ≤ j.1; omega))
  · simp only [Function.update_of_ne hki.symm, Function.update_self]
    have := k.2; have hlt : i.1 < k.1 := lt_of_le_of_ne hij (Fin.val_ne_of_ne hki).symm
    exact (hx (show i ≤ ⟨k.1 - 1, by omega⟩ by change i.1 ≤ k.1 - 1; omega)).trans
      (hleft (by omega))
  · simp only [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]; exact hx hij

private lemma zigzag_contourDist_eq_of_strict_card_max {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : 1 ≤ p)
    {x : Fin M → Icc (0 : ℝ) 1}
    (hmin : ∀ k < M, maxPartitionPVariation k p f < maxPartitionPVariation M p f)
    (hmax : IsMaxPartitionPVariation M p f x) (i : Fin (M - 1)) :
    Metric.contourDist (circleExcursion f) (x ⟨i.1, by omega⟩).1
        (x ⟨i.1 + 1, by omega⟩).1 =
      |circleExcursion f (x ⟨i.1, by omega⟩).1 -
        circleExcursion f (x ⟨i.1 + 1, by omega⟩).1| := by
  have hi_lt : i.1 < M - 1 := i.2; let g := circleExcursion f
  have hg_cont : ContinuousOn g (Icc 0 1) := (isExcursion_circleExcursion f).continuousOn
  have hx_strict : StrictMono x := strictMono_of_strict_card_max hp hmin hmax
  have hp0 : 0 ≤ p := zero_le_one.trans hp; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let ia : Fin M := ⟨i.1, by omega⟩; let ib : Fin M := ⟨i.1 + 1, by omega⟩
  let a := x ia; let b := x ib
  have hab_lt : a.1 < b.1 := hx_strict (show ia < ib by simp [ia, ib])
  have hge : |g a.1 - g b.1| ≤ Metric.contourDist g a.1 b.1 := by
    rw [Metric.contourDist_def]
    rcases le_total (g a.1) (g b.1) with hga | hgb
    · have hinf := Metric.contourInf_le_left hg_cont a.2 b.2
      rw [abs_of_nonpos (sub_nonpos.mpr hga), neg_sub]; linarith
    · have hinf := Metric.contourInf_le_right hg_cont a.2 b.2
      rw [abs_of_nonneg (sub_nonneg.mpr hgb)]; linarith
  refine le_antisymm ?_ hge
  by_contra hgt; rw [not_le] at hgt
  obtain ⟨z₀, hz₀_mem, hgz₀⟩ := Metric.exists_mem_Icc_eq_contourInf hg_cont a.2 b.2
  rw [min_eq_left hab_lt.le, max_eq_right hab_lt.le] at hz₀_mem
  have hgt' : |g a.1 - g b.1| < g a.1 + g b.1 - 2 * g z₀ := by
    rw [hgz₀]; simpa [g, ia, ib, a, b, Metric.contourDist_def] using hgt
  dsimp only [a, b] at hgt'
  have hgz₀_lt_a : g z₀ < g a.1 := by have := neg_le_abs (g a.1 - g b.1); linarith
  have hgz₀_lt_b : g z₀ < g b.1 := by have := le_abs_self (g a.1 - g b.1); linarith
  have haz₀ : a.1 < z₀ := lt_of_le_of_ne hz₀_mem.1 fun h ↦ hgz₀_lt_a.ne (by rw [← h])
  have hz₀b : z₀ < b.1 := lt_of_le_of_ne hz₀_mem.2 fun h ↦ hgz₀_lt_b.ne (by rw [h])
  let z : Icc (0 : ℝ) 1 := ⟨z₀, a.2.1.trans hz₀_mem.1, hz₀_mem.2.trans b.2.2⟩
  rcases lt_or_gt_of_ne (zigzag_step_ne_of_strict_card_max hf hM hp hmin hmax i) with
    hab_val | hba_val
  · have hx'_mono : Monotone (Function.update x ia z) := monotone_update_of_between hmax.1 ia z
      (fun _ ↦ (hx_strict (show (⟨ia.1 - 1, by omega⟩ : Fin M) < ia by
        simp [ia]; omega)).le.trans (Subtype.coe_le_coe.mp haz₀.le))
      (fun _ ↦ by
        rw [show (⟨ia.1 + 1, by omega⟩ : Fin M) = ib from by ext; simp [ia, ib]]
        exact Subtype.coe_le_coe.mp hz₀b.le)
    have hlt_sum := partitionVariationSum_lt_update hM f x ia z
      (fun hi0 ↦ by
        dsimp only [ia, ib] at hi0 ⊢
        have halt := zigzag_alternating_of_strict_card_max hf hM hp hmin hmax ⟨i.1 - 1, by omega⟩
        rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin M) = ia from by ext; dsimp [ia]; omega,
          show (⟨i.1 - 1 + 2, by omega⟩ : Fin M) = ib from by ext; dsimp [ib]; omega] at halt
        change (g (x ⟨i.1 - 1, by omega⟩).1 < g a.1 ∧ g b.1 < g a.1) ∨
          (g a.1 < g (x ⟨i.1 - 1, by omega⟩).1 ∧ g a.1 < g b.1) at halt
        have hprev_gt : g a.1 < g (x ⟨i.1 - 1, by omega⟩).1 := by
          rcases halt with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact False.elim (hab_val.asymm h2)
          · exact h1
        refine Real.rpow_lt_rpow (abs_nonneg _) ?_ hp_pos
        rw [abs_of_pos (sub_pos.mpr hprev_gt),
          abs_of_pos (sub_pos.mpr (hgz₀_lt_a.trans hprev_gt))]; linarith)
      (fun _ ↦ by
        rw [show (⟨ia.1 + 1, by omega⟩ : Fin M) = ib from by ext; simp [ia, ib]]
        refine Real.rpow_lt_rpow (abs_nonneg _) ?_ hp_pos
        rw [abs_of_neg (sub_neg.mpr hab_val), neg_sub,
          abs_of_neg (sub_neg.mpr hgz₀_lt_b), neg_sub]; linarith)
    exact hlt_sum.not_ge (hmax.2 ▸ partitionVariationSum_le_maxPartitionPVariation hp0 hx'_mono)
  · have hx'_mono : Monotone (Function.update x ib z) := monotone_update_of_between hmax.1 ib z
      (fun _ ↦ by
        rw [show (⟨ib.1 - 1, by omega⟩ : Fin M) = ia from by ext; simp [ia, ib]]
        exact Subtype.coe_le_coe.mp haz₀.le)
      (fun hk ↦ (Subtype.coe_le_coe.mp hz₀b.le).trans
        (hx_strict (show ib < ⟨ib.1 + 1, hk⟩ by simp [ib])).le)
    have hlt_sum := partitionVariationSum_lt_update hM f x ib z
      (fun _ ↦ by
        rw [show (⟨ib.1 - 1, by omega⟩ : Fin M) = ia from by ext; simp [ia, ib]]
        refine Real.rpow_lt_rpow (abs_nonneg _) ?_ hp_pos
        rw [abs_of_pos (sub_pos.mpr hba_val), abs_of_pos (sub_pos.mpr hgz₀_lt_a)]; linarith)
      (fun hi_mid ↦ by
        dsimp only [ia, ib] at hi_mid ⊢
        have halt := zigzag_alternating_of_strict_card_max hf hM hp hmin hmax ⟨i.1, by omega⟩
        change (g a.1 < g b.1 ∧ g (x ⟨i.1 + 2, by omega⟩).1 < g b.1) ∨
          (g b.1 < g a.1 ∧ g b.1 < g (x ⟨i.1 + 2, by omega⟩).1) at halt
        have hnext_gt : g b.1 < g (x ⟨i.1 + 2, by omega⟩).1 := by
          rcases halt with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (hba_val.asymm h1)
          · exact h2
        rw [show (⟨ib.1 + 1, by omega⟩ : Fin M) = ⟨i.1 + 2, by omega⟩ from by ext; simp [ib]]
        refine Real.rpow_lt_rpow (abs_nonneg _) ?_ hp_pos
        rw [abs_of_neg (sub_neg.mpr hnext_gt), neg_sub,
          abs_of_neg (sub_neg.mpr (hgz₀_lt_b.trans hnext_gt)), neg_sub]; linarith)
    exact hlt_sum.not_ge (hmax.2 ▸ partitionVariationSum_le_maxPartitionPVariation hp0 hx'_mono)

/-- **Lemma 3.2**: for a non-constant circle map $f \in C(\mathbb{S}^1)$
and any exponent `1 ≤ p` with `circlePVariation p f = ⊤`, there exist a strictly increasing
sequence of cardinalities `M : ℕ → ℕ` (`2 ≤ M n`) and `(M n, p)`-variation maximal partitions
`x n : Fin (M n) → Icc (0 : ℝ) 1` satisfying conditions (1)–(5) of Lemma 3.2. -/
theorem exists_zigzag_maxPartition {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) {p : ℝ} (hp : 1 ≤ p)
    (hp_inf : circlePVariation p f = ⊤) :
    ∃ (M : ℕ → ℕ) (x : ∀ n, Fin (M n) → Icc (0 : ℝ) 1),
      StrictMono M ∧ (∀ n, 2 ≤ M n) ∧
      (∀ n, IsMaxPartitionPVariation (M n) p f (x n)) ∧
      StrictMono (fun n ↦ maxPartitionPVariation (M n) p f) ∧
      Tendsto (fun n ↦ ENNReal.ofReal (maxPartitionPVariation (M n) p f)) atTop
        (𝓝 (circlePVariation p f)) ∧
      (∀ n, ∀ k < M n, maxPartitionPVariation k p f < maxPartitionPVariation (M n) p f) ∧
      (∀ n, StrictMono (x n)) ∧
      (∀ n (i : Fin (M n - 2)),
        (circleExcursion f (x n ⟨i.1, by omega⟩).1 <
            circleExcursion f (x n ⟨i.1 + 1, by omega⟩).1 ∧
          circleExcursion f (x n ⟨i.1 + 2, by omega⟩).1 <
            circleExcursion f (x n ⟨i.1 + 1, by omega⟩).1) ∨
        (circleExcursion f (x n ⟨i.1 + 1, by omega⟩).1 <
            circleExcursion f (x n ⟨i.1, by omega⟩).1 ∧
          circleExcursion f (x n ⟨i.1 + 1, by omega⟩).1 <
            circleExcursion f (x n ⟨i.1 + 2, by omega⟩).1)) ∧
      (∀ n (i : Fin (M n - 1)),
        Metric.contourDist (circleExcursion f) (x n ⟨i.1, by omega⟩).1
            (x n ⟨i.1 + 1, by omega⟩).1 =
          |circleExcursion f (x n ⟨i.1, by omega⟩).1 -
            circleExcursion f (x n ⟨i.1 + 1, by omega⟩).1|) := by
  classical
  have hp0 : 0 ≤ p := zero_le_one.trans hp; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have ht := tendsto_ofReal_maxPartitionPVariation hp_pos f; rw [hp_inf] at ht
  have hex_exceed : ∀ B : ℝ, ∃ m : ℕ, 2 ≤ m ∧ B < maxPartitionPVariation m p f := by
    intro B; let B' := max B 0
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
      ((ENNReal.tendsto_nhds_top_iff_nnreal.mp ht) (Real.toNNReal B'))
    let m := max m₀ 2
    have hm_gt : (Real.toNNReal B' : ℝ≥0∞) < ENNReal.ofReal (maxPartitionPVariation m p f) :=
      hm₀ m (le_max_left m₀ 2)
    have hB'_eq : (Real.toNNReal B' : ℝ≥0∞) = ENNReal.ofReal B' :=
      ENNReal.ofReal_coe_nnreal.symm.trans
        (by congr 1; exact Real.coe_toNNReal B' (le_max_right B 0))
    rw [hB'_eq] at hm_gt
    exact ⟨m, le_max_right m₀ 2, lt_of_le_of_lt (le_max_left B 0)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right B 0)).mp hm_gt)⟩
  let step : ℝ → ℕ := fun B ↦ Nat.find (hex_exceed B)
  have hstep_spec : ∀ B, 2 ≤ step B ∧ B < maxPartitionPVariation (step B) p f :=
    fun B ↦ Nat.find_spec (hex_exceed B)
  have hstep_min : ∀ B k, 2 ≤ k → k < step B → maxPartitionPVariation k p f ≤ B := by
    intro B k hk2 hklt; by_contra hnot
    exact Nat.find_min (hex_exceed B) hklt ⟨hk2, not_le.mp hnot⟩
  let M : ℕ → ℕ := Nat.rec (step (maxPartitionPVariation 2 p f))
    fun _ prev ↦ step (maxPartitionPVariation prev p f + 1)
  have hM2 : ∀ n, 2 ≤ M n := fun n ↦ by cases n <;> exact (hstep_spec _).1
  have hM_val_succ : ∀ n,
      maxPartitionPVariation (M n) p f + 1 < maxPartitionPVariation (M (n + 1)) p f :=
    fun n ↦ (hstep_spec _).2
  have hM_val_strictMono : StrictMono (fun n ↦ maxPartitionPVariation (M n) p f) :=
    strictMono_nat_of_lt_succ fun n ↦ by linarith [hM_val_succ n]
  have hM_strictMono : StrictMono M := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    by_contra hle
    have hmono := maxPartitionPVariation_mono hp_pos f (not_lt.mp hle); linarith [hM_val_succ n]
  have hM_min : ∀ n, ∀ k < M n,
      maxPartitionPVariation k p f < maxPartitionPVariation (M n) p f := by
    intro n k hk; rcases lt_or_ge k 2 with hk2 | hk2
    · obtain ⟨y, _, hy_eq⟩ := exists_isMaxPartitionPVariation k hp0 f
      have hk0 : maxPartitionPVariation k p f = 0 := by
        rw [← hy_eq, partitionVariationSum_def]
        exact Finset.sum_eq_zero fun i _ ↦ by have := i.2; omega
      rw [hk0]; exact (maxPartitionPVariation_pos_of_nontrivial hf hp_pos (le_rfl : 2 ≤ 2)).trans_le
        (maxPartitionPVariation_mono hp_pos f (hM2 n))
    · cases n with
      | zero => exact (hstep_min _ k hk2 hk).trans_lt (hstep_spec _).2
      | succ n => exact (hstep_min _ k hk2 hk).trans_lt (by linarith [hM_val_succ n])
  let x : ∀ n, Fin (M n) → Icc (0 : ℝ) 1 :=
    fun n ↦ (exists_isMaxPartitionPVariation (M n) hp0 f).choose
  have hx_max : ∀ n, IsMaxPartitionPVariation (M n) p f (x n) :=
    fun n ↦ (exists_isMaxPartitionPVariation (M n) hp0 f).choose_spec
  have hM_tendsto : Tendsto (fun n ↦ ENNReal.ofReal (maxPartitionPVariation (M n) p f)) atTop
      (𝓝 (circlePVariation p f)) := by
    rw [hp_inf]; refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_
    have hgrow : ∀ n : ℕ, maxPartitionPVariation (M 0) p f + (n : ℝ) ≤
        maxPartitionPVariation (M n) p f := by
      intro n; induction n with
      | zero => simp
      | succ n ih => push_cast; linarith [hM_val_succ n]
    obtain ⟨N, hN⟩ := exists_nat_gt (B : ℝ)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h0_nn : 0 ≤ maxPartitionPVariation (M 0) p f := maxPartitionPVariation_nonneg _ hp0 f
    have hlt_real : (B : ℝ) < maxPartitionPVariation (M n) p f := by linarith [hgrow n]
    simpa [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg B.coe_nonneg).mpr hlt_real
  refine ⟨M, x, hM_strictMono, hM2, hx_max, hM_val_strictMono, hM_tendsto, hM_min,
    fun n ↦ strictMono_of_strict_card_max hp (hM_min n) (hx_max n),
    fun n i ↦ zigzag_alternating_of_strict_card_max hf (hM2 n) hp (hM_min n) (hx_max n) i,
    fun n i ↦ zigzag_contourDist_eq_of_strict_card_max hf (hM2 n) hp (hM_min n) (hx_max n) i⟩


end Papers.arxiv_2401_08479
