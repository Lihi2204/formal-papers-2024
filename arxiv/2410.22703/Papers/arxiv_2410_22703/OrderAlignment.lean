module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2410_22703.DegreeConcentration
import Papers.arxiv_2410_22703.WeightSpacings

/-!
# Alignment of Upper Order Statistics in Scale-Free Inhomogeneous Random Graphs

Formalizes Section 3 (`\label{sec:orderstat}`, Theorem 1) and Section 6.5 (`\label{sec:ord_proof}`,
Theorem 5 and Lemma 12) of Cirkovic, Wang, and Cline, *"On tail inference in scale-free
inhomogeneous random graphs"* (`arXiv:2410.22703`), for both the ordered Norros-Reittu and
ordered Chung-Lu random graph models, together with deterministic alignment and joint
alignment-concentration results for downstream estimator approximation.

## Main declarations

* `isAlignedUpperDegrees_of_strictAntiOn_of_gt`,
  `decreasingOrderStat_real_eq_of_strictAntiOn_of_gt`: deterministic alignment and order-statistic
  identity for strictly decreasing upper degrees dominating all remaining degrees.
* `thm_CS_norrosReittu`, `thm_CS_chungLu`: strict ordering of the top `k(n)` degrees
  (`\label{thm:C&S}`).
* `lem_M_norrosReittu`, `lem_M_chungLu`: separation of the `k(n)`-th degree from all lower
  degrees (`\label{lem:M}`).
* `tendsto_aligned_and_deg_conc_norrosReittu`, `tendsto_aligned_and_deg_conc_chungLu`: joint
  asymptotic probability-one event combining upper-degree alignment, degree concentration,
  logarithmic weight lower bound, and consecutive weight spacing.
* `thm_order_norrosReittu`, `thm_order_chungLu`: upper-order-statistic rank alignment
  (`\label{thm:order}`).

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 3 `\label{sec:orderstat}`, `\label{thm:order}`, and Section 6.5 `\label{sec:ord_proof}`,
`\label{thm:C&S}`, `\label{lem:M}`).
-/

public section

namespace Papers.arxiv_2410_22703

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Deterministic Alignment and Order-Statistic Identity -/

section DeterministicAlignment

private lemma degree_lt_of_lt_of_strictAntiOn {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℕ)
    (hanti : StrictAntiOn d {i : Fin n | i.val < k})
    (hgt : ∀ hk0 : 0 < k, ∀ i : Fin n, k ≤ i.val → d i < d ⟨k - 1, by omega⟩)
    {a b : Fin n} (ha : a.val < k) (hab : a < b) : d b < d a := by
  by_cases hb : b.val < k
  · exact hanti ha hb hab
  · have hk0 : 0 < k := by omega
    have hlt_last : d b < d ⟨k - 1, by omega⟩ := hgt hk0 b (by omega)
    rcases Nat.eq_or_lt_of_le (by omega : a.val ≤ k - 1) with ha_eq | ha_lt
    · have ha_last : a = ⟨k - 1, by omega⟩ := Fin.ext ha_eq
      rwa [← ha_last] at hlt_last
    · have h_last_lt_a : d ⟨k - 1, by omega⟩ < d a :=
        hanti ha (by simp; omega) (Fin.mk_lt_mk.mpr ha_lt)
      exact hlt_last.trans h_last_lt_a

private lemma degree_le_iff_le_of_lt {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℕ)
    (hanti : StrictAntiOn d {i : Fin n | i.val < k})
    (hgt : ∀ hk0 : 0 < k, ∀ i : Fin n, k ≤ i.val → d i < d ⟨k - 1, by omega⟩)
    {i : Fin n} (hi : i.val < k) (j : Fin n) : d i ≤ d j ↔ j ≤ i := by
  constructor
  · intro hij
    by_contra! hji
    exact not_lt_of_ge hij (degree_lt_of_lt_of_strictAntiOn hk d hanti hgt hi hji)
  · intro hji
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact le_rfl
    · exact (degree_lt_of_lt_of_strictAntiOn hk d hanti hgt (lt_trans hlt hi) hlt).le

private lemma le_degree_iff_le_of_lt {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℕ)
    (hanti : StrictAntiOn d {i : Fin n | i.val < k})
    (hgt : ∀ hk0 : 0 < k, ∀ i : Fin n, k ≤ i.val → d i < d ⟨k - 1, by omega⟩)
    {i : Fin n} (hi : i.val < k) (j : Fin n) : d j ≤ d i ↔ i ≤ j := by
  constructor
  · intro hji
    by_contra! hij
    exact not_lt_of_ge hji (degree_lt_of_lt_of_strictAntiOn hk d hanti hgt (lt_trans hij hi) hij)
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (degree_lt_of_lt_of_strictAntiOn hk d hanti hgt hi hlt).le

/-- If the first `k` degrees `d 0 > d 1 > ... > d (k - 1)` are strictly decreasing and strictly
exceed all remaining degrees `d i` (`k ≤ i`), then the upper `k` degree ranks are aligned:
`degreeRank n d i = i + 1` for every `i < k`. -/
theorem isAlignedUpperDegrees_of_strictAntiOn_of_gt {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℕ)
    (hanti : StrictAntiOn d {i : Fin n | i.val < k})
    (hgt : ∀ hk0 : 0 < k, ∀ i : Fin n, k ≤ i.val → d i < d ⟨k - 1, by omega⟩) :
    IsAlignedUpperDegrees n k d := by
  intro i hi
  rw [degreeRank_apply, show (Finset.univ.filter fun j : Fin n ↦ d i ≤ d j) = Finset.Iic i from by
    ext j; simp [degree_le_iff_le_of_lt hk d hanti hgt hi j]]
  exact Fin.card_Iic i

/-- If the first `k` degrees `d 0 > d 1 > ... > d (k - 1)` are strictly decreasing and strictly
exceed all remaining degrees `d i` (`k ≤ i`), then for every `i < k` the `(i + 1)`-st
decreasing order statistic of the real-cast degrees equals `d i`. -/
theorem decreasingOrderStat_real_eq_of_strictAntiOn_of_gt {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℕ)
    (hanti : StrictAntiOn d {i : Fin n | i.val < k})
    (hgt : ∀ hk0 : 0 < k, ∀ i : Fin n, k ≤ i.val → d i < d ⟨k - 1, by omega⟩)
    (i : Fin n) (hi : i.val < k) :
    decreasingOrderStat n (fun j ↦ (d j : ℝ)) i = (d i : ℝ) := by
  rw [decreasingOrderStat_apply]
  let x : Fin n → ℝ := fun j ↦ (d j : ℝ)
  have hlt_iff : ∀ j : Fin n, x j < x i ↔ i < j := fun j ↦ by
    simp only [x, Nat.cast_lt]
    rw [← not_le, degree_le_iff_le_of_lt hk d hanti hgt hi j, not_le]
  have hle_iff : ∀ j : Fin n, x j ≤ x i ↔ i ≤ j := fun j ↦ by
    simp only [x, Nat.cast_le, le_degree_iff_le_of_lt hk d hanti hgt hi j]
  have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ x j < x i).card = n - 1 - i.val := by
    rw [show (Finset.univ.filter fun j : Fin n ↦ x j < x i) = Finset.Ioi i from by
      ext j; simp [hlt_iff j]]
    exact Fin.card_Ioi i
  have hcard_le : (Finset.univ.filter fun j : Fin n ↦ x j ≤ x i).card = n - i.val := by
    rw [show (Finset.univ.filter fun j : Fin n ↦ x j ≤ x i) = Finset.Ici i from by
      ext j; simp [hle_iff j]]
    exact Fin.card_Ici i
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff, hcard_le, Fin.val_rev]
    omega
  · rw [← not_lt, TauCeti.orderStatistic_lt_iff, hcard_lt, Fin.val_rev]
    omega

end DeterministicAlignment

/-! ### 2. Measure-Theoretic Lifting and Asymptotic Event Helpers -/

section MeasureHelpers

private lemma measurable_adjDegree (n : ℕ) (i : Fin n) :
    Measurable (fun a : UpperTriIdx n → ℕ ↦ adjDegree n a i) := by
  simp_rw [adjDegree_apply]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _

private lemma measurable_adjDegree_real (n : ℕ) (i : Fin n) :
    Measurable (fun a : UpperTriIdx n → ℕ ↦ (adjDegree n a i : ℝ)) :=
  measurable_from_top.comp (measurable_adjDegree n i)

private lemma tendsto_real_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)] {A B : ∀ n, Set (α n)}
    (hAm : ∀ᶠ n in atTop, MeasurableSet (A n)) (hBm : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (A n ∩ B n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hA.add hB).sub_const 1)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hAm, hBm] with n hAmn hBmn
  have hcompl := probReal_compl_eq_one_sub (μ := P n) (hAmn.inter hBmn)
  have hle : (P n).real (A n ∩ B n)ᶜ ≤ (1 - (P n).real (A n)) + (1 - (P n).real (B n)) := by
    rw [Set.compl_inter, ← probReal_compl_eq_one_sub hAmn, ← probReal_compl_eq_one_sub hBmn]
    exact measureReal_union_le _ _
  linarith

private lemma tendsto_real_one_of_eventually_subset {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)] {A B : ∀ n, Set (α n)}
    (hsub : ∀ᶠ n in atTop, A n ⊆ B n)
    (hA : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (hsub.mono fun _ h ↦ measureReal_mono (h₂ := measure_ne_top _ _) h)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

private lemma compProd_fst_preimage_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β) [IsMarkovKernel κ]
    {E : Set α} (hE : MeasurableSet E) :
    (ν ⊗ₘ κ).real (Prod.fst ⁻¹' E) = ν.real E := by
  rw [measureReal_def, ← Measure.fst_apply hE, Measure.fst_compProd, measureReal_def]

private lemma ae_pos_pi_of_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ j : Fin n, 0 < w j :=
  ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving.ae <| by
      rw [ae_iff]; convert hpos using 2; ext; simp

private lemma measurableSet_pos_weights (n : ℕ) :
    MeasurableSet {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j} :=
  (show {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j} = ⋂ j : Fin n, {w | 0 < w j} by ext; simp) ▸
    MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)

private lemma probReal_pos_weights_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).real {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j} = 1 := by
  have h0 : (Measure.pi fun _ : Fin n ↦ μ).real {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j}ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    simpa [Set.compl_ofPred] using ae_iff.mp (ae_pos_pi_of_Iic_zero hpos n)
  rw [probReal_compl_eq_one_sub (measurableSet_pos_weights n)] at h0
  linarith

private lemma measurableSet_repel_event (k : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {w : Fin n → ℝ | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
        decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} :=
  (show {w : Fin n → ℝ | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
        decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} =
      ⋂ i : Fin n, ⋂ (_ : i.val < k n), ⋂ hi : i.val + 1 < n,
        {w | 2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} by
    ext; simp) ▸
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun hi ↦
      measurableSet_lt ((measurable_const.mul (measurable_decreasingOrderStat n i)).sqrt.const_mul
        2) ((measurable_decreasingOrderStat n i).sub (measurable_decreasingOrderStat n _))

private lemma measurableSet_deg_conc_event (c : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n, i.val < k n →
      |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)} :=
  (show {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n, i.val < k n →
      |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)} =
      ⋂ i : Fin n, ⋂ (_ : i.val < k n),
        {p | |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)} by
    ext; simp) ▸
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
      (continuous_abs.measurable.comp (((measurable_adjDegree_real n i).comp measurable_snd).sub
        ((measurable_decreasingOrderStat n i).comp measurable_fst)))
      ((measurable_const.mul ((measurable_decreasingOrderStat n i).comp measurable_fst)).sqrt)

private lemma measurableSet_deg_upper_event (c : ℝ) (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n,
      (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)) (c * Real.log n)} :=
  (show {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n,
      (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)) (c * Real.log n)} =
      ⋂ i : Fin n, {p | (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)) (c * Real.log n)} by
    ext; simp) ▸
    MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((measurable_adjDegree_real n i).comp measurable_snd)
      (((measurable_decreasingOrderStat n i).comp measurable_fst).add
        ((measurable_const.mul ((measurable_decreasingOrderStat n i).comp measurable_fst)).sqrt.max
          measurable_const))

private lemma measurableSet_log_next_event (k : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {w : Fin n → ℝ | ∀ hk : k n < n,
      5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩} :=
  (show {w : Fin n → ℝ | ∀ hk : k n < n,
      5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩} =
      ⋂ hk : k n < n, {w | 5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩} by
    ext; simp) ▸
    MeasurableSet.iInter fun hk ↦ measurableSet_lt measurable_const
      (measurable_decreasingOrderStat n ⟨k n, hk⟩)

private lemma measurableSet_strictAntiOn_deg (k : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) |
      StrictAntiOn (adjDegree n p.2) {i : Fin n | i.val < k n}} :=
  (show {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) |
      StrictAntiOn (adjDegree n p.2) {i : Fin n | i.val < k n}} =
      ⋂ i : Fin n, ⋂ (_ : i.val < k n), ⋂ j : Fin n, ⋂ (_ : j.val < k n), ⋂ (_ : i < j),
        {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | adjDegree n p.2 j < adjDegree n p.2 i} by
    ext p; simp [StrictAntiOn]) ▸
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_lt
          ((measurable_adjDegree n j).comp measurable_snd)
          ((measurable_adjDegree n i).comp measurable_snd)

private lemma measurableSet_gt_tail_deg (k : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ hk : k n - 1 < n,
      ∀ i : Fin n, k n ≤ i.val → adjDegree n p.2 i < adjDegree n p.2 ⟨k n - 1, hk⟩} :=
  (show {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ hk : k n - 1 < n,
      ∀ i : Fin n, k n ≤ i.val → adjDegree n p.2 i < adjDegree n p.2 ⟨k n - 1, hk⟩} =
      ⋂ hk : k n - 1 < n, ⋂ i : Fin n, ⋂ (_ : k n ≤ i.val),
        {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) |
          adjDegree n p.2 i < adjDegree n p.2 ⟨k n - 1, hk⟩} by
    ext; simp) ▸
    MeasurableSet.iInter fun hk ↦ MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((measurable_adjDegree n i).comp measurable_snd)
          ((measurable_adjDegree n ⟨k n - 1, hk⟩).comp measurable_snd)

end MeasureHelpers

/-! ### 3. Core Asymptotic Bounds and Joint Event -/

section CoreAsymptotics

private lemma tendsto_d_upper_norrosReittu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ∀ i : Fin n, (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)})
      atTop (𝓝 1) := by
  let bad (n : ℕ) : Set ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    {p | ∃ i : Fin n, decreasingOrderStat n p.1 i +
      max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n) ≤
        (adjDegree n p.2 i : ℝ)}
  have hbm (n : ℕ) : MeasurableSet (bad n) :=
    (show bad n = ({p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n,
        (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
          max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)})ᶜ by
      ext; simp [bad]) ▸ (measurableSet_deg_upper_event 5 n).compl
  have hbad_zero : Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real (bad n))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hae : ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ μ),
        norrosReittuKernel n w (Prod.mk w ⁻¹' bad n) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      filter_upwards [ae_pos_pi_of_Iic_zero hpos n] with w hw0
      have htot : 0 < totalWeight n w := (totalWeight_apply n w).symm ▸
        Finset.sum_pos (fun j _ ↦ hw0 j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hpre : Prod.mk w ⁻¹' bad n = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          {a | decreasingOrderStat n w i +
            max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n) ≤
              (adjDegree n a i : ℝ)} := by
        ext; simp [bad]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hpre]
      refine ENNReal.ofReal_le_ofReal <| (measureReal_biUnion_finset_le _ _).trans ?_
      have h_each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (norrosReittuKernel n w).real {a | decreasingOrderStat n w i +
            max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n) ≤
              (adjDegree n a i : ℝ)} ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := fun i _ ↦ by
        refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun a ha ↦ ?_)).trans
          (lem_Poi_conc hn (fun j ↦ (hw0 j).le) htot i)
        simp only [mem_ofPred_eq] at ha ⊢
        exact (by linarith : max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i))
          (5 * Real.log n) ≤ (adjDegree n a i : ℝ) - decreasingOrderStat n w i).trans
            (le_abs_self _)
      refine (Finset.sum_le_sum h_each).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Real.rpow_one_add' hn_pos.le (by norm_num : (1 : ℝ) + -(5 / 4 : ℝ) ≠ 0)]
      norm_num
    have hle : (orderedNorrosReittuMeasure μ n) (bad n) ≤
        ENNReal.ofReal ((n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      change ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ norrosReittuKernel n) (bad n) ≤ _
      rw [Measure.compProd_apply (hbm n)]
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ((sub_zero (1 : ℝ)) ▸ tendsto_const_nhds.sub hbad_zero).congr fun n ↦ ?_
  have hcompl : {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ∀ i : Fin n,
      (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)} =
      (bad n)ᶜ := by ext; simp [bad]
  rw [hcompl, probReal_compl_eq_one_sub (hbm n)]

private lemma tendsto_d_upper_chungLu_five (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {α : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)})
      atTop (𝓝 1) := by
  have hpos_ev : Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      (Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j})) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ Eq.symm ?_
    change ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ chungLuKernel n).real _ = _
    rw [compProd_fst_preimage_real _ _ (measurableSet_pos_weights n),
      probReal_pos_weights_eq_one hpos n]
  have hinter := tendsto_real_inter_one
    (Eventually.of_forall fun n ↦ measurableSet_deg_upper_event 4 n)
    (Eventually.of_forall fun n ↦ (measurableSet_pos_weights n).preimage measurable_fst)
    (lem_d_upper μ hpos hα hrv) hpos_ev
  refine tendsto_real_one_of_eventually_subset ?_ hinter
  filter_upwards [eventually_ge_atTop 1] with n hn p ⟨hp4, hpw⟩ i
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hwi_pos : 0 < decreasingOrderStat n p.1 i := by
    rw [decreasingOrderStat_apply, TauCeti.orderStatistic_def]
    exact hpw _
  have hle_max : max (Real.sqrt (4 * Real.log n * decreasingOrderStat n p.1 i)) (4 * Real.log n) ≤
      max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n) :=
    max_le_max (Real.sqrt_le_sqrt (by nlinarith)) (by linarith)
  linarith [hp4 i]

private lemma tendsto_CL_conc_five (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) := by
  refine tendsto_real_one_of_eventually_subset (Eventually.of_forall fun n p hp i hi ↦ ?_)
    (lem_CL_conc hpos hcont hα hrv hlow hk_pos hk_rate)
  have hlt := hp i hi
  have hsqrt_pos : 0 < Real.sqrt (3 * Real.log n * decreasingOrderStat n p.1 i) :=
    (abs_nonneg _).trans_lt hlt
  have hprod_pos : 0 < 3 * Real.log n * decreasingOrderStat n p.1 i :=
    Real.sqrt_pos.mp hsqrt_pos
  exact hlt.trans_le (Real.sqrt_le_sqrt (by linarith))

private lemma tendsto_log_next_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ hk : k n < n, 5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩}) atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hk1_log : Tendsto (fun n : ℕ ↦ ((k n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ α / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
        positivity) ?_ (by simpa using hk_log.const_mul 2)
    filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1] with n hn hk1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ α := Real.rpow_nonneg hlog_nn α
    have hk_le : ((k n + 1 : ℕ) : ℝ) ≤ 2 * (k n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ k n from by exact_mod_cast hk1]
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hrpow_nn)
      (Nat.cast_nonneg n)).trans_eq (by ring)
  exact (lem_log_of_rate hpos hcont hrv hlow (L := (5 : ℝ)) (by norm_num)
    (Eventually.of_forall fun n ↦ Nat.succ_pos (k n)) hk1_log).congr fun n ↦ by
    congr 1

private lemma strictAntiOn_of_repel_and_conc {n kn : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℝ} {a : UpperTriIdx n → ℕ}
    (hS : ∀ i : Fin n, i.val < kn → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
        decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩)
    (hC : ∀ i : Fin n, i.val < kn →
      |(adjDegree n a i : ℝ) - decreasingOrderStat n w i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) :
    StrictAntiOn (adjDegree n a) {i : Fin n | i.val < kn} := by
  intro i hi j hj hij
  have hi1 : i.val + 1 < n := lt_of_le_of_lt hij j.isLt
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hSi := hS i hi hi1
  have hCi := abs_sub_lt_iff.mp (hC i hi)
  have hCj := abs_sub_lt_iff.mp (hC j hj)
  have hW_anti : decreasingOrderStat n w j ≤ decreasingOrderStat n w ⟨i.val + 1, hi1⟩ :=
    decreasingOrderStat_antitone n w (Fin.mk_le_mk.mpr hij)
  have hW_ji : decreasingOrderStat n w j ≤ decreasingOrderStat n w i :=
    decreasingOrderStat_antitone n w hij.le
  have hsqrt_le : Real.sqrt (5 * Real.log n * decreasingOrderStat n w j) ≤
      Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_ji (by linarith))
  exact (Nat.cast_lt (α := ℝ)).mp (by linarith [hCi.2, hCj.1])

private lemma gt_tail_of_events {n kn : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ kn) (hkn : kn < n)
    {w : Fin n → ℝ} {a : UpperTriIdx n → ℕ}
    (hS : ∀ i : Fin n, i.val < kn → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
        decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩)
    (hC : ∀ i : Fin n, i.val < kn →
      |(adjDegree n a i : ℝ) - decreasingOrderStat n w i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n w i))
    (hB : ∀ i : Fin n, (adjDegree n a i : ℝ) < decreasingOrderStat n w i +
      max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n))
    (hL : ∀ hk : kn < n, 5 * Real.log n < decreasingOrderStat n w ⟨kn, hk⟩) :
    ∀ hk : kn - 1 < n, ∀ i : Fin n, kn ≤ i.val →
      adjDegree n a i < adjDegree n a ⟨kn - 1, hk⟩ := by
  intro hk i hi
  have hk_prev_lt : kn - 1 < kn := Nat.sub_lt hk1 zero_lt_one
  have hk_succ_lt : (kn - 1) + 1 < n := by omega
  let prev : Fin n := ⟨kn - 1, hk⟩
  let next : Fin n := ⟨kn, hkn⟩
  have hnext_eq : (⟨prev.val + 1, hk_succ_lt⟩ : Fin n) = next :=
    Fin.ext (by dsimp [prev, next]; omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hW_i_le : decreasingOrderStat n w i ≤ decreasingOrderStat n w next :=
    decreasingOrderStat_antitone n w (Fin.mk_le_mk.mpr hi)
  have hW_next_le : decreasingOrderStat n w next ≤ decreasingOrderStat n w prev :=
    decreasingOrderStat_antitone n w (Fin.mk_le_mk.mpr (by omega))
  have hW_i_prev : decreasingOrderStat n w i ≤ decreasingOrderStat n w prev :=
    hW_i_le.trans hW_next_le
  have hL_next : 5 * Real.log n < decreasingOrderStat n w next := hL hkn
  have hsqrt_i : Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) ≤
      Real.sqrt (5 * Real.log n * decreasingOrderStat n w prev) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_i_prev (by linarith))
  have hlog_le_sqrt : 5 * Real.log n ≤
      Real.sqrt (5 * Real.log n * decreasingOrderStat n w prev) := by
    have hsq : (5 * Real.log n) ^ 2 ≤ 5 * Real.log n * decreasingOrderStat n w next := by
      nlinarith
    exact (Real.le_sqrt_of_sq_le hsq).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_next_le (by linarith)))
  have hmax_le : max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n) ≤
      Real.sqrt (5 * Real.log n * decreasingOrderStat n w prev) :=
    max_le hsqrt_i hlog_le_sqrt
  have hS_prev := hS prev hk_prev_lt hk_succ_lt
  rw [hnext_eq] at hS_prev
  have hC_prev := abs_sub_lt_iff.mp (hC prev hk_prev_lt)
  have hB_i := hB i
  exact (Nat.cast_lt (α := ℝ)).mp (by linarith [hC_prev.2])

private lemma tendsto_joint_SC_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ)) [∀ n, IsMarkovKernel (κ n)]
    (hC : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      (Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} ∩
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)})) atTop (𝓝 1) := by
  have hS : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      (Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩})) atTop (𝓝 1) :=
    (lem_w_repel hpos hcont hrv hlow hk_top hk_rate).congr fun n ↦
      (compProd_fst_preimage_real _ _ (measurableSet_repel_event k n)).symm
  exact tendsto_real_inter_one
    (Eventually.of_forall fun n ↦ (measurableSet_repel_event k n).preimage measurable_fst)
    (Eventually.of_forall fun n ↦ measurableSet_deg_conc_event 5 k n) hS hC

private lemma tendsto_joint_good_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ)) [∀ n, IsMarkovKernel (κ n)]
    (hC : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)})
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      ((Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} ∩
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) ∩
      ({p | ∀ i : Fin n, (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)) (5 * Real.log n)} ∩
      Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ hk : k n < n,
        5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩}))) atTop (𝓝 1) := by
  have hSC := tendsto_joint_SC_of_kernel hpos hcont hrv hlow hk_top hk_rate κ hC
  have hL : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      (Prod.fst ⁻¹' {w : Fin n → ℝ | ∀ hk : k n < n,
        5 * Real.log n < decreasingOrderStat n w ⟨k n, hk⟩})) atTop (𝓝 1) :=
    (tendsto_log_next_pi hpos hcont hrv hlow hk_top hk_rate).congr fun n ↦
      (compProd_fst_preimage_real _ _ (measurableSet_log_next_event k n)).symm
  have hBL := tendsto_real_inter_one
    (Eventually.of_forall fun n ↦ measurableSet_deg_upper_event 5 n)
    (Eventually.of_forall fun n ↦ (measurableSet_log_next_event k n).preimage measurable_fst)
    hB hL
  exact tendsto_real_inter_one
    (Eventually.of_forall fun n ↦
      ((measurableSet_repel_event k n).preimage measurable_fst).inter
        (measurableSet_deg_conc_event 5 k n))
    (Eventually.of_forall fun n ↦
      (measurableSet_deg_upper_event 5 n).inter
        ((measurableSet_log_next_event k n).preimage measurable_fst))
    hSC hBL

end CoreAsymptotics

/-! ### 4. Main Alignment Theorems (Theorem 5, Lemma 12, Theorem 1) and Joint Event -/

section MainTheorems

/-- **Theorem 5 (Norros-Reittu, `\label{thm:C&S}`)**: under regular variation (`\eqref{eq:rv}`)
with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the top `k(n)` vertex degrees are strictly decreasing
with probability tending to `1` under the ordered Norros-Reittu model. -/
theorem thm_CS_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | StrictAntiOn (adjDegree n p.2) {i : Fin n | i.val < k n}}) atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := lem_d_conc hpos hcont hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_SC_of_kernel hpos hcont hrv hlow hk_top hk_rate norrosReittuKernel hC)
  filter_upwards [eventually_ge_atTop 1] with n hn p ⟨hpS, hpC⟩
  exact strictAntiOn_of_repel_and_conc hn hpS hpC

/-- **Theorem 5 (Chung-Lu, `\label{thm:C&S}`)**: under regular variation (`\eqref{eq:rv}`) with
`α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the top `k(n)` vertex degrees are strictly decreasing
with probability tending to `1` under the ordered Chung-Lu model. -/
theorem thm_CS_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | StrictAntiOn (adjDegree n p.2) {i : Fin n | i.val < k n}}) atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := tendsto_CL_conc_five μ hpos hcont hα hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_SC_of_kernel hpos hcont hrv hlow hk_top hk_rate chungLuKernel hC)
  filter_upwards [eventually_ge_atTop 1] with n hn p ⟨hpS, hpC⟩
  exact strictAntiOn_of_repel_and_conc hn hpS hpC

/-- **Lemma 12 (Norros-Reittu, `\label{lem:M}`)**: under regular variation (`\eqref{eq:rv}`) with
`α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the `k(n)`-th vertex degree strictly exceeds all remaining
degrees `D_i(n)` (`k(n) ≤ i`) with probability tending to `1` under the ordered Norros-Reittu
model. -/
theorem lem_M_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ∀ hk : k n - 1 < n, ∀ i : Fin n, k n ≤ i.val →
        adjDegree n p.2 i < adjDegree n p.2 ⟨k n - 1, hk⟩}) atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := lem_d_conc hpos hcont hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  have hB := tendsto_d_upper_norrosReittu μ hpos
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_good_of_kernel hpos hcont hrv hlow hk_top hk_rate norrosReittuKernel hC hB)
  filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1,
    eventually_k_lt_n_of_log_rate hrv.1 hk_log] with n hn hk1 hkn p ⟨⟨hpS, hpC⟩, ⟨hpB, hpL⟩⟩
  exact gt_tail_of_events hn hk1 hkn hpS hpC hpB hpL

/-- **Lemma 12 (Chung-Lu, `\label{lem:M}`)**: under regular variation (`\eqref{eq:rv}`) with
`α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the `k(n)`-th vertex degree strictly exceeds all remaining
degrees `D_i(n)` (`k(n) ≤ i`) with probability tending to `1` under the ordered Chung-Lu model. -/
theorem lem_M_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ hk : k n - 1 < n, ∀ i : Fin n, k n ≤ i.val →
        adjDegree n p.2 i < adjDegree n p.2 ⟨k n - 1, hk⟩}) atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := tendsto_CL_conc_five μ hpos hcont hα hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  have hB := tendsto_d_upper_chungLu_five μ hpos hα hrv
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_good_of_kernel hpos hcont hrv hlow hk_top hk_rate chungLuKernel hC hB)
  filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1,
    eventually_k_lt_n_of_log_rate hrv.1 hk_log] with n hn hk1 hkn p ⟨⟨hpS, hpC⟩, ⟨hpB, hpL⟩⟩
  exact gt_tail_of_events hn hk1 hkn hpS hpC hpB hpL

/-- Combined high-probability event for the ordered Norros-Reittu model: simultaneously for all
`i < k(n)`, the `(i + 1)`-st decreasing degree order statistic equals `D_i(n)`,
`|D_i(n) - W_{(i)}(n)| < √(5 log(n) W_{(i)}(n))`, `W_{(i)}(n) > 5 log n`, and consecutive weight
spacings satisfy `W_{(i)}(n) - W_{(i + 1)}(n) > 2 √(5 log(n) W_{(i)}(n))`. -/
theorem tendsto_aligned_and_deg_conc_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n →
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
        5 * Real.log n < decreasingOrderStat n p.1 i ∧
        ∀ hi : i.val + 1 < n,
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩})
      atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := lem_d_conc hpos hcont hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  have hB := tendsto_d_upper_norrosReittu μ hpos
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_good_of_kernel hpos hcont hrv hlow hk_top hk_rate norrosReittuKernel hC hB)
  filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1,
    eventually_k_lt_n_of_log_rate hrv.1 hk_log] with
    n hn hk1 hkn p ⟨⟨hpS, hpC⟩, ⟨hpB, hpL⟩⟩ i hi
  have hanti := strictAntiOn_of_repel_and_conc hn hpS hpC
  have hgt := gt_tail_of_events hn hk1 hkn hpS hpC hpB hpL
  refine ⟨decreasingOrderStat_real_eq_of_strictAntiOn_of_gt hkn.le (adjDegree n p.2) hanti
    (fun _ ↦ hgt (by omega)) i hi, hpC i hi, ?_, hpS i hi⟩
  exact (hpL hkn).trans_le (decreasingOrderStat_antitone n p.1 (Fin.mk_le_mk.mpr hi.le))

/-- Combined high-probability event for the ordered Chung-Lu model (`α > 2`): simultaneously for
all `i < k(n)`, the `(i + 1)`-st decreasing degree order statistic equals `D_i(n)`,
`|D_i(n) - W_{(i)}(n)| < √(5 log(n) W_{(i)}(n))`, `W_{(i)}(n) > 5 log n`, and consecutive weight
spacings satisfy `W_{(i)}(n) - W_{(i + 1)}(n) > 2 √(5 log(n) W_{(i)}(n))`. -/
theorem tendsto_aligned_and_deg_conc_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n →
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
        5 * Real.log n < decreasingOrderStat n p.1 i ∧
        ∀ hi : i.val + 1 < n,
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩})
      atTop (𝓝 1) := by
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  have hC := tendsto_CL_conc_five μ hpos hcont hα hrv hlow (hk_top.eventually_ge_atTop 1) hk_log
  have hB := tendsto_d_upper_chungLu_five μ hpos hα hrv
  refine tendsto_real_one_of_eventually_subset ?_
    (tendsto_joint_good_of_kernel hpos hcont hrv hlow hk_top hk_rate chungLuKernel hC hB)
  filter_upwards [eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1,
    eventually_k_lt_n_of_log_rate hrv.1 hk_log] with
    n hn hk1 hkn p ⟨⟨hpS, hpC⟩, ⟨hpB, hpL⟩⟩ i hi
  have hanti := strictAntiOn_of_repel_and_conc hn hpS hpC
  have hgt := gt_tail_of_events hn hk1 hkn hpS hpC hpB hpL
  refine ⟨decreasingOrderStat_real_eq_of_strictAntiOn_of_gt hkn.le (adjDegree n p.2) hanti
    (fun _ ↦ hgt (by omega)) i hi, hpC i hi, ?_, hpS i hi⟩
  exact (hpL hkn).trans_le (decreasingOrderStat_antitone n p.1 (Fin.mk_le_mk.mpr hi.le))

/-- **Theorem 1 (Norros-Reittu, `\label{thm:order}`)**: under regular variation (`\eqref{eq:rv}`)
with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the top `k(n)` degree ranks align with `(1, 2, ..., k(n))`
with probability tending to `1` under the ordered Norros-Reittu model. -/
theorem thm_order_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | IsAlignedUpperDegrees n (k n) (adjDegree n p.2)}) atTop (𝓝 1) := by
  have hinter := tendsto_real_inter_one
    (Eventually.of_forall fun n ↦ measurableSet_strictAntiOn_deg k n)
    (Eventually.of_forall fun n ↦ measurableSet_gt_tail_deg k n)
    (thm_CS_norrosReittu hpos hcont hrv hlow hk_top hk_rate)
    (lem_M_norrosReittu hpos hcont hrv hlow hk_top hk_rate)
  refine tendsto_real_one_of_eventually_subset ?_ hinter
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  filter_upwards [eventually_k_lt_n_of_log_rate hrv.1 hk_log] with n hkn p ⟨hanti, hgt⟩
  exact isAlignedUpperDegrees_of_strictAntiOn_of_gt hkn.le (adjDegree n p.2) hanti
    (fun _ ↦ hgt (by omega))

/-- **Theorem 1 (Chung-Lu, `\label{thm:order}`)**: under regular variation (`\eqref{eq:rv}`) with
`α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the top `k(n)` degree ranks align with `(1, 2, ..., k(n))`
with probability tending to `1` under the ordered Chung-Lu model. -/
theorem thm_order_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | IsAlignedUpperDegrees n (k n) (adjDegree n p.2)}) atTop (𝓝 1) := by
  have hinter := tendsto_real_inter_one
    (Eventually.of_forall fun n ↦ measurableSet_strictAntiOn_deg k n)
    (Eventually.of_forall fun n ↦ measurableSet_gt_tail_deg k n)
    (thm_CS_chungLu hpos hcont hα hrv hlow hk_top hk_rate)
    (lem_M_chungLu hpos hcont hα hrv hlow hk_top hk_rate)
  refine tendsto_real_one_of_eventually_subset ?_ hinter
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hrv.1 hk_rate
  filter_upwards [eventually_k_lt_n_of_log_rate hrv.1 hk_log] with n hkn p ⟨hanti, hgt⟩
  exact isAlignedUpperDegrees_of_strictAntiOn_of_gt hkn.le (adjDegree n p.2) hanti
    (fun _ ↦ hgt (by omega))

end MainTheorems

end Papers.arxiv_2410_22703
