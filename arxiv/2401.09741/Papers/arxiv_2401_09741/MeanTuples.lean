module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v1,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.WeakMeanEquicontinuity
public import Papers.arxiv_2401_09741.AlmostWeakMeanEquicontinuity
public import Papers.arxiv_2401_09741.FunctionEquicontinuity
import PaperLib.Analysis.ErgodicDualityPrinciple.ErgodicOptimization
import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean Tuples, Weak $\overline{F}$-Sensitivity in the Mean, and Minimal Triviality

Formalization of Section 6 (`main.tex`, lines 872–1230) and
Remark 4.6 (`main.tex`, lines 579–580) of Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean
equicontinuity and strong mean sensitivity"*, `arXiv:2401.09741v1`: exceedance-density lemma (6.1),
tuple inclusions (6.3, 6.5 backward), weak $\overline{F}$-sensitivity in the mean and weak mean
equicontinuity equivalence (6.7, 6.8, Remark 4.6, 6.10 backward, 6.11 forward), and minimal/factor
tuple results (6.12, 6.13, 6.14, 6.15(1)–(2), 6.16(1)). False converses/lifts of 6.3, 6.5, 6.10,
6.11, and 6.16(2) are separately refuted in `DensityEquicontinuity.lean`.
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma continuous_finset_sum_real' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simpa only [Finset.sum_insert hi, zero_add] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma div_nat_le_one {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) (n : ℕ) : (f n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (hf n))

private lemma isBoundedUnder_div_nat {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, div_nat_le_one hf⟩

private lemma isCoboundedUnder_le_div_nat (f : ℕ → ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity)

private lemma weakMeanStep_le_supWeakMeanStep_of_compact {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (n : ℕ) (x y : X) :
    weakMeanStep T n x y ≤ supWeakMeanStep T x y := by
  have hbd : BddAbove (Set.range fun k : ℕ ↦ weakMeanStep T (k + 1) x y) :=
    ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨k, rfl⟩; exact weakMeanStep_le_diam T _ x y⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [weakMeanStep_zero, supWeakMeanStep_def]
    exact (weakMeanStep_nonneg T 1 x y).trans (le_ciSup hbd 0)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [supWeakMeanStep_def]; exact le_ciSup hbd k

private lemma permHitCount_le_card {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X)
    (σ : Equiv.Perm (Fin n)) {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ i, p i ↔ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂) :
    permHitCount T n U₁ U₂ y₁ y₂ ≤ (Finset.univ.filter p).card := by
  rw [permHitCount_def]
  exact (Finset.inf'_le _ (Finset.mem_univ σ)).trans_eq (congrArg Finset.card
    (Finset.ext fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp]))

private lemma permHitCount_mul_le_weakMeanStep {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (n : ℕ) {x₁ x₂ : X} {r : ℝ} (hr : 4 * r ≤ dist x₁ x₂) (hr0 : 0 ≤ r) (y₁ y₂ : X) :
    2 * r * ((permHitCount T n (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ : ℝ) / (n : ℝ)) ≤
      weakMeanStep T n y₁ y₂ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [weakMeanStep_zero]
  rw [weakMeanStep_def, permDistSum_def, mul_div_assoc',
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn), Finset.le_inf'_iff]; intro σ _
  let F := Finset.univ.filter fun i : Fin n ↦
    T^[i.1 + 1] y₁ ∈ Metric.ball x₁ r ∧ T^[(σ i).1 + 1] y₂ ∈ Metric.ball x₂ r
  have hterm : ∀ i ∈ F, 2 * r ≤ dist (T^[i.1 + 1] y₁) (T^[(σ i).1 + 1] y₂) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    rw [Metric.mem_ball, dist_comm] at h1; rw [Metric.mem_ball] at h2
    linarith [dist_triangle4 x₁ (T^[i.1 + 1] y₁) (T^[(σ i).1 + 1] y₂) x₂]
  calc (2 * r) * (permHitCount T n (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ : ℝ)
      ≤ (2 * r) * (F.card : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (permHitCount_le_card _ _ _ _ _ _ σ fun _ ↦ .rfl)) (by linarith)
    _ = ∑ _ ∈ F, (2 * r) := by simp [mul_comm]
    _ ≤ ∑ i ∈ F, dist (T^[i.1 + 1] y₁) (T^[(σ i).1 + 1] y₂) := Finset.sum_le_sum hterm
    _ ≤ ∑ i : Fin n, dist (T^[i.1 + 1] y₁) (T^[(σ i).1 + 1] y₂) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg

private lemma card_filter_add_ge_le' {n r : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card ≤ r :=
  (Finset.card_le_card_of_injOn Fin.val (t := Finset.Ico (n - r) n)
    (fun i hi ↦ Finset.mem_Ico.mpr
      ⟨by simp only [Finset.mem_coe, Finset.mem_filter] at hi; omega, i.2⟩)
    fun _ _ _ _ h ↦ Fin.ext h).trans (by rw [Nat.card_Ico]; omega)

private lemma weakMeanStep_shift_sub_le' {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (n k : ℕ) (x y : X) :
    weakMeanStep T n x y ≤ weakMeanStep T n (T^[k] x) (T^[k] y) +
      2 * (k : ℝ) * Metric.diam (Set.univ : Set X) / (n : ℝ) := by
  let M := Metric.diam (Set.univ : Set X); have hM : 0 ≤ M := Metric.diam_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [weakMeanStep_zero]
  rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  let _ : NeZero n := ⟨hn.ne'⟩
  let ck : Equiv.Perm (Fin n) := Equiv.addRight ⟨k % n, Nat.mod_lt k hn⟩
  have hperm_inv : permDistSum dist (fun i : Fin n ↦ T^[i.1 + 1] x)
      (fun i : Fin n ↦ T^[i.1 + 1] y) = permDistSum dist (fun i : Fin n ↦ T^[(ck i).1 + 1] x)
      (fun i : Fin n ↦ T^[(ck i).1 + 1] y) := by
    rw [permDistSum_def, permDistSum_def]
    refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ ?_) (Finset.le_inf' _ _ fun σ _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (ck⁻¹.trans (σ.trans ck)))).trans_eq
        (Fintype.sum_equiv ck _ _ fun i ↦ by simp).symm
    · exact (Finset.inf'_le _ (Finset.mem_univ (ck.trans (σ.trans ck⁻¹)))).trans_eq
        (Fintype.sum_equiv ck⁻¹ _ _ fun i ↦ by simp).symm
  rw [hperm_inv, permDistSum_def, permDistSum_def]
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y))
  rw [hσ]; refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
  have hit (a : Fin n) (ha : a.1 + k < n) (z : X) : T^[a.1 + 1] (T^[k] z) = T^[(ck a).1 + 1] z := by
    have hca : (ck a).1 = a.1 + k := by simp [ck, Fin.val_add,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) ha), Nat.mod_eq_of_lt ha]
    rw [← Function.iterate_add_apply, hca, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
  have hterm (i : Fin n) : dist (T^[(ck i).1 + 1] x) (T^[(ck (σ i)).1 + 1] y) ≤
      dist (T^[i.1 + 1] (T^[k] x)) (T^[(σ i).1 + 1] (T^[k] y)) +
        (if i.1 + k < n then (0 : ℝ) else M) + (if (σ i).1 + k < n then (0 : ℝ) else M) := by
    by_cases hi : i.1 + k < n <;> by_cases hj : (σ i).1 + k < n
    · simp only [hi, ↓reduceIte, hj, add_zero, hit i hi x, hit (σ i) hj y, le_refl]
    all_goals
      simp only [hi, ↓reduceIte, hj, add_zero]
      linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ (T^[(ck i).1 + 1] x)) (Set.mem_univ (T^[(ck (σ i)).1 + 1] y)),
        dist_nonneg (x := T^[i.1 + 1] (T^[k] x)) (y := T^[(σ i).1 + 1] (T^[k] y))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hr_bad : (∑ i : Fin n, if i.1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M := by
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le') hM
  have hs_bad : (∑ i : Fin n, if (σ i).1 + k < n then (0 : ℝ) else M) ≤ (k : ℝ) * M :=
    (Fintype.sum_equiv σ _ (fun i ↦ if i.1 + k < n then (0 : ℝ) else M) fun _ ↦ rfl).symm ▸ hr_bad
  linarith

private lemma exists_perm_card_ne_le {M N : ℕ} (p q : Fin M → Fin N) :
    ∃ σ : Equiv.Perm (Fin M),
      (Finset.univ.filter fun i : Fin M ↦ p i ≠ q (σ i)).card ≤ M - ∑ j : Fin N, min
        (Finset.univ.filter fun i : Fin M ↦ p i = j).card
        (Finset.univ.filter fun i : Fin M ↦ q i = j).card := by
  classical
  let A (j : Fin N) := Finset.univ.filter fun i : Fin M ↦ p i = j
  let B (j : Fin N) := Finset.univ.filter fun i : Fin M ↦ q i = j
  let m (j : Fin N) := min (A j).card (B j).card
  choose A' hA'sub hA'card using fun j ↦
    Finset.exists_subset_card_eq (min_le_left (A j).card (B j).card)
  choose B' hB'sub hB'card using fun j ↦
    Finset.exists_subset_card_eq (min_le_right (A j).card (B j).card)
  let S : Finset (Fin M) := Finset.univ.biUnion A'
  let T' : Finset (Fin M) := Finset.univ.biUnion B'
  have hfib (r : Fin M → Fin N) (C : Fin N → Finset (Fin M))
      (hsub : ∀ j, C j ⊆ Finset.univ.filter fun i ↦ r i = j) (hc : ∀ j, (C j).card = m j) :
      (Finset.univ.biUnion C).card = ∑ j : Fin N, m j :=
    (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ hne
      (((Finset.mem_filter.mp (hsub j₁ h1)).2).symm.trans
        (Finset.mem_filter.mp (hsub j₂ h2)).2)).trans (Finset.sum_congr rfl fun j _ ↦ hc j)
  have hS_card : S.card = ∑ j : Fin N, m j := hfib p A' hA'sub hA'card
  have hT'_card : T'.card = ∑ j : Fin N, m j := hfib q B' hB'sub hB'card
  let e (j : Fin N) : A' j ≃ B' j := Finset.equivOfCardEq (by rw [hA'card, hB'card])
  have hS_mem {i : Fin M} (hi : i ∈ S) : i ∈ A' (p i) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi; rwa [(Finset.mem_filter.mp (hA'sub j hj)).2]
  let eOut : (Finset.univ \ S : Finset (Fin M)) ≃ (Finset.univ \ T' : Finset (Fin M)) :=
    Finset.equivOfCardEq (by simp only [Finset.card_sdiff, Finset.inter_univ, hS_card, hT'_card])
  let toFun (i : Fin M) : Fin M := if hi : i ∈ S then (e (p i) ⟨i, hS_mem hi⟩).1
    else (eOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hto_in {i : Fin M} (hi : i ∈ S) :
      toFun i ∈ B' (p i) ∧ toFun i ∈ T' ∧ q (toFun i) = p i := by
    have hB : toFun i ∈ B' (p i) := by simp [toFun, hi]
    exact ⟨hB, Finset.mem_biUnion.mpr ⟨p i, Finset.mem_univ _, hB⟩,
      (Finset.mem_filter.mp (hB'sub (p i) hB)).2⟩
  have hto_out {i : Fin M} (hi : i ∉ S) : toFun i ∉ T' := by
    simpa [toFun, hi] using (Finset.mem_sdiff.mp (eOut _).2).2
  have hinj : Function.Injective toFun := fun i₁ i₂ heq ↦ by
    by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
    · have hp : p i₁ = p i₂ := (hto_in h1).2.2.symm.trans (heq ▸ (hto_in h2).2.2)
      have hval : ∀ {j₁ j₂ : Fin N} (_ : j₁ = j₂) (u : A' j₁) (v : A' j₂),
          (e j₁ u).1 = (e j₂ v).1 → u.1 = v.1 := by
        rintro _ _ rfl u v huv; exact congrArg Subtype.val ((e _).injective (Subtype.ext huv))
      exact hval hp ⟨i₁, hS_mem h1⟩ ⟨i₂, hS_mem h2⟩ (by simpa [toFun, h1, h2] using heq)
    · exact False.elim (hto_out h2 (heq ▸ (hto_in h1).2.1))
    · exact False.elim (hto_out h1 (heq.symm ▸ (hto_in h2).2.1))
    · have heq' : (eOut ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩).1 =
          (eOut ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩).1 := by
        simpa [toFun, h1, h2] using heq
      exact congrArg Subtype.val (eOut.injective (Subtype.ext heq'))
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), ?_⟩
  have hsub : Finset.univ.filter (fun i : Fin M ↦ p i ≠ q (toFun i)) ⊆ Finset.univ \ S :=
    fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦
      (Finset.mem_filter.mp hi).2 (hto_in hiS).2.2.symm⟩
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card])

private lemma frontier_sdiff_subset' {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t :=
  Set.sdiff_eq s t ▸ (frontier_inter_subset s tᶜ).trans (by simp [frontier_compl])

private lemma frontier_finset_biUnion_subset' {X ι : Type*} [TopologicalSpace X] (I : Finset ι)
    (f : ι → Set X) : frontier (⋃ i ∈ I, f i) ⊆ ⋃ i ∈ I, frontier (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    simp_rw [Finset.set_biUnion_insert]
    exact (frontier_union_subset _ _).trans (Set.union_subset
      (Set.inter_subset_left.trans Set.subset_union_left)
      ((Set.inter_subset_right.trans ih).trans Set.subset_union_right))

private lemma occupationProbMeasure_real_apply {X : Type*} [MeasurableSpace X]
    (f : ℕ → X) {m : ℕ} (hm : 1 ≤ m)
    {S : Set X} (hS : MeasurableSet S) {p : Fin m → Prop} [DecidablePred p]
    (hp : ∀ i : Fin m, p i ↔ f i.1 ∈ S) :
    (occupationProbMeasure f (m - 1) : Measure X).real S =
      ((Finset.univ.filter p).card : ℝ) / (m : ℝ) := by
  rw [coe_occupationProbMeasure, Nat.sub_add_cancel hm, Measure.real,
    occupationMeasure_apply _ _ hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range]
  have hind (t : Fin m) : S.indicator (1 : X → ℝ≥0∞) (f t.1) =
      if t ∈ Finset.univ.filter p then (1 : ℝ≥0∞) else 0 := by
    by_cases ht : p t
    · simp [Set.indicator_of_mem ((hp t).mp ht), ht]
    · simp [Set.indicator_of_notMem (mt (hp t).mpr ht), ht]
  simp_rw [hind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ENNReal.toReal_natCast]

private lemma permHitCount_pos_measure_add_ge_one {X : Type*} [MeasurableSpace X]
    {T : X → X} {m : ℕ} (hm : 1 ≤ m)
    {U₁ U₂ : Set X} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) {y₁ y₂ : X}
    (hpos : 0 < permHitCount T m U₁ U₂ y₁ y₂) :
    (1 : ℝ) ≤ (occupationProbMeasure (fun t ↦ T^[t + 1] y₁) (m - 1) : Measure X).real U₁ +
      (occupationProbMeasure (fun t ↦ T^[t + 1] y₂) (m - 1) : Measure X).real U₂ := by
  classical
  rw [permHitCount_eq_sub] at hpos
  have hcard (y : X) (U : Set X) :
      (@Finset.filter (Fin m) (fun i ↦ T^[i.1 + 1] y ∈ U) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun i : Fin m ↦ T^[i.1 + 1] y ∈ U).card :=
    congrArg Finset.card (Finset.ext fun _ ↦ by simp only [Finset.mem_filter])
  rw [hcard y₁ U₁, hcard y₂ U₂] at hpos
  rw [occupationProbMeasure_real_apply _ hm hU₁ (p := fun i : Fin m ↦ T^[i.1 + 1] y₁ ∈ U₁)
      (fun _ ↦ .rfl),
    occupationProbMeasure_real_apply _ hm hU₂ (p := fun i : Fin m ↦ T^[i.1 + 1] y₂ ∈ U₂)
      (fun _ ↦ .rfl), ← add_div, one_le_div (Nat.cast_pos.mpr hm)]
  exact_mod_cast (by omega : m ≤ _ + _)

private lemma closed_sum_ge_one_of_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    {F₁ F₂ : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hsum : ∀ᶠ j in atTop,
      (1 : ℝ) ≤ (μs j : Measure X).real F₁ + (νs j : Measure X).real F₂) :
    (1 : ℝ) ≤ (μ : Measure X).real F₁ + (ν : Measure X).real F₂ := by
  have hlim (ρs : ℕ → ProbabilityMeasure X) (ρ : ProbabilityMeasure X)
      (hρ : Tendsto ρs atTop (𝓝 ρ)) (F : Set X) (hF : IsClosed F)
      (r' : ℝ) (hr' : (ρ : Measure X).real F < r') :
      ∀ᶠ j in atTop, (ρs j : Measure X).real F < r' := by
    have hlt_enn : (ρ : Measure X) F < ENNReal.ofReal r' := by
      rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (measureReal_nonneg.trans_lt hr').le]
    exact (eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF).trans_lt hlt_enn)
      (isBoundedUnder_of ⟨1, fun _ ↦ prob_le_one⟩)).mono fun _ hj ↦
        ENNReal.toReal_lt_of_lt_ofReal hj
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨j, _, _, _⟩ := (hsum.and
    ((hlim _ μ hμ _ hF₁ ((μ : Measure X).real F₁ + ε / 2) (by linarith)).and
    (hlim _ ν hν _ hF₂ ((ν : Measure X).real F₂ + ε / 2) (by linarith)))).exists
  linarith

private lemma mem_invariantProbMeasures_of_tendsto_occupationProbMeasure {X : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {m : ℕ → ℕ} (hm : ∀ k : ℕ, k + 1 ≤ m k) (y : ℕ → X)
    {μ : ProbabilityMeasure X}
    (hlim : Tendsto (fun k : ℕ ↦ occupationProbMeasure (fun t ↦ T^[t + 1] (y k)) (m k - 1))
      atTop (𝓝 μ)) : μ ∈ Dynamics.invariantProbMeasures T := by
  rw [Dynamics.mem_invariantProbMeasures_iff_forall_integral_eq hT]; intro g
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (g.compContinuous ⟨T, hT⟩)
  have hdiff : Tendsto (fun k : ℕ ↦
      ∫ x, g (T x) ∂(occupationProbMeasure (fun t ↦ T^[t + 1] (y k)) (m k - 1) : Measure X) -
      ∫ x, g x ∂(occupationProbMeasure (fun t ↦ T^[t + 1] (y k)) (m k - 1) : Measure X))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖g‖ / ε); refine ⟨N, fun k hk ↦ ?_⟩
    have hmk_pos : 1 ≤ m k := (Nat.succ_le_succ (Nat.zero_le k)).trans (hm k)
    have hmk_real : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk_pos
    have hint (h : X →ᵇ ℝ) : ∫ x, h x ∂(occupationProbMeasure (fun t ↦ T^[t + 1] (y k))
        (m k - 1) : Measure X) = (m k : ℝ)⁻¹ * ∑ t ∈ Finset.range (m k), h (T^[t + 1] (y k)) := by
      rw [coe_occupationProbMeasure, Nat.sub_add_cancel hmk_pos,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ h.continuous.stronglyMeasurable]
    have h_int1 := hint g
    have h_int2 : ∫ x, g (T x) ∂(occupationProbMeasure (fun t ↦ T^[t + 1] (y k))
        (m k - 1) : Measure X) = (m k : ℝ)⁻¹ * ∑ t ∈ Finset.range (m k), g (T^[t + 2] (y k)) :=
      (hint (g.compContinuous ⟨T, hT⟩)).trans (congrArg ((m k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl
        fun t _ ↦ congrArg g (Function.iterate_succ_apply' T (t + 1) (y k)).symm))
    rw [Real.dist_eq, sub_zero, h_int1, h_int2, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun t ↦ g (T^[t + 1] (y k))) (m k),
      abs_mul, abs_inv, abs_of_pos hmk_real, inv_mul_eq_div]
    refine ((div_le_div_of_nonneg_right (abs_sub _ _) hmk_real.le).trans_lt ?_)
    have hbd : |g (T^[m k + 1] (y k))| + |g (T^[1] (y k))| ≤ 2 * ‖g‖ := by
      linarith [Real.norm_eq_abs (g (T^[m k + 1] (y k))) ▸ g.norm_coe_le_norm (T^[m k + 1] (y k)),
        Real.norm_eq_abs (g (T^[1] (y k))) ▸ g.norm_coe_le_norm (T^[1] (y k))]
    have hm_gt : (N : ℝ) < (m k : ℝ) :=
      Nat.cast_lt.mpr (hk.trans_lt ((Nat.lt_succ_self k).trans_le (hm k)))
    rw [div_lt_iff₀ hmk_real]
    nlinarith [(div_lt_iff₀ hε).mp hN, norm_nonneg g, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact sub_eq_zero.mp (tendsto_nhds_unique (h2.sub h1) hdiff)

end Helpers

/-! ### Lemma 6.1 and Valid Tuple Implications (Theorems 6.3 and 6.5 backward) -/

section Lemma6_1AndTupleInclusions

/-- Lemma 6.1: on a compact pseudometric space, $(X, T)$ is strong mean sensitive if and only if
there exists $\eta > 0$ such that every nonempty open $U \subseteq X$ contains $x_1, x_2 \in U$ with
$\limsup_{n \to \infty} \frac{1}{n} \mathrm{permExceedCount}_n(\eta, x_1, x_2) > \eta$. -/
theorem isStrongMeanSensitive_iff_limsup_permExceedCount {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} :
    IsStrongMeanSensitive T ↔
      ∃ η > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x₁ ∈ U, ∃ x₂ ∈ U,
        η < limsup (fun n : ℕ ↦ (permExceedCount T n η x₁ x₂ : ℝ) / (n : ℝ)) atTop := by
  rw [isStrongMeanSensitive_iff]; constructor
  · rintro ⟨δ, hδ, hball⟩
    let D := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
    let η : ℝ := δ / (2 * (D + 1)); have hη : 0 < η := by positivity
    refine ⟨η, hη, fun U hU ⟨x, hxU⟩ ↦ ?_⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨y, hy_ball, hy_gt⟩ := hball x ε hε
    refine ⟨x, hxU, y, hsub hy_ball, ?_⟩
    by_contra hle; push Not at hle
    let r : ℝ := η + δ / (4 * (D + 1)); have hr : η < r := lt_add_of_pos_right η (by positivity)
    have hev : ∀ᶠ n in atTop, weakMeanStep T n x y ≤ D * r + η :=
      (eventually_lt_of_limsup_lt (hle.trans_lt hr)
        (isBoundedUnder_div_nat (fun n ↦ permExceedCount_le_n T n η x y))).mono fun n hn ↦
          (weakMeanStep_le_diam_mul_permExceedCount T n hη.le x y).trans (by dsimp only [D]; gcongr)
    have hup : upperWeakMeanDist T x y ≤ D * r + η :=
      upperWeakMeanDist_def T x y ▸ limsup_le_of_le (isCoboundedUnder_le_weakMeanStep T x y) hev
    have hbound : D * r + η ≤ 3 * δ / 4 := by
      have hD1 : (0 : ℝ) < D + 1 := by linarith
      have h1 : (D + 1) * η = δ / 2 := by dsimp [η]; field_simp [hD1.ne']
      have h2 : D * (δ / (4 * (D + 1))) ≤ δ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
      linarith [show D * r + η = (D + 1) * η + D * (δ / (4 * (D + 1))) from by dsimp [r]; ring]
    linarith
  · rintro ⟨η, hη, hU⟩
    refine ⟨η ^ 2 / 3, by positivity, fun x ε hε ↦ ?_⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hlim⟩ :=
      hU (Metric.ball x ε) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
    have hup_ge : η ^ 2 ≤ upperWeakMeanDist T x₁ x₂ := by
      by_contra hlt; push Not at hlt
      have hev : ∀ᶠ n in atTop, (permExceedCount T n η x₁ x₂ : ℝ) / (n : ℝ) < η :=
        (eventually_lt_of_limsup_lt (upperWeakMeanDist_def T x₁ x₂ ▸ hlt)
          (isBoundedUnder_weakMeanStep T x₁ x₂)).mono fun n hn ↦ by
            nlinarith [(permExceedCount_mul_le_weakMeanStep T n hη.le x₁ x₂).trans_lt hn, sq η]
      exact hlim.not_ge (limsup_le_of_le (isCoboundedUnder_le_div_nat _)
        (hev.mono fun _ h ↦ h.le))
    have htri := upperWeakMeanDist_triangle T x₁ x x₂; rw [upperWeakMeanDist_comm T x₁ x] at htri
    by_cases h1 : η ^ 2 / 3 < upperWeakMeanDist T x x₁
    · exact ⟨x₁, hx₁, h1⟩
    · refine ⟨x₂, hx₂, ?_⟩; push Not at h1; linarith [sq_pos_of_pos hη]

/-- Every $\overline{F}$-mean sensitive tuple is an $\overline{F}$-sensitive in the mean tuple:
$MS_{\overline{F}}(X, T) \subseteq SM_{\overline{F}}(X, T)$. -/
theorem fMeanSensitiveTuples_subset_fSensitiveInMeanTuples {X : Type*} [PseudoMetricSpace X]
    (T : X → X) : fMeanSensitiveTuples T ⊆ fSensitiveInMeanTuples T := by
  rintro ⟨x₁, x₂⟩ hx
  simp only [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff] at hx
  simp only [mem_fSensitiveInMeanTuples_iff, isFSensitiveInMeanTuple_iff]
  refine ⟨hx.1, fun ε hε ↦ ?_⟩; obtain ⟨c, hc, hU⟩ := hx.2 ε hε
  refine ⟨c, hc, fun U hUo hUne ↦ ?_⟩; obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hU U hUo hUne
  obtain ⟨m, hm1, hm_gt⟩ :=
    frequently_atTop.mp (frequently_lt_of_lt_limsup (isCoboundedUnder_le_div_nat _) hlim) 1
  exact ⟨m, hm1, y₁, hy₁, y₂, hy₂, hm_gt⟩

/-- Every $\overline{F}$-sensitive in the mean tuple is a weakly $\overline{F}$-sensitive in the
mean tuple: $SM_{\overline{F}}(X, T) \subseteq WSM_{\overline{F}}(X, T)$. -/
theorem fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples {X : Type*}
    [PseudoMetricSpace X] (T : X → X) :
    fSensitiveInMeanTuples T ⊆ weaklyFSensitiveInMeanTuples T := by
  rintro ⟨x₁, x₂⟩ hx
  simp only [mem_fSensitiveInMeanTuples_iff, isFSensitiveInMeanTuple_iff] at hx
  simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff]
  refine ⟨hx.1, fun ε hε ↦ ?_⟩; obtain ⟨c, hc, hU⟩ := hx.2 ε hε
  refine ⟨c, hc, fun τ hτ ↦ ?_⟩
  obtain ⟨m, hm, y₁, hy₁, y₂, hy₂, hgt⟩ :=
    hU (Metric.ball x₁ (τ / 2)) Metric.isOpen_ball ⟨x₁, Metric.mem_ball_self (half_pos hτ)⟩
  rw [Metric.mem_ball] at hy₁ hy₂
  exact ⟨m, hm, y₁, y₂, (dist_triangle y₁ x₁ y₂).trans_lt (by rw [dist_comm x₁ y₂]; linarith), hgt⟩

/-- Theorem 6.3 (backward direction): on a compact metric space, admitting an $\overline{F}$-mean
sensitive tuple implies strong mean sensitivity. -/
theorem isStrongMeanSensitive_of_nonempty_fMeanSensitiveTuples {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hne : (fMeanSensitiveTuples T).Nonempty) :
    IsStrongMeanSensitive T := by
  obtain ⟨⟨x₁, x₂⟩, hmem⟩ := hne
  simp only [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff] at hmem
  let r := dist x₁ x₂ / 4; have hr : 0 < r := div_pos (dist_pos.mpr hmem.1) (by norm_num)
  obtain ⟨c, hc, hU⟩ := hmem.2 r hr; rw [isStrongMeanSensitive_iff]
  refine ⟨r * c / 2, by positivity, fun x ε hε ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hU (Metric.ball x ε) Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self hε⟩
  have hfreq := frequently_lt_of_lt_limsup (isCoboundedUnder_le_div_nat _) hlim
  have hup : 2 * r * c ≤ upperWeakMeanDist T y₁ y₂ :=
    upperWeakMeanDist_def T y₁ y₂ ▸ le_limsup_of_frequently_le (hfreq.mono fun n hn ↦
      (mul_le_mul_of_nonneg_left hn.le (by positivity)).trans
        (permHitCount_mul_le_weakMeanStep T n (by dsimp [r]; linarith) hr.le y₁ y₂))
      (isBoundedUnder_weakMeanStep T y₁ y₂)
  have htri := upperWeakMeanDist_triangle T y₁ x y₂; rw [upperWeakMeanDist_comm T y₁ x] at htri
  by_cases h1 : r * c / 2 < upperWeakMeanDist T x y₁
  · exact ⟨y₁, hy₁, h1⟩
  · refine ⟨y₂, hy₂, ?_⟩; push Not at h1; linarith [mul_pos hr hc]

/-- Theorem 6.5 (backward direction): on a metric space, admitting an $\overline{F}$-sensitive in
the mean tuple implies strong sensitivity in the mean. -/
theorem isStrongSensitiveInMean_of_nonempty_fSensitiveInMeanTuples {X : Type*} [MetricSpace X]
    {T : X → X} (hne : (fSensitiveInMeanTuples T).Nonempty) : IsStrongSensitiveInMean T := by
  obtain ⟨⟨x₁, x₂⟩, hmem⟩ := hne
  simp only [mem_fSensitiveInMeanTuples_iff, isFSensitiveInMeanTuple_iff] at hmem
  let r := dist x₁ x₂ / 4; have hr : 0 < r := div_pos (dist_pos.mpr hmem.1) (by norm_num)
  obtain ⟨c, hc, hU⟩ := hmem.2 r hr; rw [isStrongSensitiveInMean_iff]
  refine ⟨r * c, mul_pos hr hc, fun x ε hε ↦ ?_⟩
  obtain ⟨m, hm, y₁, hy₁, y₂, hy₂, hgt⟩ := hU (Metric.ball x ε) Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self hε⟩
  have hstep : 2 * r * c < weakMeanStep T m y₁ y₂ :=
    (mul_lt_mul_of_pos_left hgt (by positivity)).trans_le
      (permHitCount_mul_le_weakMeanStep T m (by dsimp [r]; linarith) hr.le y₁ y₂)
  have htri := weakMeanStep_triangle T m y₁ x y₂; rw [weakMeanStep_comm T m y₁ x] at htri
  by_cases h1 : r * c < weakMeanStep T m x y₁
  · exact ⟨m, hm, y₁, hy₁, h1⟩
  · refine ⟨m, hm, y₂, hy₂, ?_⟩; push Not at h1; linarith

end Lemma6_1AndTupleInclusions

/-! ### Lemma 6.7, Proposition 6.8, Remark 4.6, Theorem 6.10 backward, and Corollary 6.11 -/

section Lemma6_7AndProp6_8

/-- Lemma 6.7: on a compact pseudometric space, three equivalent characterizations of weak
$\overline{F}$-sensitivity in the mean for a continuous map $T$. -/
theorem isWeaklyFSensitiveInMean_tfae {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) :
    List.TFAE
      [IsWeaklyFSensitiveInMean T,
       ∃ δ > 0, ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N, ∃ x₁ x₂ : X,
         x₁ ≠ x₂ ∧ dist x₁ x₂ < ε ∧ δ < weakMeanStep T m x₁ x₂,
       ∃ δ > 0, ∃ (m : ℕ → ℕ) (x₁ x₂ : ℕ → X) (L : ℝ),
         (∀ ℓ : ℕ, 1 ≤ m ℓ ∧ x₁ ℓ ≠ x₂ ℓ ∧ dist (x₁ ℓ) (x₂ ℓ) < 1 / (ℓ + 1 : ℝ)) ∧
         Tendsto (fun ℓ ↦ weakMeanStep T (m ℓ) (x₁ ℓ) (x₂ ℓ)) atTop (𝓝 L) ∧ δ < L] := by
  tfae_have 1 → 2 := by
    intro h; rw [isWeaklyFSensitiveInMean_iff] at h; obtain ⟨δ, hδ, hstep⟩ := h
    refine ⟨δ, hδ, fun ε hε N ↦ ?_⟩
    choose η_fn hη_pos hη_dist using fun k : ℕ ↦ Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hT.iterate k)) δ hδ
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let η := min ε ((Finset.range (N + 1)).inf' hne η_fn)
    obtain ⟨m, hm1, x₁, x₂, hne12, hdist, hgt⟩ :=
      hstep η (lt_min hε ((Finset.lt_inf'_iff hne).mpr fun k _ ↦ hη_pos k))
    rcases le_or_gt N m with hNm | hmN
    · exact ⟨m, hNm, x₁, x₂, hne12, hdist.trans_le (min_le_left _ _), hgt⟩
    · exfalso
      have hlt_step : weakMeanStep T m x₁ x₂ < δ := by
        rw [weakMeanStep_def, permDistSum_def, div_lt_iff₀ (Nat.cast_pos.mpr hm1)]
        refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin m)))).trans_lt ?_
        have hsum : ∑ i : Fin m, dist (T^[i.1 + 1] x₁) (T^[i.1 + 1] x₂) < ∑ _ : Fin m, δ :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ fun i _ ↦
            hη_dist (i.1 + 1) ((hdist.trans_le (min_le_right _ _)).trans_le
              (Finset.inf'_le _ (Finset.mem_range.mpr (by omega))))
        simpa [mul_comm] using hsum
      exact hgt.not_ge hlt_step.le
  tfae_have 2 → 3 := by
    rintro ⟨δ, hδ, hstep⟩
    choose m hge y₁ y₂ hne hdist hgt using fun ℓ : ℕ ↦ hstep (1 / (ℓ + 1 : ℝ)) (by positivity) 1
    obtain ⟨L, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun ℓ ↦ ⟨weakMeanStep_nonneg T (m ℓ) (y₁ ℓ) (y₂ ℓ), weakMeanStep_le_diam T _ _ _⟩)
    have hL_ge : δ ≤ L := by
      by_contra hlt; push Not at hlt
      obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hlt)).exists; exact (hgt (φ k)).not_ge hk.le
    refine ⟨δ / 2, half_pos hδ, fun k ↦ m (φ k), fun k ↦ y₁ (φ k), fun k ↦ y₂ (φ k), L,
      fun k ↦ ⟨hge (φ k), hne (φ k), (hdist (φ k)).trans_le (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.succ_le_succ (hφ.id_le k)))⟩, hlim, by linarith⟩
  tfae_have 3 → 1 := by
    rintro ⟨δ, hδ, m, x₁, x₂, L, hprop, hlim, hδL⟩; rw [isWeaklyFSensitiveInMean_iff]
    refine ⟨δ, hδ, fun ε hε ↦ ?_⟩; obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hδL))
    let ℓ := max N₁ N₂
    exact ⟨m ℓ, (hprop ℓ).1, x₁ ℓ, x₂ ℓ, (hprop ℓ).2.1,
      (hprop ℓ).2.2.trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_left N₁ N₂))).trans_lt hN₁),
      hN₂ ℓ (le_max_right N₁ N₂)⟩
  tfae_finish

private lemma isWeaklyEquicontinuousInMean_of_not_isWeaklyFSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] {T : X → X} (hnot : ¬ IsWeaklyFSensitiveInMean T) :
    IsWeaklyEquicontinuousInMean T := by
  rw [isWeaklyFSensitiveInMean_iff] at hnot; push Not at hnot
  rw [isWeaklyEquicontinuousInMean_iff]; intro x; rw [isWeaklyEquicontinuousInMeanPt_iff]
  intro ε hε; obtain ⟨δ, hδ, hle⟩ := hnot (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩; rw [supWeakMeanStep_def]
  refine (ciSup_le fun n ↦ ?_).trans_lt (half_lt_self hε)
  by_cases hxy : x = y
  · subst hxy; rw [weakMeanStep_self]; exact (half_pos hε).le
  · exact hle (n + 1) (Nat.succ_pos n) x y hxy (by simpa [dist_comm] using Metric.mem_ball.mp hy)

private lemma isWeaklyMeanEquicontinuous_of_isWeaklyEquicontinuousInMean {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {T : X → X} (h : IsWeaklyEquicontinuousInMean T) :
    IsWeaklyMeanEquicontinuous T := by
  rw [isWeaklyEquicontinuousInMean_iff] at h; rw [isWeaklyMeanEquicontinuous_iff]; intro x
  rw [isWeaklyMeanEquicontinuousPt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (isWeaklyEquicontinuousInMeanPt_iff.mp (h x)) ε hε
  exact ⟨δ, hδ, fun y hy ↦ (upperWeakMeanDist_def T x y).symm ▸ (limsup_le_of_le
    (isCoboundedUnder_le_weakMeanStep T x y)
    (Eventually.of_forall fun n ↦ weakMeanStep_le_supWeakMeanStep_of_compact T n x y)).trans_lt
      (hball y hy)⟩

private lemma not_isWeaklyFSensitiveInMean_of_isWeaklyMeanEquicontinuous {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hWME : IsWeaklyMeanEquicontinuous T) : ¬ IsWeaklyFSensitiveInMean T := by
  classical
  intro hWSIM
  rcases isEmpty_or_nonempty X with hE | hNE
  · obtain ⟨_, _, hstep⟩ := isWeaklyFSensitiveInMean_iff.mp hWSIM
    obtain ⟨_, _, x₁, _⟩ := hstep 1 zero_lt_one; exact hE.false x₁
  have : Nonempty X := hNE; let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  obtain ⟨δ, hδ, hstep⟩ := ((isWeaklyFSensitiveInMean_tfae hT).out 1 2).mp hWSIM
  choose m hge x₁ x₂ _ hdist hwm using
    fun ℓ : ℕ ↦ hstep (1 / (ℓ + 1 : ℝ)) (by positivity) (ℓ + 1)
  obtain ⟨z, _, φ, hφ, hlim_u⟩ := isCompact_univ.tendsto_subseq (fun ℓ ↦ Set.mem_univ (x₁ ℓ))
  let u (k : ℕ) := x₁ (φ k); let v (k : ℕ) := x₂ (φ k); let M (k : ℕ) := m (φ k)
  have hM_ge (k : ℕ) : k + 1 ≤ M k := (Nat.succ_le_succ (hφ.id_le k)).trans (hge (φ k))
  have hlim_v : Tendsto v atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim_u ⊢
    have hdiff : Tendsto (fun k : ℕ ↦ dist (v k) (u k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun k ↦ by
          rw [dist_comm]; exact (hdist (φ k)).le.trans (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (hφ.id_le k)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        hdiff.add (show Tendsto (fun k : ℕ ↦ dist (u k) z) atTop (𝓝 0) from hlim_u))
      (fun _ ↦ dist_nonneg) (fun k ↦ dist_triangle (v k) (u k) z)
  have hUE_z := hWME.isUniquelyErgodic_closure_orbit hT z
  have := hUE_z.isProbabilityMeasure_uniqueErgodicMeasure
  let μ_z : ProbabilityMeasure X := ⟨hUE_z.uniqueErgodicMeasure.map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.aemeasurable).mpr inferInstance⟩
  have h_emp_conv : ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
      (∀ x : X, fStar (T x) = fStar x) ∧ fStar z = ∫ x, f x ∂(μ_z : Measure X) ∧
      TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x - fStar x) (fun _ ↦ 0) atTop := by
    intro f
    let fStarFun : X → ℝ := fun x ↦
      ∫ w : closure (Set.range fun n : ℕ ↦ T^[n] x),
        f w.1 ∂(hWME.isUniquelyErgodic_closure_orbit hT x).uniqueErgodicMeasure
    have hfStar_lim : ∀ x : X, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop
        (𝓝 (fStarFun x)) := fun x ↦ by
      let Kx := closure (Set.range fun n : ℕ ↦ T^[n] x)
      let hK_maps : Set.MapsTo T Kx Kx := Set.MapsTo.closure
        (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩) hT
      have : CompactSpace Kx := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
      have : Nonempty Kx := ⟨⟨x, subset_closure ⟨0, rfl⟩⟩⟩
      let xK : Kx := ⟨x, subset_closure ⟨0, rfl⟩⟩
      have hUE_x := hWME.isUniquelyErgodic_closure_orbit hT x
      have hpt := (hUE_x.tendstoUniformly_birkhoffAverage_integral
        (hT.continuousOn.mapsToRestrict hK_maps)
        (f.comp ⟨Subtype.val, continuous_subtype_val⟩)).tendsto_at xK
      have hit (j : ℕ) : ((Set.MapsTo.restrict T Kx Kx hK_maps)^[j] xK).1 = T^[j] x :=
        Nat.rec rfl (fun _ ih ↦ by simp only [Function.iterate_succ_apply']; exact congrArg T ih) j
      refine hpt.congr fun n ↦ ?_
      simp only [birkhoffAverage, birkhoffSum, ContinuousMap.coe_comp, Function.comp_apply]
      exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ congrArg f (hit i))
    obtain ⟨B, _, hB⟩ := continuous_bound_abs_sub f
    have hshift (x : X) : Tendsto
        (fun n : ℕ ↦ birkhoffAverage ℝ T f n (T x) - birkhoffAverage ℝ T f n x) atTop (𝓝 0) := by
      simp only [birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0)) (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr hn), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hB _ _) (Nat.cast_nonneg n)
    have hfStar_lim_T (x : X) :
        Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n (T x)) atTop (𝓝 (fStarFun x)) := by
      simpa only [zero_add, sub_add_cancel] using (hshift x).add (hfStar_lim x)
    have hfStar_inv (x : X) : fStarFun (T x) = fStarFun x :=
      tendsto_nhds_unique (hfStar_lim (T x)) (hfStar_lim_T x)
    have hfStar_bd (x y : X) : |fStarFun x - fStarFun y| ≤ upperFuncWeakMeanDist T f x y := by
      have h_lim_diff : Tendsto
          (fun n : ℕ ↦ |birkhoffAverage ℝ T f n (T x) - birkhoffAverage ℝ T f n (T y)|)
          atTop (𝓝 |fStarFun x - fStarFun y|) := ((hfStar_lim_T x).sub (hfStar_lim_T y)).abs
      have hstep_le (n : ℕ) : |birkhoffAverage ℝ T f n (T x) - birkhoffAverage ℝ T f n (T y)| ≤
          funcWeakMeanStep T f n x y := by
        rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [funcWeakMeanStep_zero]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [funcWeakMeanStep_def, permDistSum_def, le_div_iff₀ hn_pos, Finset.le_inf'_iff]
        intro σ _
        have hb (w : X) : birkhoffAverage ℝ T f n (T w) =
            (∑ i : Fin n, f (T^[i.1 + 1] w)) / (n : ℝ) := by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div,
            ← Fin.sum_univ_eq_sum_range]
          exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦
            congrArg f (Function.iterate_succ_apply T i.1 w).symm)
        rw [hb x, hb y, ← sub_div, abs_div, abs_of_pos hn_pos, div_mul_cancel₀ _ hn_pos.ne',
          ← Fintype.sum_equiv σ (fun i ↦ f (T^[(σ i).1 + 1] y))
            (fun i ↦ f (T^[i.1 + 1] y)) fun _ ↦ rfl, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      rw [upperFuncWeakMeanDist_def, h_lim_diff.limsup_eq.symm]
      exact limsup_le_limsup (Eventually.of_forall hstep_le)
        h_lim_diff.isCoboundedUnder_le (isBoundedUnder_funcWeakMeanStep T f x y)
    have hfStar_cont : Continuous fStarFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
      obtain ⟨r, hr, hball⟩ := (isFuncWeaklyMeanEquicontinuousPt_iff.mp
        (isFuncWeaklyMeanEquicontinuous_iff.mp (hWME.isFuncWeaklyMeanEquicontinuous f) x)) ε hε
      exact ⟨r, hr, fun y hy ↦ Real.dist_eq _ _ ▸ abs_sub_comm (fStarFun y) (fStarFun x) ▸
        (hfStar_bd x y).trans_lt (hball y (Metric.mem_ball.mpr (by simpa [dist_comm] using hy)))⟩
    let fStarC : C(X, ℝ) := ⟨fStarFun, hfStar_cont⟩
    have hfStar_int : ∀ μ : Measure X, MeasurePreserving T μ μ → IsProbabilityMeasure μ →
        ∫ x, (f - fStarC) x ∂μ = 0 := fun μ hμ_mp _ ↦ by
      obtain ⟨M_f, hM_f⟩ := isCompact_univ.bddAbove_image f.continuous.abs.continuousOn
      have hM_f_bd (x : X) : |f x| ≤ M_f := hM_f ⟨x, Set.mem_univ x, rfl⟩
      have hint_cont (g : C(X, ℝ)) : Integrable g μ := g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _))
      have hF_meas (n : ℕ) : AEStronglyMeasurable (fun x ↦ birkhoffAverage ℝ T f n x) μ :=
        (continuous_const.mul (continuous_finset_sum_real' (Finset.range n) fun k _ ↦
          f.continuous.comp (hT.iterate k))).aestronglyMeasurable
      have hF_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖birkhoffAverage ℝ T f n x‖ ≤ M_f :=
        Eventually.of_forall fun x ↦ by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simpa [birkhoffAverage_zero_apply] using (abs_nonneg (f z)).trans (hM_f_bd z)
          · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            rw [Real.norm_eq_abs, birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv,
              abs_of_pos hn_pos, inv_mul_le_iff₀ hn_pos]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun k _ ↦ hM_f_bd _).trans_eq (by simp))
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ M_f)
        hF_meas (integrable_const _) hF_bound (Eventually.of_forall hfStar_lim)
      have hconst_int (n : ℕ) (hn : 1 ≤ n) :
          ∫ x, birkhoffAverage ℝ T f n x ∂μ = ∫ x, f x ∂μ := by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [integral_const_mul, integral_finsetSum (Finset.range n) (f := fun k a ↦ f (T^[k] a))
          fun k _ ↦ hint_cont (f.comp ⟨T^[k], hT.iterate k⟩)]
        have hinv (k : ℕ) : ∫ x, f (T^[k] x) ∂μ = ∫ x, f x ∂μ := by
          rw [← integral_map (hμ_mp.iterate k).measurable.aemeasurable
            ((hμ_mp.iterate k).map_eq.symm ▸ f.continuous.aestronglyMeasurable),
            (hμ_mp.iterate k).map_eq]
        simp_rw [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ ((Nat.cast_pos.mpr hn).ne' : (n : ℝ) ≠ 0) _
      have h_eq : ∫ x, fStarC x ∂μ = ∫ x, f x ∂μ := tendsto_nhds_unique hdom
        (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hconst_int n hn).symm))
      rw [ContinuousMap.coe_sub, Pi.sub_def,
        integral_sub (hint_cont f) (hint_cont fStarC), h_eq, sub_self]
    have hunif_sub :=
      (MeasureTheory.tendstoUniformly_birkhoffAverage_iff_forall_measurePreserving_integral_eq
        ⟨T, hT⟩ (f - fStarC) 0).mpr hfStar_int
    refine ⟨fStarC, hfStar_inv,
      (integral_map continuous_subtype_val.aemeasurable f.continuous.aestronglyMeasurable).symm, ?_⟩
    rw [Metric.tendstoUniformly_iff] at hunif_sub ⊢; intro ε hε
    filter_upwards [hunif_sub ε hε, eventually_ge_atTop 1] with n hnu hn1 x
    have hfStar_avg : birkhoffAverage ℝ T fStarC n x = fStarC x :=
      birkhoffAverage_apply_of_comp_eq ℝ (funext hfStar_inv) (Nat.cast_pos.mpr hn1).ne' x
    simpa only [ContinuousMap.coe_sub, birkhoffAverage_sub_apply, hfStar_avg, zero_sub,
      dist_zero_left, Real.norm_eq_abs, ContinuousMap.coe_mk] using hnu x
  let μ_seq (k : ℕ) := occupationProbMeasure (fun t ↦ T^[t + 1] (u k)) (M k - 1)
  let ν_seq (k : ℕ) := occupationProbMeasure (fun t ↦ T^[t + 1] (v k)) (M k - 1)
  have hconv_seq (w : ℕ → X) (hw : Tendsto w atTop (𝓝 z)) :
      Tendsto (fun k : ℕ ↦ occupationProbMeasure (fun t ↦ T^[t + 1] (w k)) (M k - 1))
        atTop (𝓝 μ_z) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    obtain ⟨gStar, hgStar_inv, hgStar_z, hgStar_unif⟩ := h_emp_conv g.toContinuousMap
    change gStar z = ∫ ω : X, g ω ∂(μ_z : Measure X) at hgStar_z
    rw [Metric.tendstoUniformly_iff] at hgStar_unif; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hgStar_unif (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun k ↦ gStar (T (w k)))
      atTop (𝓝 (gStar z)) by simpa only [Function.comp_def, hgStar_inv z] using
        (gStar.continuous.comp hT).continuousAt.tendsto.comp hw) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hMk_pos : 1 ≤ M k := (Nat.succ_le_succ (Nat.zero_le k)).trans (hM_ge k)
    have h_int : ∫ x, g x ∂(occupationProbMeasure (fun t ↦ T^[t + 1] (w k))
        (M k - 1) : Measure X) = birkhoffAverage ℝ T g (M k) (T (w k)) := by
      rw [coe_occupationProbMeasure, Nat.sub_add_cancel hMk_pos,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ g.continuous.stronglyMeasurable,
        birkhoffAverage, birkhoffSum, smul_eq_mul]
      exact congrArg ((M k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦
        congrArg g (Function.iterate_succ_apply T t (w k)).symm)
    rw [h_int, ← hgStar_z, Real.dist_eq]
    have h1 := hN₁ (M k) ((le_max_left N₁ N₂).trans (hk.trans (le_trans (Nat.le_succ k) (hM_ge k))))
      (T (w k))
    have h2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
    rw [Real.dist_eq, abs_sub_comm, sub_zero, BoundedContinuousFunction.coe_toContinuousMap] at h1
    rw [Real.dist_eq] at h2
    exact (abs_sub_le _ (gStar (T (w k))) (gStar z)).trans_lt (by linarith)
  have hμ_lim := hconv_seq u hlim_u; have hν_lim := hconv_seq v hlim_v
  choose r hr_mem hr_null using fun c : X ↦
    MeasureTheory.exists_null_frontier_thickening (μ_z : Measure X) {c} (by positivity : 0 < δ / 8)
  let C_c (c : X) := Metric.thickening (r c) {c}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover C_c (fun _ ↦ Metric.isOpen_thickening)
    fun c _ ↦ Set.mem_iUnion.mpr ⟨c, Metric.mem_thickening_iff.mpr ⟨c, rfl, by simp [(hr_mem c).1]⟩⟩
  let N := s.card; let e : Fin N ≃ s := s.equivFin.symm; let C (j : Fin N) := C_c (e j).1
  have hC_cov (x : X) : ∃ j : Fin N, x ∈ C j :=
    let ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x)); ⟨e.symm ⟨c, hc⟩, by simpa [C]⟩
  have hC_diam (j : Fin N) {a b : X} (ha : a ∈ C j) (hb : b ∈ C j) : dist a b < δ / 4 := by
    dsimp only [C, C_c] at ha hb; rw [Metric.thickening_singleton] at ha hb
    have ha' := (Metric.mem_ball.mp ha).trans (hr_mem (e j).1).2
    have hb' := dist_comm b (e j).1 ▸ (Metric.mem_ball.mp hb).trans (hr_mem (e j).1).2
    exact (dist_triangle a (e j).1 b).trans_lt (by linarith)
  let P (j : Fin N) := C j \ ⋃ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), C i
  have hP_mble (j : Fin N) : MeasurableSet (P j) := Metric.isOpen_thickening.measurableSet.diff
    (MeasurableSet.biUnion (Set.toFinite _).countable fun _ _ ↦
      Metric.isOpen_thickening.measurableSet)
  have hP_null (j : Fin N) : μ_z (frontier (P j)) = 0 := by
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    exact measure_mono_null (frontier_sdiff_subset' _ _) (measure_union_null (hr_null (e j).1)
      (measure_mono_null (frontier_finset_biUnion_subset' _ _)
        ((measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun i _ ↦ hr_null (e i).1)))
  have hP_part (x : X) : ∃! j : Fin N, x ∈ P j := by
    let Sx := Finset.univ.filter fun j : Fin N ↦ x ∈ C j
    have hSx_ne : Sx.Nonempty :=
      let ⟨j, hj⟩ := hC_cov x; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := Sx.min' hSx_ne
    refine ⟨j₀, ⟨(Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      exact fun i hij hiC ↦
        hij.not_ge (Sx.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩))
    · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ((Sx.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩)).not_gt hlt).elim
      · exact hj.2 (Set.mem_iUnion₂.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          (Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2⟩)
  have hP_diff_lim (j : Fin N) :
      Tendsto (fun k : ℕ ↦ |((μ_seq k (P j) : ℝ≥0) : ℝ) - ((ν_seq k (P j) : ℝ≥0) : ℝ)|)
        atTop (𝓝 0) := by
    have ht {ρs : ℕ → ProbabilityMeasure X} (hρ : Tendsto ρs atTop (𝓝 μ_z)) :
        Tendsto (fun k ↦ ((ρs k (P j) : ℝ≥0) : ℝ)) atTop (𝓝 ((μ_z (P j) : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hρ (hP_null j))
    simpa only [sub_self, abs_zero] using ((ht hμ_lim).sub (ht hν_lim)).abs
  let D := Metric.diam (Set.univ : Set X)
  have hstep_bound (k : ℕ) : weakMeanStep T (M k) (u k) (v k) ≤
      δ / 4 + D * ∑ j : Fin N, |((μ_seq k (P j) : ℝ≥0) : ℝ) - ((ν_seq k (P j) : ℝ≥0) : ℝ)| := by
    have hMk_pos : 1 ≤ M k := (Nat.succ_le_succ (Nat.zero_le k)).trans (hM_ge k)
    have hMk_real : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr hMk_pos
    let p : Fin (M k) → Fin N := fun i ↦ (hP_part (T^[i.1 + 1] (u k))).choose
    let q : Fin (M k) → Fin N := fun i ↦ (hP_part (T^[i.1 + 1] (v k))).choose
    have hp_mem (i : Fin (M k)) := (hP_part (T^[i.1 + 1] (u k))).choose_spec.1
    have hq_mem (i : Fin (M k)) := (hP_part (T^[i.1 + 1] (v k))).choose_spec.1
    have hp_eq (i : Fin (M k)) (j : Fin N) : p i = j ↔ T^[i.1 + 1] (u k) ∈ P j :=
      ⟨fun h ↦ h ▸ hp_mem i, fun h ↦ ((hP_part (T^[i.1 + 1] (u k))).choose_spec.2 j h).symm⟩
    have hq_eq (i : Fin (M k)) (j : Fin N) : q i = j ↔ T^[i.1 + 1] (v k) ∈ P j :=
      ⟨fun h ↦ h ▸ hq_mem i, fun h ↦ ((hP_part (T^[i.1 + 1] (v k))).choose_spec.2 j h).symm⟩
    obtain ⟨σ, hσ⟩ := exists_perm_card_ne_le p q
    let A (j : Fin N) := Finset.univ.filter fun i : Fin (M k) ↦ p i = j
    let B (j : Fin N) := Finset.univ.filter fun i : Fin (M k) ↦ q i = j
    have hocc_card (w : X) (r_fn : Fin (M k) → Fin N)
        (hr_eq : ∀ i j, r_fn i = j ↔ T^[i.1 + 1] w ∈ P j) (j : Fin N) :
        ((occupationProbMeasure (fun t ↦ T^[t + 1] w) (M k - 1) (P j) : ℝ≥0) : ℝ) =
          ((Finset.univ.filter fun i : Fin (M k) ↦ r_fn i = j).card : ℝ) / (M k : ℝ) := by
      rw [ProbabilityMeasure.coeFn_def]; dsimp only
      exact occupationProbMeasure_real_apply _ hMk_pos (hP_mble j) fun i ↦ hr_eq i j
    have hsumA : ∑ j : Fin N, (A j).card = M k := by
      simpa [A, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
    have hne_bound : ((Finset.univ.filter fun i : Fin (M k) ↦ p i ≠ q (σ i)).card : ℝ) /
        (M k : ℝ) ≤ ∑ j : Fin N, |((μ_seq k (P j) : ℝ≥0) : ℝ) - ((ν_seq k (P j) : ℝ≥0) : ℝ)| := by
      have hmin_le : ∑ j : Fin N, min (A j).card (B j).card ≤ M k :=
        (Finset.sum_le_sum fun j _ ↦ min_le_left (A j).card (B j).card).trans_eq hsumA
      have hsumA_real : ∑ j : Fin N, ((A j).card : ℝ) = (M k : ℝ) := by exact_mod_cast hsumA
      calc ((Finset.univ.filter fun i : Fin (M k) ↦ p i ≠ q (σ i)).card : ℝ) / (M k : ℝ)
          ≤ ((M k - ∑ j : Fin N, min (A j).card (B j).card : ℕ) : ℝ) / (M k : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hσ) hMk_real.le
        _ = ∑ j : Fin N, (((A j).card : ℝ) - (min (A j).card (B j).card : ℝ)) / (M k : ℝ) := by
            rw [Nat.cast_sub hmin_le, ← hsumA_real, Nat.cast_sum, ← Finset.sum_sub_distrib,
              Finset.sum_div]; simp only [Nat.cast_min]
        _ ≤ ∑ j : Fin N, |((A j).card : ℝ) / (M k : ℝ) - ((B j).card : ℝ) / (M k : ℝ)| :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [← sub_div, abs_div, abs_of_pos hMk_real]
              refine div_le_div_of_nonneg_right ?_ hMk_real.le
              rcases le_total (A j).card (B j).card with hle | hle
              · rw [min_eq_left (Nat.cast_le.mpr hle), sub_self]; exact abs_nonneg _
              · rw [min_eq_right (Nat.cast_le.mpr hle)]; exact le_abs_self _
        _ = ∑ j : Fin N, |((μ_seq k (P j) : ℝ≥0) : ℝ) - ((ν_seq k (P j) : ℝ≥0) : ℝ)| := by
            dsimp only [μ_seq, ν_seq, A, B]
            simp_rw [hocc_card (u k) p hp_eq, hocc_card (v k) q hq_eq]
    have hterm (i : Fin (M k)) : dist (T^[i.1 + 1] (u k)) (T^[(σ i).1 + 1] (v k)) ≤
        δ / 4 + if p i ≠ q (σ i) then D else 0 := by
      split_ifs with hne
      · linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded
          (Set.mem_univ (T^[i.1 + 1] (u k))) (Set.mem_univ (T^[(σ i).1 + 1] (v k)))]
      · push Not at hne; rw [add_zero]
        exact (hC_diam (p i) (hp_mem i).1 (hne ▸ (hq_mem (σ i)).1)).le
    rw [weakMeanStep_def, permDistSum_def, div_le_iff₀ hMk_real]
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hD : 0 ≤ D := Metric.diam_nonneg
    calc ∑ i : Fin (M k), dist (T^[i.1 + 1] (u k)) (T^[(σ i).1 + 1] (v k))
        ≤ ∑ i : Fin (M k), (δ / 4 + if p i ≠ q (σ i) then D else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (M k : ℝ) * (δ / 4) +
            D * ((Finset.univ.filter fun i : Fin (M k) ↦ p i ≠ q (σ i)).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite, mul_zero, add_zero, mul_comm _ D]
      _ ≤ (δ / 4 + D * ∑ j : Fin N, |((μ_seq k (P j) : ℝ≥0) : ℝ) -
            ((ν_seq k (P j) : ℝ≥0) : ℝ)|) * (M k : ℝ) := by
          have := (div_le_iff₀' hMk_real).mp hne_bound; nlinarith
  have hlim_sum : Tendsto (fun k : ℕ ↦ δ / 4 + D * ∑ j : Fin N,
      |((μ_seq k (P j) : ℝ≥0) : ℝ) - ((ν_seq k (P j) : ℝ≥0) : ℝ)|) atTop (𝓝 (δ / 4)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_finset_sum_zero' Finset.univ fun j _ ↦ hP_diff_lim j))
  obtain ⟨k, hk⟩ := (hlim_sum.eventually (Iio_mem_nhds (by linarith : δ / 4 < δ))).exists
  exact (hwm (φ k)).not_ge ((hstep_bound k).trans hk.le)

/-- Proposition 6.8: on a compact metric space, a continuous map $(X, T)$ is weakly mean
equicontinuous if and only if it is not weakly $\overline{F}$-sensitive in the mean. -/
theorem isWeaklyMeanEquicontinuous_iff_not_isWeaklyFSensitiveInMean {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) :
    IsWeaklyMeanEquicontinuous T ↔ ¬ IsWeaklyFSensitiveInMean T :=
  ⟨not_isWeaklyFSensitiveInMean_of_isWeaklyMeanEquicontinuous hT,
    fun hnot ↦ isWeaklyMeanEquicontinuous_of_isWeaklyEquicontinuousInMean
      (isWeaklyEquicontinuousInMean_of_not_isWeaklyFSensitiveInMean hnot)⟩

/-- Remark 4.6: on a compact metric space, a continuous map $(X, T)$ is weakly mean equicontinuous
if and only if it is weakly equicontinuous in the mean. -/
theorem isWeaklyMeanEquicontinuous_iff_isWeaklyEquicontinuousInMean {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) :
    IsWeaklyMeanEquicontinuous T ↔ IsWeaklyEquicontinuousInMean T :=
  ⟨fun hwme ↦ isWeaklyEquicontinuousInMean_of_not_isWeaklyFSensitiveInMean
      (not_isWeaklyFSensitiveInMean_of_isWeaklyMeanEquicontinuous hT hwme),
    isWeaklyMeanEquicontinuous_of_isWeaklyEquicontinuousInMean⟩

/-- Theorem 6.10 (backward direction): on a metric space, admitting a weakly
$\overline{F}$-sensitive in the mean tuple implies weak $\overline{F}$-sensitivity in the mean. -/
theorem isWeaklyFSensitiveInMean_of_nonempty_weaklyFSensitiveInMeanTuples {X : Type*}
    [MetricSpace X] {T : X → X} (hne : (weaklyFSensitiveInMeanTuples T).Nonempty) :
    IsWeaklyFSensitiveInMean T := by
  obtain ⟨⟨x₁, x₂⟩, hmem⟩ := hne
  simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff] at hmem
  let r := dist x₁ x₂ / 4; have hr : 0 < r := div_pos (dist_pos.mpr hmem.1) (by norm_num)
  obtain ⟨c, hc, hτ⟩ := hmem.2 r hr; rw [isWeaklyFSensitiveInMean_iff]
  refine ⟨r * c, mul_pos hr hc, fun ε hε ↦ ?_⟩; obtain ⟨m, hm, y₁, y₂, hdist, hgt⟩ := hτ ε hε
  have hcnt_pos : 0 < permHitCount T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at hgt
    exact hc.not_ge hgt.le
  have hne_y : y₁ ≠ y₂ := by
    intro heq; subst heq; rw [permHitCount_def] at hcnt_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (hcnt_pos.trans_le (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin m)))))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball,
      Equiv.refl_apply] at hi
    have htri := dist_triangle x₁ (T^[i.1 + 1] y₁) x₂
    rw [dist_comm x₁ (T^[i.1 + 1] y₁)] at htri; dsimp only [r] at hi
    linarith [hi.1, hi.2, dist_pos.mpr hmem.1]
  have hstep : 2 * r * c < weakMeanStep T m y₁ y₂ :=
    (mul_lt_mul_of_pos_left hgt (by positivity)).trans_le
      (permHitCount_mul_le_weakMeanStep T m (by dsimp [r]; linarith) hr.le y₁ y₂)
  exact ⟨m, hm, y₁, y₂, hne_y, hdist, by linarith [mul_pos hr hc]⟩

/-- Corollary 6.11 (forward direction): on a compact metric space, a continuous weakly mean
equicontinuous map has no weakly $\overline{F}$-sensitive in the mean tuples. -/
theorem IsWeaklyMeanEquicontinuous.weaklyFSensitiveInMeanTuples_eq_empty {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hWME : IsWeaklyMeanEquicontinuous T) :
    weaklyFSensitiveInMeanTuples T = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    (isWeaklyMeanEquicontinuous_iff_not_isWeaklyFSensitiveInMean hT).mp hWME
      (isWeaklyFSensitiveInMean_of_nonempty_weaklyFSensitiveInMeanTuples ⟨p, hp⟩)

end Lemma6_7AndProp6_8

/-! ### Minimal-System Tuple Triviality, Proposition 6.12, Corollary 6.13, Theorems 6.14–6.16 -/

section MinimalAndFactorTuples

private lemma finite_not_mem_weaklyFSensitiveInMeanTuples {X : Type*} [MetricSpace X]
    [Finite X] (T : X → X) : weaklyFSensitiveInMeanTuples T = ∅ := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff] at hx
  let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  have hSne : S.Nonempty := ⟨(x₁, x₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let τ₀ := S.inf' hSne fun p ↦ dist p.1 p.2
  have hτ₀ : 0 < τ₀ := (Finset.lt_inf'_iff hSne).mpr fun p hp ↦
    dist_pos.mpr (Finset.mem_filter.mp hp).2
  let r := dist x₁ x₂ / 4; have hr : 0 < r := div_pos (dist_pos.mpr hx.1) (by norm_num)
  obtain ⟨c, hc, hτ⟩ := hx.2 r hr; obtain ⟨m, _, y₁, y₂, hdist, hgt⟩ := hτ τ₀ hτ₀
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    exact hdist.not_ge (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (y₁, y₂), hne⟩))
  subst hy_eq
  have hle0 : permHitCount T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₁ ≤ 0 := by
    simpa only [Finset.filter_false, Finset.card_empty] using
      permHitCount_le_card T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₁
        (Equiv.refl (Fin m)) (p := fun _ ↦ False) fun i ↦ iff_of_false id fun ⟨h1, h2⟩ ↦ by
          dsimp only [Equiv.refl_apply, r] at h1 h2
          rw [Metric.mem_ball, dist_comm] at h1; rw [Metric.mem_ball] at h2
          linarith [dist_triangle x₁ (T^[i.1 + 1] y₁) x₂, dist_pos.mpr hx.1]
  rw [Nat.eq_zero_of_le_zero hle0, Nat.cast_zero, zero_div] at hgt; exact hc.not_ge hgt.le

/-- On a compact metric space, a minimal continuous map has no weakly $\overline{F}$-sensitive in
the mean tuples: $WSM_{\overline{F}}(X, T) = \emptyset$. -/
theorem IsMinimalMap.weaklyFSensitiveInMeanTuples_eq_empty {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    weaklyFSensitiveInMeanTuples T = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
  have hx' := hx
  simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff] at hx'
  have : Nonempty X := ⟨x₁⟩; let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  have hdx : 0 < dist x₁ x₂ / 4 := div_pos (dist_pos.mpr hx'.1) (by norm_num)
  have hinv_seq : ∀ k : ℕ, ∃ μ ν : ProbabilityMeasure X,
      μ ∈ Dynamics.invariantProbMeasures T ∧ ν ∈ Dynamics.invariantProbMeasures T ∧
      (1 : ℝ) ≤ (μ : Measure X).real (Metric.closedBall x₁ (1 / (k + 1 : ℝ))) +
        (ν : Measure X).real (Metric.closedBall x₂ (1 / (k + 1 : ℝ))) := fun k ↦ by
    let r := min (1 / (k + 1 : ℝ)) (dist x₁ x₂ / 4)
    obtain ⟨c, hc, hτ⟩ := hx'.2 r (lt_min (by positivity) hdx)
    have hstepN (N : ℕ) : ∃ m ≥ N + 1, ∃ y₁ y₂ : X,
        c < (permHitCount T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ : ℝ) / (m : ℝ) := by
      choose η_fn hη_pos hη_dist using fun i : ℕ ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (hT.iterate i)) (dist x₁ x₂ / 4) hdx
      have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      obtain ⟨m, _, y₁, y₂, hdist, hgt⟩ := hτ ((Finset.range (N + 1)).inf' hne η_fn)
        ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hη_pos i)
      by_cases hmN : N + 1 ≤ m
      · exact ⟨m, hmN, y₁, y₂, hgt⟩
      · have hle0 : permHitCount T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ ≤ 0 := by
          simpa only [Finset.filter_false, Finset.card_empty] using
            permHitCount_le_card T m (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂
              (Equiv.refl (Fin m)) (p := fun _ ↦ False) fun i ↦ iff_of_false id fun ⟨h1, h2⟩ ↦ by
                dsimp only [Equiv.refl_apply] at h2
                have h1' := (Metric.mem_ball.mp h1).trans_le (min_le_right _ _)
                have h2' := (Metric.mem_ball.mp h2).trans_le (min_le_right _ _)
                have h12 := hη_dist (i.1 + 1)
                  (hdist.trans_le (Finset.inf'_le _ (Finset.mem_range.mpr (by omega))))
                rw [dist_comm (T^[i.1 + 1] y₁) x₁] at h1'
                linarith [dist_triangle4 x₁ (T^[i.1 + 1] y₁) (T^[i.1 + 1] y₂) x₂]
        rw [Nat.eq_zero_of_le_zero hle0, Nat.cast_zero, zero_div] at hgt
        exact (hc.not_ge hgt.le).elim
    choose m_seq hm_seq y₁_seq y₂_seq hy_gt using hstepN
    let μ_seq (N : ℕ) := occupationProbMeasure (fun t ↦ T^[t + 1] (y₁_seq N)) (m_seq N - 1)
    let ν_seq (N : ℕ) := occupationProbMeasure (fun t ↦ T^[t + 1] (y₂_seq N)) (m_seq N - 1)
    have hseq_cpt : IsSeqCompact (Set.univ : Set (ProbabilityMeasure X)) :=
      Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
        Dynamics.isCompact_probabilityMeasure_univ
    obtain ⟨μ, _, ψ₁, hψ₁, hμ_lim⟩ := hseq_cpt (fun N ↦ Set.mem_univ (μ_seq N))
    obtain ⟨ν, _, ψ₂, hψ₂, hν_lim⟩ := hseq_cpt (fun j ↦ Set.mem_univ (ν_seq (ψ₁ j)))
    let ψ := ψ₁ ∘ ψ₂; have hψ := hψ₁.comp hψ₂
    have hμ_sub : Tendsto (fun j ↦ μ_seq (ψ j)) atTop (𝓝 μ) := hμ_lim.comp hψ₂.tendsto_atTop
    have hm_sub (j : ℕ) : j + 1 ≤ m_seq (ψ j) :=
      (Nat.succ_le_succ (hψ.id_le j)).trans (hm_seq (ψ j))
    refine ⟨μ, ν,
      mem_invariantProbMeasures_of_tendsto_occupationProbMeasure hT hm_sub (fun j ↦ y₁_seq (ψ j))
        hμ_sub,
      mem_invariantProbMeasures_of_tendsto_occupationProbMeasure hT hm_sub (fun j ↦ y₂_seq (ψ j))
        hν_lim,
      closed_sum_ge_one_of_tendsto hμ_sub hν_lim Metric.isClosed_closedBall
        Metric.isClosed_closedBall (Eventually.of_forall fun j ↦ ?_)⟩
    have hpos : 0 < permHitCount T (m_seq (ψ j)) (Metric.ball x₁ r) (Metric.ball x₂ r)
        (y₁_seq (ψ j)) (y₂_seq (ψ j)) := by
      by_contra h0; have hgt := hy_gt (ψ j)
      rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at hgt; exact hc.not_ge hgt.le
    have hsub (x₀ : X) : Metric.ball x₀ r ⊆ Metric.closedBall x₀ (1 / (k + 1 : ℝ)) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
    exact (permHitCount_pos_measure_add_ge_one ((Nat.succ_le_succ j.zero_le).trans (hm_sub j))
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hpos).trans
      (add_le_add (measureReal_mono (hsub x₁) (measure_ne_top _ _))
        (measureReal_mono (hsub x₂) (measure_ne_top _ _)))
  choose μ_k ν_k hμk_inv hνk_inv hsum_k using hinv_seq
  have hinv_cpt : IsSeqCompact (Dynamics.invariantProbMeasures T) :=
    Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
      (Dynamics.isCompact_invariantProbMeasures hT)
  obtain ⟨μ₀, hμ₀_inv, ψ₁, hψ₁, hμ₀_lim⟩ := hinv_cpt hμk_inv
  obtain ⟨ν₀, hν₀_inv, ψ₂, hψ₂, hν₀_lim⟩ := hinv_cpt (fun j ↦ hνk_inv (ψ₁ j))
  let ψ := ψ₁ ∘ ψ₂; have hψ := hψ₁.comp hψ₂
  have hclosed_m (m : ℕ) : (1 : ℝ) ≤ (μ₀ : Measure X).real (Metric.closedBall x₁ (1 / (m + 1 : ℝ)))
      + (ν₀ : Measure X).real (Metric.closedBall x₂ (1 / (m + 1 : ℝ))) :=
    closed_sum_ge_one_of_tendsto (hμ₀_lim.comp hψ₂.tendsto_atTop) hν₀_lim
      Metric.isClosed_closedBall Metric.isClosed_closedBall (by
        filter_upwards [eventually_ge_atTop m] with j hj
        have hm_le : 1 / ((ψ j : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.succ_le_succ (hj.trans (hψ.id_le j)))
        exact (hsum_k (ψ j)).trans (add_le_add
          (measureReal_mono (Metric.closedBall_subset_closedBall hm_le) (measure_ne_top _ _))
          (measureReal_mono (Metric.closedBall_subset_closedBall hm_le) (measure_ne_top _ _))))
  have htend_atom (ρ : Measure X) [IsProbabilityMeasure ρ] (x₀ : X) :
      Tendsto (fun m : ℕ ↦ ρ.real (Metric.closedBall x₀ (1 / (m + 1 : ℝ))))
        atTop (𝓝 (ρ.real {x₀})) := by
    have hiInter : (⋂ m : ℕ, Metric.closedBall x₀ (1 / (m + 1 : ℝ))) = {x₀} :=
      Set.Subset.antisymm (fun y hy ↦ dist_le_zero.mp <| le_of_forall_pos_le_add fun ε hε ↦
        let ⟨m, hm⟩ := exists_nat_one_div_lt hε; (Set.mem_iInter.mp hy m).trans (by linarith))
        (Set.subset_iInter fun _ ↦ Set.singleton_subset_iff.mpr
          (by simp only [Metric.mem_closedBall, dist_self]; positivity))
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hiInter ▸
      MeasureTheory.tendsto_measure_iInter_atTop
        (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
        (fun _ _ h ↦ Metric.closedBall_subset_closedBall
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)))
        ⟨0, measure_ne_top _ _⟩)
  have hsum_sing : (1 : ℝ) ≤ (μ₀ : Measure X).real {x₁} + (ν₀ : Measure X).real {x₂} :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((htend_atom μ₀ x₁).add (htend_atom ν₀ x₂))
      (Eventually.of_forall hclosed_m)
  obtain ⟨ρ, x, hρ_inv, hx_pos⟩ : ∃ (ρ : ProbabilityMeasure X) (x : X),
      ρ ∈ Dynamics.invariantProbMeasures T ∧ 0 < (ρ : Measure X).real {x} :=
    if h1 : 0 < (μ₀ : Measure X).real {x₁} then ⟨μ₀, x₁, hμ₀_inv, h1⟩
    else ⟨ν₀, x₂, hν₀_inv, by linarith⟩
  have hmp := Dynamics.mem_invariantProbMeasures_iff.mp hρ_inv
  have hρ_le (k : ℕ) : (ρ : Measure X) {x} ≤ (ρ : Measure X) {T^[k] x} := by
    rw [← (hmp.iterate k).measure_preimage (measurableSet_singleton (T^[k] x)).nullMeasurableSet]
    exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  have hex_rep : ∃ j k : ℕ, j < k ∧ T^[j] x = T^[k] x := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (fun k : ℕ ↦ T^[k] x) := fun j k hjk ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      exacts [(hno j k hlt hjk).elim, rfl, (hno k j hgt hjk.symm).elim]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ρ : Measure X).real {x})
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k ↦ ({T^[k] x} : Set X)) :=
      fun _ _ _ _ hjk ↦ Set.disjoint_singleton.mpr fun h ↦ hjk (hinj h)
    have hsum_le : ∑ k ∈ Finset.range N, (ρ : Measure X).real {T^[k] x} ≤ 1 := by
      simp_rw [Measure.real, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
        ← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have hN_le : (N : ℝ) * (ρ : Measure X).real {x} ≤ 1 := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
        ENNReal.toReal_mono (measure_ne_top _ _) (hρ_le k)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact this.trans hsum_le
    linarith [(div_lt_iff₀ hx_pos).mp hN]
  obtain ⟨j, k, hjk, hjk_eq⟩ := hex_rep
  let p := k - j; have hp_pos : 0 < p := Nat.sub_pos_of_lt hjk; let z := T^[j] x
  have hz_per : T^[p] z = z := by
    dsimp only [z, p]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le, hjk_eq]
  have horb_fin : (Set.range fun n : ℕ ↦ T^[n] z).Finite := by
    refine (Set.finite_range (fun i : Fin p ↦ T^[i.1] z)).subset ?_
    rintro _ ⟨n, rfl⟩; refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, ?_⟩
    have hper_mul : ∀ q : ℕ, T^[q * p] z = z := fun q ↦ Nat.rec (by simp)
      (fun q ih ↦ by rw [Nat.succ_mul, Function.iterate_add_apply, hz_per, ih]) q
    dsimp only; conv_rhs => rw [← Nat.div_add_mod n p, add_comm, Function.iterate_add_apply,
      mul_comm p (n / p), hper_mul]
  have : Finite X := Set.finite_univ_iff.mp (by
    rwa [← (Dynamics.isTransitivePoint_iff.mp (hmin z)).closure_eq, horb_fin.isClosed.closure_eq])
  rwa [finite_not_mem_weaklyFSensitiveInMeanTuples T] at hx

/-- On a compact metric space, a minimal continuous map has no $\overline{F}$-sensitive in the
mean tuples: $SM_{\overline{F}}(X, T) = \emptyset$. -/
theorem IsMinimalMap.fSensitiveInMeanTuples_eq_empty {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    fSensitiveInMeanTuples T = ∅ :=
  Set.eq_empty_of_subset_empty ((fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples T).trans
    (IsMinimalMap.weaklyFSensitiveInMeanTuples_eq_empty hT hmin).subset)

/-- On a compact metric space, a minimal continuous map has no $\overline{F}$-mean sensitive
tuples: $MS_{\overline{F}}(X, T) = \emptyset$. -/
theorem IsMinimalMap.fMeanSensitiveTuples_eq_empty {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    fMeanSensitiveTuples T = ∅ :=
  Set.eq_empty_of_subset_empty ((fMeanSensitiveTuples_subset_fSensitiveInMeanTuples T).trans
    (IsMinimalMap.fSensitiveInMeanTuples_eq_empty hT hmin).subset)

/-- Proposition 6.12: for a minimal continuous map on a compact metric space,
$WSM_{\overline{F}}(X, T) = SM_{\overline{F}}(X, T)$ (both are empty). -/
theorem IsMinimalMap.weaklyFSensitiveInMeanTuples_eq_fSensitiveInMeanTuples {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) :
    weaklyFSensitiveInMeanTuples T = fSensitiveInMeanTuples T := by
  rw [IsMinimalMap.weaklyFSensitiveInMeanTuples_eq_empty hT hmin,
    IsMinimalMap.fSensitiveInMeanTuples_eq_empty hT hmin]

/-- Corollary 6.13: for a minimal continuous map on a compact metric space, nonemptiness of
$SM_{\overline{F}}(X, T)$, $MS_{\overline{F}}(X, T)$, and $WSM_{\overline{F}}(X, T)$ are pairwise
equivalent. -/
theorem IsMinimalMap.fSensitiveInMeanTuples_nonempty_iff {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T) :
    ((fSensitiveInMeanTuples T).Nonempty ↔ (fMeanSensitiveTuples T).Nonempty) ∧
      ((fMeanSensitiveTuples T).Nonempty ↔ (weaklyFSensitiveInMeanTuples T).Nonempty) := by
  simp [IsMinimalMap.fSensitiveInMeanTuples_eq_empty hT hmin,
    IsMinimalMap.fMeanSensitiveTuples_eq_empty hT hmin,
    IsMinimalMap.weaklyFSensitiveInMeanTuples_eq_empty hT hmin]

/-- Theorem 6.14: for a minimal continuous map on a nonempty compact pseudometric space, $(X, T)$ is
strong sensitive in the mean if and only if it is weakly $\overline{F}$-sensitive in the mean. -/
theorem IsMinimalMap.isStrongSensitiveInMean_iff_isWeaklyFSensitiveInMean {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalMap T) :
    IsStrongSensitiveInMean T ↔ IsWeaklyFSensitiveInMean T := by
  constructor
  · intro h; rw [isStrongSensitiveInMean_iff] at h; obtain ⟨δ, hδ, hstep⟩ := h
    rw [isWeaklyFSensitiveInMean_iff]; refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
    obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨m, hm, y, hy, hgt⟩ := hstep x ε hε
    have hne : x ≠ y := by rintro rfl; rw [weakMeanStep_self] at hgt; exact hδ.not_ge hgt.le
    exact ⟨m, hm, x, y, hne, by simpa [dist_comm] using Metric.mem_ball.mp hy, hgt⟩
  · intro hWSIM
    obtain ⟨δ, hδ, hstep⟩ := ((isWeaklyFSensitiveInMean_tfae hT).out 1 2).mp hWSIM
    choose m hge y₁ y₂ _ hdist hwm using
      fun ℓ : ℕ ↦ hstep (1 / (ℓ + 1 : ℝ)) (by positivity) (ℓ + 1)
    obtain ⟨z, _, φ, hφ, hlim_y₁⟩ := isCompact_univ.tendsto_subseq (fun ℓ ↦ Set.mem_univ (y₁ ℓ))
    rw [isStrongSensitiveInMean_iff]; refine ⟨δ / 4, by positivity, fun x r hr ↦ ?_⟩
    obtain ⟨_, hk_ball, ⟨k, rfl⟩⟩ :=
      (Dynamics.isTransitivePoint_iff.mp (hmin z)).inter_open_nonempty
        (Metric.ball x (r / 2)) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨η, hη, hTk⟩ :=
      Metric.continuousAt_iff.mp ((hT.iterate k).continuousAt (x := z)) (r / 2) (half_pos hr)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_y₁ (η / 2) (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hη)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 * (k : ℝ) * Metric.diam (Set.univ : Set X) / δ)
    let ℓ := max N₁ (max N₂ N₃); let M := m (φ ℓ)
    have hM_ge : ℓ + 1 ≤ M := (Nat.succ_le_succ (hφ.id_le ℓ)).trans (hge (φ ℓ))
    have hM_pos : 1 ≤ M := (Nat.succ_pos ℓ).trans_le hM_ge
    have hN₁' : dist (y₁ (φ ℓ)) z < η / 2 := hN₁ ℓ (le_max_left _ _)
    have h1_lt : 1 / ((φ ℓ : ℝ) + 1) < η / 2 := by
      have hN₂' : N₂ ≤ φ ℓ := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans (hφ.id_le ℓ))
      exact (one_div_le_one_div_of_le (by positivity) (by
        linarith [(Nat.cast_le (α := ℝ)).mpr hN₂'])).trans_lt hN₂
    have hy₂_z : dist (y₂ (φ ℓ)) z < η := (dist_triangle (y₂ (φ ℓ)) (y₁ (φ ℓ)) z).trans_lt
      (by rw [dist_comm (y₂ (φ ℓ))]; linarith [hdist (φ ℓ), hN₁', h1_lt])
    have hT_ball {w : X} (hw : dist w z < η) : T^[k] w ∈ Metric.ball x r := by
      rw [Metric.mem_ball] at hk_ball ⊢
      exact (dist_triangle (T^[k] w) (T^[k] z) x).trans_lt (by linarith [hTk hw])
    have herr : 2 * (k : ℝ) * Metric.diam (Set.univ : Set X) / (M : ℝ) < δ / 2 := by
      have hN₃_lt : (N₃ : ℝ) < M := Nat.cast_lt.mpr (by
        have : N₃ ≤ ℓ := (le_max_right N₂ N₃).trans (le_max_right N₁ _)
        omega)
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      linarith [(div_lt_iff₀ hδ).mp hN₃, mul_le_mul_of_nonneg_right hN₃_lt.le hδ.le]
    have hshift : δ / 2 < weakMeanStep T M (T^[k] (y₁ (φ ℓ))) (T^[k] (y₂ (φ ℓ))) := by
      linarith [hwm (φ ℓ), weakMeanStep_shift_sub_le' T M k (y₁ (φ ℓ)) (y₂ (φ ℓ))]
    have htri := weakMeanStep_triangle T M (T^[k] (y₁ (φ ℓ))) x (T^[k] (y₂ (φ ℓ)))
    rw [weakMeanStep_comm T M (T^[k] (y₁ (φ ℓ))) x] at htri
    by_cases h1 : δ / 4 < weakMeanStep T M x (T^[k] (y₁ (φ ℓ)))
    · exact ⟨M, hM_pos, T^[k] (y₁ (φ ℓ)), hT_ball (hN₁'.trans (half_lt_self hη)), h1⟩
    · refine ⟨M, hM_pos, T^[k] (y₂ (φ ℓ)), hT_ball hy₂_z, ?_⟩; push Not at h1; linarith

private lemma permHitCount_map_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {π : X → Y} {T : X → X} {S : Y → Y} (hsemi : Function.Semiconj π T S)
    {x₁ x₂ : X} {ε δ₁ δ₂ : ℝ}
    (h1 : ∀ {z : X}, dist z x₁ < δ₁ → dist (π z) (π x₁) < ε)
    (h2 : ∀ {z : X}, dist z x₂ < δ₂ → dist (π z) (π x₂) < ε)
    (n : ℕ) (y₁ y₂ : X) :
    permHitCount T n (Metric.ball x₁ (min δ₁ δ₂)) (Metric.ball x₂ (min δ₁ δ₂)) y₁ y₂ ≤
      permHitCount S n (Metric.ball (π x₁) ε) (Metric.ball (π x₂) ε) (π y₁) (π y₂) := by
  rw [permHitCount_def, permHitCount_def, Finset.le_inf'_iff]; intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball] at hi ⊢
  rw [← hsemi.iterate_right (i.1 + 1) y₁, ← hsemi.iterate_right ((σ i).1 + 1) y₂]
  exact ⟨h1 (hi.1.trans_le (min_le_left _ _)), h2 (hi.2.trans_le (min_le_right _ _))⟩

/-- Theorem 6.15(1): the product image of $\overline{F}$-mean sensitive tuples under a factor map
$\pi : (X, T) \to (Y, S)$ lies in $MS_{\overline{F}}(Y, S) \cup \Delta(Y)$. -/
theorem IsTopologicalSemiconj.prod_image_fMeanSensitiveTuples_subset {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Dynamics.IsTopologicalSemiconj π T S) :
    Prod.map π π '' fMeanSensitiveTuples T ⊆ fMeanSensitiveTuples S ∪ Set.diagonal Y := by
  rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
  by_cases hdiag : π x₁ = π x₂
  · exact Or.inr (Set.mem_diagonal_iff.mpr hdiag)
  · left
    simp only [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff] at hx ⊢
    refine ⟨hdiag, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      Metric.continuousAt_iff.mp (hπ.continuous.continuousAt (x := x₁)) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ :=
      Metric.continuousAt_iff.mp (hπ.continuous.continuousAt (x := x₂)) ε hε
    obtain ⟨c, hc, hU⟩ := hx.2 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    refine ⟨c, hc, fun V hV ⟨v₀, hv₀⟩ ↦ ?_⟩; obtain ⟨u₀, rfl⟩ := hπ.surjective v₀
    obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hU (π ⁻¹' V) (hV.preimage hπ.continuous) ⟨u₀, hv₀⟩
    refine ⟨π y₁, hy₁, π y₂, hy₂, hlim.trans_le (limsup_le_limsup (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (permHitCount_map_le hπ.semiconj
        (fun h ↦ h1 h) (fun h ↦ h2 h) n y₁ y₂)) (Nat.cast_nonneg n))
      (isCoboundedUnder_le_div_nat _)
      (isBoundedUnder_div_nat fun n ↦ permHitCount_le_n _ n _ _ _ _))⟩

/-- Theorem 6.15(2): for a factor map $\pi : (X, T) \to (Y, S)$ from a compact minimal metric
system onto a metric system, $(\pi \times \pi)(MS_{\overline{F}}(X, T) \cup \Delta(X)) =
MS_{\overline{F}}(Y, S) \cup \Delta(Y)$. -/
theorem IsMinimalMap.prod_image_fMeanSensitiveTuples_union_diagonal {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] {π : X → Y} {T : X → X} {S : Y → Y}
    (hT : Continuous T) (hmin : Dynamics.IsMinimalMap T)
    (hπ : Dynamics.IsTopologicalSemiconj π T S) :
    Prod.map π π '' (fMeanSensitiveTuples T ∪ Set.diagonal X) =
      fMeanSensitiveTuples S ∪ Set.diagonal Y := by
  have : CompactSpace Y := ⟨hπ.surjective.range_eq ▸ isCompact_range hπ.continuous⟩
  have hS_cont : Continuous S := continuous_iff_isClosed.mpr fun F hF ↦ by
    have heq : S ⁻¹' F = π '' (T ⁻¹' (π ⁻¹' F)) := by
      ext y; obtain ⟨x, rfl⟩ := hπ.surjective y
      exact ⟨fun hy ↦ ⟨x, by simpa [hπ.eq x] using hy, rfl⟩,
        fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx, hπ.eq w] using hw⟩
    exact heq ▸
      (((hF.preimage hπ.continuous).preimage hT).isCompact.image hπ.continuous).isClosed
  have hminS : Dynamics.IsMinimalMap S := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπ.surjective y
    rw [Dynamics.isTransitivePoint_iff, dense_iff_inter_open]; intro V hV ⟨v, hv⟩
    obtain ⟨u, hu⟩ := hπ.surjective v
    obtain ⟨_, hw, ⟨n, rfl⟩⟩ := (Dynamics.isTransitivePoint_iff.mp (hmin x)).inter_open_nonempty
      (π ⁻¹' V) (hV.preimage hπ.continuous) ⟨u, by simpa [hu] using hv⟩
    exact ⟨S^[n] (π x), by simpa [hπ.semiconj.iterate_right n x] using hw, n, rfl⟩
  rw [IsMinimalMap.fMeanSensitiveTuples_eq_empty hT hmin,
    IsMinimalMap.fMeanSensitiveTuples_eq_empty hS_cont hminS, Set.empty_union, Set.empty_union]
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_image, Prod.exists, Set.mem_diagonal_iff, Prod.map_apply, Prod.mk.injEq]
  refine ⟨by rintro ⟨x₁, x₂, rfl, h1, h2⟩; exact h1.symm.trans h2,
    fun heq ↦ let ⟨x, hx⟩ := hπ.surjective y₁; ⟨x, x, rfl, hx, hx.trans heq⟩⟩

/-- Theorem 6.16(1): for a factor map $\pi : (X, T) \to (Y, S)$ from a compact pseudometric system,
$(\pi \times \pi)(WSM_{\overline{F}}(X, T)) \subseteq WSM_{\overline{F}}(Y, S) \cup \Delta(Y)$. -/
theorem IsTopologicalSemiconj.prod_image_weaklyFSensitiveInMeanTuples_subset {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] {π : X → Y} {T : X → X}
    {S : Y → Y} (hπ : Dynamics.IsTopologicalSemiconj π T S) :
    Prod.map π π '' weaklyFSensitiveInMeanTuples T ⊆
      weaklyFSensitiveInMeanTuples S ∪ Set.diagonal Y := by
  rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
  by_cases hdiag : π x₁ = π x₂
  · exact Or.inr (Set.mem_diagonal_iff.mpr hdiag)
  · left
    simp only [mem_weaklyFSensitiveInMeanTuples_iff, isWeaklyFSensitiveInMeanTuple_iff] at hx ⊢
    refine ⟨hdiag, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      Metric.continuousAt_iff.mp (hπ.continuous.continuousAt (x := x₁)) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ :=
      Metric.continuousAt_iff.mp (hπ.continuous.continuousAt (x := x₂)) ε hε
    obtain ⟨c, hc, hτ⟩ := hx.2 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    refine ⟨c, hc, fun τ hτ_pos ↦ ?_⟩
    obtain ⟨θ, hθ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hπ.continuous) τ hτ_pos
    obtain ⟨m, hm, y₁, y₂, hdist, hgt⟩ := hτ θ hθ
    exact ⟨m, hm, π y₁, π y₂, huc hdist, hgt.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (permHitCount_map_le hπ.semiconj (fun h ↦ h1 h) (fun h ↦ h2 h) m y₁ y₂))
      (Nat.cast_nonneg m))⟩

end MinimalAndFactorTuples

end Papers.arxiv_2401_09741
