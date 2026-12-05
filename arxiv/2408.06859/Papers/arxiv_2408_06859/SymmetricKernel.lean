module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06859.GraphicalProcess
public import Mathlib.Probability.IdentDistrib

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Time-Reversal Symmetry of the Continuous-Time SAD Kernel

This module establishes the deterministic time-reversal identity and the distributional symmetry
$\xi_t(u, v) \stackrel{d}{=} \xi_t(v, u)$ (Proposition 3.1) for the continuous-time
Sharing-a-Drink (SAD) transition kernel `sadKernel` on infinite bounded-degree graphs.

## Main declarations

* `sadKernel_congr_restrict_Ioc`: `sadKernel` depends on the edge clock measures only through
  their restrictions to `(0, t]`.
* `sadKernel_reverseEdgeMeasures`: deterministic time-reversal duality
  `sadKernel G d r (fun e _ ↦ μ₀ e) (reverseEdgeMeasures t M) t u v =
   sadKernel G d r (fun e _ ↦ μ₀ e) M t v u` on good clock configurations with no arrival at `t`.
* `measurable_sadKernel_of_measure`, `measurableSet_isGoodAllSlices_of_measure`: Borel
  measurability of `sadKernel` and the good-slices event with respect to the product `σ`-algebra
  on `G.edgeSet → Measure ℝ`.
* `sadKernel_identDistrib_swap`, `integral_sadKernel_swap`: distributional and expectation
  symmetry of `sadKernel` under `IsEdgePoissonClocks` (Proposition 3.1).

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Section 3, Proposition 3.1
  (lines 323–333).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section DeterministicTimeReversal

/-- The continuous-time averaging process at time `t` depends on the edge clock measures only
through their restrictions to `(0, t]`. -/
theorem avgProcess_congr_restrict_Ioc {V : Type*} {G : SimpleGraph V} {d : ℕ} {r t : ℝ}
    (μ : Sym2 V → ℝ → ℝ) {M₁ M₂ : G.edgeSet → Measure ℝ}
    (hM : (fun e ↦ (M₁ e).restrict (Set.Ioc 0 t)) = (fun e ↦ (M₂ e).restrict (Set.Ioc 0 t)))
    (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M₁ t η₀ v = avgProcess G d r μ M₂ t η₀ v := by
  by_cases ht : t ≤ 0
  · rw [avgProcess_of_nonpos G d r μ M₁ ht, avgProcess_of_nonpos G d r μ M₂ ht]
  · push Not at ht
    by_cases hgood : IsGoodAllSlices G d r (fun e ↦ (M₁ e).restrict (Set.Ioc 0 t)) t
    · have hgood₂ : IsGoodAllSlices G d r (fun e ↦ (M₂ e).restrict (Set.Ioc 0 t)) t :=
        hM ▸ hgood
      rw [avgProcess_eq_steps_of_good ht hgood, avgProcess_eq_steps_of_good ht hgood₂, hM]
    · have hbad₂ : ¬ IsGoodAllSlices G d r (fun e ↦ (M₂ e).restrict (Set.Ioc 0 t)) t :=
        hM ▸ hgood
      rw [avgProcess_of_not_good hgood, avgProcess_of_not_good hbad₂]

/-- The continuous-time SAD transition kernel at time `t` depends on the edge clock measures
only through their restrictions to `(0, t]`. -/
theorem sadKernel_congr_restrict_Ioc {V : Type*} {G : SimpleGraph V} {d : ℕ} {r t : ℝ}
    (μ : Sym2 V → ℝ → ℝ) {M₁ M₂ : G.edgeSet → Measure ℝ}
    (hM : (fun e ↦ (M₁ e).restrict (Set.Ioc 0 t)) = (fun e ↦ (M₂ e).restrict (Set.Ioc 0 t)))
    (u v : V) :
    sadKernel G d r μ M₁ t u v = sadKernel G d r μ M₂ t u v := by
  rw [sadKernel_eq_avgProcess_dirac, sadKernel_eq_avgProcess_dirac]
  exact avgProcess_congr_restrict_Ioc μ hM (diracProfile u) v

/-- Restricting edge clocks from `(0, t]` to `(0, t)` leaves `sadKernel` unchanged whenever no
edge has a clock ring at `t`. -/
theorem sadKernel_restrict_Ioo_eq_of_singleton_top_eq_zero {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {r t : ℝ} (ht : 0 < t) (μ : Sym2 V → ℝ → ℝ) {M : G.edgeSet → Measure ℝ}
    (htop : ∀ e : G.edgeSet, M e {t} = 0) (u v : V) :
    sadKernel G d r μ (fun e ↦ (M e).restrict (Set.Ioo 0 t)) t u v =
      sadKernel G d r μ M t u v := by
  refine sadKernel_congr_restrict_Ioc μ (funext fun e ↦ ?_) u v
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioo_subset_Ioc_self]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← Set.Ioo_union_right ht,
    Set.inter_union_distrib_left]
  have hnull : M e (A ∩ {t}) = 0 :=
    le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (htop e)) bot_le
  have hdisj : Disjoint (A ∩ Set.Ioo 0 t) (A ∩ {t}) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl t h.2)
  rw [measure_union hdisj (hA.inter (measurableSet_singleton t)), hnull, add_zero]

private theorem isSimpleDisjointOn_restrict_Ioc_of_isGoodAllSlices {V : Type*}
    {G : SimpleGraph V} {d : ℕ} {r t : ℝ} (ht : 0 < t) {M : G.edgeSet → Measure ℝ}
    (hgood : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    (F : Finset G.edgeSet) :
    IsSimpleDisjointOn F (fun e ↦ (M e).restrict (Set.Ioc 0 t)) (Set.Ioc 0 t) := by
  classical
  let K := sliceCount d r t
  have hK_pos_nat : 0 < K := sliceCount_pos d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
  let a (k : ℕ) : ℝ := (k : ℝ) * (t / (K : ℝ))
  let b (k : ℕ) : ℝ := ((k : ℝ) + 1) * (t / (K : ℝ))
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (Nat.cast_nonneg k) (div_nonneg ht.le hK_pos.le)
  have hab_le : ∀ k : ℕ, a k ≤ b k := fun k ↦ by
    dsimp [a, b]
    nlinarith [div_nonneg ht.le hK_pos.le]
  have hb_le_t : ∀ {k : ℕ}, k < K → b k ≤ t := by
    intro k hk
    dsimp [b]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    push_cast at hk1
    calc ((k : ℝ) + 1) * (t / (K : ℝ))
        ≤ (K : ℝ) * (t / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg ht.le hK_pos.le)
      _ = t := mul_div_cancel₀ t hK_pos.ne'
  have hmem_slice : ∀ {s : ℝ}, s ∈ Set.Ioc 0 t →
      ∃ k : ℕ, k < K ∧ s ∈ Set.Ioc (a k) (b k) := by
    intro s ⟨hs0, hst⟩
    have hstep_pos : 0 < t / (K : ℝ) := div_pos ht hK_pos
    have hq_pos : 0 < s / (t / (K : ℝ)) := div_pos hs0 hstep_pos
    have hq_le : s / (t / (K : ℝ)) ≤ (K : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      calc s ≤ t := hst
        _ = (K : ℝ) * (t / (K : ℝ)) := (mul_div_cancel₀ t hK_pos.ne').symm
    have hceil_pos : 1 ≤ ⌈s / (t / (K : ℝ))⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : ⌈s / (t / (K : ℝ))⌉₊ ≤ K := Nat.ceil_le.mpr hq_le
    let k₀ : ℕ := ⌈s / (t / (K : ℝ))⌉₊ - 1
    have hk₀_succ : k₀ + 1 = ⌈s / (t / (K : ℝ))⌉₊ := Nat.sub_add_cancel hceil_pos
    have hk₀_cast : ((k₀ : ℝ) + 1) = (⌈s / (t / (K : ℝ))⌉₊ : ℝ) := by exact_mod_cast hk₀_succ
    refine ⟨k₀, by omega, ?_, ?_⟩
    · dsimp [a]
      rw [← lt_div_iff₀ hstep_pos]
      have hlt_ceil : (⌈s / (t / (K : ℝ))⌉₊ : ℝ) < s / (t / (K : ℝ)) + 1 :=
        Nat.ceil_lt_add_one hq_pos.le
      linarith
    · dsimp [b]
      rw [← div_le_iff₀ hstep_pos, hk₀_cast]
      exact Nat.le_ceil (s / (t / (K : ℝ)))
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun k ↦ Set.Ioc (a k) (b k)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro s hsi hsj
    have hstep_pos : 0 < t / (K : ℝ) := div_pos ht hK_pos
    dsimp [a, b] at hsi hsj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      have hle : ((i : ℝ) + 1) * (t / (K : ℝ)) ≤ (j : ℝ) * (t / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hstep_pos.le
      linarith [hsi.2, hsj.1]
    · exact hij rfl
    · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      have hle : ((j : ℝ) + 1) * (t / (K : ℝ)) ≤ (i : ℝ) * (t / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hstep_pos.le
      linarith [hsj.2, hsi.1]
  have hioc_eq : Set.Ioc 0 t = ⋃ k ∈ Finset.range K, Set.Ioc (a k) (b k) := by
    ext s
    simp only [Finset.mem_range, Set.mem_iUnion, exists_prop]
    exact ⟨hmem_slice, fun ⟨k, hk, hs⟩ ↦
      Set.Ioc_subset_Ioc (ha_nonneg k) (hb_le_t hk) hs⟩
  have hclean_k : ∀ k : ℕ, k < K →
      IsSimpleDisjointOn F (fun e ↦ (M e).restrict (Set.Ioc 0 t)) (Set.Ioc (a k) (b k)) :=
    fun k hk ↦ (hgood k (Finset.mem_range.mpr hk)).2.2 F
  have hfin_all : ∀ e ∈ F, ((M e).restrict (Set.Ioc 0 t)) (Set.Ioc 0 t) < ∞ := by
    intro e he
    conv_lhs => arg 2; rw [hioc_eq]
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    exact ENNReal.sum_lt_top.mpr fun k hk ↦ (hclean_k k (Finset.mem_range.mp hk)).2.1 e he
  refine ⟨fun e he ↦ ?_, hfin_all, fun e he s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne s hs ↦ ?_⟩
  · rw [Measure.isIntegerValued_def]
    intro A hA hA_fin
    have hpart : A ∩ Set.Ioc 0 t = ⋃ k ∈ Finset.range K, A ∩ Set.Ioc (a k) (b k) := by
      rw [hioc_eq, Set.inter_iUnion₂]
    have hdisj_A : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
        (fun k ↦ A ∩ Set.Ioc (a k) (b k)) :=
      hdisj.mono fun _ ↦ Set.inter_subset_right
    have hsum_eq : ((M e).restrict (Set.Ioc 0 t)) A =
        ∑ k ∈ Finset.range K, ((M e).restrict (Set.Ioc (a k) (b k))) A := by
      rw [Measure.restrict_apply hA, hpart,
        measure_biUnion_finset hdisj_A (fun _ _ ↦ hA.inter measurableSet_Ioc)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Measure.restrict_apply hA]
    rw [hsum_eq] at hA_fin ⊢
    have hterm : ∀ k : ℕ, k < K →
        ∃ n : ℕ, ((M e).restrict (Set.Ioc (a k) (b k))) A = n := by
      intro k hk_lt
      have hk : k ∈ Finset.range K := Finset.mem_range.mpr hk_lt
      have hsub_ab : Set.Ioc (a k) (b k) ⊆ Set.Ioc 0 t :=
        Set.Ioc_subset_Ioc (ha_nonneg k) (hb_le_t hk_lt)
      have h0 : ((M e).restrict (Set.Ioc (a k) (b k))).IsIntegerValued := by
        have h1 : (((M e).restrict (Set.Ioc 0 t)).restrict
            (Set.Ioc (a k) (b k))).IsIntegerValued := ((hclean_k k hk_lt).1 e he).restrict
        rwa [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab] at h1
      have hlt_k : ((M e).restrict (Set.Ioc (a k) (b k))) A < ∞ :=
        lt_of_le_of_lt (Finset.single_le_sum
          (f := fun k' ↦ ((M e).restrict (Set.Ioc (a k') (b k'))) A)
          (fun _ _ ↦ bot_le) hk) hA_fin
      exact h0.exists_eq_natCast hA hlt_k
    choose f hf using hterm
    refine ⟨∑ k ∈ (Finset.range K).attach, f k.1 (Finset.mem_range.mp k.2), ?_⟩
    rw [← Finset.sum_attach (Finset.range K)
      (fun k ↦ ((M e).restrict (Set.Ioc (a k) (b k))) A)]
    push_cast
    exact Finset.sum_congr rfl fun k _ ↦ hf k.1 (Finset.mem_range.mp k.2)
  · obtain ⟨k, hk, hsk⟩ := hmem_slice hs
    exact (hclean_k k hk).2.2.1 e he s hsk
  · obtain ⟨k, hk, hsk⟩ := hmem_slice hs
    exact (hclean_k k hk).2.2.2 e₁ he₁ e₂ he₂ hne s hsk

/-- Deterministic time-reversal duality for `sadKernel`: when both `M` and `reverseEdgeMeasures t M`
are good on `(0, t]` and `M` has no clock rings at `t`, reversing the edge clocks in time
exchanges the source and target vertices of `sadKernel`. -/
theorem sadKernel_reverseEdgeMeasures {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) {r t : ℝ} (ht : 0 ≤ t) (μ₀ : Sym2 V → ℝ)
    {M : G.edgeSet → Measure ℝ}
    (hgood_fwd : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    (hgood_rev :
      IsGoodAllSlices G d r (fun e ↦ (reverseEdgeMeasures t M e).restrict (Set.Ioc 0 t)) t)
    (htop : ∀ e : G.edgeSet, M e {t} = 0) (u v : V) :
    sadKernel G d r (fun e _ ↦ μ₀ e) (reverseEdgeMeasures t M) t u v =
      sadKernel G d r (fun e _ ↦ μ₀ e) M t v u := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [sadKernel_of_nonpos G d r _ _ le_rfl u v, sadKernel_of_nonpos G d r _ _ le_rfl v u]
    by_cases huv : u = v
    · subst huv; rfl
    · simp [huv, Ne.symm huv]
  · let S := causalFinsetOfGoodAllSlices hgood_rev {v} ∪
      causalFinsetOfGoodAllSlices hgood_fwd {u}
    let F := incidentEdgeFinset G hG.finite_neighborSet S
    have hF_rev : incidentEdgeFinset G
        (hgood_rev 0 (Finset.mem_range.mpr (sliceCount_pos d r t))).1 S = F := by
      ext e; simp only [F, mem_incidentEdgeFinset]
    have hF_fwd : incidentEdgeFinset G
        (hgood_fwd 0 (Finset.mem_range.mpr (sliceCount_pos d r t))).1 S = F := by
      ext e; simp only [F, mem_incidentEdgeFinset]
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht_pos hgood_rev Finset.subset_union_left
        (fun e _ ↦ μ₀ e) (diracProfile u),
      hF_rev, ← sadProfile_def,
      sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht_pos hgood_fwd Finset.subset_union_right
        (fun e _ ↦ μ₀ e) (diracProfile v),
      hF_fwd, ← sadProfile_def]
    let M₀ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 t)
    have hclean₀ : IsSimpleDisjointOn F M₀ (Set.Ioc 0 t) :=
      isSimpleDisjointOn_restrict_Ioc_of_isGoodAllSlices ht_pos hgood_fwd F
    have htop₀ : ∀ e ∈ F, M₀ e {t} = 0 := fun e _ ↦
      le_antisymm ((Measure.restrict_le_self _).trans_eq (htop e)) bot_le
    have hrev_eq : reverseEdgeMeasures t M₀ = reverseEdgeMeasures t M := by
      ext e
      simp only [reverseEdgeMeasures_apply, reverseMeasure_def, M₀]
      rw [Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioc_self]
    have hchron_eq :
        chronologicalEdges F M₀ 0 t (fun e _ ↦ μ₀ e.val) =
          chronologicalEdges F M 0 t (fun e _ ↦ μ₀ e.val) :=
      chronologicalEdges_restrict_of_subset F M Set.Subset.rfl (fun e _ ↦ μ₀ e.val)
    have hrev_chron := chronologicalEdges_reverseEdgeMeasures ht_pos hclean₀ htop₀
      (fun e _ ↦ μ₀ e.val)
    rw [hrev_eq, hchron_eq] at hrev_chron
    rw [hrev_chron, sadProfile_reverse_eq]

end DeterministicTimeReversal

section MeasurabilityOnClockSpace

private theorem isPoissonRandomMeasure_dirac_zero :
    TauCeti.Probability.IsPoissonRandomMeasure (Measure.dirac (0 : Measure ℝ)) id 0 := by
  have hpois0 : (poissonMeasure (0 : ℝ≥0)).map (Nat.cast : ℕ → ℝ≥0∞) = Measure.dirac 0 := by
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      refine le_antisymm prob_le_one ?_
      have hsub : ({0} : Set ℕ) ⊆ (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' s := by
        intro n hn
        rw [Set.mem_singleton_iff] at hn
        subst hn
        simpa using h0
      calc (1 : ℝ≥0∞) = poissonMeasure (0 : ℝ≥0) {0} := by
            rw [poissonMeasure_singleton]; simp
        _ ≤ poissonMeasure (0 : ℝ≥0) ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' s) := measure_mono hsub
    · rw [Set.indicator_of_notMem h0]
      have hsub : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' s ⊆ ({0} : Set ℕ)ᶜ := by
        intro n hn hne
        rw [Set.mem_singleton_iff] at hne
        subst hne
        exact h0 (by simpa using hn)
      refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
      rw [prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton]
      simp
  rw [TauCeti.Probability.isPoissonRandomMeasure_iff]
  refine ⟨measurable_id, fun n A hA _ ↦ ⟨?_, fun i ↦ ?_⟩, fun A _ htop ↦ by simp at htop⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s E hE
    dsimp only [id_eq]
    have hE_meas : ∀ i ∈ s, MeasurableSet ((fun m : Measure ℝ ↦ m (A i)) ⁻¹' E i) :=
      fun i hi ↦ (Measure.measurable_coe (hA i).1) (hE i hi)
    have h_inter_meas : MeasurableSet (⋂ i ∈ s, (fun m : Measure ℝ ↦ m (A i)) ⁻¹' E i) :=
      MeasurableSet.biInter s.countable_toSet hE_meas
    rw [Measure.dirac_apply' (0 : Measure ℝ) h_inter_meas]
    by_cases hall : ∀ i ∈ s, (0 : Measure ℝ) ∈ (fun m : Measure ℝ ↦ m (A i)) ⁻¹' E i
    · have hmem : (0 : Measure ℝ) ∈ ⋂ i ∈ s, (fun m : Measure ℝ ↦ m (A i)) ⁻¹' E i :=
        Set.mem_iInter₂.mpr hall
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i hi ↦ by
        rw [Measure.dirac_apply' (0 : Measure ℝ) (hE_meas i hi),
          Set.indicator_of_mem (hall i hi), Pi.one_apply]
    · push Not at hall
      obtain ⟨i₀, hi₀, hnot⟩ := hall
      have hnmem : (0 : Measure ℝ) ∉ ⋂ i ∈ s, (fun m : Measure ℝ ↦ m (A i)) ⁻¹' E i :=
        fun h ↦ hnot (Set.mem_iInter₂.mp h i₀ hi₀)
      rw [Set.indicator_of_notMem hnmem]
      symm
      refine Finset.prod_eq_zero hi₀ ?_
      rw [Measure.dirac_apply' (0 : Measure ℝ) (hE_meas i₀ hi₀), Set.indicator_of_notMem hnot]
  · refine ⟨(Measure.measurable_coe (hA i).1).aemeasurable, ?_⟩
    dsimp only [id_eq]
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero, hpois0]
    ext s hs
    rw [Measure.map_apply (Measure.measurable_coe (hA i).1) hs,
      Measure.dirac_apply' _ ((Measure.measurable_coe (hA i).1) hs),
      Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ≥0∞) ∈ s <;> simp [h0]

private noncomputable def zeroEdgePoissonMeasure {V : Type*} (G : SimpleGraph V) :
    Measure (G.edgeSet → Measure ℝ) :=
  Measure.infinitePi (fun _ : G.edgeSet ↦ Measure.dirac (0 : Measure ℝ))

private theorem iIndepFun_zeroEdgePoissonMeasure {V : Type*} (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun (fun (e : G.edgeSet) (M : G.edgeSet → Measure ℝ) ↦ M e)
      (zeroEdgePoissonMeasure G) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : G.edgeSet ↦ Measure.dirac (0 : Measure ℝ))

private theorem clockSigmaAlg_le_pi {V : Type*} (G : SimpleGraph V) (t : ℝ) :
    clockSigmaAlg G (fun (e : G.edgeSet) (M : G.edgeSet → Measure ℝ) ↦ M e) t ≤
      (inferInstance : MeasurableSpace (G.edgeSet → Measure ℝ)) := by
  have h_int0 : edgeIntensity 0 = 0 := by
    rw [edgeIntensity_def, ENNReal.ofReal_zero, zero_smul]
  have hprm₀ : TauCeti.Probability.IsPoissonRandomMeasure
      (Measure.dirac (0 : Measure ℝ)) id (edgeIntensity 0) := by
    rw [h_int0]
    exact isPoissonRandomMeasure_dirac_zero
  have hN_can : @IsEdgePoissonClocks V (G.edgeSet → Measure ℝ)
      (inferInstance : MeasurableSpace (G.edgeSet → Measure ℝ)) G 0
      (zeroEdgePoissonMeasure G)
      (fun (e : G.edgeSet) (M : G.edgeSet → Measure ℝ) ↦ M e) := by
    refine ⟨fun e ↦ ?_, iIndepFun_zeroEdgePoissonMeasure G⟩
    have hid : ProbabilityTheory.IdentDistrib id (fun M : G.edgeSet → Measure ℝ ↦ M e)
        (Measure.dirac (0 : Measure ℝ)) (zeroEdgePoissonMeasure G) :=
      ⟨measurable_id.aemeasurable, (measurable_pi_apply e).aemeasurable, by
        rw [Measure.map_id, zeroEdgePoissonMeasure, Measure.infinitePi_map_eval]⟩
    exact hprm₀.of_identDistrib (measurable_pi_apply e) hid
  exact @clockSigmaAlg_le V (G.edgeSet → Measure ℝ)
    (inferInstance : MeasurableSpace (G.edgeSet → Measure ℝ)) G 0
    (zeroEdgePoissonMeasure G) (fun (e : G.edgeSet) (M : G.edgeSet → Measure ℝ) ↦ M e)
    hN_can t

/-- Borel measurability of `sadKernel G d r μ M t u v` as a function of the clock measure family
`M : G.edgeSet → Measure ℝ`. -/
theorem measurable_sadKernel_of_measure {V : Type*} [Countable V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (r t : ℝ) (μ : Sym2 V → ℝ → ℝ) (hμ : ∀ e, Measurable (μ e))
    (u v : V) :
    Measurable (fun M : G.edgeSet → Measure ℝ ↦ sadKernel G d r μ M t u v) :=
  fun _ hs ↦ clockSigmaAlg_le_pi G t _
    (measurable_sadKernel hG r t μ hμ
      (fun (e : G.edgeSet) (M : G.edgeSet → Measure ℝ) ↦ M e) u v hs)

/-- Borel measurability of the good-slices event `IsGoodAllSlices` on `(0, t]` (`0 < t`) in the
product `σ`-algebra on `G.edgeSet → Measure ℝ`. -/
theorem measurableSet_isGoodAllSlices_of_measure {V : Type*} [Countable V] {G : SimpleGraph V}
    {d : ℕ} (hG : G.HasBoundedDegree d) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasurableSet
      {M : G.edgeSet → Measure ℝ |
        IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t} := by
  classical
  let N_id : G.edgeSet → (G.edgeSet → Measure ℝ) → Measure ℝ := fun e M ↦ M e
  let m_clk := clockSigmaAlg G N_id t
  have hm_eval : ∀ (e : G.edgeSet) {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Set.Ioc 0 t),
      Measurable[m_clk] (fun M : G.edgeSet → Measure ℝ ↦ M e I) := fun e {_} hI hsub ↦
    measurable_clockSigmaAlg_eval N_id t e hI hsub
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  let a (k : ℕ) : ℝ := (k : ℝ) * (t / (K : ℝ))
  let b (k : ℕ) : ℝ := ((k : ℝ) + 1) * (t / (K : ℝ))
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (Nat.cast_nonneg k) (div_nonneg ht.le hK_pos.le)
  have hab_le : ∀ k : ℕ, a k ≤ b k := fun k ↦ by
    dsimp [a, b]
    nlinarith [div_nonneg ht.le hK_pos.le]
  have hb_le_t : ∀ {k : ℕ}, k < K → b k ≤ t := by
    intro k hk
    dsimp [b]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    push_cast at hk1
    calc ((k : ℝ) + 1) * (t / (K : ℝ))
        ≤ (K : ℝ) * (t / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg ht.le hK_pos.le)
      _ = t := mul_div_cancel₀ t hK_pos.ne'
  have heq :
      {M : G.edgeSet → Measure ℝ |
        IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t} =
      ⋂ k ∈ Finset.range K,
        (⋂ x : V, ⋃ C : Finset V, ⋃ (_ : x ∈ C),
          ⋂ e ∈ incidentEdgeFinset G hG.finite_neighborSet C,
          ⋂ (_ : ∃ w ∈ e.val, w ∉ C),
            {M : G.edgeSet → Measure ℝ | M e (Set.Ioc (a k) (b k)) = 0}) ∩
        (⋂ F : Finset G.edgeSet,
          {M : G.edgeSet → Measure ℝ | DyadicSimpleDisjoint F (a k) (b k) M}) := by
    ext M
    simp only [isGoodAllSlices_iff, isGoodSlice_iff, Finset.mem_range, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro hgood k hk
      have hsub_ab : Set.Ioc (a k) (b k) ⊆ Set.Ioc 0 t :=
        Set.Ioc_subset_Ioc (ha_nonneg k) (hb_le_t hk)
      obtain ⟨_, hfin, hclean⟩ := hgood k hk
      refine ⟨fun x ↦ ?_, fun F ↦ ?_⟩
      · refine ⟨(hfin x).toFinset, (hfin x).mem_toFinset.mpr (SimpleGraph.Reachable.refl x), ?_⟩
        intro e he ⟨w, hwe, hw_not⟩
        rw [mem_incidentEdgeFinset] at he
        obtain ⟨z, hzC, hze⟩ := he
        rw [Set.Finite.mem_toFinset] at hzC hw_not
        by_contra hne0
        have hpos : 0 < M e (Set.Ioc (a k) (b k)) := pos_iff_ne_zero.mpr hne0
        rcases e with ⟨e_val, he_adj⟩
        induction e_val using Sym2.ind with
        | _ a₁ a₂ =>
          rw [Sym2.mem_iff] at hze hwe
          have hadj_s : (sliceGraph G (fun e' ↦ (M e').restrict (Set.Ioc 0 t))
              (a k) (b k)).Adj a₁ a₂ := ⟨he_adj, by
            rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab]
            exact hpos⟩
          rcases hze with rfl | rfl <;> rcases hwe with rfl | rfl
          · exact hw_not hzC
          · exact hw_not (hzC.trans hadj_s.reachable)
          · exact hw_not (hzC.trans hadj_s.symm.reachable)
          · exact hw_not hzC
      · have h0 := hclean F
        have hmono_le : ∀ e : G.edgeSet,
            (M e).restrict (Set.Ioc (a k) (b k)) ≤ (M e).restrict (Set.Ioc 0 t) :=
          fun e ↦ Measure.restrict_mono hsub_ab le_rfl
        refine (dyadicSimpleDisjoint_iff (hab_le k)).mpr ⟨fun e he ↦ ?_, fun e he ↦ ?_,
          fun e he s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne s hs ↦ ?_⟩
        · have h1 : (((M e).restrict (Set.Ioc 0 t)).restrict
              (Set.Ioc (a k) (b k))).IsIntegerValued := (h0.1 e he).restrict
          rwa [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab] at h1
        · have h1 := h0.2.1 e he
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab] at h1
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
          exact h1
        · exact (hmono_le e {s}).trans (h0.2.2.1 e he s hs)
        · rcases h0.2.2.2 e₁ he₁ e₂ he₂ hne s hs with h1 | h2
          · exact Or.inl (le_antisymm ((hmono_le e₁ {s}).trans_eq h1) bot_le)
          · exact Or.inr (le_antisymm ((hmono_le e₂ {s}).trans_eq h2) bot_le)
    · intro hall
      have h_int_all : ∀ e : G.edgeSet, ((M e).restrict (Set.Ioc 0 t)).IsIntegerValued := by
        intro e
        rw [Measure.isIntegerValued_def]
        intro A hA hA_fin
        have hpart : A ∩ Set.Ioc 0 t = ⋃ k ∈ Finset.range K, A ∩ Set.Ioc (a k) (b k) := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Finset.mem_range, Set.mem_iUnion, exists_prop]
          refine ⟨fun ⟨hsA, hs0, hst⟩ ↦ ?_, ?_⟩
          · have hstep_pos : 0 < t / (K : ℝ) := div_pos ht hK_pos
            have hq_pos : 0 < s / (t / (K : ℝ)) := div_pos hs0 hstep_pos
            have hq_le : s / (t / (K : ℝ)) ≤ (K : ℝ) := by
              rw [div_le_iff₀ hstep_pos]
              calc s ≤ t := hst
                _ = (K : ℝ) * (t / (K : ℝ)) := (mul_div_cancel₀ t hK_pos.ne').symm
            have hceil_pos : 1 ≤ ⌈s / (t / (K : ℝ))⌉₊ :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
            have hceil_le : ⌈s / (t / (K : ℝ))⌉₊ ≤ K := Nat.ceil_le.mpr hq_le
            let k₀ : ℕ := ⌈s / (t / (K : ℝ))⌉₊ - 1
            have hk₀_succ : k₀ + 1 = ⌈s / (t / (K : ℝ))⌉₊ := Nat.sub_add_cancel hceil_pos
            have hk₀_cast : ((k₀ : ℝ) + 1) = (⌈s / (t / (K : ℝ))⌉₊ : ℝ) := by
              exact_mod_cast hk₀_succ
            refine ⟨k₀, by omega, hsA, ?_, ?_⟩
            · dsimp [a]
              rw [← lt_div_iff₀ hstep_pos]
              have hlt_ceil : (⌈s / (t / (K : ℝ))⌉₊ : ℝ) < s / (t / (K : ℝ)) + 1 :=
                Nat.ceil_lt_add_one hq_pos.le
              linarith
            · dsimp [b]
              rw [← div_le_iff₀ hstep_pos, hk₀_cast]
              exact Nat.le_ceil (s / (t / (K : ℝ)))
          · rintro ⟨k, hk, hsA, hsa, hsb⟩
            exact ⟨hsA, lt_of_le_of_lt (ha_nonneg k) hsa, hsb.trans (hb_le_t hk)⟩
        have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
            (fun k ↦ A ∩ Set.Ioc (a k) (b k)) := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro s hsi hsj
          have hstep_pos : 0 < t / (K : ℝ) := div_pos ht hK_pos
          dsimp [a, b] at hsi hsj
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
            have hle : ((i : ℝ) + 1) * (t / (K : ℝ)) ≤ (j : ℝ) * (t / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hstep_pos.le
            linarith [hsi.2.2, hsj.2.1]
          · exact hij rfl
          · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
            have hle : ((j : ℝ) + 1) * (t / (K : ℝ)) ≤ (i : ℝ) * (t / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hstep_pos.le
            linarith [hsj.2.2, hsi.2.1]
        have hsum_eq : ((M e).restrict (Set.Ioc 0 t)) A =
            ∑ k ∈ Finset.range K, ((M e).restrict (Set.Ioc (a k) (b k))) A := by
          rw [Measure.restrict_apply hA, hpart,
            measure_biUnion_finset hdisj (fun _ _ ↦ hA.inter measurableSet_Ioc)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Measure.restrict_apply hA]
        rw [hsum_eq] at hA_fin ⊢
        have hterm : ∀ k : ℕ, k < K →
            ∃ n : ℕ, ((M e).restrict (Set.Ioc (a k) (b k))) A = n := by
          intro k hk_lt
          have hk : k ∈ Finset.range K := Finset.mem_range.mpr hk_lt
          have h0 := ((dyadicSimpleDisjoint_iff (hab_le k)).mp ((hall k hk_lt).2 {e})).1
            e (Finset.mem_singleton_self e)
          have hlt_k : ((M e).restrict (Set.Ioc (a k) (b k))) A < ∞ :=
            lt_of_le_of_lt (Finset.single_le_sum
              (f := fun k' ↦ ((M e).restrict (Set.Ioc (a k') (b k'))) A)
              (fun _ _ ↦ bot_le) hk) hA_fin
          exact h0.exists_eq_natCast hA hlt_k
        choose f hf using hterm
        refine ⟨∑ k ∈ (Finset.range K).attach, f k.1 (Finset.mem_range.mp k.2), ?_⟩
        rw [← Finset.sum_attach (Finset.range K)
          (fun k ↦ ((M e).restrict (Set.Ioc (a k) (b k))) A)]
        push_cast
        exact Finset.sum_congr rfl fun k _ ↦ hf k.1 (Finset.mem_range.mp k.2)
      intro k hk
      have hsub_ab : Set.Ioc (a k) (b k) ⊆ Set.Ioc 0 t :=
        Set.Ioc_subset_Ioc (ha_nonneg k) (hb_le_t hk)
      obtain ⟨hbox, hdyad⟩ := hall k hk
      refine ⟨hG.finite_neighborSet, fun x ↦ ?_, fun F ↦ ?_⟩
      · obtain ⟨C, hxC, hsealed⟩ := hbox x
        refine C.finite_toSet.subset fun y hy ↦ ?_
        obtain ⟨p⟩ := hy
        induction p with
        | nil => exact hxC
        | @cons a₁ a₂ _ hadj _ ih =>
          refine ih ?_
          by_contra ha₂
          have he_mem : (⟨s(a₁, a₂), hadj.1⟩ : G.edgeSet) ∈
              incidentEdgeFinset G hG.finite_neighborSet C :=
            mem_incidentEdgeFinset.mpr ⟨a₁, hxC, Sym2.mem_mk_left a₁ a₂⟩
          have h0 := hsealed ⟨s(a₁, a₂), hadj.1⟩ he_mem ⟨a₂, Sym2.mem_mk_right a₁ a₂, ha₂⟩
          have hpos := hadj.2
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab, h0] at hpos
          exact lt_irrefl 0 hpos
      · have h0 := (dyadicSimpleDisjoint_iff (hab_le k)).mp (hdyad F)
        refine ⟨fun e _ ↦ h_int_all e, fun e he ↦ ?_, fun e he s hs ↦ ?_,
          fun e₁ he₁ e₂ he₂ hne s hs ↦ ?_⟩
        · have h1 := h0.2.1 e he
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self] at h1
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub_ab]
          exact h1
        · have h1 := h0.2.2.1 e he s hs
          rw [Measure.restrict_apply (measurableSet_singleton s),
            Set.singleton_inter_of_mem hs] at h1
          rw [Measure.restrict_apply (measurableSet_singleton s),
            Set.singleton_inter_of_mem (hsub_ab hs)]
          exact h1
        · rcases h0.2.2.2 e₁ he₁ e₂ he₂ hne s hs with h1 | h2
          · left
            rw [Measure.restrict_apply (measurableSet_singleton s),
              Set.singleton_inter_of_mem hs] at h1
            rw [Measure.restrict_apply (measurableSet_singleton s),
              Set.singleton_inter_of_mem (hsub_ab hs)]
            exact h1
          · right
            rw [Measure.restrict_apply (measurableSet_singleton s),
              Set.singleton_inter_of_mem hs] at h2
            rw [Measure.restrict_apply (measurableSet_singleton s),
              Set.singleton_inter_of_mem (hsub_ab hs)]
            exact h2
  refine clockSigmaAlg_le_pi G t _ ?_
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k hk ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iUnion fun C ↦
      MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biInter _ fun e _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    exact (hm_eval e measurableSet_Ioc (Set.Ioc_subset_Ioc (ha_nonneg k) (hb_le_t hk_lt)))
      (measurableSet_singleton 0)
  · refine MeasurableSet.iInter fun F ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    exact measurableSet_dyadicSimpleDisjoint N_id t F (ha_nonneg k) (hab_le k) (hb_le_t hk_lt)

end MeasurabilityOnClockSpace

section DistributionalSymmetry

private theorem ae_forall_edge_singleton_eq_zero {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ e : G.edgeSet, N e ω {t} = 0 := by
  have := hN.isProbabilityMeasure
  rw [ae_all_iff]
  intro e
  have h_int : edgeIntensity r {t} = 0 := by
    rw [edgeIntensity_def, smul_apply, Measure.restrict_apply (measurableSet_singleton t),
      smul_eq_mul]
    have hvol : volume ({t} ∩ Set.Ioi 0) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans (by simp)) bot_le
    rw [hvol, mul_zero]
  have hlaw := (hN.isPoissonRandomMeasure e).hasLaw (measurableSet_singleton t)
    (by rw [h_int]; exact ENNReal.zero_lt_top)
  rw [h_int, ENNReal.toNNReal_zero] at hlaw
  have hm : Measurable (fun ω ↦ N e ω {t}) :=
    (Measure.measurable_coe (measurableSet_singleton t)).comp
      (hN.isPoissonRandomMeasure e).measurable
  have hset : MeasurableSet {ω | N e ω {t} = 0} := hm (measurableSet_singleton 0)
  have hprob1 : P {ω | N e ω {t} = 0} = 1 := by
    have hpre : {ω | N e ω {t} = 0} = (fun ω ↦ N e ω {t}) ⁻¹' {0} := rfl
    have hnat : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
      ext n; simp
    rw [hpre, ← Measure.map_apply hm (measurableSet_singleton 0), hlaw.map_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0), hnat,
      poissonMeasure_singleton]
    simp
  rw [ae_iff]
  have hcompl : {ω | ¬ N e ω {t} = 0} = ({ω | N e ω {t} = 0})ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hset, hprob1]
  simp

/-- Distributional symmetry of the continuous-time SAD transition kernel (Proposition 3.1):
for any countable bounded-degree graph `G`, clock rate `r ≥ 0`, time `t : ℝ`, constant edge
averaging weights `μ₀ : Sym2 V → ℝ`, and vertices `u, v : V`, the random variables `ξ_t(u, v)` and
`ξ_t(v, u)` are identically distributed. -/
theorem sadKernel_identDistrib_swap {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (μ₀ : Sym2 V → ℝ) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (u v : V) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t u v)
      (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t v u) P P := by
  by_cases ht : t ≤ 0
  · have h1 : (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t u v) =
        fun _ ↦ diracProfile u v := by
      ext ω; exact sadKernel_of_nonpos G d r _ _ ht u v
    have h2 : (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t v u) =
        fun _ ↦ diracProfile u v := by
      ext ω
      rw [sadKernel_of_nonpos G d r _ _ ht v u]
      by_cases huv : u = v
      · subst huv; rfl
      · simp [huv, Ne.symm huv]
    rw [h1, h2]
    exact ProbabilityTheory.IdentDistrib.refl measurable_const.aemeasurable
  · push Not at ht
    have hm_ker : Measurable (fun M : G.edgeSet → Measure ℝ ↦
        sadKernel G d r (fun e _ ↦ μ₀ e) M t u v) :=
      measurable_sadKernel_of_measure hG r t (fun e _ ↦ μ₀ e) (fun _ ↦ measurable_const) u v
    have hid_rev := (hN.identDistrib_reverseEdgeMeasures t).comp hm_ker
    have hae_top : ∀ᵐ ω ∂P, ∀ e : G.edgeSet, N e ω {t} = 0 :=
      ae_forall_edge_singleton_eq_zero hN t
    have hae_good_fwd : ∀ᵐ ω ∂P,
        IsGoodAllSlices G d r (fun e ↦ (N e ω).restrict (Set.Ioc 0 t)) t := by
      filter_upwards [hN.ae_isGoodAllSlices hG hr ht.le] with ω hgood
      exact isGoodAllSlices_restrict_Ioc ht.le hgood
    have hS_meas : MeasurableSet {M : G.edgeSet → Measure ℝ |
        IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t} :=
      measurableSet_isGoodAllSlices_of_measure hG r ht
    have hae_ioo_good : ∀ᵐ ω ∂P,
        IsGoodAllSlices G d r
          (fun e ↦ ((N e ω).restrict (Set.Ioo 0 t)).restrict (Set.Ioc 0 t)) t := by
      filter_upwards [hae_top, hae_good_fwd] with ω htop hgood
      have heq : (fun e ↦ ((N e ω).restrict (Set.Ioo 0 t)).restrict (Set.Ioc 0 t)) =
          (fun e ↦ (N e ω).restrict (Set.Ioc 0 t)) := by
        ext e A hA
        rw [Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_right.mpr Set.Ioo_subset_Ioc_self,
          Measure.restrict_apply hA, Measure.restrict_apply hA, ← Set.Ioo_union_right ht,
          Set.inter_union_distrib_left]
        have hnull : N e ω (A ∩ {t}) = 0 :=
          le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (htop e)) bot_le
        have hdisj : Disjoint (A ∩ Set.Ioo 0 t) (A ∩ {t}) :=
          Disjoint.mono Set.inter_subset_right Set.inter_subset_right
            (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl t h.2)
        rw [measure_union hdisj (hA.inter (measurableSet_singleton t)), hnull, add_zero]
      rwa [heq]
    have hae_good_rev : ∀ᵐ ω ∂P,
        IsGoodAllSlices G d r
          (fun e ↦ (reverseEdgeMeasures t (fun e' ↦ N e' ω) e).restrict (Set.Ioc 0 t)) t :=
      ((hN.identDistrib_reverseEdgeMeasures t).symm).ae_snd hS_meas hae_ioo_good
    have hae_ioo_eq :
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e)
          (fun e ↦ (N e ω).restrict (Set.Ioo 0 t)) t u v) =ᵐ[P]
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t u v) := by
      filter_upwards [hae_top] with ω htop
      exact sadKernel_restrict_Ioo_eq_of_singleton_top_eq_zero ht (fun e _ ↦ μ₀ e) htop u v
    have hae_rev_swap :
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e)
          (reverseEdgeMeasures t (fun e ↦ N e ω)) t u v) =ᵐ[P]
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t v u) := by
      filter_upwards [hae_top, hae_good_fwd, hae_good_rev] with ω htop hgf hgr
      exact sadKernel_reverseEdgeMeasures hG ht.le μ₀ hgf hgr htop u v
    have h_ioo_id : ProbabilityTheory.IdentDistrib
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ (N e ω).restrict (Set.Ioo 0 t)) t u v)
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t u v) P P :=
      ProbabilityTheory.IdentDistrib.of_ae_eq hid_rev.aemeasurable_snd hae_ioo_eq
    have h_rev_id : ProbabilityTheory.IdentDistrib
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (reverseEdgeMeasures t (fun e ↦ N e ω)) t u v)
        (fun ω ↦ sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t v u) P P :=
      ProbabilityTheory.IdentDistrib.of_ae_eq hid_rev.aemeasurable_fst hae_rev_swap
    exact (h_rev_id.symm.trans (hid_rev.trans h_ioo_id)).symm

/-- Equality of expected SAD transition weights `𝔼[ξ_t(u, v)] = 𝔼[ξ_t(v, u)]` on any countable
bounded-degree graph `G` (`main.tex`, Section 3). -/
theorem integral_sadKernel_swap {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (μ₀ : Sym2 V → ℝ) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (u v : V) :
    ∫ ω, sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t u v ∂P =
      ∫ ω, sadKernel G d r (fun e _ ↦ μ₀ e) (fun e ↦ N e ω) t v u ∂P :=
  (sadKernel_identDistrib_swap hG hr t μ₀ hN u v).integral_eq

end DistributionalSymmetry

end Papers.arxiv_2408_06859
end
