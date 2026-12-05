/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18153.SymmetryFixedPoints
public import Papers.arxiv_2403_18153.WeightedTree

/-!
# Fixed Points of $\pi_{1,2}$ and $\pi_{2,2}$ on Finite Gromov $0$-Hyperbolic Spaces

Classifies fixed points of the stationary distribution mappings $\pi_{1,2}$ and $\pi_{2,2}$ on
finite Gromov $0$-hyperbolic metric spaces with distinct pairwise distances, proved purely under
standard Lean axioms:

1. Finite-space singleton mass identities (`sum_measureReal_singleton`,
   `measureReal_finset_eq_sum`, and `bind_nearestKernel_singleton_real`).
2. Non-existence of full-support invariant probability distributions on any finite Gromov
   $0$-hyperbolic metric space with at least $3$ points and distinct pairwise distances
   (`no_fullSupport_invariant_of_isGromovHyperbolic_zero`), proved via diameter-maximizing point
   pairs and the $0$-hyperbolic four-point inequality.
3. Exact uniformity of any two-point supported $\pi_{1,2}$-invariant probability measure
   (`eq_twoPointProb_of_invariant_card_two`).
4. Omnipresence of every $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability measure on any finite
   Gromov $0$-hyperbolic metric space with distinct pairwise distances
   (`omnipresent_of_invariant_isGromovHyperbolic_zero`), by restricting to the support subtype.

## Main declarations

* `Papers.arxiv_2403_18153.sum_measureReal_singleton`,
  `Papers.arxiv_2403_18153.measureReal_finset_eq_sum`,
  `Papers.arxiv_2403_18153.bind_nearestKernel_singleton_real`: real-valued finite-space
  singleton mass summation and Markov invariance balance equations.
* `Papers.arxiv_2403_18153.no_fullSupport_invariant_of_isGromovHyperbolic_zero`: non-existence
  of full-support $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability measures on finite
  $0$-hyperbolic spaces of cardinality at least $3$ with distinct pairwise distances.
* `Papers.arxiv_2403_18153.eq_twoPointProb_of_invariant_card_two`: uniqueness of the uniform
  two-point distribution among two-point supported $\pi_{1,2}$-invariant probability measures.
* `Papers.arxiv_2403_18153.omnipresent_of_invariant_isGromovHyperbolic_zero`: every
  $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability measure on a finite $0$-hyperbolic space with
  distinct pairwise distances is omnipresent.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 6
  (`\label{sec:tree}`, eq. `\label{distinct}`, Theorem `\ref{Conj}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section FiniteMeasureHelpers

/-- The real singleton masses of a probability measure on a finite type sum to `1`. -/
theorem sum_measureReal_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : ProbabilityMeasure S) :
    ∑ s : S, (θ : Measure S).real {s} = 1 := by
  have hsum : (∑ s : S, (θ : Measure S) {s}) = 1 := by
    rw [MeasureTheory.sum_measure_singleton (μ := (θ : Measure S)) (s := Finset.univ),
      Finset.coe_univ, measure_univ]
  have htoReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun s _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at htoReal
  simpa only [measureReal_def] using htoReal

/-- The real measure of a finite set equals the sum of its real singleton masses. -/
theorem measureReal_finset_eq_sum {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : ProbabilityMeasure S) (A : Finset S) :
    (θ : Measure S).real (A : Set S) = ∑ s ∈ A, (θ : Measure S).real {s} := by
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton (μ := (θ : Measure S)) (s := A),
    ENNReal.toReal_sum (fun s _ ↦ measure_ne_top _ _)]
  rfl

/-- Real singleton balance equation for an invariant probability measure of `nearestKernel θ j k`
on a finite metric space. -/
theorem bind_nearestKernel_singleton_real {S : Type*} [Fintype S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) {j k : ℕ}
    (hinv : (nearestKernel θ j k).Invariant (θ : Measure S)) (a : S) :
    (θ : Measure S).real {a} =
      ∑ s : S, (θ : Measure S).real {s} * (nearestKernel θ j k s).real {a} := by
  have heq := congrArg (fun m : Measure S ↦ (m {a}).toReal) hinv.def
  rw [Measure.bind_apply (measurableSet_singleton a) (Kernel.aemeasurable _),
    lintegral_fintype, ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top
      (measure_ne_top _ _) (measure_ne_top _ _))] at heq
  simpa only [ENNReal.toReal_mul, mul_comm, measureReal_def] using heq.symm

private lemma singleton_measureReal_lt_one {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : ProbabilityMeasure S)
    (hsupp : ∀ s : S, 0 < (θ : Measure S) {s}) (hcard : 2 ≤ Fintype.card S) (a : S) :
    (θ : Measure S).real {a} < 1 := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
  obtain ⟨b, hba⟩ : ∃ b : S, b ≠ a := by
    by_cases hxa : x = a
    · exact ⟨y, hxa ▸ hxy.symm⟩
    · exact ⟨x, hxa⟩
  have hle : (θ : Measure S).real {a} + (θ : Measure S).real {b} ≤ 1 := by
    rw [← sum_measureReal_singleton θ]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (θ : Measure S).real {x})
      (Finset.subset_univ ({a, b} : Finset S)) (fun _ _ _ ↦ measureReal_nonneg)
    rwa [Finset.sum_pair hba.symm] at hs
  have hpos : 0 < (θ : Measure S).real {b} :=
    ENNReal.toReal_pos (hsupp b).ne' (measure_ne_top _ _)
  linarith

end FiniteMeasureHelpers

section ZeroHyperbolicNoFullSupport

private lemma nearestKernel_one_two_singleton_eq_sq_of_uniquely_farthest {S : Type*}
    [Finite S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (θ : ProbabilityMeasure S) {s a : S}
    (hfar : ∀ t : S, t ≠ a → dist s t < dist s a) :
    (nearestKernel θ 1 2 s).real {a} = (θ : Measure S).real {a} ^ 2 := by
  let P : Set (Fin 2 → S) := Set.pi Set.univ (fun _ : Fin 2 ↦ ({a} : Set S))
  have hP : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton a
  have hker : nearestKernel θ 1 2 s {a} = (θ : Measure S) {a} ^ 2 := by
    rw [nearestKernel_apply_of_le (by decide) (by decide) s (measurableSet_singleton a)]
    have hfun : (fun y : Fin 2 → S ↦ ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator 1 (y i)) = P.indicator 1 := by
      funext y
      by_cases hy : y ∈ P
      · have hya : ∀ i : Fin 2, y i = a := fun i ↦ by
          simpa [P] using hy i (Set.mem_univ i)
        have hsum : ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y i) =
            ((tieGroup s y 1).card : ℝ≥0∞) := by
          simp [hya, nsmul_eq_mul]
        have hpos : ((tieGroup s y 1).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (tieGroup_nonempty s y (by decide) (by decide)).card_pos.ne'
        rw [hsum, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _),
          Set.indicator_of_mem hy, Pi.one_apply]
      · have hnot : ∃ i₁ : Fin 2, y i₁ ≠ a := by
          by_contra hall
          push Not at hall
          exact hy fun i _ ↦ hall i
        obtain ⟨i₁, hi₁⟩ := hnot
        have hzero : ∀ i ∈ tieGroup s y 1,
            ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y i) = 0 := by
          intro i hi
          rw [mem_tieGroup] at hi
          have hc0 : closerCount s y i = 0 := by omega
          rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
          have hle : dist s (y i) ≤ dist s (y i₁) :=
            not_lt.mp (hc0 (Finset.mem_univ i₁))
          have hne : y i ≠ a := fun hia ↦ by
            have hlt : dist s (y i₁) < dist s a := hfar (y i₁) hi₁
            rw [hia] at hle
            linarith
          simp [Set.indicator_of_notMem, hne]
        rw [Finset.sum_eq_zero hzero, mul_zero, Set.indicator_of_notMem hy]
    rw [hfun, lintegral_indicator hP]
    simp only [Pi.one_apply, setLIntegral_one]
    rw [Measure.pi_pi]
    simp
  rw [measureReal_def, hker, ENNReal.toReal_pow, measureReal_def]

private lemma pi_two_event_union_real {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : ProbabilityMeasure S) (a : S) :
    (Measure.pi fun _ : Fin 2 ↦ (θ : Measure S)).real {y : Fin 2 → S | y 0 = a ∨ y 1 = a} =
      2 * (θ : Measure S).real {a} - (θ : Measure S).real {a} ^ 2 := by
  let μ₂ := Measure.pi (fun _ : Fin 2 ↦ (θ : Measure S))
  let E₀ : Set (Fin 2 → S) := Set.pi Set.univ fun i ↦ if i = 0 then {a} else Set.univ
  let E₁ : Set (Fin 2 → S) := Set.pi Set.univ fun i ↦ if i = 1 then {a} else Set.univ
  have hE₁_meas : MeasurableSet E₁ :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> simp
  have hE_eq : {y : Fin 2 → S | y 0 = a ∨ y 1 = a} = E₀ ∪ E₁ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies, E₀, E₁]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl fun i ↦ by fin_cases i <;> simp [h0])
        (fun h1 ↦ Or.inr fun i ↦ by fin_cases i <;> simp [h1]),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by simpa using h0 0))
        (fun h1 ↦ Or.inr (by simpa using h1 1))⟩
  have hE_inter : E₀ ∩ E₁ = Set.pi Set.univ fun _ : Fin 2 ↦ ({a} : Set S) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, E₀, E₁]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i; exacts [by simpa using h0 0, by simpa using h1 1],
      fun h ↦ ⟨fun i ↦ by split_ifs <;> simp [h i], fun i ↦ by split_ifs <;> simp [h i]⟩⟩
  have hμ₀ : μ₂.real E₀ = (θ : Measure S).real {a} := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]; simp [measureReal_def]
  have hμ₁ : μ₂.real E₁ = (θ : Measure S).real {a} := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]; simp [measureReal_def]
  have hμ_inter : μ₂.real (E₀ ∩ E₁) = (θ : Measure S).real {a} ^ 2 := by
    rw [hE_inter, measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
    simp [measureReal_def, sq]
  have hunion := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ₂) E₀ hE₁_meas)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hunion
  change μ₂.real (E₀ ∪ E₁) + μ₂.real (E₀ ∩ E₁) = μ₂.real E₀ + μ₂.real E₁ at hunion
  rw [hE_eq]; linarith

private lemma nearestKernel_one_two_singleton_le_and_lt {S : Type*} [Finite S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S) (s a : S) :
    (nearestKernel θ 1 2 s).real {a} ≤
        2 * (θ : Measure S).real {a} - (θ : Measure S).real {a} ^ 2 ∧
      (s ≠ a → 0 < (θ : Measure S) {s} → 0 < (θ : Measure S) {a} →
        (nearestKernel θ 1 2 s).real {a} <
          2 * (θ : Measure S).real {a} - (θ : Measure S).real {a} ^ 2) := by
  let μ₂ := Measure.pi (fun _ : Fin 2 ↦ (θ : Measure S))
  let E : Set (Fin 2 → S) := {y : Fin 2 → S | y 0 = a ∨ y 1 = a}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_singleton a).preimage (measurable_pi_apply 0)).union
      ((measurableSet_singleton a).preimage (measurable_pi_apply 1))
  have hE_real : μ₂.real E = 2 * (θ : Measure S).real {a} - (θ : Measure S).real {a} ^ 2 :=
    pi_two_event_union_real θ a
  have hbound : ∀ (B : Set (Fin 2 → S)), MeasurableSet B →
      (∀ y, ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator 1 (y i) ≤ B.indicator 1 y) →
      (nearestKernel θ 1 2 s).real {a} ≤ μ₂.real B := by
    intro B hB hle
    have hker : nearestKernel θ 1 2 s {a} ≤ μ₂ B := by
      rw [nearestKernel_apply_of_le (by decide) (by decide) s (measurableSet_singleton a)]
      refine (lintegral_mono hle).trans_eq ?_
      rw [lintegral_indicator hB]; simp only [Pi.one_apply, setLIntegral_one]; rfl
    exact ENNReal.toReal_mono (measure_ne_top _ _) hker
  have hle_E : ∀ y : Fin 2 → S,
      ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator 1 (y i) ≤ E.indicator 1 y := by
    intro y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      have hsum_le : ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y i) ≤
          ((tieGroup s y 1).card : ℝ≥0∞) := by
        calc
          ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y i)
            ≤ ∑ _i ∈ tieGroup s y 1, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ by
              by_cases hmem : y i ∈ ({a} : Set S) <;> simp [hmem]
          _ = ((tieGroup s y 1).card : ℝ≥0∞) := by simp
      calc
        ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator 1 (y i)
          ≤ ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ * ((tieGroup s y 1).card : ℝ≥0∞) := by gcongr
        _ ≤ 1 := ENNReal.inv_mul_le_one _
    · have hnot : ∀ i : Fin 2, y i ≠ a := fun i hi ↦ hy (by
        fin_cases i; exacts [Or.inl hi, Or.inr hi])
      have hzero : ∀ i ∈ tieGroup s y 1, ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y i) = 0 :=
        fun i _ ↦ Set.indicator_of_notMem (hnot i) 1
      rw [Finset.sum_eq_zero hzero, mul_zero]; exact bot_le
  refine ⟨(hbound E hE_meas hle_E).trans_eq hE_real, fun hsa hθs hθa ↦ ?_⟩
  let y₀ : Fin 2 → S := fun i ↦ if i = 0 then s else a
  have hy₀E : y₀ ∈ E := Or.inr rfl
  have hy₀_sing : ({y₀} : Set (Fin 2 → S)) = Set.pi Set.univ fun i ↦ {y₀ i} := by
    ext y; simp [Set.mem_pi, funext_iff, Fin.forall_fin_two]
  have hy₀_meas : MeasurableSet ({y₀} : Set (Fin 2 → S)) := by
    rw [hy₀_sing]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hy₀_zero : ((tieGroup s y₀ 1).card : ℝ≥0∞)⁻¹ *
      ∑ i ∈ tieGroup s y₀ 1, ({a} : Set S).indicator 1 (y₀ i) = 0 := by
    have h1_not : (1 : Fin 2) ∉ tieGroup s y₀ 1 := by
      rw [mem_tieGroup, not_and_or]; left; rw [not_lt, closerCount_def]
      exact Finset.card_pos.mpr ⟨0, by simp [y₀, dist_pos.mpr hsa]⟩
    have hsum0 : ∑ i ∈ tieGroup s y₀ 1, ({a} : Set S).indicator (1 : S → ℝ≥0∞) (y₀ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i = 0 := by fin_cases i; exacts [rfl, (h1_not hi).elim]
      simp [hi0, y₀, Set.indicator_of_notMem (show s ∉ ({a} : Set S) from hsa)]
    rw [hsum0, mul_zero]
  have hle_diff : ∀ y : Fin 2 → S,
      ((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup s y 1, ({a} : Set S).indicator 1 (y i) ≤
      (E \ {y₀}).indicator 1 y := by
    intro y
    by_cases hy : y = y₀
    · subst hy; rw [hy₀_zero]; exact bot_le
    · by_cases hyE : y ∈ E
      · rw [Set.indicator_of_mem (⟨hyE, hy⟩ : y ∈ E \ {y₀}), Pi.one_apply]
        exact (hle_E y).trans_eq (Set.indicator_of_mem hyE 1)
      · rw [Set.indicator_of_notMem (fun h : y ∈ E \ {y₀} ↦ hyE h.1)]
        exact (hle_E y).trans_eq (Set.indicator_of_notMem hyE 1)
  have hμ_diff : μ₂.real (E \ {y₀}) = μ₂.real E - μ₂.real {y₀} := by
    have hsub : {y₀} ⊆ E := Set.singleton_subset_iff.mpr hy₀E
    rw [measureReal_def, measure_sdiff hsub hy₀_meas.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
      measureReal_def, measureReal_def]
  have hμ_y₀ : 0 < μ₂.real {y₀} := by
    have hpos : 0 < μ₂ {y₀} := by
      rw [hy₀_sing, Measure.pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_pos hθs.ne' hθa.ne'
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hle_res := hbound (E \ {y₀}) (hE_meas.diff hy₀_meas) hle_diff
  linarith

private lemma half_le_measureReal_of_uniquely_farthest {S : Type*} [Fintype S] [DecidableEq S]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S)
    (hsupp : ∀ s : S, 0 < (θ : Measure S) {s})
    (h12 : nearestStationary θ 1 2 = θ) {a : S} (ha_lt : (θ : Measure S).real {a} < 1)
    {A B : Finset S} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hfar : ∀ s ∈ B, ∀ t : S, t ≠ a → dist s t < dist s a) :
    1 / 2 ≤ (θ : Measure S).real (A : Set S) ∧
      ((A \ {a}).Nonempty → 1 / 2 < (θ : Measure S).real (A : Set S)) := by
  have hinv : (nearestKernel θ 1 2).Invariant (θ : Measure S) := by
    simpa only [h12] using nearestStationary_invariant θ (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
  have hbind := bind_nearestKernel_singleton_real θ hinv a
  have hsplit : (∑ s : S, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}) =
      (∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}) +
      (∑ s ∈ B, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}) := by
    rw [← Finset.sum_union hdisj, hunion]
  let p : ℝ := (θ : Measure S).real {a}
  let qA : ℝ := (θ : Measure S).real (A : Set S)
  let qB : ℝ := (θ : Measure S).real (B : Set S)
  have hp0 : 0 < p := ENNReal.toReal_pos (hsupp a).ne' (measure_ne_top _ _)
  have hqA_sum : qA = ∑ s ∈ A, (θ : Measure S).real {s} := measureReal_finset_eq_sum θ A
  have hqB_sum : qB = ∑ s ∈ B, (θ : Measure S).real {s} := measureReal_finset_eq_sum θ B
  have hqAB : qA + qB = 1 := by
    rw [hqA_sum, hqB_sum, ← Finset.sum_union hdisj, hunion]
    exact sum_measureReal_singleton θ
  have hB_eq : ∑ s ∈ B, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a} =
      qB * p ^ 2 := by
    calc
      ∑ s ∈ B, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}
        = ∑ s ∈ B, (θ : Measure S).real {s} * p ^ 2 := Finset.sum_congr rfl fun s hs ↦ by
          rw [nearestKernel_one_two_singleton_eq_sq_of_uniquely_farthest θ (hfar s hs)]
      _ = qB * p ^ 2 := by rw [← Finset.sum_mul, ← hqB_sum]
  have hA_le : ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a} ≤
      qA * (2 * p - p ^ 2) := by
    calc
      ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}
        ≤ ∑ s ∈ A, (θ : Measure S).real {s} * (2 * p - p ^ 2) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (nearestKernel_one_two_singleton_le_and_lt θ s a).1
            measureReal_nonneg
      _ = qA * (2 * p - p ^ 2) := by rw [← Finset.sum_mul, ← hqA_sum]
  have h2 : qB = 1 - qA := by linarith
  have hp_le : p ≤ qA * (2 * p - p ^ 2) + (1 - qA) * p ^ 2 := by
    have h1 : p = ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a} +
        qB * p ^ 2 := by linarith
    rw [h2] at h1; linarith
  have hprod_le : p * (1 - p) * (1 - 2 * qA) ≤ 0 := by nlinarith
  have hpos_pp : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr ha_lt)
  have hhalf_le : 1 / 2 ≤ qA := by
    by_contra hlt; push Not at hlt
    have : 0 < p * (1 - p) * (1 - 2 * qA) := mul_pos hpos_pp (by linarith)
    linarith
  refine ⟨hhalf_le, fun hne ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hs₀
  have hlt_s₀ := (nearestKernel_one_two_singleton_le_and_lt θ s₀ a).2 hs₀.2 (hsupp s₀) (hsupp a)
  have hs₀_pos : 0 < (θ : Measure S).real {s₀} :=
    ENNReal.toReal_pos (hsupp s₀).ne' (measure_ne_top _ _)
  have hA_lt : ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a} <
      qA * (2 * p - p ^ 2) := by
    calc
      ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a}
        < ∑ s ∈ A, (θ : Measure S).real {s} * (2 * p - p ^ 2) :=
          Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left
            (nearestKernel_one_two_singleton_le_and_lt θ s a).1 measureReal_nonneg)
            ⟨s₀, hs₀.1, mul_lt_mul_of_pos_left hlt_s₀ hs₀_pos⟩
      _ = qA * (2 * p - p ^ 2) := by rw [← Finset.sum_mul, ← hqA_sum]
  have hp_lt : p < qA * (2 * p - p ^ 2) + (1 - qA) * p ^ 2 := by
    have h1 : p = ∑ s ∈ A, (θ : Measure S).real {s} * (nearestKernel θ 1 2 s).real {a} +
        qB * p ^ 2 := by linarith
    rw [h2] at h1; linarith
  have hprod_lt : p * (1 - p) * (1 - 2 * qA) < 0 := by nlinarith
  by_contra hle; push Not at hle
  have : 0 ≤ p * (1 - p) * (1 - 2 * qA) := mul_nonneg hpos_pp.le (by linarith)
  linarith

private lemma dist_lt_of_dist_lt_right {S : Type*} [MetricSpace S]
    (hhyp : Metric.IsGromovHyperbolicWith 0 S) (hdist : HasDistinctPairwiseDist S)
    {a b : S} (hab : a ≠ b) (hmax : ∀ u v : S, dist u v ≤ dist a b)
    {s : S} (hs : dist s a < dist s b) {t : S} (ht : t ≠ b) :
    dist s t < dist s b := by
  rcases eq_or_ne t a with rfl | hta
  · exact hs
  · have hat_lt : dist a t < dist a b :=
      lt_of_le_of_ne (hmax a t) <| (hasDistinctPairwiseDist_iff.mp hdist) a t a b hta.symm hab
        (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction)
    have hbt_lt : dist b t < dist a b :=
      lt_of_le_of_ne (hmax b t) <| (hasDistinctPairwiseDist_iff.mp hdist) b t a b ht.symm hab
        (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction)
    have hfp := hhyp.dist_add_dist_le a b s t
    rw [mul_zero, add_zero, le_max_iff, dist_comm a s, dist_comm b s] at hfp
    rcases hfp with h1 | h2 <;> linarith

/-- No finite Gromov `0`-hyperbolic metric space with at least `3` points and distinct pairwise
distances admits a full-support fixed point of $\pi_{1,2}$ or $\pi_{2,2}$. -/
theorem no_fullSupport_invariant_of_isGromovHyperbolic_zero {S : Type*} [Fintype S]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (hcard : 3 ≤ Fintype.card S) (hhyp : Metric.IsGromovHyperbolicWith 0 S)
    (hdist : HasDistinctPairwiseDist S) (θ : ProbabilityMeasure S)
    (hsupp : ∀ s : S, 0 < (θ : Measure S) {s})
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) : False := by
  classical
  have h12 : nearestStationary θ 1 2 = θ :=
    hinv.elim id (nearestStationary_one_two_eq_iff_two_two θ).mpr
  have hneS : (Finset.univ : Finset (S × S)).Nonempty := by
    have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    exact Finset.univ_nonempty
  obtain ⟨⟨a, b⟩, _, hab_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (S × S)) (fun p ↦ dist p.1 p.2) hneS
  have hmax : ∀ u v : S, dist u v ≤ dist a b := fun u v ↦ hab_max (u, v) (Finset.mem_univ _)
  have hab : a ≠ b := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
    have hpos : 0 < dist u v := dist_pos.mpr huv
    have hle : dist u v ≤ dist a b := hmax u v
    intro rfl; rw [dist_self] at hle; linarith
  have hab_pos : 0 < dist a b := dist_pos.mpr hab
  have hne_dist : ∀ s : S, dist s a ≠ dist s b := fun s ↦ by
    rcases eq_or_ne s a with rfl | hsa
    · rw [dist_self]; exact hab_pos.ne
    rcases eq_or_ne s b with rfl | hsb
    · rw [dist_self, dist_comm]; exact hab_pos.ne'
    · exact (hasDistinctPairwiseDist_iff.mp hdist) s a s b hsa hsb
        (by rintro (⟨_, h⟩ | ⟨h1, _⟩) <;> [exact hab h; exact hsb h1])
  let A : Finset S := Finset.univ.filter fun s : S ↦ dist s a < dist s b
  let B : Finset S := Finset.univ.filter fun s : S ↦ dist s b < dist s a
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro s _ h1 h2; linarith
  have hunion : A ∪ B = Finset.univ := by
    ext s
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_gt_of_ne (hne_dist s)⟩
  have hfarB : ∀ s ∈ B, ∀ t : S, t ≠ a → dist s t < dist s a := fun s hs t ht ↦
    dist_lt_of_dist_lt_right hhyp hdist hab.symm (fun u v ↦ (hmax u v).trans_eq (dist_comm a b))
      (Finset.mem_filter.mp hs).2 ht
  have hfarA : ∀ s ∈ A, ∀ t : S, t ≠ b → dist s t < dist s b := fun s hs t ht ↦
    dist_lt_of_dist_lt_right hhyp hdist hab hmax (Finset.mem_filter.mp hs).2 ht
  have ha_lt1 : (θ : Measure S).real {a} < 1 :=
    singleton_measureReal_lt_one θ hsupp (by omega) a
  have hb_lt1 : (θ : Measure S).real {b} < 1 :=
    singleton_measureReal_lt_one θ hsupp (by omega) b
  obtain ⟨hqA_le, hqA_lt⟩ :=
    half_le_measureReal_of_uniquely_farthest θ hsupp h12 ha_lt1 hdisj hunion hfarB
  obtain ⟨hqB_le, hqB_lt⟩ :=
    half_le_measureReal_of_uniquely_farthest θ hsupp h12 hb_lt1 hdisj.symm
      (Finset.union_comm A B ▸ hunion) hfarA
  have hsum_AB : (θ : Measure S).real (A : Set S) + (θ : Measure S).real (B : Set S) = 1 := by
    rw [measureReal_finset_eq_sum θ A, measureReal_finset_eq_sum θ B,
      ← Finset.sum_union hdisj, hunion, sum_measureReal_singleton]
  have hcard_AB : A.card + B.card = Fintype.card S := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hstrict : (A \ {a}).Nonempty ∨ (B \ {b}).Nonempty := by
    by_contra hnot
    rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hnot
    have hA1 : A.card ≤ 1 :=
      (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hnot.1)).trans_eq
        (Finset.card_singleton a)
    have hB1 : B.card ≤ 1 :=
      (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hnot.2)).trans_eq
        (Finset.card_singleton b)
    omega
  rcases hstrict with hneA | hneB
  · have := hqA_lt hneA; linarith
  · have := hqB_lt hneB; linarith

end ZeroHyperbolicNoFullSupport

section TwoPointAndOmnipresence

private lemma closerCount_fin_two_eq_zero {S : Type*} [PseudoMetricSpace S] (s x y : S)
    {i : Fin 2} (hi : ∀ m : Fin 2, ¬ dist s (![x, y] m) < dist s (![x, y] i)) :
    closerCount s ![x, y] i = 0 := by
  rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun m _ ↦ hi m

private lemma tieGroup_fin_two_of_eq {S : Type*} [PseudoMetricSpace S] (s x y : S)
    (h : dist s x = dist s y) : tieGroup s ![x, y] 1 = Finset.univ := by
  ext i
  rw [mem_tieGroup, closerCount_fin_two_eq_zero s x y fun m ↦ by
    fin_cases m <;> fin_cases i <;> simp [h]]
  have hpos := tieCount_pos s ![x, y] i
  simp only [Finset.mem_univ, iff_true]; omega

private lemma tieGroup_fin_two_of_lt {S : Type*} [PseudoMetricSpace S] (s x y : S)
    (h : dist s x < dist s y) : tieGroup s ![x, y] 1 = {0} := by
  ext i; fin_cases i
  · have hpos := tieCount_pos s ![x, y] 0
    have h0 : closerCount s ![x, y] 0 = 0 :=
      closerCount_fin_two_eq_zero s x y fun m ↦ by fin_cases m <;> simp [not_lt.mpr h.le]
    rw [mem_tieGroup, Finset.mem_singleton]
    change closerCount s ![x, y] 0 < 1 ∧ 1 ≤ closerCount s ![x, y] 0 + tieCount s ![x, y] 0 ↔
      (0 : Fin 2) = 0
    omega
  · simp only [mem_tieGroup, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, _⟩ ↦ False.elim ?_, fun h10 ↦ absurd h10 (by decide)⟩
    have hpos : 1 ≤ closerCount s ![x, y] 1 := by
      rw [closerCount_def]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using h⟩⟩
    change closerCount s ![x, y] 1 < 1 at hlt; omega

private lemma tieGroup_fin_two_of_gt {S : Type*} [PseudoMetricSpace S] (s x y : S)
    (h : dist s y < dist s x) : tieGroup s ![x, y] 1 = {1} := by
  ext i; fin_cases i
  · simp only [mem_tieGroup, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, _⟩ ↦ False.elim ?_, fun h01 ↦ absurd h01 (by decide)⟩
    have hpos : 1 ≤ closerCount s ![x, y] 0 := by
      rw [closerCount_def]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simpa using h⟩⟩
    change closerCount s ![x, y] 0 < 1 at hlt; omega
  · have hpos := tieCount_pos s ![x, y] 1
    have h0 : closerCount s ![x, y] 1 = 0 :=
      closerCount_fin_two_eq_zero s x y fun m ↦ by fin_cases m <;> simp [not_lt.mpr h.le]
    rw [mem_tieGroup, Finset.mem_singleton]
    change closerCount s ![x, y] 1 < 1 ∧ 1 ≤ closerCount s ![x, y] 1 + tieCount s ![x, y] 1 ↔
      (1 : Fin 2) = 1
    omega

/-- Any $\pi_{1,2}$-invariant probability measure on a finite metric space supported on two
distinct points `s₁ ≠ s₂` with positive mass on both points equals `twoPointProb s₁ s₂`. -/
theorem eq_twoPointProb_of_invariant_card_two {S : Type*} [Finite S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ : ProbabilityMeasure S)
    (h12 : nearestStationary θ 1 2 = θ) {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hp₁_pos : 0 < (θ : Measure S) {s₁}) (hp₂_pos : 0 < (θ : Measure S) {s₂})
    (hsupp : ∀ s : S, s ≠ s₁ → s ≠ s₂ → (θ : Measure S) {s} = 0) :
    θ = twoPointProb s₁ s₂ := by
  classical
  have := Fintype.ofFinite S
  have hms₂ : MeasurableSingletonClass (Fin 2 → S) :=
    ⟨fun y ↦ by
      have hy : ({y} : Set (Fin 2 → S)) = Set.pi Set.univ fun i ↦ {y i} := by
        ext z; simp [Set.mem_pi, funext_iff]
      rw [hy]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩
  have hker_eval : ∀ s : S, (nearestKernel θ 1 2 s).real {s₁} =
      ∑ a : S, ∑ b : S, (θ : Measure S).real {a} * (θ : Measure S).real {b} *
        (((tieGroup s ![a, b] 1).card : ℝ)⁻¹ *
          ∑ i ∈ tieGroup s ![a, b] 1, if (![a, b] : Fin 2 → S) i = s₁ then (1 : ℝ) else 0) := by
    intro s
    have hker : nearestKernel θ 1 2 s {s₁} =
        ∑ y : Fin 2 → S, (((tieGroup s y 1).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s y 1, ({s₁} : Set S).indicator 1 (y i)) *
            ((θ : Measure S) {y 0} * (θ : Measure S) {y 1}) := by
      rw [nearestKernel_apply_of_le (by decide) (by decide) s (measurableSet_singleton s₁),
        lintegral_fintype]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hsing : ({y} : Set (Fin 2 → S)) = Set.pi Set.univ fun i ↦ {y i} := by
        ext z; simp [Set.mem_pi, funext_iff]
      rw [hsing, Measure.pi_pi, Fin.prod_univ_two]
    have htoReal : (nearestKernel θ 1 2 s).real {s₁} =
        ∑ y : Fin 2 → S, (θ : Measure S).real {y 0} * (θ : Measure S).real {y 1} *
          (((tieGroup s y 1).card : ℝ)⁻¹ *
            ∑ i ∈ tieGroup s y 1, if y i = s₁ then (1 : ℝ) else 0) := by
      rw [measureReal_def, hker, ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
          exact_mod_cast (tieGroup_nonempty s y (by decide) (by decide)).card_pos.ne'))
          (ENNReal.sum_ne_top.mpr fun i _ ↦ by by_cases hyi : y i = s₁ <;> simp [hyi]))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
          by_cases hyi : y i = s₁ <;> simp [hyi])]
      have hterm : ∑ i ∈ tieGroup s y 1, (({s₁} : Set S).indicator (1 : S → ℝ≥0∞) (y i)).toReal =
          ∑ i ∈ tieGroup s y 1, if y i = s₁ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hyi : y i = s₁ <;> simp [hyi]
      rw [hterm, ← measureReal_def, ← measureReal_def]; ring
    rw [htoReal]
    let e : (S × S) ≃ (Fin 2 → S) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun y ↦ (y 0, y 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
    have hsum_e : ∑ p : S × S, (θ : Measure S).real {p.1} * (θ : Measure S).real {p.2} *
        (((tieGroup s (e p) 1).card : ℝ)⁻¹ *
          ∑ i ∈ tieGroup s (e p) 1, if e p i = s₁ then (1 : ℝ) else 0) =
        ∑ y : Fin 2 → S, (θ : Measure S).real {y 0} * (θ : Measure S).real {y 1} *
          (((tieGroup s y 1).card : ℝ)⁻¹ *
            ∑ i ∈ tieGroup s y 1, if y i = s₁ then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ fun ⟨_, _⟩ ↦ rfl
    rw [← hsum_e, Fintype.sum_prod_type]; rfl
  let p₁ : ℝ := (θ : Measure S).real {s₁}
  let p₂ : ℝ := (θ : Measure S).real {s₂}
  have hsum1 : ∀ g : S → ℝ, (∑ a : S, (θ : Measure S).real {a} * g a) =
      p₁ * g s₁ + p₂ * g s₂ := fun g ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({s₁, s₂} : Finset S)) fun x _ hx ↦ ?_]
    · rw [Finset.sum_pair hne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [measureReal_def, hsupp x hx.1 hx.2]
  have hcollapse : ∀ (f : S → S → ℝ),
      (∑ a : S, ∑ b : S, (θ : Measure S).real {a} * (θ : Measure S).real {b} * f a b) =
        p₁ * p₁ * f s₁ s₁ + p₁ * p₂ * f s₁ s₂ + p₂ * p₁ * f s₂ s₁ + p₂ * p₂ * f s₂ s₂ := by
    intro f
    have houter :
        (∑ a : S, ∑ b : S, (θ : Measure S).real {a} * (θ : Measure S).real {b} * f a b) =
          ∑ a : S, (θ : Measure S).real {a} * ∑ b : S, (θ : Measure S).real {b} * f a b :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [houter, hsum1]; simp_rw [hsum1]; ring
  have hdist_pos : 0 < dist s₁ s₂ := dist_pos.mpr hne
  have hk₁ : (nearestKernel θ 1 2 s₁).real {s₁} = p₁ * p₁ + 2 * (p₁ * p₂) := by
    rw [hker_eval s₁, hcollapse, tieGroup_fin_two_of_eq s₁ s₁ s₁ rfl,
      tieGroup_fin_two_of_lt s₁ s₁ s₂ (by simpa using hdist_pos),
      tieGroup_fin_two_of_gt s₁ s₂ s₁ (by simpa using hdist_pos),
      tieGroup_fin_two_of_eq s₁ s₂ s₂ rfl]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Fin.sum_univ_two,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, inv_one,
      ite_true]
    norm_num [hne.symm]; ring
  have hk₂ : (nearestKernel θ 1 2 s₂).real {s₁} = p₁ * p₁ := by
    rw [hker_eval s₂, hcollapse, tieGroup_fin_two_of_eq s₂ s₁ s₁ rfl,
      tieGroup_fin_two_of_gt s₂ s₁ s₂ (by simpa [dist_comm] using hdist_pos),
      tieGroup_fin_two_of_lt s₂ s₂ s₁ (by simpa [dist_comm] using hdist_pos),
      tieGroup_fin_two_of_eq s₂ s₂ s₂ rfl]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Fin.sum_univ_two,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, inv_one,
      ite_true]
    norm_num [hne.symm]
  have hinv_k : (nearestKernel θ 1 2).Invariant (θ : Measure S) := by
    simpa only [h12] using nearestStationary_invariant θ (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
  have hsum_univ : p₁ + p₂ = 1 := by
    have h1 := hsum1 fun _ ↦ 1
    simp only [mul_one, sum_measureReal_singleton] at h1
    exact h1.symm
  have hbind_two : p₁ = p₁ * (nearestKernel θ 1 2 s₁).real {s₁} +
      p₂ * (nearestKernel θ 1 2 s₂).real {s₁} :=
    (bind_nearestKernel_singleton_real θ hinv_k s₁).trans (hsum1 _)
  rw [hk₁, hk₂] at hbind_two
  have hp₁_pos' : 0 < p₁ := ENNReal.toReal_pos hp₁_pos.ne' (measure_ne_top _ _)
  have hp₂_pos' : 0 < p₂ := ENNReal.toReal_pos hp₂_pos.ne' (measure_ne_top _ _)
  have hfactor : p₁ * (1 - p₁) * (2 * p₁ - 1) = 0 := by nlinarith
  have hp₁_half : p₁ = 1 / 2 := by
    rcases mul_eq_zero.mp hfactor with h0 | h2
    · rcases mul_eq_zero.mp h0 with h00 | h10 <;> linarith
    · linarith
  have hp₂_half : p₂ = 1 / 2 := by linarith
  have hmeas_eq : ∀ s : S, (θ : Measure S) {s} = (twoPointProb s₁ s₂ : Measure S) {s} := by
    intro s
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, coe_twoPointProb, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton s),
      Measure.dirac_apply' _ (measurableSet_singleton s), smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rcases eq_or_ne s s₁ with rfl | hs1
    · simp [Set.indicator_of_notMem (show s₂ ∉ ({s} : Set S) from hne.symm), hp₁_half, p₁]
    · rcases eq_or_ne s s₂ with rfl | hs2
      · simp [Set.indicator_of_notMem (show s₁ ∉ ({s} : Set S) from hne), hp₂_half, p₂]
      · simp [Set.indicator_of_notMem (show s₁ ∉ ({s} : Set S) from Ne.symm hs1),
          Set.indicator_of_notMem (show s₂ ∉ ({s} : Set S) from Ne.symm hs2),
          measureReal_def, hsupp s hs1 hs2]
  exact ProbabilityMeasure.toMeasure_injective (Measure.ext_iff_singleton.mpr hmeas_eq)

/-- Every $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability measure on a finite Gromov
`0`-hyperbolic metric space with distinct pairwise distances is omnipresent. -/
theorem omnipresent_of_invariant_isGromovHyperbolic_zero {S : Type*} [Finite S]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (hhyp : Metric.IsGromovHyperbolicWith 0 S) (hdist : HasDistinctPairwiseDist S)
    (θ : ProbabilityMeasure S)
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) :
    IsOmnipresent θ := by
  classical
  have := Fintype.ofFinite S
  have h12 : nearestStationary θ 1 2 = θ :=
    hinv.elim id (nearestStationary_one_two_eq_iff_two_two θ).mpr
  let F : Finset S := Finset.univ.filter fun s : S ↦ 0 < (θ : Measure S) {s}
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hzero : ∀ s : S, (θ : Measure S) {s} = 0 := fun s ↦ by
      simpa [F] using (hF_empty ▸ Finset.notMem_empty s : s ∉ F)
    have huniv : (θ : Measure S) Set.univ = 0 := by
      rw [← Finset.coe_univ, ← MeasureTheory.sum_measure_singleton]; simp [hzero]
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr hF_ne
  have hsupp_zero : ∀ s : S, s ∉ F → (θ : Measure S) {s} = 0 := fun s hs ↦ by simpa [F] using hs
  rcases Nat.lt_trichotomy F.card 2 with hF1 | hF2 | hF3
  · obtain ⟨s₀, hF_eq⟩ := Finset.card_eq_one.mp (by omega : F.card = 1)
    have hdirac : ∀ s : S, (θ : Measure S) {s} = (diracProb s₀ : Measure S) {s} := fun s ↦ by
      by_cases hs : s = s₀
      · subst hs
        have huniv : (θ : Measure S) Set.univ = 1 := measure_univ
        rw [← Finset.coe_univ, ← MeasureTheory.sum_measure_singleton,
          ← Finset.sum_subset (Finset.subset_univ ({s} : Finset S)) fun x _ hx ↦ ?_,
          Finset.sum_singleton] at huniv
        · rw [huniv, coe_diracProb, Measure.dirac_apply' _ (measurableSet_singleton s),
            Set.indicator_of_mem (Set.mem_singleton s), Pi.one_apply]
        · exact hsupp_zero x (by simpa [hF_eq] using hx)
      · rw [hsupp_zero s (by simpa [hF_eq] using hs), coe_diracProb,
          Measure.dirac_apply' _ (measurableSet_singleton s),
          Set.indicator_of_notMem (show s₀ ∉ ({s} : Set S) from Ne.symm hs)]
    exact isOmnipresent_iff.mpr (Or.inl ⟨s₀,
      ProbabilityMeasure.toMeasure_injective (Measure.ext_iff_singleton.mpr hdirac)⟩)
  · obtain ⟨s₁, s₂, hne, hF_eq⟩ := Finset.card_eq_two.mp hF2
    have hp₁ : 0 < (θ : Measure S) {s₁} :=
      (Finset.mem_filter.mp (show s₁ ∈ F by rw [hF_eq]; simp)).2
    have hp₂ : 0 < (θ : Measure S) {s₂} :=
      (Finset.mem_filter.mp (show s₂ ∈ F by rw [hF_eq]; simp)).2
    have hzero : ∀ s : S, s ≠ s₁ → s ≠ s₂ → (θ : Measure S) {s} = 0 :=
      fun s hs1 hs2 ↦ hsupp_zero s (by simpa [hF_eq] using ⟨hs1, hs2⟩)
    exact isOmnipresent_iff.mpr (Or.inr ⟨s₁, s₂,
      eq_twoPointProb_of_invariant_card_two θ h12 hne hp₁ hp₂ hzero⟩)
  · exfalso
    let μ' : Measure {s : S // s ∈ F} :=
      Measure.sum fun s : {s : S // s ∈ F} ↦ (θ : Measure S) {s.1} • Measure.dirac s
    have hμ'_sing : ∀ s : {s : S // s ∈ F}, μ' {s} = (θ : Measure S) {s.1} := fun s ↦ by
      rw [Measure.sum_apply _ (measurableSet_singleton s)]
      have hsingle : ∀ t : {s : S // s ∈ F},
          ((θ : Measure S) {t.1} • Measure.dirac t) {s} =
            if t = s then (θ : Measure S) {s.1} else 0 := fun t ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s)]
        by_cases hts : t = s
        · subst hts; simp
        · simp [hts]
      simp_rw [hsingle, tsum_ite_eq]
    have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
      rw [← Finset.coe_univ, ← MeasureTheory.sum_measure_singleton]
      simp_rw [hμ'_sing]
      have heq_sum : (∑ s : {s : S // s ∈ F}, (θ : Measure S) {s.1}) =
          ∑ s ∈ F, (θ : Measure S) {s} :=
        (Finset.sum_subtype F (fun _ ↦ Iff.rfl) fun s ↦ (θ : Measure S) {s}).symm
      rw [heq_sum, Finset.sum_subset (Finset.subset_univ F) fun x _ hx ↦ hsupp_zero x hx,
        MeasureTheory.sum_measure_singleton, Finset.coe_univ, measure_univ]⟩
    let θ' : ProbabilityMeasure {s : S // s ∈ F} := ⟨μ', hμ'_prob⟩
    have hmap : θ'.map (Subtype.val : {s : S // s ∈ F} → S) = θ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.ext_iff_singleton]
      intro t
      rw [Measure.map_apply continuous_subtype_val.measurable (measurableSet_singleton t)]
      by_cases ht : t ∈ F
      · have hpre : (Subtype.val : {s : S // s ∈ F} → S) ⁻¹' {t} = {⟨t, ht⟩} := by
          ext ⟨_, _⟩; simp
        rw [hpre]; exact hμ'_sing ⟨t, ht⟩
      · have hpre : (Subtype.val : {s : S // s ∈ F} → S) ⁻¹' {t} = ∅ := by
          ext ⟨_, hx⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro rfl; exact ht hx
        rw [hpre, measure_empty, hsupp_zero t ht]
    have hinv' : nearestStationary θ' 1 2 = θ' := by
      refine (eq_nearestStationary_of_invariant θ' (j := 1) (k := 2)
        (by decide) (by decide) (by decide) ?_).symm
      rw [Kernel.Invariant, Measure.ext_iff_singleton]
      intro t
      rw [Measure.bind_apply (measurableSet_singleton t) (Kernel.aemeasurable _),
        lintegral_fintype]
      have hker : ∀ s : {s : S // s ∈ F},
          nearestKernel θ' 1 2 s {t} = nearestKernel θ 1 2 s.1 {t.1} := fun s ↦ by
        have hpre : (Subtype.val : {s : S // s ∈ F} → S) ⁻¹' {t.1} = {t} := by
          ext ⟨_, _⟩; simp [Subtype.ext_iff]
        rw [← hpre, ← Measure.map_apply continuous_subtype_val.measurable
          (measurableSet_singleton t.1),
          nearestKernel_map_of_isometry_to isometry_subtype_coe hmap 1 2 s]
      simp_rw [hker]
      have hsum_eq :
          ∑ s : {s : S // s ∈ F},
              nearestKernel θ 1 2 s.1 {t.1} * (θ' : Measure {s : S // s ∈ F}) {s} =
            ∑ s ∈ F, nearestKernel θ 1 2 s {t.1} * (θ : Measure S) {s} := by
        calc
          ∑ s : {s : S // s ∈ F},
              nearestKernel θ 1 2 s.1 {t.1} * (θ' : Measure {s : S // s ∈ F}) {s}
            = ∑ s : {s : S // s ∈ F}, nearestKernel θ 1 2 s.1 {t.1} * (θ : Measure S) {s.1} :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [show (θ' : Measure {s : S // s ∈ F}) {s} = (θ : Measure S) {s.1} from
                  hμ'_sing s]
          _ = ∑ s ∈ F, nearestKernel θ 1 2 s {t.1} * (θ : Measure S) {s} :=
              (Finset.sum_subtype F (fun _ ↦ Iff.rfl) fun s ↦
                nearestKernel θ 1 2 s {t.1} * (θ : Measure S) {s}).symm
      rw [hsum_eq, Finset.sum_subset (Finset.subset_univ F) fun x _ hx ↦ by
        simp [hsupp_zero x hx]]
      have hinv12 : (nearestKernel θ 1 2).Invariant (θ : Measure S) := by
        simpa only [h12] using nearestStationary_invariant θ (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
      have hbind12 := congrArg (fun m : Measure S ↦ m {t.1}) hinv12.def
      rw [Measure.bind_apply (measurableSet_singleton t.1) (Kernel.aemeasurable _),
        lintegral_fintype] at hbind12
      rw [hbind12]
      exact (hμ'_sing t).symm
    have hcard' : 3 ≤ Fintype.card {s : S // s ∈ F} := by
      have hfc : Fintype.card {s : S // s ∈ F} = F.card := Fintype.card_coe F
      omega
    have hsupp' : ∀ s : {s : S // s ∈ F},
        0 < (θ' : Measure {s : S // s ∈ F}) {s} := fun s ↦ by
      rw [show (θ' : Measure {s : S // s ∈ F}) {s} = (θ : Measure S) {s.1} from hμ'_sing s]
      exact (Finset.mem_filter.mp s.2).2
    exact no_fullSupport_invariant_of_isGromovHyperbolic_zero hcard' (hhyp.subtype (· ∈ F))
      (hdist.subtype (· ∈ F)) θ' hsupp' (Or.inl hinv')

end TwoPointAndOmnipresence

end Papers.arxiv_2403_18153
