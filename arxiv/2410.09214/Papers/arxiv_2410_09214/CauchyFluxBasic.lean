module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.AdaptedOpenSets

/-!
# Cauchy Fluxes and Frontier Measure Representation

This module formalizes Section 6.2 (Definition 6.4) and Section 7.1 (Lemma 7.1) of
Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields,
the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- **Cauchy flux predicate and axioms**: `IsCauchyFlux`, `isCauchyFlux_def`, `isCauchyFlux_iff`,
  `IsCauchyFlux.isOpen_domain`, `IsCauchyFlux.isConcentratedOn_sigma`,
  `IsCauchyFlux.isMeasureConcentratedOn_mu`, `IsCauchyFlux.isFiniteMeasure_mu`,
  `IsCauchyFlux.balance`, `IsCauchyFlux.additive`, `IsCauchyFlux.localize`,
  `IsCauchyFlux.abs_le_collarWeakStarLimit`, and `IsCauchyFlux.apply_empty`.
- **Measure representation on adapted open sets**: `existsUnique_cauchyFluxMeasure`,
  `cauchyFluxMeasure`, `cauchyFluxMeasure_def`, `isConcentratedOn_cauchyFluxMeasure`,
  `cauchyFluxMeasure_apply`, `cauchyFluxMeasure_apply_eq_inter_frontier`,
  `cauchyFluxMeasure_frontier`, `variation_cauchyFluxMeasure_le`, and
  `cauchyFluxMeasure_restrict_open_eq`.

## Source correspondence

- Lines 2347–2389, Definition 6.4 (`\label{DefinitionCauchyFlux}`, `\label{balancelaw2}`,
  `\label{item:additivity}`, `\label{item:localisation}`, `\label{item:eta_bound}`,
  `\label{eq:eta_bound}`): `IsCauchyFlux`, `isCauchyFlux_def`, `isCauchyFlux_iff`, and projection
  lemmas.
- Lines 2521–2552, Lemma 7.1 (`\label{lem:flux_measure}`): `existsUnique_cauchyFluxMeasure`,
  `cauchyFluxMeasure`, `cauchyFluxMeasure_apply`, `cauchyFluxMeasure_frontier`,
  `variation_cauchyFluxMeasure_le`, and `cauchyFluxMeasure_restrict_open_eq`.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

local notation "Euc" => EuclideanSpace ℝ

/-! ### Cauchy fluxes and frontier measure representation -/

section CauchyFluxAndMeasure

variable {n : ℕ}

/-- **Cauchy flux**: a functional `ℱ U S` on open `U ⋐ Ω` and Borel `S ⊆ frontier U` satisfying
the balance law with signed source measure `σ` together with finite additivity, open-set
localization, and collar weak-* upper bounds controlled by a finite measure `μ` concentrated on
`Ω`. -/
def IsCauchyFlux (Ω : Set (Euc (Fin n))) (σ : SignedMeasure (Euc (Fin n)))
    (μ : Measure (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : Prop :=
  IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧ IsFiniteMeasure μ ∧
  (∀ U, IsOpen U → IsCompactlyContained U Ω → ℱ U (frontier U) = σ U) ∧
  (∀ U ∈ adaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
    S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
  (∀ U ∈ adaptedOpenClass Ω μ, ∀ V ∈ adaptedOpenClass Ω μ, ∀ A, IsOpen A → A ⊆ Ω →
    A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
  (∀ U ∈ adaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit Ω μ U ν →
    ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S)

theorem isCauchyFlux_def (Ω : Set (Euc (Fin n))) (σ : SignedMeasure (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) :
    IsCauchyFlux Ω σ μ ℱ = (IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧
      IsFiniteMeasure μ ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω → ℱ U (frontier U) = σ U) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
        S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ V ∈ adaptedOpenClass Ω μ, ∀ A, IsOpen A → A ⊆ Ω →
        A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit Ω μ U ν →
        ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S)) := (rfl)

@[grind =] theorem isCauchyFlux_iff {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} :
    IsCauchyFlux Ω σ μ ℱ ↔ IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧
      IsFiniteMeasure μ ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω → ℱ U (frontier U) = σ U) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
        S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ V ∈ adaptedOpenClass Ω μ, ∀ A, IsOpen A → A ⊆ Ω →
        A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
      (∀ U ∈ adaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit Ω μ U ν →
        ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S) := Iff.rfl

/-- The ambient domain `Ω` of a Cauchy flux is open. -/
theorem IsCauchyFlux.isOpen_domain {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) : IsOpen Ω := h.1

/-- The signed source measure `σ` of a Cauchy flux is concentrated on `Ω`. -/
theorem IsCauchyFlux.isConcentratedOn_sigma {Ω : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) : IsConcentratedOn σ Ω := h.2.1

/-- The dominating measure `μ` of a Cauchy flux is concentrated on `Ω`. -/
theorem IsCauchyFlux.isMeasureConcentratedOn_mu {Ω : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) : IsMeasureConcentratedOn μ Ω := h.2.2.1

/-- The dominating measure `μ` of a Cauchy flux is finite. -/
theorem IsCauchyFlux.isFiniteMeasure_mu {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) : IsFiniteMeasure μ := h.2.2.2.1

/-- Balance law `ℱ U (frontier U) = σ U` for any open set `U ⋐ Ω`. -/
theorem IsCauchyFlux.balance {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω) : ℱ U (frontier U) = σ U := h.2.2.2.2.1 U hU hUΩ

/-- Finite additivity of `ℱ U` on disjoint Borel subsets of `frontier U` for
`U ∈ adaptedOpenClass Ω μ`. -/
theorem IsCauchyFlux.additive {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ)
    {S T : Set (Euc (Fin n))} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSU : S ⊆ frontier U) (hTU : T ⊆ frontier U) (hdisj : Disjoint S T) :
    ℱ U (S ∪ T) = ℱ U S + ℱ U T := h.2.2.2.2.2.1 U hU S T hS hT hSU hTU hdisj

/-- Localization of `ℱ` on open subsets `A ⊆ Ω` where `A ∩ U = A ∩ V`. -/
theorem IsCauchyFlux.localize {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) {U V A : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ)
    (hV : V ∈ adaptedOpenClass Ω μ) (hA : IsOpen A) (hAΩ : A ⊆ Ω) (heq : A ∩ U = A ∩ V) :
    ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V) :=
  h.2.2.2.2.2.2.1 U hU V hV A hA hAΩ heq

/-- Upper bound `|ℱ U S| ≤ ν.real S` against any collar weak-* limit measure `ν` of
`U ∈ adaptedOpenClass Ω μ`. -/
theorem IsCauchyFlux.abs_le_collarWeakStarLimit {Ω : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (h : IsCauchyFlux Ω σ μ ℱ)
    {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) {ν : Measure (Euc (Fin n))}
    (hν : IsCollarWeakStarLimit Ω μ U ν) {S : Set (Euc (Fin n))} (hS : MeasurableSet S)
    (hSU : S ⊆ frontier U) : |ℱ U S| ≤ ν.real S :=
  h.2.2.2.2.2.2.2 U hU ν hν S hS hSU

/-- On any `U ∈ adaptedOpenClass Ω μ`, a Cauchy flux maps `∅` to `0`. -/
theorem IsCauchyFlux.apply_empty {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) :
    ℱ U ∅ = 0 := by
  have hadd := h.additive hU MeasurableSet.empty MeasurableSet.empty (Set.empty_subset _)
    (Set.empty_subset _) (Set.disjoint_empty _)
  rw [Set.empty_union] at hadd; linarith

private lemma signedMeasure_eq_of_frontier_eq {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    {U : Set (Euc (Fin n))} {τ₁ τ₂ : SignedMeasure (Euc (Fin n))}
    (h₁ : IsConcentratedOn τ₁ (frontier U)) (h₂ : IsConcentratedOn τ₂ (frontier U))
    (heq₁ : ∀ S, MeasurableSet S → S ⊆ frontier U → τ₁ S = ℱ U S)
    (heq₂ : ∀ S, MeasurableSet S → S ⊆ frontier U → τ₂ S = ℱ U S) : τ₁ = τ₂ := by
  ext B hB
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hzero (τ : SignedMeasure (Euc (Fin n))) (hτ : IsConcentratedOn τ (frontier U)) :
      τ B = τ (B ∩ frontier U) := by
    have hdisj : Disjoint (B ∩ frontier U) (B \ frontier U) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have h0 : τ (B \ frontier U) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hfr.compl).mp (isConcentratedOn_iff.mp hτ)
        (B \ frontier U) (fun _ hx ↦ hx.2) (hB.diff hfr)
    conv_lhs => rw [← Set.inter_union_sdiff B (frontier U)]
    rw [τ.of_union hdisj (hB.inter hfr) (hB.diff hfr), h0, add_zero]
  rw [hzero τ₁ h₁, hzero τ₂ h₂, heq₁ _ (hB.inter hfr) Set.inter_subset_right,
    heq₂ _ (hB.inter hfr) Set.inter_subset_right]

/-- **Measure representation of a Cauchy flux on adapted open sets**: for any Cauchy flux `ℱ` and
`U ∈ adaptedOpenClass Ω μ`, `ℱ U` is uniquely represented on Borel subsets of `frontier U` by a
signed Borel measure concentrated on `frontier U` whose total variation is dominated by every
collar weak-* limit `ν` of `U`. -/
theorem existsUnique_cauchyFluxMeasure {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) :
    ∃! τ : SignedMeasure (Euc (Fin n)), IsConcentratedOn τ (frontier U) ∧
      (∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S) ∧
      ∀ ν, IsCollarWeakStarLimit Ω μ U ν → τ.variation ≤ ν := by
  obtain ⟨ν₀, hν₀⟩ := exists_isCollarWeakStarLimit (mem_adaptedOpenClass_iff_global.mp hU).2
  let _ := hν₀.isFiniteMeasure
  classical
  let m : Set (Euc (Fin n)) → ℝ :=
    fun B ↦ if MeasurableSet B then ℱ U (B ∩ frontier U) else 0
  have hfr_meas : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hm_union : ∀ f : ℕ → Set (Euc (Fin n)), (∀ i, MeasurableSet (f i)) →
      Pairwise (Disjoint on f) → HasSum (fun i ↦ m (f i)) (m (⋃ i, f i)) := by
    intro f hf hdisj
    let g : ℕ → Set (Euc (Fin n)) := fun i ↦ f i ∩ frontier U
    have hg_meas : ∀ i, MeasurableSet (g i) := fun i ↦ (hf i).inter hfr_meas
    have hg_sub : ∀ i, g i ⊆ frontier U := fun _ ↦ Set.inter_subset_right
    have hg_disj : Pairwise (Disjoint on g) :=
      hdisj.mono fun _ _ hij ↦ hij.mono Set.inter_subset_left Set.inter_subset_left
    have hfin_sum (N : ℕ) : ∑ i ∈ Finset.range N, ℱ U (g i) =
        ℱ U (⋃ i ∈ Finset.range N, g i) := by
      induction N with
      | zero => simp [hℱ.apply_empty hU]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hunion_succ : (⋃ i ∈ Finset.range (N + 1), g i) =
            (⋃ i ∈ Finset.range N, g i) ∪ g N := by
          ext x; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff,
            le_iff_lt_or_eq]
          aesop
        have hdisj_N : Disjoint (⋃ i ∈ Finset.range N, g i) (g N) :=
          Set.disjoint_iUnion₂_left.mpr fun i hi ↦ hg_disj (Finset.mem_range.mp hi).ne
        rw [hunion_succ, hℱ.additive hU
          ((Finset.range N).measurableSet_biUnion fun i _ ↦ hg_meas i) (hg_meas N)
          (Set.iUnion₂_subset fun i _ ↦ hg_sub i) (hg_sub N) hdisj_N]
    let R : ℕ → Set (Euc (Fin n)) := fun N ↦ ⋃ i ≥ N, g i
    have hR_meas : ∀ N, MeasurableSet (R N) :=
      fun N ↦ MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hg_meas i
    have hR_anti : Antitone R := fun _ _ hle ↦
      Set.iUnion₂_subset fun i hi ↦ Set.subset_iUnion₂_of_subset i (hle.trans hi) subset_rfl
    have hR_inter : (⋂ N, R N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨k₀, -, hxk₀⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx 0)
      obtain ⟨k₁, hk₁, hxk₁⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx (k₀ + 1))
      exact Set.disjoint_left.mp (hg_disj (by omega : k₀ ≠ k₁)) hxk₀ hxk₁
    have hR_tend : Tendsto (fun N ↦ ν₀.real (R N)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (fun N ↦ (hR_meas N).nullMeasurableSet) hR_anti
        ⟨0, measure_ne_top ν₀ (R 0)⟩
      rw [hR_inter, measure_empty] at ht
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp only [m, hf, MeasurableSet.iUnion hf, ↓reduceIte, Set.iUnion_inter]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hR_tend
      have hpart : (⋃ i, g i) = (⋃ i ∈ Finset.range N, g i) ∪ R N := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, R, ge_iff_le]
        exact ⟨fun ⟨i, hi⟩ ↦ (lt_or_ge i N).imp (fun h ↦ ⟨i, h, hi⟩) (fun h ↦ ⟨i, h, hi⟩),
          fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩
      have hdisj_part : Disjoint (⋃ i ∈ Finset.range N, g i) (R N) :=
        Set.disjoint_iUnion₂_left.mpr fun i hi ↦ Set.disjoint_iUnion₂_right.mpr fun j hj ↦
          hg_disj (lt_of_lt_of_le (Finset.mem_range.mp hi) hj).ne
      have hdiff : ∑ i ∈ Finset.range N, ℱ U (g i) - ℱ U (⋃ i, g i) = -ℱ U (R N) := by
        rw [hfin_sum N, hpart, hℱ.additive hU
          ((Finset.range N).measurableSet_biUnion fun i _ ↦ hg_meas i) (hR_meas N)
          (Set.iUnion₂_subset fun i _ ↦ hg_sub i) (Set.iUnion₂_subset fun i _ ↦ hg_sub i)
          hdisj_part]
        ring
      rw [hdiff, Real.norm_eq_abs, abs_neg]
      exact hℱ.abs_le_collarWeakStarLimit hU hν₀ (hR_meas N)
        (Set.iUnion₂_subset fun i _ ↦ hg_sub i)
    · have hsum_ν : Summable fun i ↦ ν₀.real (g i) := by
        simp_rw [Measure.real]
        exact ENNReal.summable_toReal (by
          rw [← measure_iUnion hg_disj hg_meas]; exact measure_ne_top ν₀ _)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum_ν
      simp only [m, hf i, ↓reduceIte, Real.norm_eq_abs]
      exact hℱ.abs_le_collarWeakStarLimit hU hν₀ (hg_meas i) (hg_sub i)
  let τ : SignedMeasure (Euc (Fin n)) :=
    { measureOf' := m
      empty' := by simp [m, hℱ.apply_empty hU]
      not_measurable' := fun B hB ↦ by simp [m, hB]
      m_iUnion' := fun f hf hd ↦ hm_union f hf hd }
  have hτ_var : ∀ ν, IsCollarWeakStarLimit Ω μ U ν → τ.variation ≤ ν.restrict (frontier U) :=
    fun ν hν ↦ by
      let _ := hν.isFiniteMeasure
      refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
      have hval : τ E = ℱ U (E ∩ frontier U) := by change m E = _; simp [m, hE]
      rw [hval, Real.eNorm_eq_ofReal_abs, Measure.restrict_apply hE]
      exact (ENNReal.ofReal_le_ofReal (hℱ.abs_le_collarWeakStarLimit hU hν
        (hE.inter hfr_meas) Set.inter_subset_right)).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top ν _))
  have hτ_conc : IsConcentratedOn τ (frontier U) := by
    rw [isConcentratedOn_iff]
    exact nonpos_iff_eq_zero.mp ((hτ_var ν₀ hν₀ (frontier U)ᶜ).trans_eq
      (by rw [Measure.restrict_apply hfr_meas.compl, Set.compl_inter_self, measure_empty]))
  have hτ_apply : ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S := fun S hS hSU ↦ by
    change m S = _; simp [m, hS, Set.inter_eq_self_of_subset_left hSU]
  exact ⟨τ, ⟨hτ_conc, hτ_apply, fun ν hν ↦ (hτ_var ν hν).trans Measure.restrict_le_self⟩,
    fun τ' ⟨hτ'_conc, hτ'_apply, _⟩ ↦
      signedMeasure_eq_of_frontier_eq hτ'_conc hτ_conc hτ'_apply hτ_apply⟩

/-- The signed Borel measure representing the Cauchy flux `ℱ U` on `frontier U` when
`U ∈ adaptedOpenClass Ω μ`, totalized to `0` outside its domain. -/
noncomputable def cauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    SignedMeasure (Euc (Fin n)) := by
  classical
  exact if h : IsOpen Ω ∧ U ⊆ Ω ∧
      ∃ τ : SignedMeasure (Euc (Fin n)), IsConcentratedOn τ (frontier U) ∧
        ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S
    then h.2.2.choose else 0

theorem cauchyFluxMeasure_def (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    cauchyFluxMeasure Ω ℱ U =
      (by classical exact if h : IsOpen Ω ∧ U ⊆ Ω ∧
          ∃ τ : SignedMeasure (Euc (Fin n)), IsConcentratedOn τ (frontier U) ∧
            ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S
        then h.2.2.choose else 0) := (rfl)

/-- `cauchyFluxMeasure Ω ℱ U` is always concentrated on `frontier U`. -/
@[simp] theorem isConcentratedOn_cauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    IsConcentratedOn (cauchyFluxMeasure Ω ℱ U) (frontier U) := by
  classical
  rw [cauchyFluxMeasure_def]
  split_ifs with h
  · exact h.2.2.choose_spec.1
  · exact isConcentratedOn_zero _

private lemma cauchyFluxMeasure_eq_unique {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) :
    cauchyFluxMeasure Ω ℱ U = (existsUnique_cauchyFluxMeasure hℱ hU).choose := by
  classical
  obtain ⟨hτ_conc, hτ_apply, _⟩ := (existsUnique_cauchyFluxMeasure hℱ hU).choose_spec.1
  rw [cauchyFluxMeasure_def]
  split_ifs with h
  · exact signedMeasure_eq_of_frontier_eq h.2.2.choose_spec.1 hτ_conc
      h.2.2.choose_spec.2 hτ_apply
  · exact False.elim <| h ⟨hℱ.isOpen_domain, (mem_adaptedOpenClass.mp hU).2.1.subset,
      ⟨(existsUnique_cauchyFluxMeasure hℱ hU).choose, hτ_conc, hτ_apply⟩⟩

/-- Evaluation of `cauchyFluxMeasure Ω ℱ U` on any Borel subset `S ⊆ frontier U`. -/
theorem cauchyFluxMeasure_apply {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ)
    {S : Set (Euc (Fin n))} (hS : MeasurableSet S) (hSU : S ⊆ frontier U) :
    cauchyFluxMeasure Ω ℱ U S = ℱ U S := by
  rw [cauchyFluxMeasure_eq_unique hℱ hU]
  exact (existsUnique_cauchyFluxMeasure hℱ hU).choose_spec.1.2.1 S hS hSU

/-- Evaluation of `cauchyFluxMeasure Ω ℱ U` on an arbitrary Borel set `B` equals
`ℱ U (B ∩ frontier U)`. -/
theorem cauchyFluxMeasure_apply_eq_inter_frontier {Ω : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ)
    {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    cauchyFluxMeasure Ω ℱ U B = ℱ U (B ∩ frontier U) := by
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have h0 : cauchyFluxMeasure Ω ℱ U (B \ frontier U) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hfr.compl).mp
      (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ U)) (B \ frontier U)
      (fun _ hx ↦ hx.2) (hB.diff hfr)
  conv_lhs => rw [← Set.inter_union_sdiff B (frontier U)]
  rw [(cauchyFluxMeasure Ω ℱ U).of_union
    (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hB.inter hfr) (hB.diff hfr),
    h0, add_zero, cauchyFluxMeasure_apply hℱ hU (hB.inter hfr) Set.inter_subset_right]

/-- Total-mass balance law for `cauchyFluxMeasure Ω ℱ U` on `frontier U`. -/
theorem cauchyFluxMeasure_frontier {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) :
    cauchyFluxMeasure Ω ℱ U (frontier U) = σ U := by
  rw [cauchyFluxMeasure_apply hℱ hU isClosed_frontier.measurableSet subset_rfl]
  exact hℱ.balance (mem_adaptedOpenClass.mp hU).1 (mem_adaptedOpenClass.mp hU).2.1

/-- Total-variation bound `(cauchyFluxMeasure Ω ℱ U).variation ≤ ν` for every collar weak-* limit
`ν` of `U`. -/
theorem variation_cauchyFluxMeasure_le {Ω : Set (Euc (Fin n))} {σ : SignedMeasure (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ)
    {ν : Measure (Euc (Fin n))} (hν : IsCollarWeakStarLimit Ω μ U ν) :
    (cauchyFluxMeasure Ω ℱ U).variation ≤ ν := by
  rw [cauchyFluxMeasure_eq_unique hℱ hU]
  exact (existsUnique_cauchyFluxMeasure hℱ hU).choose_spec.1.2.2 ν hν

/-- **Measure-level localization of `cauchyFluxMeasure`**: if `U, V ∈ adaptedOpenClass Ω μ` agree
inside an open set `A ⊆ Ω` (`A ∩ U = A ∩ V`), then `(cauchyFluxMeasure Ω ℱ U).restrict A =
(cauchyFluxMeasure Ω ℱ V).restrict A`. -/
theorem cauchyFluxMeasure_restrict_open_eq {Ω : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    {U V A : Set (Euc (Fin n))} (hU : U ∈ adaptedOpenClass Ω μ) (hV : V ∈ adaptedOpenClass Ω μ)
    (hA : IsOpen A) (hAΩ : A ⊆ Ω) (heq : A ∩ U = A ∩ V) :
    (cauchyFluxMeasure Ω ℱ U).restrict A = (cauchyFluxMeasure Ω ℱ V).restrict A := by
  refine signedMeasure_eq_of_eq_on_piSystem_univ (𝒜 := {W : Set (Euc (Fin n)) | IsOpen W})
    isPiSystem_isOpen BorelSpace.measurable_eq.symm (by simp) fun W hW ↦ ?_
  rw [VectorMeasure.restrict_apply _ hA.measurableSet hW.measurableSet,
    VectorMeasure.restrict_apply _ hA.measurableSet hW.measurableSet,
    cauchyFluxMeasure_apply_eq_inter_frontier hℱ hU (hW.inter hA).measurableSet,
    cauchyFluxMeasure_apply_eq_inter_frontier hℱ hV (hW.inter hA).measurableSet]
  refine hℱ.localize hU hV (hW.inter hA) (Set.inter_subset_right.trans hAΩ) ?_
  rw [Set.inter_assoc, heq, ← Set.inter_assoc]

end CauchyFluxAndMeasure

end Papers.arxiv_2410_09214
