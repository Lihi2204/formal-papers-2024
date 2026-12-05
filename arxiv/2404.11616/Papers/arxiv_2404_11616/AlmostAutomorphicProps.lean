module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.Preliminaries

import Mathlib.Topology.Sequences

/-!
# Range Compactness and Composition Theorems for Almost Automorphic Functions

Propositions 1, 2, 4, and 5 from Section 3 of `arXiv:2404.11616v1`:

1. **Range compactness (`prop_1`, `prop_2`)**: Under the standing conditions `(0 : ℝ) ∈ 𝕋`,
   `IsSymmetricTimeScale 𝕋`, and `IsSemigroupTimeScale 𝕋` (so `translationPeriods 𝕋 = 𝕋`), the
   range of every `AA(𝕋, Y)` function is relatively compact (`prop_1`), and the nonnegative-time
   range of every `AAA(𝕋^+, Y)` function is relatively compact (`prop_2`), yielding explicit
   uniform norm bounds (`isAlmostAutomorphic_exists_bound`,
   `isAsymptoticallyAlmostAutomorphic_exists_bound_nonneg`).
2. **Almost automorphic composition (`prop_4`)**: For `F ∈ AA(𝕋 × Y × Y, Y)` satisfying a
   time-varying Lipschitz condition with `L_F ∈ AA(𝕋, ℝ^+)` and `x, y ∈ AA(𝕋, Y)`, the
   composite `s ↦ F s (x s) (y s)` lies in `AA(𝕋, Y)`.
3. **Asymptotically almost automorphic composition (`prop_5`)**: Under `(0 : ℝ) ∈ 𝕋`,
   `IsSymmetricTimeScale 𝕋`, `IsSemigroupTimeScale 𝕋`, and `(H1')` (repairing the
   `(H2')` label typo in `main.tex:628, 641`), for `x, y ∈ AAA(𝕋^+, Y)`, the composite
   `s ↦ F s (x s) (y s)` lies in `AAA(𝕋^+, Y)`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `main.tex` (`\label{prop-1}` through `\label{prop-5}`, lines
  570–650).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter Set Metric TimeScale
open scoped Topology

/-! ### Internal Helpers -/

private lemma exists_strictMono_tendsto_atTop_of_not_bddAbove {s : ℕ → ℝ}
    (hnb : ¬ BddAbove (Set.range s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop atTop := by
  have step : ∀ (m : ℕ) (B : ℝ), ∃ n, m < n ∧ B < s n := by
    intro m B
    by_contra h
    push Not at h
    have hfin : BddAbove (s '' {i : ℕ | i ≤ m}) := ((Set.finite_le_nat m).image s).bddAbove
    obtain ⟨M, hM⟩ := hfin
    refine hnb ⟨max B M, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ m
    · exact (hM ⟨i, hi, rfl⟩).trans (le_max_right B M)
    · exact (h i (lt_of_not_ge hi)).trans (le_max_left B M)
  let f0 : ℕ := Classical.choose (step 0 0)
  let φ : ℕ → ℕ := Nat.rec f0 (fun k prev ↦ Classical.choose (step prev ((k + 1 : ℕ) : ℝ)))
  have hlt : ∀ k, φ k < φ (k + 1) := fun k ↦
    (Classical.choose_spec (step (φ k) ((k + 1 : ℕ) : ℝ))).1
  have hbound : ∀ k : ℕ, (k : ℝ) < s (φ k) := by
    intro k
    cases k with
    | zero => simpa [φ, f0] using (Classical.choose_spec (step 0 0)).2
    | succ m => exact (Classical.choose_spec (step (φ m) ((m + 1 : ℕ) : ℝ))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hlt, tendsto_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have h1 : b < (N : ℝ) := hN
  have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h3 : (k : ℝ) < s (φ k) := hbound k
  dsimp only [Function.comp_apply]
  linarith

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∀ k, η k ∈ S := by
  have step : ∀ m : ℕ, ∃ n, m < n ∧ n ∈ S := by
    intro m
    by_contra h
    push Not at h
    have hsub : S ⊆ ↑(Finset.range (m + 1)) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (not_lt.mp fun hlt ↦ h n hlt hn)
    exact hS ((Finset.finite_toSet (Finset.range (m + 1))).subset hsub)
  have hne : S.Nonempty := by
    obtain ⟨n, _, hn⟩ := step 0
    exact ⟨n, hn⟩
  let η : ℕ → ℕ := Nat.rec (Classical.choose hne) (fun _ prev ↦ Classical.choose (step prev))
  have hlt : ∀ k, η k < η (k + 1) := fun k ↦ (Classical.choose_spec (step (η k))).1
  have hmem : ∀ k, η k ∈ S := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec hne
    | succ m => exact (Classical.choose_spec (step (η m))).2
  exact ⟨η, strictMono_nat_of_lt_succ hlt, hmem⟩

private lemma isRdContinuous_congr_on {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (heq : ∀ t ∈ 𝕋, f t = g t) :
    𝕋.IsRdContinuous g := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_mem : t ∈ 𝕋 := (TimeScale.isRightDense_iff_forall_exists.mp ht).1
    have hlim := (hf.continuousWithinAt_of_isRightDense ht).tendsto
    rw [heq t ht_mem] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx)
  · obtain ⟨l, hl⟩ := hf.exists_tendsto_left_of_isLeftDense ht
    exact ⟨l, hl.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx.1)⟩

private lemma isRdContinuous_prodMk {𝕋 : TimeScale} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : ℝ → X} {y : ℝ → Y}
    (hx : 𝕋.IsRdContinuous x) (hy : 𝕋.IsRdContinuous y) :
    𝕋.IsRdContinuous (fun s ↦ (x s, y s)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hx.continuousWithinAt_of_isRightDense ht).prodMk
      (hy.continuousWithinAt_of_isRightDense ht)
  · obtain ⟨lx, hlx⟩ := hx.exists_tendsto_left_of_isLeftDense ht
    obtain ⟨ly, hly⟩ := hy.exists_tendsto_left_of_isLeftDense ht
    exact ⟨(lx, ly), hlx.prodMk_nhds hly⟩

private lemma exists_local_bound_of_isRdContinuous {𝕋 : TimeScale} {L : ℝ → ℝ}
    (hL : 𝕋.IsRdContinuous L) :
    ∀ t ∈ 𝕋, ∃ C > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → L s ≤ C := by
  intro t ht
  have hright : ∃ C₁ > 0, ∃ δ₁ > 0, ∀ s ∈ 𝕋, t ≤ s → s - t < δ₁ → L s ≤ C₁ := by
    by_cases hr : 𝕋.IsRightDense t
    · obtain ⟨δ₁, hδ₁, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hL.continuousWithinAt_of_isRightDense hr) 1 zero_lt_one
      refine ⟨|L t| + 1, by positivity, δ₁, hδ₁, fun s hs hts hlt ↦ ?_⟩
      have hdist : dist s t < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hlt
      have hLdist : |L s - L t| < 1 := by
        simpa [Real.dist_eq] using hball hs hdist
      linarith [le_abs_self (L t), (abs_lt.mp hLdist).2]
    · rw [TimeScale.isRightDense_iff_forall_exists] at hr
      push Not at hr
      obtain ⟨δ₁, hδ₁, hnone⟩ := hr ht
      refine ⟨|L t| + 1, by positivity, δ₁, hδ₁, fun s hs hts hlt ↦ ?_⟩
      rcases eq_or_lt_of_le hts with rfl | hstrict
      · linarith [le_abs_self (L t)]
      · linarith [hnone s hs hstrict]
  have hleft : ∃ C₂ > 0, ∃ δ₂ > 0, ∀ s ∈ 𝕋, s < t → t - s < δ₂ → L s ≤ C₂ := by
    by_cases hl : 𝕋.IsLeftDense t
    · obtain ⟨l, hl_lim⟩ := hL.exists_tendsto_left_of_isLeftDense hl
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl_lim 1 zero_lt_one
      refine ⟨|l| + 1, by positivity, δ₂, hδ₂, fun s hs hst hlt ↦ ?_⟩
      have hdist : dist s t < δ₂ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
        exact hlt
      have hLdist : |L s - l| < 1 := by
        simpa [Real.dist_eq] using hball ⟨hs, hst⟩ hdist
      linarith [le_abs_self l, (abs_lt.mp hLdist).2]
    · rw [TimeScale.isLeftDense_iff_forall_exists] at hl
      push Not at hl
      obtain ⟨δ₂, hδ₂, hnone⟩ := hl ht
      refine ⟨1, zero_lt_one, δ₂, hδ₂, fun s hs hst hlt ↦ ?_⟩
      linarith [hnone s hs (by linarith)]
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hr_bd⟩ := hright
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hl_bd⟩ := hleft
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs habs ↦ ?_⟩
  rcases le_or_gt t s with hts | hst
  · have hlt : s - t < δ₁ := by
      calc s - t ≤ |s - t| := le_abs_self _
        _ < min δ₁ δ₂ := habs
        _ ≤ δ₁ := min_le_left _ _
    exact (hr_bd s hs hts hlt).trans (le_max_left _ _)
  · have hlt : t - s < δ₂ := by
      calc t - s = |s - t| := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
        _ < min δ₁ δ₂ := habs
        _ ≤ δ₂ := min_le_right _ _
    exact (hl_bd s hs hst hlt).trans (le_max_right _ _)

private lemma tendsto_inv_nat_add_one_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)

/-! ### 1. Range Compactness (`prop_1` and `prop_2`) -/

section RangeCompactness

/-- Range compactness under `(0 : ℝ) ∈ 𝕋` and `translationPeriods 𝕋 = (𝕋 : Set ℝ)`: for every
`f ∈ AA(𝕋, Y)` into a pseudo-metric space `Y`, `closure (f '' (𝕋 : Set ℝ))` is compact. -/
theorem isCompact_closure_image_of_translationPeriods_eq {𝕋 : TimeScale}
    (h0 : (0 : ℝ) ∈ 𝕋) (hper : translationPeriods 𝕋 = (𝕋 : Set ℝ))
    {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    IsCompact (closure (f '' (𝕋 : Set ℝ))) := by
  refine IsSeqCompact.isCompact ?_
  intro u hu
  have hex : ∀ n : ℕ, ∃ t ∈ 𝕋, dist (u n) (f t) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy_img, hy_dist⟩ :=
      Metric.mem_closure_iff.mp (hu n) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨t, ht, rfl⟩ := hy_img
    exact ⟨t, ht, hy_dist⟩
  let s : ℕ → ℝ := fun n ↦ Classical.choose (hex n)
  have hs_mem : ∀ n, s n ∈ 𝕋 := fun n ↦ (Classical.choose_spec (hex n)).1
  have hs_dist : ∀ n, dist (u n) (f (s n)) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  have hs_per : ∀ n, s n ∈ translationPeriods 𝕋 := by
    intro n
    rw [hper]
    exact hs_mem n
  obtain ⟨φ, fbar, hφ, hf_fwd, _⟩ := (isAlmostAutomorphic_iff.mp hf).2 s hs_per
  have hlim_f : Tendsto (fun n ↦ f (s (φ n))) atTop (𝓝 (fbar 0)) := by
    simpa [zero_add] using hf_fwd 0 h0
  have hmem_cl : fbar 0 ∈ closure (f '' (𝕋 : Set ℝ)) :=
    mem_closure_of_tendsto hlim_f
      (Filter.Eventually.of_forall fun n ↦ Set.mem_image_of_mem f (hs_mem (φ n)))
  refine ⟨fbar 0, hmem_cl, φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ 1 / ((φ n : ℝ) + 1) + dist (f (s (φ n))) (fbar 0))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · calc dist (u (φ n)) (fbar 0)
        ≤ dist (u (φ n)) (f (s (φ n))) + dist (f (s (φ n))) (fbar 0) := dist_triangle _ _ _
      _ ≤ 1 / ((φ n : ℝ) + 1) + dist (f (s (φ n))) (fbar 0) := by
          gcongr
          exact (hs_dist (φ n)).le
  · simpa using (tendsto_inv_nat_add_one_subseq hφ).add
      (tendsto_iff_dist_tendsto_zero.mp hlim_f)

/-- **Proposition 1** (`main.tex`, `\label{prop-1}`, lines 570–572): under the paper's standing
assumptions `(0 : ℝ) ∈ 𝕋`, `IsSymmetricTimeScale 𝕋`, and `IsSemigroupTimeScale 𝕋`, for every
`f ∈ AA(𝕋, Y)` into a pseudo-metric space `Y`, the range `f '' (𝕋 : Set ℝ)` is relatively
compact. -/
theorem prop_1 {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    IsCompact (closure (f '' (𝕋 : Set ℝ))) :=
  isCompact_closure_image_of_translationPeriods_eq h0
    (translationPeriods_eq_of_symmetric_semigroup h0 hsym hsemi) hf

/-- Boundedness of the range of an `AA(𝕋, Y)` function under `prop_1`. -/
theorem isAlmostAutomorphic_isBounded_image {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    Bornology.IsBounded (f '' (𝕋 : Set ℝ)) :=
  (prop_1 h0 hsym hsemi hf).isBounded.subset subset_closure

/-- Uniform positive norm bound on `𝕋` for an `AA(𝕋, Y)` function into a normed group. -/
theorem isAlmostAutomorphic_exists_bound {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ 𝕋, ‖f t‖ ≤ C := by
  obtain ⟨r, hr⟩ := (isAlmostAutomorphic_isBounded_image h0 hsym hsemi hf).subset_closedBall (0 : Y)
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), fun t ht ↦ ?_⟩
  have hmem : f t ∈ Metric.closedBall (0 : Y) r := hr (Set.mem_image_of_mem f ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left r 1)

/-- **Proposition 2** (`main.tex`, `\label{prop-2}`, lines 573–575): under `(0 : ℝ) ∈ 𝕋`,
`IsSymmetricTimeScale 𝕋`, and `IsSemigroupTimeScale 𝕋`, for every `f ∈ AAA(𝕋^+, Y)`, the
nonnegative-time range `f '' tsIci 𝕋 0` is relatively compact. -/
theorem prop_2 {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → Y}
    (hf : IsAsymptoticallyAlmostAutomorphic 𝕋 f) :
    IsCompact (closure (f '' tsIci 𝕋 0)) := by
  rw [isAsymptoticallyAlmostAutomorphic_iff] at hf
  obtain ⟨g, φ, hg, hφ, hfg⟩ := hf
  have hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty := ⟨0, h0, le_rfl⟩
  rw [isCrdZero_iff] at hφ
  obtain ⟨hφ_rd, hφ_lim⟩ := hφ hne
  refine IsSeqCompact.isCompact ?_
  intro u hu
  have hex : ∀ n : ℕ, ∃ s ∈ tsIci 𝕋 0, dist (u n) (f s) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy_img, hy_dist⟩ :=
      Metric.mem_closure_iff.mp (hu n) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, rfl⟩ := hy_img
    exact ⟨s, hs, hy_dist⟩
  let s : ℕ → ℝ := fun n ↦ Classical.choose (hex n)
  have hs_mem : ∀ n, s n ∈ tsIci 𝕋 0 := fun n ↦ (Classical.choose_spec (hex n)).1
  have hs_dist : ∀ n, dist (u n) (f (s n)) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  have hfrom_subseq : ∀ (l : Y) (ρ : ℕ → ℕ), StrictMono ρ →
      Tendsto (fun n ↦ f (s (ρ n))) atTop (𝓝 l) →
      ∃ y ∈ closure (f '' tsIci 𝕋 0), ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
        Tendsto (u ∘ φ₀) atTop (𝓝 y) := by
    intro l ρ hρ hlim
    have hl_mem : l ∈ closure (f '' tsIci 𝕋 0) :=
      mem_closure_of_tendsto hlim
        (Filter.Eventually.of_forall fun n ↦ Set.mem_image_of_mem f (hs_mem (ρ n)))
    refine ⟨l, hl_mem, ρ, hρ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ 1 / ((ρ n : ℝ) + 1) + dist (f (s (ρ n))) l)
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · calc dist (u (ρ n)) l
          ≤ dist (u (ρ n)) (f (s (ρ n))) + dist (f (s (ρ n))) l := dist_triangle _ _ _
        _ ≤ 1 / ((ρ n : ℝ) + 1) + dist (f (s (ρ n))) l := by
            gcongr
            exact (hs_dist (ρ n)).le
    · simpa using (tendsto_inv_nat_add_one_subseq hρ).add
        (tendsto_iff_dist_tendsto_zero.mp hlim)
  by_cases hbdd : BddAbove (Set.range s)
  · obtain ⟨B, hB⟩ := hbdd
    have hs_Icc : ∀ n, s n ∈ 𝕋.Icc 0 B := fun n ↦
      TimeScale.mem_Icc.mpr ⟨(mem_tsIci.mp (hs_mem n)).1, hB ⟨n, rfl⟩,
        (mem_tsIci.mp (hs_mem n)).2⟩
    obtain ⟨t₀, ht₀, ψ, hψ_mono, ht₀_lim⟩ := (𝕋.isCompact_Icc 0 B).isSeqCompact hs_Icc
    have ht₀_nonneg : t₀ ∈ 𝕋.nonneg hne :=
      TimeScale.mem_nonneg.mpr ⟨(TimeScale.mem_Icc.mp ht₀).2.2, (TimeScale.mem_Icc.mp ht₀).1⟩
    have hf_nonneg : (𝕋.nonneg hne).IsRdContinuous f := by
      have hg_nonneg := isRdContinuous_nonneg hne (isAlmostAutomorphic_iff.mp hg).1
      refine isRdContinuous_congr_on (hg_nonneg.add hφ_rd) fun t ht ↦ ?_
      have ht' := TimeScale.mem_nonneg.mp ht
      exact (hfg t ht'.1 ht'.2).symm
    let S_eq : Set ℕ := {k : ℕ | s (ψ k) = t₀}
    let S_gt : Set ℕ := {k : ℕ | t₀ < s (ψ k)}
    let S_lt : Set ℕ := {k : ℕ | s (ψ k) < t₀}
    have huniv : (Set.univ : Set ℕ) ⊆ S_eq ∪ S_gt ∪ S_lt := by
      intro k _
      rcases lt_trichotomy (s (ψ k)) t₀ with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (Or.inl heq)
      · exact Or.inl (Or.inr hgt)
    have hinf_or : S_eq.Infinite ∨ S_gt.Infinite ∨ S_lt.Infinite := by
      by_contra h
      push Not at h
      exact Set.infinite_univ (((h.1.union h.2.1).union h.2.2).subset huniv)
    rcases hinf_or with hS | hS | hS
    · obtain ⟨η, hη_mono, hη_mem⟩ := exists_strictMono_mem_of_infinite hS
      refine hfrom_subseq (f t₀) (ψ ∘ η) (hψ_mono.comp hη_mono) ?_
      have hconst : (fun k ↦ f (s (ψ (η k)))) = fun _ ↦ f t₀ := by
        ext k; exact congrArg f (hη_mem k)
      rw [hconst]
      exact tendsto_const_nhds
    · obtain ⟨η, hη_mono, hη_mem⟩ := exists_strictMono_mem_of_infinite hS
      let ρ := ψ ∘ η
      have hρ_mono : StrictMono ρ := hψ_mono.comp hη_mono
      have hρ_lim : Tendsto (s ∘ ρ) atTop (𝓝 t₀) := ht₀_lim.comp hη_mono.tendsto_atTop
      have ht₀_rd : (𝕋.nonneg hne).IsRightDense t₀ := by
        rw [TimeScale.isRightDense_iff_forall_exists]
        refine ⟨ht₀_nonneg, fun ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hρ_lim ε hε).exists
        have hgt : t₀ < s (ρ k) := hη_mem k
        have hlt : s (ρ k) < t₀ + ε := by
          have habs : |s (ρ k) - t₀| < ε := by simpa [Real.dist_eq] using hk
          linarith [(abs_lt.mp habs).2]
        have hs_nonneg : s (ρ k) ∈ 𝕋.nonneg hne :=
          TimeScale.mem_nonneg.mpr ⟨(mem_tsIci.mp (hs_mem (ρ k))).2,
            (mem_tsIci.mp (hs_mem (ρ k))).1⟩
        exact ⟨s (ρ k), hs_nonneg, hgt, hlt⟩
      have hcont := (hf_nonneg.continuousWithinAt_of_isRightDense ht₀_rd).tendsto
      have hwithin : Tendsto (s ∘ ρ) atTop (nhdsWithin t₀ (𝕋.nonneg hne : Set ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_lim
          (Filter.Eventually.of_forall fun k ↦
            TimeScale.mem_nonneg.mpr ⟨(mem_tsIci.mp (hs_mem (ρ k))).2,
              (mem_tsIci.mp (hs_mem (ρ k))).1⟩)
      exact hfrom_subseq (f t₀) ρ hρ_mono (hcont.comp hwithin)
    · obtain ⟨η, hη_mono, hη_mem⟩ := exists_strictMono_mem_of_infinite hS
      let ρ := ψ ∘ η
      have hρ_mono : StrictMono ρ := hψ_mono.comp hη_mono
      have hρ_lim : Tendsto (s ∘ ρ) atTop (𝓝 t₀) := ht₀_lim.comp hη_mono.tendsto_atTop
      have ht₀_ld : (𝕋.nonneg hne).IsLeftDense t₀ := by
        rw [TimeScale.isLeftDense_iff_forall_exists]
        refine ⟨ht₀_nonneg, fun ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hρ_lim ε hε).exists
        have hlt_t₀ : s (ρ k) < t₀ := hη_mem k
        have hgt_t₀ : t₀ - ε < s (ρ k) := by
          have habs : |s (ρ k) - t₀| < ε := by simpa [Real.dist_eq] using hk
          linarith [(abs_lt.mp habs).1]
        have hs_nonneg : s (ρ k) ∈ 𝕋.nonneg hne :=
          TimeScale.mem_nonneg.mpr ⟨(mem_tsIci.mp (hs_mem (ρ k))).2,
            (mem_tsIci.mp (hs_mem (ρ k))).1⟩
        exact ⟨s (ρ k), hs_nonneg, hgt_t₀, hlt_t₀⟩
      obtain ⟨l, hl⟩ := hf_nonneg.exists_tendsto_left_of_isLeftDense ht₀_ld
      have hwithin :
          Tendsto (s ∘ ρ) atTop (nhdsWithin t₀ ((𝕋.nonneg hne : Set ℝ) ∩ Set.Iio t₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_lim
          (Filter.Eventually.of_forall fun k ↦
            ⟨TimeScale.mem_nonneg.mpr ⟨(mem_tsIci.mp (hs_mem (ρ k))).2,
              (mem_tsIci.mp (hs_mem (ρ k))).1⟩, hη_mem k⟩)
      exact hfrom_subseq l ρ hρ_mono (hl.comp hwithin)
  · obtain ⟨ψ, hψ_mono, hψ_top⟩ := exists_strictMono_tendsto_atTop_of_not_bddAbove hbdd
    have hg_comp : IsCompact (closure (g '' (𝕋 : Set ℝ))) := prop_1 h0 hsym hsemi hg
    have hg_seq : ∀ n, g (s (ψ n)) ∈ closure (g '' (𝕋 : Set ℝ)) := fun n ↦
      subset_closure (Set.mem_image_of_mem g (mem_tsIci.mp (hs_mem (ψ n))).2)
    obtain ⟨y₀, _, η, hη_mono, hy₀⟩ := hg_comp.isSeqCompact hg_seq
    let ρ := ψ ∘ η
    have hρ_mono : StrictMono ρ := hψ_mono.comp hη_mono
    have hρ_top : Tendsto (s ∘ ρ) atTop (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) := by
      refine tendsto_inf.mpr ⟨hψ_top.comp hη_mono.tendsto_atTop, tendsto_principal.mpr ?_⟩
      exact Filter.Eventually.of_forall fun k ↦
        ⟨(mem_tsIci.mp (hs_mem (ρ k))).2, (mem_tsIci.mp (hs_mem (ρ k))).1⟩
    have hφ_sub : Tendsto (fun k ↦ φ (s (ρ k))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hφ_lim.comp hρ_top)
    have hf_lim : Tendsto (fun k ↦ f (s (ρ k))) atTop (𝓝 y₀) := by
      have hsum : Tendsto (fun k ↦ g (s (ρ k)) + φ (s (ρ k))) atTop (𝓝 (y₀ + 0)) :=
        hy₀.add hφ_sub
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      have hk := mem_tsIci.mp (hs_mem (ρ k))
      exact (hfg (s (ρ k)) hk.2 hk.1).symm
    exact hfrom_subseq y₀ ρ hρ_mono hf_lim

/-- Uniform positive norm bound on `tsIci 𝕋 0` for an `AAA(𝕋^+, Y)` function. -/
theorem isAsymptoticallyAlmostAutomorphic_exists_bound_nonneg {𝕋 : TimeScale}
    (h0 : (0 : ℝ) ∈ 𝕋) (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → Y}
    (hf : IsAsymptoticallyAlmostAutomorphic 𝕋 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ 𝕋, 0 ≤ t → ‖f t‖ ≤ C := by
  have hbdd : Bornology.IsBounded (f '' tsIci 𝕋 0) :=
    (prop_2 h0 hsym hsemi hf).isBounded.subset subset_closure
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : Y)
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), fun t ht ht0 ↦ ?_⟩
  have hmem : f t ∈ Metric.closedBall (0 : Y) r :=
    hr (Set.mem_image_of_mem f (mem_tsIci.mpr ⟨ht0, ht⟩))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left r 1)

end RangeCompactness

/-! ### 2. Composition Theorems (`prop_4` and `prop_5`) -/

section Composition

/-- **Proposition 4** (`main.tex`, `\label{prop-4}`, lines 576–626): if
`F ∈ AA(𝕋 × Y × Y, Y)` satisfies `‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)`
for all `s ∈ 𝕋` and `x₁, x₂, y₁, y₂ ∈ Y` with `L_F ∈ AA(𝕋, ℝ^+)` and `x, y ∈ AA(𝕋, Y)`, then
`s ↦ F s (x s) (y s)` is in `AA(𝕋, Y)`. -/
theorem prop_4 {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {F : ℝ → Y → Y → Y} {L_F : ℝ → ℝ}
    (hF : IsAlmostAutomorphic3 𝕋 F) (hL : IsAlmostAutomorphic 𝕋 L_F)
    (hL_nn : ∀ s ∈ 𝕋, 0 ≤ L_F s)
    (hLip : ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
      ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x y : ℝ → Y} (hx : IsAlmostAutomorphic 𝕋 x) (hy : IsAlmostAutomorphic 𝕋 y) :
    IsAlmostAutomorphic 𝕋 (fun s ↦ F s (x s) (y s)) := by
  rw [isAlmostAutomorphic3_iff] at hF
  rw [isAlmostAutomorphic_iff] at hL hx hy ⊢
  have hF_rd := hF.1
  rw [isRdContinuous3_iff] at hF_rd
  refine ⟨?_, ?_⟩
  · let G : ℝ → Y × Y → Y := fun s p ↦ F s p.1 p.2
    have hG_rd : ∀ p : Y × Y, 𝕋.IsRdContinuous (fun s ↦ G s p) := fun p ↦ hF_rd.2 p.1 p.2
    have hG_lip : ∀ s ∈ 𝕋, ∀ p q : Y × Y, dist (G s p) (G s q) ≤ (2 * L_F s) * dist p q := by
      intro s hs p q
      rw [dist_eq_norm]
      have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      calc ‖F s p.1 p.2 - F s q.1 q.2‖
          ≤ L_F s * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := hLip s hs p.1 q.1 p.2 q.2
        _ ≤ L_F s * (dist p q + dist p q) := by
            gcongr
            · exact hL_nn s hs
            · simpa [dist_eq_norm] using h1
            · simpa [dist_eq_norm] using h2
        _ = (2 * L_F s) * dist p q := by ring
    have hL_bdd : ∀ t ∈ 𝕋, ∃ C > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → 2 * L_F s ≤ C := by
      intro t ht
      obtain ⟨C, hC, δ, hδ, hLC⟩ := exists_local_bound_of_isRdContinuous hL.1 t ht
      exact ⟨2 * C, by positivity, δ, hδ, fun s hs hlt ↦ by linarith [hLC s hs hlt]⟩
    exact TimeScale.IsRdContinuous.comp_lipschitz hG_rd hG_lip hL_bdd
      (isRdContinuous_prodMk hx.1 hy.1)
  · intro s hs_per
    obtain ⟨φ₁, xbar, hφ₁, hx_fwd, hx_bwd⟩ := hx.2 s hs_per
    obtain ⟨φ₂, ybar, hφ₂, hy_fwd, hy_bwd⟩ := hy.2 (s ∘ φ₁) (fun n ↦ hs_per (φ₁ n))
    obtain ⟨φ₃, Ftilde, hφ₃, hF_fwd, hF_bwd⟩ :=
      hF.2 (s ∘ φ₁ ∘ φ₂) (fun n ↦ hs_per (φ₁ (φ₂ n)))
    obtain ⟨φ₄, Lbar, hφ₄, hL_fwd, hL_bwd⟩ :=
      hL.2 (s ∘ φ₁ ∘ φ₂ ∘ φ₃) (fun n ↦ hs_per (φ₁ (φ₂ (φ₃ n))))
    let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
    have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
    have h2_top : Tendsto (φ₂ ∘ φ₃ ∘ φ₄) atTop atTop :=
      (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
    have h3_top : Tendsto (φ₃ ∘ φ₄) atTop atTop := (hφ₃.comp hφ₄).tendsto_atTop
    have h4_top : Tendsto φ₄ atTop atTop := hφ₄.tendsto_atTop
    have hshift : ∀ (u : ℝ) (n : ℕ), u ∈ 𝕋 → u + s (φ n) ∈ 𝕋 ∧ u - s (φ n) ∈ 𝕋 := by
      intro u n hu
      have hsn := hs_per (φ n)
      rw [mem_translationPeriods] at hsn
      exact hsn u hu
    have hFtilde_lip : ∀ u ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
        ‖Ftilde u x₁ y₁ - Ftilde u x₂ y₂‖ ≤ Lbar u * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
      intro u hu x₁ x₂ y₁ y₂
      have hLHS : Tendsto (fun n ↦ ‖F (u + s (φ n)) x₁ y₁ - F (u + s (φ n)) x₂ y₂‖)
          atTop (𝓝 ‖Ftilde u x₁ y₁ - Ftilde u x₂ y₂‖) :=
        (((hF_fwd u hu x₁ y₁).comp h4_top).sub ((hF_fwd u hu x₂ y₂).comp h4_top)).norm
      have hRHS : Tendsto (fun n ↦ L_F (u + s (φ n)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
          atTop (𝓝 (Lbar u * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))) :=
        (hL_fwd u hu).mul_const _
      refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun n ↦ ?_)
      exact hLip (u + s (φ n)) (hshift u n hu).1 x₁ x₂ y₁ y₂
    refine ⟨φ, (fun t ↦ Ftilde t (xbar t) (ybar t)), hφ, ?_, ?_⟩
    · intro t ht
      rw [tendsto_iff_dist_tendsto_zero]
      have hbound : ∀ n,
          dist (F (t + s (φ n)) (x (t + s (φ n))) (y (t + s (φ n))))
              (Ftilde t (xbar t) (ybar t)) ≤
            L_F (t + s (φ n)) * (‖x (t + s (φ n)) - xbar t‖ + ‖y (t + s (φ n)) - ybar t‖) +
              ‖F (t + s (φ n)) (xbar t) (ybar t) - Ftilde t (xbar t) (ybar t)‖ := by
        intro n
        rw [dist_eq_norm]
        calc ‖F (t + s (φ n)) (x (t + s (φ n))) (y (t + s (φ n))) - Ftilde t (xbar t) (ybar t)‖
            ≤ ‖F (t + s (φ n)) (x (t + s (φ n))) (y (t + s (φ n))) -
                  F (t + s (φ n)) (xbar t) (ybar t)‖ +
                ‖F (t + s (φ n)) (xbar t) (ybar t) - Ftilde t (xbar t) (ybar t)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ L_F (t + s (φ n)) *
                  (‖x (t + s (φ n)) - xbar t‖ + ‖y (t + s (φ n)) - ybar t‖) +
                ‖F (t + s (φ n)) (xbar t) (ybar t) - Ftilde t (xbar t) (ybar t)‖ := by
              gcongr
              exact hLip (t + s (φ n)) (hshift t n ht).1 _ _ _ _
      have h_x : Tendsto (fun n ↦ ‖x (t + s (φ n)) - xbar t‖) atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hx_fwd t ht).comp h2_top)
      have h_y : Tendsto (fun n ↦ ‖y (t + s (φ n)) - ybar t‖) atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hy_fwd t ht).comp h3_top)
      have h_F : Tendsto (fun n ↦ ‖F (t + s (φ n)) (xbar t) (ybar t) -
          Ftilde t (xbar t) (ybar t)‖) atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hF_fwd t ht (xbar t) (ybar t)).comp h4_top)
      have h_rhs : Tendsto (fun n ↦
          L_F (t + s (φ n)) * (‖x (t + s (φ n)) - xbar t‖ + ‖y (t + s (φ n)) - ybar t‖) +
            ‖F (t + s (φ n)) (xbar t) (ybar t) - Ftilde t (xbar t) (ybar t)‖) atTop (𝓝 0) := by
        simpa [φ] using ((hL_fwd t ht).mul (h_x.add h_y)).add h_F
      exact squeeze_zero (fun _ ↦ dist_nonneg) hbound h_rhs
    · intro t ht
      rw [tendsto_iff_dist_tendsto_zero]
      have hbound : ∀ n,
          dist (Ftilde (t - s (φ n)) (xbar (t - s (φ n))) (ybar (t - s (φ n))))
              (F t (x t) (y t)) ≤
            Lbar (t - s (φ n)) *
                (‖xbar (t - s (φ n)) - x t‖ + ‖ybar (t - s (φ n)) - y t‖) +
              ‖Ftilde (t - s (φ n)) (x t) (y t) - F t (x t) (y t)‖ := by
        intro n
        rw [dist_eq_norm]
        calc ‖Ftilde (t - s (φ n)) (xbar (t - s (φ n))) (ybar (t - s (φ n))) - F t (x t) (y t)‖
            ≤ ‖Ftilde (t - s (φ n)) (xbar (t - s (φ n))) (ybar (t - s (φ n))) -
                  Ftilde (t - s (φ n)) (x t) (y t)‖ +
                ‖Ftilde (t - s (φ n)) (x t) (y t) - F t (x t) (y t)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ Lbar (t - s (φ n)) *
                  (‖xbar (t - s (φ n)) - x t‖ + ‖ybar (t - s (φ n)) - y t‖) +
                ‖Ftilde (t - s (φ n)) (x t) (y t) - F t (x t) (y t)‖ := by
              gcongr
              exact hFtilde_lip (t - s (φ n)) (hshift t n ht).2 _ _ _ _
      have h_x : Tendsto (fun n ↦ ‖xbar (t - s (φ n)) - x t‖) atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hx_bwd t ht).comp h2_top)
      have h_y : Tendsto (fun n ↦ ‖ybar (t - s (φ n)) - y t‖) atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hy_bwd t ht).comp h3_top)
      have h_F : Tendsto (fun n ↦ ‖Ftilde (t - s (φ n)) (x t) (y t) - F t (x t) (y t)‖)
          atTop (𝓝 0) := by
        simpa only [dist_eq_norm, Function.comp_apply, φ] using
          tendsto_iff_dist_tendsto_zero.mp ((hF_bwd t ht (x t) (y t)).comp h4_top)
      have h_rhs : Tendsto (fun n ↦
          Lbar (t - s (φ n)) * (‖xbar (t - s (φ n)) - x t‖ + ‖ybar (t - s (φ n)) - y t‖) +
            ‖Ftilde (t - s (φ n)) (x t) (y t) - F t (x t) (y t)‖) atTop (𝓝 0) := by
        simpa [φ] using ((hL_bwd t ht).mul (h_x.add h_y)).add h_F
      exact squeeze_zero (fun _ ↦ dist_nonneg) hbound h_rhs

/-- **Proposition 5** (`main.tex`, `\label{prop-5}`, lines 627–650), repairing the hypothesis
label (`(H_1')` in place of the `(H_2')` typo in `main.tex:628, 641`): under `(0 : ℝ) ∈ 𝕋`,
`IsSymmetricTimeScale 𝕋`, and `IsSemigroupTimeScale 𝕋`, if `F` and `L_F` satisfy `(H_1')`
(`HasH1' 𝕋 F L_F`) and `x, y ∈ AAA(𝕋^+, Y)`, then `s ↦ F s (x s) (y s)` lies in
`AAA(𝕋^+, Y)`. -/
theorem prop_5 {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] {F : ℝ → Y → Y → Y} {L_F : ℝ → ℝ}
    (hF : HasH1' 𝕋 F L_F)
    {x y : ℝ → Y} (hx : IsAsymptoticallyAlmostAutomorphic 𝕋 x)
    (hy : IsAsymptoticallyAlmostAutomorphic 𝕋 y) :
    IsAsymptoticallyAlmostAutomorphic 𝕋 (fun s ↦ F s (x s) (y s)) := by
  by_cases hnt : Nontrivial 𝕋
  · have h𝕋 : IsTranslationInvariant 𝕋 :=
      remark_symmetric_semigroup_translationInvariant hnt h0 hsym hsemi
    rw [hasH1'_iff] at hF
    obtain ⟨hF_aaa, hL_aa, hL_nn, hF_lip⟩ := hF
    rw [isAsymptoticallyAlmostAutomorphic3_iff] at hF_aaa
    obtain ⟨G, I, hG, hI, hF_eq⟩ := hF_aaa
    rw [isAsymptoticallyAlmostAutomorphic_iff] at hx hy ⊢
    obtain ⟨u, w, hu, hw, hx_eq⟩ := hx
    obtain ⟨v, z, hv, hz, hy_eq⟩ := hy
    have hG_lip : ∀ t ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
        ‖G t x₁ y₁ - G t x₂ y₂‖ ≤ L_F t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
      obtain ⟨τ, hτ, hτ_pos⟩ := exists_pos_translationPeriod_gt h𝕋 0
      let s : ℕ → ℝ := fun n ↦ (n : ℝ) * τ
      have hs_per : ∀ n, s n ∈ translationPeriods 𝕋 :=
        fun n ↦ nsmul_mem_translationPeriods hτ n
      have hG_un := isAlmostAutomorphic3_iff.mp hG
      have hL_un := isAlmostAutomorphic_iff.mp hL_aa
      obtain ⟨φ₁, Gtilde, hφ₁, hG_fwd, hG_bwd⟩ := hG_un.2 s hs_per
      obtain ⟨φ₂, Lbar, hφ₂, hL_fwd, hL_bwd⟩ := hL_un.2 (s ∘ φ₁) (fun n ↦ hs_per (φ₁ n))
      let σ : ℕ → ℕ := φ₁ ∘ φ₂
      have hσ_mono : StrictMono σ := hφ₁.comp hφ₂
      have hφ₂_top : Tendsto φ₂ atTop atTop := hφ₂.tendsto_atTop
      have hshift : ∀ (a : ℝ) (n : ℕ), a ∈ 𝕋 → a + s (σ n) ∈ 𝕋 ∧ a - s (σ n) ∈ 𝕋 := by
        intro a n ha
        have hn := hs_per (σ n)
        rw [mem_translationPeriods] at hn
        exact hn a ha
      have hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty := ⟨0, h0, le_rfl⟩
      have hI_un := isCrdZero3_iff.mp hI hne
      have hGtilde_lip : ∀ a ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
          ‖Gtilde a x₁ y₁ - Gtilde a x₂ y₂‖ ≤ Lbar a * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
        intro a ha x₁ x₂ y₁ y₂
        have ha_top :
            Tendsto (fun n ↦ a + s (σ n)) atTop (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) := by
          refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
          · have hs_top : Tendsto (fun n ↦ s (σ n)) atTop atTop := by
              have : Tendsto (fun n : ℕ ↦ ((σ n : ℕ) : ℝ)) atTop atTop :=
                tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop
              exact (tendsto_mul_const_atTop_of_pos hτ_pos).mpr this
            exact tendsto_const_nhds.add_atTop hs_top
          · obtain ⟨N, hN⟩ := exists_nat_gt (-a / τ)
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨(hshift a n ha).1, ?_⟩⟩
            have hn' : (N : ℝ) ≤ (σ n : ℝ) := Nat.cast_le.mpr (hn.trans (hσ_mono.id_le n))
            have h1 : -a < (N : ℝ) * τ := (div_lt_iff₀ hτ_pos).mp hN
            have h2 : (N : ℝ) * τ ≤ (σ n : ℝ) * τ := mul_le_mul_of_nonneg_right hn' hτ_pos.le
            change 0 ≤ a + (σ n : ℝ) * τ
            linarith
        have hI1 : Tendsto (fun n ↦ I (a + s (σ n)) x₁ y₁) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr ((hI_un.2 x₁ y₁).comp ha_top)
        have hI2 : Tendsto (fun n ↦ I (a + s (σ n)) x₂ y₂) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr ((hI_un.2 x₂ y₂).comp ha_top)
        have hF1 : Tendsto (fun n ↦ F (a + s (σ n)) x₁ y₁) atTop (𝓝 (Gtilde a x₁ y₁)) := by
          have hsum := ((hG_fwd a ha x₁ y₁).comp hφ₂_top).add hI1
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [ha_top (mem_inf_of_right (mem_principal_self _))] with n hn
          exact (hF_eq _ hn.1 hn.2 x₁ y₁).symm
        have hF2 : Tendsto (fun n ↦ F (a + s (σ n)) x₂ y₂) atTop (𝓝 (Gtilde a x₂ y₂)) := by
          have hsum := ((hG_fwd a ha x₂ y₂).comp hφ₂_top).add hI2
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [ha_top (mem_inf_of_right (mem_principal_self _))] with n hn
          exact (hF_eq _ hn.1 hn.2 x₂ y₂).symm
        have hLHS : Tendsto (fun n ↦ ‖F (a + s (σ n)) x₁ y₁ - F (a + s (σ n)) x₂ y₂‖)
            atTop (𝓝 ‖Gtilde a x₁ y₁ - Gtilde a x₂ y₂‖) := (hF1.sub hF2).norm
        have hRHS : Tendsto (fun n ↦ L_F (a + s (σ n)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
            atTop (𝓝 (Lbar a * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))) :=
          (hL_fwd a ha).mul_const _
        refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun n ↦ ?_)
        exact hF_lip (a + s (σ n)) (hshift a n ha).1 x₁ x₂ y₁ y₂
      intro t ht x₁ x₂ y₁ y₂
      have hLHS : Tendsto (fun n ↦ ‖Gtilde (t - s (σ n)) x₁ y₁ - Gtilde (t - s (σ n)) x₂ y₂‖)
          atTop (𝓝 ‖G t x₁ y₁ - G t x₂ y₂‖) :=
        (((hG_bwd t ht x₁ y₁).comp hφ₂_top).sub ((hG_bwd t ht x₂ y₂).comp hφ₂_top)).norm
      have hRHS : Tendsto (fun n ↦ Lbar (t - s (σ n)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
          atTop (𝓝 (L_F t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))) :=
        (hL_bwd t ht).mul_const _
      refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun n ↦ ?_)
      exact hGtilde_lip (t - s (σ n)) (hshift t n ht).2 x₁ x₂ y₁ y₂
    have hGu : IsAlmostAutomorphic 𝕋 (fun s ↦ G s (u s) (v s)) :=
      prop_4 hG hL_aa hL_nn hG_lip hu hv
    refine ⟨fun s ↦ G s (u s) (v s), fun s ↦ F s (x s) (y s) - G s (u s) (v s), hGu, ?_, ?_⟩
    · rw [isCrdZero_iff]
      intro hne
      have hG_rd := (isAlmostAutomorphic3_iff.mp hG).1
      have hI_un := isCrdZero3_iff.mp hI hne
      have hw_un := isCrdZero_iff.mp hw hne
      have hz_un := isCrdZero_iff.mp hz hne
      have hGu_rd := isRdContinuous_nonneg hne (isAlmostAutomorphic_iff.mp hGu).1
      have hF_nonneg_rd : (𝕋.nonneg hne).IsRdContinuous (fun s ↦ F s (x s) (y s)) := by
        have hG_nonneg_rd := (isRdContinuous3_iff.mp hG_rd).2
        have hI_nonneg_rd := (isRdContinuous3_iff.mp hI_un.1).2
        have hF_pt_rd : ∀ p : Y × Y, (𝕋.nonneg hne).IsRdContinuous (fun s ↦ F s p.1 p.2) := by
          intro p
          refine isRdContinuous_congr_on
            ((isRdContinuous_nonneg hne (hG_nonneg_rd p.1 p.2)).add (hI_nonneg_rd p.1 p.2))
            fun t ht ↦ ?_
          have ht' := TimeScale.mem_nonneg.mp ht
          exact (hF_eq t ht'.1 ht'.2 p.1 p.2).symm
        have hx_nonneg_rd : (𝕋.nonneg hne).IsRdContinuous x := by
          refine isRdContinuous_congr_on
            ((isRdContinuous_nonneg hne (isAlmostAutomorphic_iff.mp hu).1).add hw_un.1)
            fun t ht ↦ ?_
          have ht' := TimeScale.mem_nonneg.mp ht
          exact (hx_eq t ht'.1 ht'.2).symm
        have hy_nonneg_rd : (𝕋.nonneg hne).IsRdContinuous y := by
          refine isRdContinuous_congr_on
            ((isRdContinuous_nonneg hne (isAlmostAutomorphic_iff.mp hv).1).add hz_un.1)
            fun t ht ↦ ?_
          have ht' := TimeScale.mem_nonneg.mp ht
          exact (hy_eq t ht'.1 ht'.2).symm
        have hF_lip_nonneg : ∀ s ∈ 𝕋.nonneg hne, ∀ p q : Y × Y,
            dist (F s p.1 p.2) (F s q.1 q.2) ≤ (2 * L_F s) * dist p q := by
          intro s hs p q
          have hs' := (TimeScale.mem_nonneg.mp hs).1
          rw [dist_eq_norm]
          calc ‖F s p.1 p.2 - F s q.1 q.2‖
              ≤ L_F s * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := hF_lip s hs' p.1 q.1 p.2 q.2
            _ ≤ L_F s * (dist p q + dist p q) := by
                gcongr
                · exact hL_nn s hs'
                · exact (dist_eq_norm p.1 q.1).symm ▸
                    (le_max_left (dist p.1 q.1) (dist p.2 q.2) : dist p.1 q.1 ≤ dist p q)
                · exact (dist_eq_norm p.2 q.2).symm ▸
                    (le_max_right (dist p.1 q.1) (dist p.2 q.2) : dist p.2 q.2 ≤ dist p q)
            _ = (2 * L_F s) * dist p q := by ring
        have hL_bdd_nonneg : ∀ t ∈ 𝕋.nonneg hne, ∃ C > 0, ∃ δ > 0,
            ∀ s ∈ 𝕋.nonneg hne, |s - t| < δ → 2 * L_F s ≤ C := by
          intro t ht
          have hL_nrd := isRdContinuous_nonneg hne (isAlmostAutomorphic_iff.mp hL_aa).1
          obtain ⟨C, hC, δ, hδ, hLC⟩ := exists_local_bound_of_isRdContinuous hL_nrd t ht
          exact ⟨2 * C, by positivity, δ, hδ, fun s hs hlt ↦ by linarith [hLC s hs hlt]⟩
        exact TimeScale.IsRdContinuous.comp_lipschitz hF_pt_rd hF_lip_nonneg hL_bdd_nonneg
          (isRdContinuous_prodMk hx_nonneg_rd hy_nonneg_rd)
      refine ⟨hF_nonneg_rd.sub hGu_rd, ?_⟩
      obtain ⟨C_L, hC_L, hL_bd⟩ := isAlmostAutomorphic_exists_bound h0 hsym hsemi hL_aa
      have hL_le : ∀ t ∈ 𝕋, L_F t ≤ C_L := fun t ht ↦ (le_abs_self _).trans (hL_bd t ht)
      rw [Metric.tendsto_nhds]
      intro ε hε
      simp only [Real.dist_eq, sub_zero, abs_norm]
      have h_wz : Tendsto (fun s ↦ C_L * (‖w s‖ + ‖z s‖))
          (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (hw_un.2.add hz_un.2) :
          Tendsto (fun s ↦ C_L * (‖w s‖ + ‖z s‖)) _ (𝓝 (C_L * (0 + 0))))
      have hev_wz : ∀ᶠ s in atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0),
          C_L * (‖w s‖ + ‖z s‖) < ε / 2 := by
        filter_upwards [Metric.tendsto_nhds.mp h_wz (ε / 2) (half_pos hε)] with s hs
        have hnn : 0 ≤ C_L * (‖w s‖ + ‖z s‖) :=
          mul_nonneg hC_L.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hs
      let K : Set (Y × Y) := closure (u '' (𝕋 : Set ℝ)) ×ˢ closure (v '' (𝕋 : Set ℝ))
      have hK_comp : IsCompact K := (prop_1 h0 hsym hsemi hu).prod (prop_1 h0 hsym hsemi hv)
      let δ : ℝ := ε / (16 * C_L)
      have hδ : 0 < δ := by positivity
      obtain ⟨T, hT_cov⟩ := hK_comp.elim_finite_subcover (fun p : Y × Y ↦ Metric.ball p δ)
        (fun _ ↦ Metric.isOpen_ball)
        (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self hδ⟩)
      have hev_I_fin : ∀ᶠ s in atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0),
          ∀ p ∈ T, ‖I s p.1 p.2‖ < ε / 4 := by
        refine (T.eventually_all).mpr fun p _ ↦ ?_
        filter_upwards [Metric.tendsto_nhds.mp (hI_un.2 p.1 p.2) (ε / 4) (by positivity)]
          with s hs
        simpa [Real.dist_eq, abs_norm] using hs
      filter_upwards [hev_wz, hev_I_fin, mem_inf_of_right (mem_principal_self _)]
        with s hs_wz hs_I hs_mem
      have huv_K : (u s, v s) ∈ K :=
        ⟨subset_closure (Set.mem_image_of_mem u hs_mem.1),
         subset_closure (Set.mem_image_of_mem v hs_mem.1)⟩
      obtain ⟨p, hpT, hp_ball⟩ := Set.mem_iUnion₂.mp (hT_cov huv_K)
      have hpu : ‖u s - p.1‖ < δ := by
        have h1 : dist (u s) p.1 ≤ dist (u s, v s) p := le_max_left _ _
        simpa [dist_eq_norm] using lt_of_le_of_lt h1 (Metric.mem_ball.mp hp_ball)
      have hpv : ‖v s - p.2‖ < δ := by
        have h2 : dist (v s) p.2 ≤ dist (u s, v s) p := le_max_right _ _
        simpa [dist_eq_norm] using lt_of_le_of_lt h2 (Metric.mem_ball.mp hp_ball)
      have hI_lip : ‖I s (u s) (v s) - I s p.1 p.2‖ ≤
          2 * C_L * (‖u s - p.1‖ + ‖v s - p.2‖) := by
        have h1 : I s (u s) (v s) = F s (u s) (v s) - G s (u s) (v s) :=
          (eq_sub_iff_add_eq'.mpr (hF_eq s hs_mem.1 hs_mem.2 (u s) (v s)).symm)
        have h2 : I s p.1 p.2 = F s p.1 p.2 - G s p.1 p.2 :=
          (eq_sub_iff_add_eq'.mpr (hF_eq s hs_mem.1 hs_mem.2 p.1 p.2).symm)
        rw [h1, h2]
        have heq_sub :
            (F s (u s) (v s) - G s (u s) (v s)) - (F s p.1 p.2 - G s p.1 p.2) =
              (F s (u s) (v s) - F s p.1 p.2) - (G s (u s) (v s) - G s p.1 p.2) := by
          abel
        rw [heq_sub]
        calc ‖(F s (u s) (v s) - F s p.1 p.2) - (G s (u s) (v s) - G s p.1 p.2)‖
            ≤ ‖F s (u s) (v s) - F s p.1 p.2‖ + ‖G s (u s) (v s) - G s p.1 p.2‖ :=
              norm_sub_le _ _
          _ ≤ L_F s * (‖u s - p.1‖ + ‖v s - p.2‖) + L_F s * (‖u s - p.1‖ + ‖v s - p.2‖) :=
              add_le_add (hF_lip s hs_mem.1 _ _ _ _) (hG_lip s hs_mem.1 _ _ _ _)
          _ ≤ C_L * (‖u s - p.1‖ + ‖v s - p.2‖) + C_L * (‖u s - p.1‖ + ‖v s - p.2‖) := by
              gcongr <;> exact hL_le s hs_mem.1
          _ = 2 * C_L * (‖u s - p.1‖ + ‖v s - p.2‖) := by ring
      have hI_small : ‖I s (u s) (v s)‖ < ε / 2 := by
        have hcalc : 2 * C_L * (δ + δ) = ε / 4 := by
          dsimp [δ]
          field_simp [hC_L.ne']
          ring
        calc ‖I s (u s) (v s)‖
            ≤ ‖I s (u s) (v s) - I s p.1 p.2‖ + ‖I s p.1 p.2‖ := norm_le_norm_sub_add _ _
          _ ≤ 2 * C_L * (‖u s - p.1‖ + ‖v s - p.2‖) + ‖I s p.1 p.2‖ := by
              gcongr
          _ < 2 * C_L * (δ + δ) + ε / 4 := by
              gcongr
              exact hs_I p hpT
          _ = ε / 2 := by linarith
      have hFG_split :
          F s (x s) (y s) - G s (u s) (v s) =
            (F s (x s) (y s) - F s (u s) (v s)) + I s (u s) (v s) := by
        rw [hF_eq s hs_mem.1 hs_mem.2 (u s) (v s)]
        abel
      have hx_sub : x s - u s = w s := by
        rw [hx_eq s hs_mem.1 hs_mem.2, add_sub_cancel_left]
      have hy_sub : y s - v s = z s := by
        rw [hy_eq s hs_mem.1 hs_mem.2, add_sub_cancel_left]
      rw [hFG_split]
      calc ‖(F s (x s) (y s) - F s (u s) (v s)) + I s (u s) (v s)‖
          ≤ ‖F s (x s) (y s) - F s (u s) (v s)‖ + ‖I s (u s) (v s)‖ := norm_add_le _ _
        _ ≤ L_F s * (‖x s - u s‖ + ‖y s - v s‖) + ‖I s (u s) (v s)‖ := by
            gcongr
            exact hF_lip s hs_mem.1 _ _ _ _
        _ ≤ C_L * (‖w s‖ + ‖z s‖) + ‖I s (u s) (v s)‖ := by
            rw [hx_sub, hy_sub]
            gcongr
            exact hL_le s hs_mem.1
        _ < ε / 2 + ε / 2 := add_lt_add hs_wz hI_small
        _ = ε := add_halves ε
    · intro s _ _
      exact (add_sub_cancel _ _).symm
  · have hsub : Subsingleton 𝕋 := not_nontrivial_iff_subsingleton.mp hnt
    have hT_eq : ∀ t ∈ 𝕋, t = 0 := fun t ht ↦
      Subtype.ext_iff.mp (hsub.elim ⟨t, ht⟩ ⟨0, h0⟩)
    rw [isAsymptoticallyAlmostAutomorphic_iff]
    refine ⟨(fun _ ↦ (0 : Y)), (fun s ↦ F s (x s) (y s)), ?_, ?_, fun _ _ _ ↦ (zero_add _).symm⟩
    · rw [isAlmostAutomorphic_iff]
      refine ⟨TimeScale.isRdContinuous_const 𝕋 0, fun s _ ↦ ⟨id, (fun _ ↦ 0), strictMono_id,
        fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ tendsto_const_nhds⟩⟩
    · rw [isCrdZero_iff]
      intro hne
      have h_no_rd : ∀ t, ¬ (𝕋.nonneg hne).IsRightDense t := by
        intro t ht
        rw [TimeScale.isRightDense_iff_forall_exists] at ht
        obtain ⟨ht_mem, hex⟩ := ht
        obtain ⟨s, hs_mem, hts, _⟩ := hex 1 zero_lt_one
        have ht0 : t = 0 := hT_eq t (TimeScale.mem_nonneg.mp ht_mem).1
        have hs0 : s = 0 := hT_eq s (TimeScale.mem_nonneg.mp hs_mem).1
        linarith
      have h_no_ld : ∀ t, ¬ (𝕋.nonneg hne).IsLeftDense t := by
        intro t ht
        rw [TimeScale.isLeftDense_iff_forall_exists] at ht
        obtain ⟨ht_mem, hex⟩ := ht
        obtain ⟨s, hs_mem, _, hst⟩ := hex 1 zero_lt_one
        have ht0 : t = 0 := hT_eq t (TimeScale.mem_nonneg.mp ht_mem).1
        have hs0 : s = 0 := hT_eq s (TimeScale.mem_nonneg.mp hs_mem).1
        linarith
      have hbot : atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0) = ⊥ := by
        rw [Filter.inf_eq_bot_iff]
        refine ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop 1, (𝕋 : Set ℝ) ∩ Set.Ici 0,
          Filter.mem_principal_self _, ?_⟩
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht1 htT _
        have ht0 : t = 0 := hT_eq t htT
        linarith
      refine ⟨⟨fun t ht ↦ absurd ht (h_no_rd t), fun t ht ↦ absurd ht (h_no_ld t)⟩, ?_⟩
      rw [hbot]
      exact tendsto_bot

end Composition

end Papers.arxiv_2404_11616
