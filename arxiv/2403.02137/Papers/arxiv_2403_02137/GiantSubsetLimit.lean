module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.StrongGiant
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# General Local Limit of the Strong Giant and Its Complement (Theorem 1.4)

This module proves the general local-limit transfer theorem for subsets of `maxSCCFinset` and
establishes Theorem 1.4 (`thm: local limit of giant scc`) of `arXiv:2403.02137v1` (*Are giants
in random digraphs `almost' local?* by Remco van der Hofstad and Manish Pandey), including the sharp
complement-of-giant repair on `infInOutSetᶜ`:

1. **General giant observable limits and uniqueness**: `giantSubsetProp`,
   `giantProp_of_ballClass_tendstoInProb`, `giantTruncNat_of_ballClass_tendstoInProb`,
   `secondSCCSize_lt_maxSCCSize_tendsto_one`, and `maxSCCFinset_unique_tendsto_one`.
2. **Theorem 1.4 (`thm: local limit of giant scc`) and complement repair**:
   `giantBallProp`, `giantComplBallProp`, `giantBallProp_tendstoInProb`,
   `giantComplProp_of_ballClass_tendstoInProb`, and `giantComplBallProp_tendstoInProb`.

## Main declarations

- `Papers.«arxiv-2403.02137».giantSubsetProp`,
  `Papers.«arxiv-2403.02137».giantProp_of_ballClass_tendstoInProb`,
  `Papers.«arxiv-2403.02137».giantTruncNat_of_ballClass_tendstoInProb`,
  `Papers.«arxiv-2403.02137».maxSCCFinset_unique_tendsto_one`
- `Papers.«arxiv-2403.02137».giantBallProp`, `Papers.«arxiv-2403.02137».giantComplBallProp`,
  `Papers.«arxiv-2403.02137».giantBallProp_tendstoInProb`,
  `Papers.«arxiv-2403.02137».giantComplBallProp_tendstoInProb`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: local limit of giant scc` (lines 383-392, 786-823):
    `giantBallProp_tendstoInProb`, `giantComplBallProp_tendstoInProb`.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section GeneralGiantLocalLimit

/-- Proportion of vertices in `maxSCCFinset D` whose rooted local class lies in `S`. -/
noncomputable def giantSubsetProp {V : Type*} [Fintype V] (D : Digraph V)
    (S : Set RootedDigraphSpace) : ℝ := by
  classical exact (Fintype.card V : ℝ)⁻¹ *
    ∑ v ∈ maxSCCFinset D, if finToRootedDigraphSpace D v ∈ S then (1 : ℝ) else 0

lemma giantSubsetProp_def {V : Type*} [Fintype V] (D : Digraph V) (S : Set RootedDigraphSpace) :
    giantSubsetProp D S = (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ maxSCCFinset D, by
      classical exact if finToRootedDigraphSpace D v ∈ S then (1 : ℝ) else 0 := by classical rfl

theorem giantSubsetProp_nonneg {V : Type*} [Fintype V] (D : Digraph V)
    (S : Set RootedDigraphSpace) : 0 ≤ giantSubsetProp D S := by
  classical
  rw [giantSubsetProp_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

theorem giantSubsetProp_le_maxSCCSize {V : Type*} [Fintype V] (D : Digraph V)
    (S : Set RootedDigraphSpace) :
    giantSubsetProp D S ≤ (maxSCCSize D : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rw [giantSubsetProp_def, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun v _ ↦
      show (if finToRootedDigraphSpace D v ∈ S then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
    (by simp [card_maxSCCFinset])) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem giantSubsetProp_add_compl {V : Type*} [Fintype V] (D : Digraph V)
    (S : Set RootedDigraphSpace) :
    giantSubsetProp D S + giantSubsetProp D Sᶜ = (maxSCCSize D : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rw [giantSubsetProp_def, giantSubsetProp_def, div_eq_inv_mul, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : (∑ v ∈ maxSCCFinset D,
      ((by classical exact if finToRootedDigraphSpace D v ∈ S then (1 : ℝ) else 0) +
       (by classical exact if finToRootedDigraphSpace D v ∈ Sᶜ then (1 : ℝ) else 0))) =
      ∑ _v ∈ maxSCCFinset D, (1 : ℝ) :=
    Finset.sum_congr rfl fun v _ ↦ by by_cases hv : finToRootedDigraphSpace D v ∈ S <;> simp [hv]
  simpa [card_maxSCCFinset] using congrArg ((Fintype.card V : ℝ)⁻¹ * ·) hsum

private lemma largeInOutSet_inter_invariant {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    ∀ x y : RootedDigraphSpace,
      ballClass (max r k) (le_trans hr (le_max_left r k)) x =
        ballClass (max r k) (le_trans hr (le_max_left r k)) y →
      (x ∈ largeInOutSet k ∩ S ↔ y ∈ largeInOutSet k ∩ S) := fun x y hxy ↦ by
  rw [Set.mem_inter_iff, Set.mem_inter_iff,
    mem_largeInOutSet_iff_of_ballClass_eq hk le_rfl (ballClass_of_le hk (le_max_right r k) hxy),
    hS x y (ballClass_of_le hr (le_max_left r k) hxy)]

private lemma tendsto_measureReal_largeInOutSet_inter (μ : ProbabilityMeasure RootedDigraphSpace)
    {S : Set RootedDigraphSpace} (hSm : MeasurableSet S) :
    Tendsto (fun k ↦ (μ : Measure RootedDigraphSpace).real (largeInOutSet k ∩ S)) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S))) := by
  rw [show infInOutSet ∩ S = ⋂ k : ℕ, (largeInOutSet k ∩ S) by
    rw [infInOutSet_eq_iInter, Set.iInter_inter]]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ ((measurableSet_largeInOutSet k).inter hSm).nullMeasurableSet)
      (fun _ _ hjk ↦ Set.inter_subset_inter_left S (antitone_largeInOutSet hjk))
      ⟨0, measure_ne_top _ _⟩

private lemma giantSubsetProp_le_Z_of_le_maxSCCSize {n k : ℕ} (hk : 1 ≤ k) (D : Digraph (Fin n))
    (hmax : k ≤ maxSCCSize D) (S : Set RootedDigraphSpace) :
    giantSubsetProp D S ≤
      empiricalLocalMean D ((largeInOutSet k ∩ S).indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  have : Nonempty (Fin n) := by
    by_contra hE; have hm := maxSCCSize_le_card D
    have h0 : Fintype.card (Fin n) = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hE)
    omega
  have hSmax : IsMaxSCCFinset D (maxSCCFinset D) := isMaxSCCFinset_maxSCCFinset D
  rw [giantSubsetProp_def, empiricalLocalMean_def, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  calc (∑ v ∈ maxSCCFinset D, by
          classical exact if finToRootedDigraphSpace D v ∈ S then (1 : ℝ) else 0)
      = ∑ v ∈ maxSCCFinset D,
          (largeInOutSet k ∩ S).indicator (fun _ ↦ (1 : ℝ)) (finToRootedDigraphSpace D v) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hmem : finToRootedDigraphSpace D v ∈ largeInOutSet k := by
            simp [mem_largeInOutSet_iff, finToRootedDigraphSpace_def,
              ← natCast_inCompCard_eq_inCompENatCard, ← natCast_outCompCard_eq_outCompENatCard,
              subset_largeInOut_of_isMaxSCCFinset hSmax hmax hv]
          by_cases hvs : finToRootedDigraphSpace D v ∈ S <;> simp [hmem, hvs]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

section ProbLimits
variable {Ω : Type*} [MeasurableSpace Ω]

theorem eventually_prob_real_lt {P : Measure Ω} {s : ℕ → Set Ω}
    (h : Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, P.real (s n) < η := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h η hη
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn⟩

theorem eventually_prob_real_sub_lt {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInProb P X Y) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, P.real {ω | ε ≤ |X n ω - Y ω|} < η :=
  eventually_prob_real_lt ((tendstoInProb_iff_measureReal.mp h) ε hε) η hη

theorem tendstoInProb_finset_sum {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (X : ι → ℕ → Ω → ℝ) (Y : ι → Ω → ℝ)
    (h : ∀ i ∈ s, TendstoInProb P (X i) (Y i)) :
    TendstoInProb P (fun n ω ↦ ∑ i ∈ s, X i n ω) (fun ω ↦ ∑ i ∈ s, Y i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInProb_const P 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

section GiantProb
variable {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}

theorem prob_maxSCCSize_lt_tendsto_zero (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (hζ : 0 < survivalProb μ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | maxSCCSize (G n ω) < k}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv
      hcond).prob_sub_le_tendsto_zero (half_pos hζ))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨Nat.ceil ((2 * (k : ℝ)) / survivalProb μ) + 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hn)
  have hm : 2 * (k : ℝ) ≤ survivalProb μ * (n : ℝ) := by
    rw [mul_comm (survivalProb μ) (n : ℝ)]
    exact (div_le_iff₀ hζ).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ 1) hn))
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiv : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) < survivalProb μ / 2 :=
    (div_lt_iff₀ hn_pos).mpr (by linarith [show (maxSCCSize (G n ω) : ℝ) < k by exact_mod_cast hω])
  linarith

/-- General Section 4 theorem: for any `ballClass r hr`-invariant set `S ⊆ RootedDigraphSpace`,
the proportion of vertices in `\mathscr{C}_{\max}` whose local class belongs to `S` converges in
probability to `\mu(\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\} \cap S)`. -/
theorem giantProp_of_ballClass_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    TendstoInProb P (fun n ω ↦ giantSubsetProp (G n ω) S)
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S)) := by
  have hSm : MeasurableSet S := measurableSet_of_ballClass hr hS
  rcases eq_or_lt_of_le (survivalProb_nonneg μ) with hζ0 | hζpos
  · have hμ0 : (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S) = 0 := by
      have hle : (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S) ≤ survivalProb μ :=
        (survivalProb_def μ).symm ▸ measureReal_mono Set.inter_subset_left
      linarith [measureReal_nonneg (μ := (μ : Measure RootedDigraphSpace)) (s := infInOutSet ∩ S)]
    rw [hμ0]
    refine TendstoInProb.squeeze (Eventually.of_forall fun n ω ↦ giantSubsetProp_nonneg (G n ω) S)
      (Eventually.of_forall fun n ω ↦ by
        simpa [Fintype.card_fin] using giantSubsetProp_le_maxSCCSize (G n ω) S)
      (tendstoInProb_const P 0) ?_
    simpa [← hζ0] using maxSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero hconv hζ0.symm
  · have hupper : ∀ (A : Set RootedDigraphSpace)
        (_ : ∀ x y, ballClass r hr x = ballClass r hr y → (x ∈ A ↔ y ∈ A))
        (hAm : MeasurableSet A) {ε : ℝ} (_ : 0 < ε),
        Tendsto (fun n : ℕ ↦ P.real {ω |
          (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ A) + ε ≤
            giantSubsetProp (G n ω) A}) atTop (𝓝 0) := by
      intro A hA hAm ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_largeInOutSet_inter μ hAm)
        (ε / 2) (half_pos hε)
      let k : ℕ := max K 1
      have hμk : (μ : Measure RootedDigraphSpace).real (largeInOutSet k ∩ A) <
          (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ A) + ε / 2 := by
        have hk' := hK k (le_max_left K 1); rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.2]
      have hZ := (hconv.tendstoInProb_indicator_of_ballClass (le_trans hr (le_max_left r k))
        (largeInOutSet k ∩ A) (largeInOutSet_inter_invariant hr (le_max_right K 1) A hA))
        |>.prob_sub_ge_tendsto_zero (half_pos hε)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (prob_maxSCCSize_lt_tendsto_zero hGm hconv hcond hζpos k).add hZ)
        (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono fun ω hω ↦ by
          by_contra hnot
          simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, not_le] at hω hnot
          linarith [giantSubsetProp_le_Z_of_le_maxSCCSize (le_max_right K 1) (G n ω) hnot.1 A,
            hnot.2, hμk]).trans (measureReal_union_le _ _)
    rw [tendstoInProb_iff_measureReal]; intro ε hε
    have hμ_sum : (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S) +
        (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ Sᶜ) = survivalProb μ := by
      have hu := measureReal_union (μ := (μ : Measure RootedDigraphSpace))
        (s₁ := infInOutSet ∩ S) (s₂ := infInOutSet ∩ Sᶜ)
        (Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1)
        (measurableSet_infInOutSet.inter hSm.compl)
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ,
        ← survivalProb_def] at hu; exact hu.symm
    have hlim := (hupper S hS hSm hε).add
      ((hupper Sᶜ (fun x y hxy ↦ not_congr (hS x y hxy)) hSm.compl (half_pos hε)).add
        (tendstoInProb_iff_measureReal.mp
          (maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond)
          (ε / 2) (half_pos hε)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hlim) (fun _ ↦ measureReal_nonneg) fun n ↦
      (measureReal_mono fun ω hω ↦ by
        by_contra hnot
        simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le] at hω hnot
        have hadd := giantSubsetProp_add_compl (G n ω) S; rw [Fintype.card_fin] at hadd
        rcases le_abs.mp hω with h1 | h2
        · linarith [hnot.1]
        · linarith [(abs_lt.mp hnot.2.2).1, hnot.2.1, hμ_sum]).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))

/-- Bounded `ℕ`-valued local observable version of `giantProp_of_ballClass_tendstoInProb`. -/
theorem giantTruncNat_of_ballClass_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) {r : ℕ} (hr : 1 ≤ r) (f : RootedDigraphSpace → ℕ)
    (hf : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → f x = f y)
    {M : ℕ} (hM : ∀ x : RootedDigraphSpace, f x ≤ M) :
    TendstoInProb P
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ v ∈ maxSCCFinset (G n ω),
        (f (finToRootedDigraphSpace (G n ω) v) : ℝ))
      (fun _ ↦ ∫ x in infInOutSet, (f x : ℝ) ∂(μ : Measure RootedDigraphSpace)) := by
  classical
  let S : ℕ → Set RootedDigraphSpace := fun j ↦ {x | j ≤ f x}
  have hS_inv : ∀ j x y, ballClass r hr x = ballClass r hr y → (x ∈ S j ↔ y ∈ S j) :=
    fun j x y hxy ↦ by simp [S, hf x y hxy]
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦ measurableSet_of_ballClass hr (hS_inv j)
  have hnat_sum : ∀ x : RootedDigraphSpace,
      (f x : ℝ) = ∑ j ∈ Finset.Icc 1 M, if x ∈ S j then (1 : ℝ) else 0 := fun x ↦ by
    have hcard : (Finset.Icc 1 M).filter (fun j ↦ x ∈ S j) = Finset.Icc 1 (f x) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hM x)⟩, h2⟩⟩
    rw [← Finset.sum_filter, hcard, Finset.sum_const, Nat.card_Icc, nsmul_one,
      show f x + 1 - 1 = f x by omega]
  have hLHS : ∀ (n : ℕ) (ω : Ω),
      (n : ℝ)⁻¹ * ∑ v ∈ maxSCCFinset (G n ω), (f (finToRootedDigraphSpace (G n ω) v) : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, giantSubsetProp (G n ω) (S j) := fun n ω ↦ by
    simp_rw [hnat_sum, giantSubsetProp_def, Fintype.card_fin, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : finToRootedDigraphSpace (G n ω) v ∈ S j <;> simp [hv]
  have hRHS : ∫ x in infInOutSet, (f x : ℝ) ∂(μ : Measure RootedDigraphSpace) =
      ∑ j ∈ Finset.Icc 1 M, (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S j) := by
    rw [show (fun x ↦ (f x : ℝ)) =
        fun x ↦ ∑ j ∈ Finset.Icc 1 M, (S j).indicator (fun _ ↦ (1 : ℝ)) x by
          ext x; simp_rw [Set.indicator_apply]; exact hnat_sum x,
      MeasureTheory.integral_finsetSum (Finset.Icc 1 M)
        fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_indicator (hS_meas j), MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.real_def,
      Measure.restrict_apply (hS_meas j), Set.inter_comm]
  exact (tendstoInProb_finset_sum (Finset.Icc 1 M) (fun j n ω ↦ giantSubsetProp (G n ω) (S j))
    (fun j _ ↦ (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S j))
    fun j _ ↦ giantProp_of_ballClass_tendstoInProb hGm hconv hcond hr (S j) (hS_inv j)).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ (hLHS n ω).symm) (Eventually.of_forall fun _ ↦ hRHS.symm)

theorem secondSCCSize_lt_maxSCCSize_tendsto_one (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (hζ : 0 < survivalProb μ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | secondSCCSize (G n ω) < maxSCCSize (G n ω)}) atTop (𝓝 1) := by
  have hmax := tendstoInProb_iff_measureReal.mp
    (maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond)
    (survivalProb μ / 3) (by positivity)
  have hsec := tendstoInProb_iff_measureReal.mp
    (secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond hGm hconv hcond)
    (survivalProb μ / 3) (by positivity)
  have hzero : Tendsto (fun n : ℕ ↦ P.real {ω | maxSCCSize (G n ω) ≤ secondSCCSize (G n ω)})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hmax.add hsec)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (measureReal_mono fun ω hω ↦ by
        by_contra hnot
        simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le] at hω hnot
        have hle := div_le_div_of_nonneg_right (by exact_mod_cast hω :
          (maxSCCSize (G n ω) : ℝ) ≤ secondSCCSize (G n ω)) (Nat.cast_pos.mpr hn).le
        linarith [(abs_lt.mp hnot.1).1, (abs_lt.mp hnot.2).2]).trans (measureReal_union_le _ _)⟩)
  have hcompl : (fun n : ℕ ↦ P.real {ω | secondSCCSize (G n ω) < maxSCCSize (G n ω)}) =
      fun n ↦ 1 - P.real {ω | maxSCCSize (G n ω) ≤ secondSCCSize (G n ω)} := by
    ext n
    have hm : MeasurableSet {ω | maxSCCSize (G n ω) ≤ secondSCCSize (G n ω)} := by
      rw [show {ω | maxSCCSize (G n ω) ≤ secondSCCSize (G n ω)} =
          (fun ω ↦ decide (maxSCCSize (G n ω) ≤ secondSCCSize (G n ω))) ⁻¹' {true} by ext ω; simp]
      exact (measurableSet_singleton true).preimage
        (measurable_of_isRandomDigraph (hGm n) fun D ↦ decide (maxSCCSize D ≤ secondSCCSize D))
    rw [show {ω | secondSCCSize (G n ω) < maxSCCSize (G n ω)} =
        {ω | maxSCCSize (G n ω) ≤ secondSCCSize (G n ω)}ᶜ by ext ω; simp [not_le],
      measureReal_compl hm, probReal_univ]
  rw [hcompl]; simpa using tendsto_const_nhds.sub hzero

/-- When `0 < survivalProb μ`, `maxSCCFinset` is asymptotically unique whp. -/
theorem maxSCCFinset_unique_tendsto_one (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (hζ : 0 < survivalProb μ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | ∀ S : Finset (Fin n), IsMaxSCCFinset (G n ω) S → S = maxSCCFinset (G n ω)})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (secondSCCSize_lt_maxSCCSize_tendsto_one hGm hconv hcond hζ) tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω hlt S hS ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨C, _⟩ := (isMaxSCCFinset_def _ _).mp hS
        obtain ⟨v, _⟩ := (G 0 ω).toSCC_surjective C; exact Fin.elim0 v
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact hS.eq_of_secondSCCSize_lt (isMaxSCCFinset_maxSCCFinset (G n ω)) hlt)
    (fun _ ↦ measureReal_le_one)

end GiantProb
end ProbLimits
end GeneralGiantLocalLimit

section Theorem1_4_GiantLocalLimit

/-- Proportion of vertices in `maxSCCFinset D` whose `r`-ball belongs to class `H`. -/
noncomputable def giantBallProp {V : Type*} [Fintype V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : ℝ := by
  classical exact (Fintype.card V : ℝ)⁻¹ *
    ∑ v ∈ maxSCCFinset D, if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0

lemma giantBallProp_def {V : Type*} [Fintype V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) :
    giantBallProp D r hr H = (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ maxSCCFinset D, by
      classical exact if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0 := by
  classical rfl

/-- Proportion of vertices outside `maxSCCFinset D` whose `r`-ball belongs to class `H`. -/
noncomputable def giantComplBallProp {V : Type*} [Fintype V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : ℝ := by
  classical exact (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ Finset.univ \ maxSCCFinset D,
    if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0

lemma giantComplBallProp_def {V : Type*} [Fintype V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) :
    giantComplBallProp D r hr H = by
      classical exact (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ Finset.univ \ maxSCCFinset D,
        if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0 := by
  classical rfl

theorem giantBallProp_add_giantComplBallProp {n : ℕ} (D : Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) :
    giantBallProp D r hr H + giantComplBallProp D r hr H = empiricalBallProp D r hr H := by
  classical
  rw [giantBallProp_def, giantComplBallProp_def, empiricalBallProp_def, Fintype.card_fin, ← mul_add,
    add_comm (∑ v ∈ maxSCCFinset D, _)]
  congr 1; convert Finset.sum_sdiff (Finset.subset_univ (maxSCCFinset D))

theorem mem_infInOutSet_compl_iff {x : RootedDigraphSpace} :
    x ∈ infInOutSetᶜ ↔ inCompENatCardSpace x < ⊤ ∨ outCompENatCardSpace x < ⊤ := by
  simp only [Set.mem_compl_iff, mem_infInOutSet_iff, not_and_or, lt_top_iff_ne_top]

section Thm14Prob
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : (n : ℕ) → Ω → Digraph (Fin n)}

/-- **Theorem 1.4, Part 1** (`thm: local limit of giant scc`, `eq: local convergence of giant`):
`n⁻¹ ∑_{v ∈ \mathscr{C}_{\max}} 1_{B_r(v) ≅ H} →_{\mathbb{P}} \mu(|\mathscr{C}_o^-| =
|\mathscr{C}_o^+| = \infty, B_r(o) ≅ H)`. -/
theorem giantBallProp_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    TendstoInProb P (fun n ω ↦ giantBallProp (G n ω) r hr H)
      (fun _ ↦
        (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ {x | ballClass r hr x = H})) := by
  refine (giantProp_of_ballClass_tendstoInProb hGm hconv hcond hr {x | ballClass r hr x = H}
    fun _ _ hxy ↦ by simp [hxy]).congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  classical simp only [giantSubsetProp_def, giantBallProp_def, Fintype.card_fin, Set.mem_ofPred_eq]

/-- General complement-of-giant local limit for any `ballClass r hr`-invariant set `S`, converging
to `\mu(infInOutSetᶜ ∩ S)` (`|\mathscr{C}_o^-| < \infty \lor |\mathscr{C}_o^+| < \infty`). -/
theorem giantComplProp_of_ballClass_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    TendstoInProb P
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ v ∈ Finset.univ \ maxSCCFinset (G n ω),
        by classical exact if finToRootedDigraphSpace (G n ω) v ∈ S then (1 : ℝ) else 0)
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real (infInOutSetᶜ ∩ S)) := by
  have hSm := measurableSet_of_ballClass hr hS
  have hμ_sub : (μ : Measure RootedDigraphSpace).real S -
      (μ : Measure RootedDigraphSpace).real (infInOutSet ∩ S) =
      (μ : Measure RootedDigraphSpace).real (infInOutSetᶜ ∩ S) := by
    have hu := measureReal_union (μ := (μ : Measure RootedDigraphSpace))
      (s₁ := infInOutSet ∩ S) (s₂ := infInOutSetᶜ ∩ S)
      (Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ h2 h1)
      (measurableSet_infInOutSet.compl.inter hSm)
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at hu; linarith
  refine ((hconv.tendstoInProb_indicator_of_ballClass hr S hS).sub
    (giantProp_of_ballClass_tendstoInProb hGm hconv hcond hr S hS)).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ hμ_sub)
  classical
  rw [empiricalLocalMean_def, giantSubsetProp_def, Fintype.card_fin, ← mul_sub]
  congr 1
  have hs := Finset.sum_sdiff (Finset.subset_univ (maxSCCFinset (G n ω)))
    (f := fun v ↦ if finToRootedDigraphSpace (G n ω) v ∈ S then (1 : ℝ) else 0)
  have heq : (∑ v : Fin n, S.indicator (fun _ ↦ (1 : ℝ)) (finToRootedDigraphSpace (G n ω) v)) =
      ∑ v ∈ Finset.univ, if finToRootedDigraphSpace (G n ω) v ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator_apply]
  rw [heq, ← hs]; ring

/-- **Theorem 1.4, Part 2 (repaired complement limit)**:
`n⁻¹ ∑_{v ∉ \mathscr{C}_{\max}} 1_{B_r(v) ≅ H} →_{\mathbb{P}} \mu((|\mathscr{C}_o^-| < \infty
\lor |\mathscr{C}_o^+| < \infty) \land B_r(o) ≅ H)`. -/
theorem giantComplBallProp_tendstoInProb (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    TendstoInProb P (fun n ω ↦ giantComplBallProp (G n ω) r hr H)
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real (infInOutSetᶜ ∩ {x | ballClass r hr x = H})) :=
  (giantComplProp_of_ballClass_tendstoInProb hGm hconv hcond hr {x | ballClass r hr x = H}
    fun _ _ hxy ↦ by simp [hxy]).congr (fun n ↦ Eventually.of_forall fun ω ↦ by
      classical simp only [giantComplBallProp_def, Fintype.card_fin]; convert rfl)
    EventuallyEq.rfl

end Thm14Prob

end Theorem1_4_GiantLocalLimit

end Papers.arxiv_2403_02137
