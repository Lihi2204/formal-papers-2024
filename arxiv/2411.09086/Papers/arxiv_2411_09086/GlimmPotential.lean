module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.CompositeChain
public import Papers.arxiv_2411_09086.IsentropicInteraction
public import Papers.arxiv_2411_09086.IsentropicResidual
public import Papers.arxiv_2411_09086.WaveBookkeeping

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Glimm Potential, Finite Wave Count, and No Finite Accumulation for the $p$-System

Formalization of Section 9.2 of Manas Bhatnagar and Robin Young, *Weak\* solutions III: A
convergent front tracking scheme* (`arXiv:2411.09086`), on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms:
* Decreasing Glimm potential: `IsGlimmPotentialStep`,
  `IsDecreasingGlimmPotential`, `IsDecreasingGlimmPotentialBefore`.
* Finite wave-count bounds: `IsCompressionCollapseStep`,
  `IsCompressiveMergeStep`, `IsRarefactionCrossingShockStep`, `IsRarefactionGrowthEpisode`,
  `IsTwoInTwoOutStep`, `IsPSystemCollapseStep`, `IsPSystemMergeStep`,
  `IsPSystemRarefactionSplitStep`, `IsPSystemMFTStep`, `HasRarefactionSplitEpisodes`,
  `count_typeA_interactions_le`, `count_typeB_interactions_le`, `count_typeC_episodes_le`,
  `split_rarefaction_pieces_le`, `uniform_wave_count_bound`.
* Asymptotic two-in, two-out regime:
  `nat_seq_eventually_const_of_bounded_increases`, `exists_twoInTwoOut_after`, together with
  genuine $p$-system producers `IsentropicPressureLaw.twoInTwoOut_isPSystemMFTStep`,
  `IsentropicPressureLaw.compressiveMerge_isPSystemMFTStep`,
  `IsentropicPressureLaw.compressionCollapse_isPSystemMFTStep`,
  `IsentropicPressureLaw.rarefactionCrossingShock_isPSystemMFTStep`, and
  `isothermal_twoInTwoOut_isPSystemMFTStep`.
* Ordered trajectories, light-cone triangle $D_\Delta$, and no finite accumulation:
  `orderedTrajectoryPos`, `leftGapIndex`, `rightGapIndex`,
  `backwardLightCone`, `no_finite_accumulation_of_interactions`.
* Heavy-passenger weight (`\eqref{hp}`): `heavyPassengerWeight`, `heavyPassengerWeight_def`,
  `heavyPassengerWeight_nonneg`, `heavyPassengerWeight_eq_zero_of_no_composite` (the uniform
  convergence rate and weak* convergence `\label{cor:rate}` are formalized in
  `PSystemConvergence.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Decreasing Glimm Potential (`ass:pot`) -/

section GlimmPotential

/-- Single interaction step `Γ ↦ Γ'` along which a non-negative Glimm potential `P` and the
Glimm functional `Γ.variation + P Γ` are non-increasing. -/
def IsGlimmPotentialStep (P : WaveSequence 2 → ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  0 ≤ P Γ ∧ 0 ≤ P Γ' ∧ P Γ' ≤ P Γ ∧ Γ'.variation + P Γ' ≤ Γ.variation + P Γ

/-- Decrease of the Glimm potential `P` by at least `δ` whenever variation increases by `δ`. -/
theorem IsGlimmPotentialStep.potential_sub_le {P : WaveSequence 2 → ℝ} {Γ Γ' : WaveSequence 2}
    (hstep : IsGlimmPotentialStep P Γ Γ') {δ : ℝ} (hδ : δ ≤ Γ'.variation - Γ.variation) :
    P Γ' + δ ≤ P Γ := by linarith [hstep.2.2.2]

/-- Global decreasing Glimm potential along `ΓSeq : ℕ → WaveSequence 2` bounded by `G₀`. -/
def IsDecreasingGlimmPotential (P : WaveSequence 2 → ℝ) (ΓSeq : ℕ → WaveSequence 2)
    (G₀ : ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ P (ΓSeq k)) ∧ (∀ k : ℕ, P (ΓSeq (k + 1)) ≤ P (ΓSeq k)) ∧
  (∀ k : ℕ, (ΓSeq (k + 1)).variation + P (ΓSeq (k + 1)) ≤ (ΓSeq k).variation + P (ΓSeq k)) ∧
  (ΓSeq 0).variation + P (ΓSeq 0) ≤ G₀

/-- Decreasing Glimm potential restricted to interactions occurring strictly before time `T`. -/
def IsDecreasingGlimmPotentialBefore (P : WaveSequence 2 → ℝ) (ΓSeq : ℕ → WaveSequence 2)
    (tSeq : ℕ → ℝ) (T G₀ : ℝ) : Prop :=
  (∀ k : ℕ, tSeq k < T → 0 ≤ P (ΓSeq k)) ∧
  (∀ k : ℕ, tSeq (k + 1) < T → P (ΓSeq (k + 1)) ≤ P (ΓSeq k)) ∧
  (∀ k : ℕ, tSeq (k + 1) < T →
    (ΓSeq (k + 1)).variation + P (ΓSeq (k + 1)) ≤ (ΓSeq k).variation + P (ΓSeq k)) ∧
  (tSeq 0 < T → (ΓSeq 0).variation + P (ΓSeq 0) ≤ G₀)

theorem isDecreasingGlimmPotentialBefore_def (P : WaveSequence 2 → ℝ) (ΓSeq : ℕ → WaveSequence 2)
    (tSeq : ℕ → ℝ) (T G₀ : ℝ) :
    IsDecreasingGlimmPotentialBefore P ΓSeq tSeq T G₀ ↔
      (∀ k : ℕ, tSeq k < T → 0 ≤ P (ΓSeq k)) ∧
      (∀ k : ℕ, tSeq (k + 1) < T → P (ΓSeq (k + 1)) ≤ P (ΓSeq k)) ∧
      (∀ k : ℕ, tSeq (k + 1) < T →
        (ΓSeq (k + 1)).variation + P (ΓSeq (k + 1)) ≤ (ΓSeq k).variation + P (ΓSeq k)) ∧
      (tSeq 0 < T → (ΓSeq 0).variation + P (ΓSeq 0) ≤ G₀) :=
  Iff.rfl

/-- If every interaction time lies strictly before `T`, `IsDecreasingGlimmPotentialBefore` yields
`IsDecreasingGlimmPotential` across all steps. -/
theorem IsDecreasingGlimmPotentialBefore.to_global {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ} {T G₀ : ℝ}
    (hbefore : IsDecreasingGlimmPotentialBefore P ΓSeq tSeq T G₀)
    (ht : ∀ k : ℕ, tSeq k < T) : IsDecreasingGlimmPotential P ΓSeq G₀ :=
  ⟨fun k ↦ hbefore.1 k (ht k), fun k ↦ hbefore.2.1 k (ht (k + 1)),
    fun k ↦ hbefore.2.2.1 k (ht (k + 1)), hbefore.2.2.2 (ht 0)⟩

theorem IsDecreasingGlimmPotential.step {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (k : ℕ) :
    IsGlimmPotentialStep P (ΓSeq k) (ΓSeq (k + 1)) :=
  ⟨hpot.1 k, hpot.1 (k + 1), hpot.2.1 k, hpot.2.2.1 k⟩

theorem IsDecreasingGlimmPotential.antitone_glimm {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {G₀ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) :
    Antitone (fun k ↦ (ΓSeq k).variation + P (ΓSeq k)) := antitone_nat_of_succ_le hpot.2.2.1

/-- Uniform variation bound `(ΓSeq k).variation ≤ (ΓSeq 0).variation + P (ΓSeq 0)` at all steps. -/
theorem IsDecreasingGlimmPotential.variation_le_init {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {G₀ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (k : ℕ) :
    (ΓSeq k).variation ≤ (ΓSeq 0).variation + P (ΓSeq 0) := by
  have hg := hpot.antitone_glimm (Nat.zero_le k); linarith [hpot.1 k]

/-- Uniform variation bound `(ΓSeq k).variation ≤ G₀` at all steps. -/
theorem IsDecreasingGlimmPotential.variation_le {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {G₀ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (k : ℕ) :
    (ΓSeq k).variation ≤ G₀ := (hpot.variation_le_init k).trans hpot.2.2.2

end GlimmPotential

/-! ### 2. Interaction Classification and Finite Wave-Count Bound (`lem:numwvs`) -/

section FiniteWaveCount

/-- Opposite-family rarefaction crossing preserves strengths, so unsplit rarefactions (`≤ εr`)
never split after crossing. -/
theorem IsentropicPressureLaw.opposite_rarefactions_crossing_no_split (P : IsentropicPressureLaw)
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)} {εr : ℝ}
    (h_in_1 : P.IsSimpleWave 1 w_l w_m) (h_in_0 : P.IsSimpleWave 0 w_m w_r)
    (h_out_0 : P.IsSimpleWave 0 w_l w_mn) (h_out_1 : P.IsSimpleWave 1 w_mn w_r)
    (h1_pos : 0 < P.waveStrength 1 w_l w_m) (h1_le : P.waveStrength 1 w_l w_m ≤ εr)
    (h0_pos : 0 < P.waveStrength 0 w_m w_r) (h0_le : P.waveStrength 0 w_m w_r ≤ εr) :
    (0 < P.waveStrength 0 w_l w_mn ∧ P.waveStrength 0 w_l w_mn ≤ εr) ∧
    (0 < P.waveStrength 1 w_mn w_r ∧ P.waveStrength 1 w_mn w_r ≤ εr) := by
  have heq0 := P.crossing_simpleWave_strength_eq_left (k := 0) h_in_1 h_out_1
  have heq1 := P.crossing_simpleWave_strength_eq_right (k := 1) h_in_0 h_out_0
  exact ⟨⟨heq0 ▸ h0_pos, heq0 ▸ h0_le⟩, ⟨heq1 ▸ h1_pos, heq1 ▸ h1_le⟩⟩

/-- Merging a shock (`ζ_s < 0`) and an unsplit rarefaction (`0 < ζ_r ≤ εr`) of the same family
reflects a compression (`< 0`) and transmits a wave of strength `< εr`. -/
theorem IsentropicPressureLaw.shock_rarefaction_merge_no_split (P : IsentropicPressureLaw)
    {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)} {εr : ℝ}
    (h_refl : P.IsSimpleWave 0 w₁ w_m) (h_trans : P.IsIsentropicWave 1 w_m w₃)
    (hsh : P.IsShockWave 1 w₁ w₂) (hsr : P.IsSimpleWave 1 w₂ w₃)
    (hr_pos : 0 < P.waveStrength 1 w₂ w₃) (hr_le : P.waveStrength 1 w₂ w₃ ≤ εr) :
    P.waveStrength 0 w₁ w_m < 0 ∧ P.waveStrength 1 w_m w₃ < εr := by
  refine ⟨(P.merge_rarefaction_reflected_waveStrength_neg h_refl h_trans).1 hsh hsr hr_pos, ?_⟩
  have hadd := (P.merge_waveStrength_eq_add (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) (w_m := w_m)).1 h_refl
  linarith [P.waveStrength_neg_of_isShockWave hsh]

/-- Monotone lower bound `μ(εw) > 0` on the reflected rarefaction strength when a compression of
strength `ζ_c ≤ -εw < 0` collapses with fixed ahead state `w₂`. -/
theorem IsentropicPressureLaw.collapse_reflected_lower_bound (P : IsentropicPressureLaw)
    {w₁ w₁' w₂ w_m w_m' : EuclideanSpace ℝ (Fin 2)} {εw : ℝ}
    (hs : P.IsSimpleWave 1 w₁ w₂) (hs' : P.IsSimpleWave 1 w₁' w₂)
    (hr : P.IsSimpleWave 0 w₁ w_m) (ht : P.IsShockWave 1 w_m w₂)
    (hr' : P.IsSimpleWave 0 w₁' w_m') (ht' : P.IsShockWave 1 w_m' w₂)
    (href : P.waveStrength 1 w₁' w₂ = -εw) (hstrong : P.waveStrength 1 w₁ w₂ ≤ -εw) :
    0 < P.waveStrength 0 w₁' w_m' ∧ P.waveStrength 0 w₁' w_m' ≤ P.waveStrength 0 w₁ w_m := by
  refine ⟨(P.collapse_reflected_waveStrength_pos).1 hs' hr' ht', ?_⟩
  rcases eq_or_lt_of_le (href ▸ hstrong : P.waveStrength 1 w₁ w₂ ≤ P.waveStrength 1 w₁' w₂) with
    heq | hlt
  · have hS : P.shockStrengthMag (w₂ 0) (w_m 0) = P.shockStrengthMag (w₂ 0) (w_m' 0) := by
      have c1 := (P.collapse_waveStrength_eq (w₁ := w₁) (w₂ := w₂) (w_m := w_m)).1 hr
      have c2 := (P.collapse_waveStrength_eq (w₁ := w₁') (w₂ := w₂) (w_m := w_m')).1 hr'
      rw [P.waveStrength_of_isShockWave ht] at c1; rw [P.waveStrength_of_isShockWave ht'] at c2
      simp only [aheadPressure_one, behindPressure_one] at c1 c2; linarith
    have hpm := (P.strictMonoOn_shockStrengthMag_right ht.2.1).injOn ht.2.2.1.le ht'.2.2.1.le hS
    have h1 := ((P.isSimpleWave_iff_riemannInv_eq 1 w₁ w₂).mp hs).2.2
    have h1' := ((P.isSimpleWave_iff_riemannInv_eq 1 w₁' w₂).mp hs').2.2
    have h2 := P.riemannInv_sub_of_isShockWave ht; have h2' := P.riemannInv_sub_of_isShockWave ht'
    rw [P.waveStrength_eq_riemannInv_sub, P.waveStrength_eq_riemannInv_sub]
    simp only [sub_zero, aheadPressure_one, behindPressure_one, hpm] at h1 h1' h2 h2' ⊢; linarith
  · exact (P.collapse_reflected_waveStrength_strictAnti hs hs' hr ht hr' ht' hlt).le

private lemma card_subset_le_potential_div {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ δ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (hδ : 0 < δ)
    (K : ℕ) (S : Finset ℕ) (hS_sub : S ⊆ Finset.range K)
    (hS_drop : ∀ k ∈ S, P (ΓSeq (k + 1)) + δ ≤ P (ΓSeq k)) : (S.card : ℝ) ≤ P (ΓSeq 0) / δ := by
  have hsum : ∑ _k ∈ S, δ ≤ ∑ k ∈ Finset.range K, (P (ΓSeq k) - P (ΓSeq (k + 1))) :=
    (Finset.sum_le_sum fun k hk ↦ by linarith [hS_drop k hk]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ sub_nonneg.mpr (hpot.2.1 k))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_range_sub' (fun k ↦ P (ΓSeq k)) K] at hsum
  rw [le_div_iff₀ hδ]; linarith [hpot.1 K]

/-- Type-(a) interaction: compression collapse (`ζ_c ≤ 0`) reflecting rarefaction `ζ_refl ≥ μ_w`. -/
def IsCompressionCollapseStep (μ_w : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ ζ_c ζ_refl : ℝ, ζ_c ≤ 0 ∧ μ_w ≤ ζ_refl ∧
    Γ'.variation = Γ.variation - |ζ_c| + (|ζ_c| + ζ_refl)

theorem isCompressionCollapseStep_potential_drop {P : WaveSequence 2 → ℝ} {μ_w : ℝ}
    {Γ Γ' : WaveSequence 2} (hstep : IsGlimmPotentialStep P Γ Γ')
    (ha : IsCompressionCollapseStep μ_w Γ Γ') : P Γ' + μ_w ≤ P Γ := by
  rcases ha with ⟨_, ζ_refl, _, hμ, hv⟩; exact hstep.potential_sub_le (by linarith)

/-- Count bound `N_{(a)} = P(Γ⁰) / μ(ε^w)` for type-(a) compression-collapse interactions. -/
theorem count_typeA_interactions_le {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ μ_w : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (hμ : 0 < μ_w)
    (K : ℕ) (S_a : Finset ℕ) (hS_sub : S_a ⊆ Finset.range K)
    (hS_a : ∀ k ∈ S_a, IsCompressionCollapseStep μ_w (ΓSeq k) (ΓSeq (k + 1))) :
    (S_a.card : ℝ) ≤ P (ΓSeq 0) / μ_w :=
  card_subset_le_potential_div hpot hμ K S_a hS_sub fun k hk ↦
    isCompressionCollapseStep_potential_drop (hpot.step k) (hS_a k hk)

/-- Type-(b) interaction: same-family compressive merge (`ζ₁ ≤ 0, ζ₂ ≤ 0`) reflecting `≥ εr / 2`. -/
def IsCompressiveMergeStep (εr : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ ζ₁ ζ₂ ζ_refl : ℝ, ζ₁ ≤ 0 ∧ ζ₂ ≤ 0 ∧ εr / 2 ≤ ζ_refl ∧
    Γ'.variation = Γ.variation - (|ζ₁| + |ζ₂|) + (|ζ₁ + ζ₂| + ζ_refl)

theorem isCompressiveMergeStep_potential_drop {P : WaveSequence 2 → ℝ} {εr : ℝ}
    {Γ Γ' : WaveSequence 2} (hstep : IsGlimmPotentialStep P Γ Γ')
    (hb : IsCompressiveMergeStep εr Γ Γ') : P Γ' + εr / 2 ≤ P Γ := by
  rcases hb with ⟨ζ₁, ζ₂, ζ_refl, h1, h2, hε, hv⟩
  rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)] at hv
  exact hstep.potential_sub_le (by linarith)

/-- Count bound `N_{(b)} = 2 * P(Γ⁰) / ε^r` for type-(b) compressive-merge interactions. -/
theorem count_typeB_interactions_le {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ εr : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (hε : 0 < εr)
    (K : ℕ) (S_b : Finset ℕ) (hS_sub : S_b ⊆ Finset.range K)
    (hS_b : ∀ k ∈ S_b, IsCompressiveMergeStep εr (ΓSeq k) (ΓSeq (k + 1))) :
    (S_b.card : ℝ) ≤ 2 * P (ΓSeq 0) / εr := by
  have h := card_subset_le_potential_div hpot (half_pos hε) K S_b hS_sub fun k hk ↦
    isCompressiveMergeStep_potential_drop (hpot.step k) (hS_b k hk)
  rw [div_div_eq_mul_div, mul_comm] at h; exact h

/-- Single step in which a rarefaction crosses an opposite shock, changing strength
`ζBefore ↦ ζAfter`. -/
def IsRarefactionCrossingShockStep (Γ Γ' : WaveSequence 2) (ζBefore ζAfter : ℝ) : Prop :=
  0 ≤ ζBefore ∧ ζBefore ≤ ζAfter ∧ Γ'.variation - Γ.variation = ζAfter - ζBefore

/-- Cumulative growth episode of a rarefaction from `≤ (4 / 5) * εr` to `> εr` across `steps`. -/
def IsRarefactionGrowthEpisode (ΓSeq : ℕ → WaveSequence 2) (εr : ℝ)
    (steps : Finset ℕ) : Prop :=
  ∃ (j_start j_end : ℕ) (ζ : ℕ → ℝ),
    j_start ≤ j_end ∧ steps ⊆ Finset.Ico j_start j_end ∧
    0 ≤ ζ j_start ∧ ζ j_start ≤ (4 / 5) * εr ∧ εr < ζ j_end ∧
    (∀ k ∈ steps, IsRarefactionCrossingShockStep (ΓSeq k) (ΓSeq (k + 1)) (ζ k) (ζ (k + 1))) ∧
    (∀ k ∈ Finset.Ico j_start j_end, k ∉ steps → ζ (k + 1) = ζ k)

private lemma sum_Ico_sub_nat (ζ : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (ζ (k + 1) - ζ k) = ζ b - ζ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih (Nat.le_add_right a d)]
    ring

/-- Across a rarefaction growth episode from `≤ (4 / 5) * εr` to `> εr`, `P` drops by `≥ εr / 5`. -/
theorem rarefactionGrowthEpisode_potential_drop {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {G₀ εr : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    {steps : Finset ℕ} (hep : IsRarefactionGrowthEpisode ΓSeq εr steps) :
    εr / 5 ≤ ∑ k ∈ steps, (P (ΓSeq k) - P (ΓSeq (k + 1))) := by
  rcases hep with ⟨j_start, j_end, ζ, hle, hsub, _, hlo, hhi, hcross, hidle⟩
  have htel := sum_Ico_sub_nat ζ j_start j_end hle
  have hsplit : ∑ k ∈ Finset.Ico j_start j_end, (ζ (k + 1) - ζ k) =
      ∑ k ∈ steps, (ζ (k + 1) - ζ k) := by
    rw [← Finset.sum_subset hsub]; intro k hk hnot; rw [hidle k hk hnot, sub_self]
  have hdrop : ∑ k ∈ steps, (ζ (k + 1) - ζ k) ≤
      ∑ k ∈ steps, (P (ΓSeq k) - P (ΓSeq (k + 1))) := Finset.sum_le_sum fun k hk ↦ by
    linarith [(hpot.step k).potential_sub_le (le_of_eq (hcross k hk).2.2.symm)]
  linarith

/-- Count bound `N_{(c)} = 5 * P(Γ⁰) / ε^r` for disjoint rarefaction-growth episodes. -/
theorem count_typeC_episodes_le {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ εr : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀) (hε : 0 < εr)
    (K c : ℕ) (steps : Fin c → Finset ℕ) (hsub : ∀ i : Fin c, steps i ⊆ Finset.range K)
    (hdisj : Pairwise fun i j ↦ Disjoint (steps i) (steps j))
    (hep : ∀ i : Fin c, IsRarefactionGrowthEpisode ΓSeq εr (steps i)) :
    (c : ℝ) ≤ 5 * P (ΓSeq 0) / εr := by
  have hsum : ∑ _i : Fin c, (εr / 5) ≤ ∑ k ∈ Finset.range K, (P (ΓSeq k) - P (ΓSeq (k + 1))) :=
    (Finset.sum_le_sum fun i _ ↦ rarefactionGrowthEpisode_potential_drop hpot (hep i)).trans
      ((Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)).symm.le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun i _ ↦ hsub i)
          fun k _ _ ↦ sub_nonneg.mpr (hpot.2.1 k)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_range_sub' (fun k ↦ P (ΓSeq k)) K] at hsum
  rw [le_div_iff₀ hε]; linarith [hpot.1 K]

/-- Number of split rarefaction pieces (`≥ κ * ε^r` each) per interaction is bounded by
`(Γ⁰.variation + P(Γ⁰)) / (κ * ε^r)`. -/
theorem split_rarefaction_pieces_le {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {G₀ κ εr ζ_r : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    (hκ : 0 < κ) (hε : 0 < εr) (m_r : ℕ) (k : ℕ)
    (hpieces : (m_r : ℝ) * (κ * εr) ≤ ζ_r) (hvar : ζ_r ≤ (ΓSeq k).variation) :
    (m_r : ℝ) ≤ ((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr) := by
  rw [le_div_iff₀ (mul_pos hκ hε)]; exact hpieces.trans (hvar.trans (hpot.variation_le_init k))

/-- Two-in, two-out opposite-family pairwise interaction at `(xInt, tInt)`: adjacent waves `i` and
`i + 1` meet at `(xInt, tInt)`, emerging as a `0`-family wave at `i` and `1`-family wave at `i + 1`
from `(xInt, tInt)`, while all other waves pass unchanged. -/
def IsTwoInTwoOutStep (tInt : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ (hcnt : Γ'.count = Γ.count) (i : ℕ) (hi : i + 1 < Γ.count) (xInt : ℝ),
    (∀ (ℓ : ℕ) (hℓ : ℓ < Γ.count), ℓ ≠ i → ℓ ≠ i + 1 →
      Γ'.waves ⟨ℓ, hcnt.symm ▸ hℓ⟩ = Γ.waves ⟨ℓ, hℓ⟩) ∧
    (Γ.waves ⟨i, Nat.lt_of_succ_lt hi⟩).pos tInt = xInt ∧ (Γ.waves ⟨i + 1, hi⟩).pos tInt = xInt ∧
    (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).family = 0 ∧
    (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).centerPos = xInt ∧
    (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).centerTime = tInt ∧
    (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).family = 1 ∧
    (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).centerPos = xInt ∧
    (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).centerTime = tInt

theorem isTwoInTwoOutStep_def (tInt : ℝ) (Γ Γ' : WaveSequence 2) :
    IsTwoInTwoOutStep tInt Γ Γ' ↔
      ∃ (hcnt : Γ'.count = Γ.count) (i : ℕ) (hi : i + 1 < Γ.count) (xInt : ℝ),
        (∀ (ℓ : ℕ) (hℓ : ℓ < Γ.count), ℓ ≠ i → ℓ ≠ i + 1 →
          Γ'.waves ⟨ℓ, hcnt.symm ▸ hℓ⟩ = Γ.waves ⟨ℓ, hℓ⟩) ∧
        (Γ.waves ⟨i, Nat.lt_of_succ_lt hi⟩).pos tInt = xInt ∧
        (Γ.waves ⟨i + 1, hi⟩).pos tInt = xInt ∧
        (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).family = 0 ∧
        (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).centerPos = xInt ∧
        (Γ'.waves ⟨i, hcnt.symm ▸ Nat.lt_of_succ_lt hi⟩).centerTime = tInt ∧
        (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).family = 1 ∧
        (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).centerPos = xInt ∧
        (Γ'.waves ⟨i + 1, hcnt.symm ▸ hi⟩).centerTime = tInt := Iff.rfl

/-- Case (a): compression collapse (`ζ_c ≤ 0`) reflecting `ζ_refl ≥ μ_w` into `m_r` pieces. -/
abbrev IsPSystemCollapseStep (μ_w εr κ : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ (m_r : ℕ) (ζ_c ζ_refl : ℝ), ζ_c ≤ 0 ∧ μ_w ≤ ζ_refl ∧
    Γ'.variation = Γ.variation - |ζ_c| + (|ζ_c| + ζ_refl) ∧
    (m_r : ℝ) * (κ * εr) ≤ ζ_refl ∧ ζ_refl ≤ Γ'.variation ∧ Γ'.count ≤ Γ.count + m_r

/-- Case (b): compressive merge (`ζ₁, ζ₂ ≤ 0`) reflecting `ζ_refl ≥ εr / 2` into `m_r` pieces. -/
abbrev IsPSystemMergeStep (εr κ : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ (m_r : ℕ) (ζ₁ ζ₂ ζ_refl : ℝ), ζ₁ ≤ 0 ∧ ζ₂ ≤ 0 ∧ εr / 2 ≤ ζ_refl ∧
    Γ'.variation = Γ.variation - (|ζ₁| + |ζ₂|) + (|ζ₁ + ζ₂| + ζ_refl) ∧
    (m_r : ℝ) * (κ * εr) ≤ ζ_refl ∧ ζ_refl ≤ Γ'.variation ∧ Γ'.count ≤ Γ.count + m_r

/-- Case (c): rarefaction crossing an opposite shock to `ζAfter > εr`, split into `m_r` pieces. -/
abbrev IsPSystemRarefactionSplitStep (εr κ : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  ∃ (m_r : ℕ) (ζBefore ζAfter : ℝ),
    IsRarefactionCrossingShockStep Γ Γ' ζBefore ζAfter ∧ εr < ζAfter ∧
    (m_r : ℝ) * (κ * εr) ≤ ζAfter ∧ ζAfter ≤ Γ'.variation ∧ Γ'.count ≤ Γ.count + m_r

/-- Single interaction step `Γ ↦ Γ'` at time `t` in the $p$-system mFT scheme (Section 9.2):
(a) compression collapse, (b) compressive merge reflecting `≥ εr / 2`, (c) rarefaction-shock
crossing split with `ζAfter > εr`, or (d) non-splitting (`count` drops or `IsTwoInTwoOutStep`). -/
def IsPSystemMFTStep (μ_w εr κ t : ℝ) (Γ Γ' : WaveSequence 2) : Prop :=
  IsPSystemCollapseStep μ_w εr κ Γ Γ' ∨ IsPSystemMergeStep εr κ Γ Γ' ∨
  IsPSystemRarefactionSplitStep εr κ Γ Γ' ∨ (Γ'.count < Γ.count ∨ IsTwoInTwoOutStep t Γ Γ')

theorem isPSystemMFTStep_def (μ_w εr κ t : ℝ) (Γ Γ' : WaveSequence 2) :
    IsPSystemMFTStep μ_w εr κ t Γ Γ' ↔
      IsPSystemCollapseStep μ_w εr κ Γ Γ' ∨ IsPSystemMergeStep εr κ Γ Γ' ∨
      IsPSystemRarefactionSplitStep εr κ Γ Γ' ∨
      (Γ'.count < Γ.count ∨ IsTwoInTwoOutStep t Γ Γ') := Iff.rfl

theorem IsPSystemMFTStep.of_twoInTwoOut {μ_w εr κ t : ℝ} {Γ Γ' : WaveSequence 2}
    (h : IsTwoInTwoOutStep t Γ Γ') : IsPSystemMFTStep μ_w εr κ t Γ Γ' :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Prefix tracking of rarefaction-growth episodes up to step `K`: every step `k < K` that is a
Case (c) rarefaction-shock split (and not Case (a), (b), or (d)) is the split step `k_split i` of
a pairwise-disjoint family of `IsRarefactionGrowthEpisode`s in `Finset.range K`. -/
abbrev HasRarefactionSplitEpisodes (ΓSeq : ℕ → WaveSequence 2) (tSeq : ℕ → ℝ)
    (μ_w εr κ : ℝ) (K : ℕ) : Prop :=
  ∃ (c : ℕ) (steps_c : Fin c → Finset ℕ) (k_split : Fin c → ℕ),
    (∀ i : Fin c, steps_c i ⊆ Finset.range K) ∧
    (Pairwise fun i j ↦ Disjoint (steps_c i) (steps_c j)) ∧
    (∀ i : Fin c, IsRarefactionGrowthEpisode ΓSeq εr (steps_c i)) ∧
    (∀ i : Fin c, k_split i ∈ steps_c i) ∧
    ∀ k < K,
      ¬ ((ΓSeq (k + 1)).count < (ΓSeq k).count ∨
          IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1))) →
      ¬ IsPSystemCollapseStep μ_w εr κ (ΓSeq k) (ΓSeq (k + 1)) →
      ¬ IsPSystemMergeStep εr κ (ΓSeq k) (ΓSeq (k + 1)) →
      IsPSystemRarefactionSplitStep εr κ (ΓSeq k) (ΓSeq (k + 1)) → ∃ i : Fin c, k = k_split i

/-- If every step `k < K` is non-splitting (`count` decreases or `IsTwoInTwoOutStep`), then
`HasRarefactionSplitEpisodes` holds with `c = 0`. -/
theorem HasRarefactionSplitEpisodes.of_nonSplitting {ΓSeq : ℕ → WaveSequence 2}
    {tSeq : ℕ → ℝ} {μ_w εr κ : ℝ} {K : ℕ}
    (h : ∀ k < K, (ΓSeq (k + 1)).count < (ΓSeq k).count ∨
      IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1))) :
    HasRarefactionSplitEpisodes ΓSeq tSeq μ_w εr κ K :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun k hk hns ↦ absurd (h k hk) hns⟩

private lemma pSystemMFTStep_count_le {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {tSeq : ℕ → ℝ} {G₀ μ_w εr κ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    (hε : 0 < εr) (hκ : 0 < κ) {k : ℕ}
    (hstep : IsPSystemMFTStep μ_w εr κ (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1))) :
    (ΓSeq (k + 1)).count ≤
      (ΓSeq k).count + ⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊ := by
  let M : ℕ := ⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊
  rcases hstep with ha | hb | hc | hd
  · rcases ha with ⟨m_r, _, _, _, _, _, hp, hv, hc⟩
    have := Nat.le_floor (split_rarefaction_pieces_le hpot hκ hε m_r (k + 1) hp hv); omega
  · rcases hb with ⟨m_r, _, _, _, _, _, _, _, hp, hv, hc⟩
    have := Nat.le_floor (split_rarefaction_pieces_le hpot hκ hε m_r (k + 1) hp hv); omega
  · rcases hc with ⟨m_r, _, _, _, _, hp, hv, hc⟩
    have := Nat.le_floor (split_rarefaction_pieces_le hpot hκ hε m_r (k + 1) hp hv); omega
  · rcases hd with hlt | ⟨hcnt, _⟩ <;> omega

private lemma prefix_wave_count_bounds {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {tSeq : ℕ → ℝ} {G₀ μ_w εr κ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    (hμ : 0 < μ_w) (hε : 0 < εr) (hκ : 0 < κ) (K : ℕ)
    (hstep_K : ∀ k < K, IsPSystemMFTStep μ_w εr κ (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (hep_K : HasRarefactionSplitEpisodes ΓSeq tSeq μ_w εr κ K) :
    let B := ⌊P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr⌋₊
    let M := ⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊
    (∃ S_ns : Finset ℕ, S_ns.card ≤ B ∧ ∀ k < K, k ∉ S_ns →
      (ΓSeq (k + 1)).count < (ΓSeq k).count ∨
        IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1))) ∧
    (Finset.filter (fun k ↦ (ΓSeq k).count < (ΓSeq (k + 1)).count) (Finset.range K)).card ≤ B ∧
    (ΓSeq K).count ≤ (ΓSeq 0).count + B * M := by
  classical
  let B : ℕ := ⌊P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr⌋₊
  let M : ℕ := ⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊
  obtain ⟨c, steps_c, k_split, hSc_sub, hSc_disj, hSc, _, hcover_c⟩ := hep_K
  let S_a := (Finset.range K).filter fun k ↦ IsPSystemCollapseStep μ_w εr κ (ΓSeq k) (ΓSeq (k + 1))
  let S_b := (Finset.range K).filter fun k ↦ IsPSystemMergeStep εr κ (ΓSeq k) (ΓSeq (k + 1))
  let S_inc : Finset ℕ := S_a ∪ (S_b ∪ Finset.univ.image k_split)
  let S_ns := (Finset.range K).filter fun k ↦
    ¬ ((ΓSeq (k + 1)).count < (ΓSeq k).count ∨
        IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
  have hSns_sub : S_ns ⊆ S_inc := by
    intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkr, hnotd⟩
    have hltK : k < K := Finset.mem_range.mp hkr
    by_cases ha : IsPSystemCollapseStep μ_w εr κ (ΓSeq k) (ΓSeq (k + 1))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkr, ha⟩)
    · by_cases hb : IsPSystemMergeStep εr κ (ΓSeq k) (ΓSeq (k + 1))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkr, hb⟩))
      · have hc : IsPSystemRarefactionSplitStep εr κ (ΓSeq k) (ΓSeq (k + 1)) := by
          rcases hstep_K k hltK with h | h | h | h
          exacts [absurd h ha, absurd h hb, h, absurd h hnotd]
        obtain ⟨i, rfl⟩ := hcover_c k hltK hnotd ha hb hc
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hSinc_card : S_inc.card ≤ S_a.card + S_b.card + c := by
    have himg : (Finset.univ.image k_split).card ≤ c := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := k_split))
    have h1 := Finset.card_union_le S_a (S_b ∪ Finset.univ.image k_split)
    have h2 := Finset.card_union_le S_b (Finset.univ.image k_split); dsimp only [S_inc]; omega
  have ha_le := count_typeA_interactions_le hpot hμ K S_a (Finset.filter_subset _ _) fun k hk ↦ by
    rcases (Finset.mem_filter.mp hk).2 with ⟨_, zc, zr, h1, h2, h3, _, _, _⟩
    exact ⟨zc, zr, h1, h2, h3⟩
  have hb_le := count_typeB_interactions_le hpot hε K S_b (Finset.filter_subset _ _) fun k hk ↦ by
    rcases (Finset.mem_filter.mp hk).2 with ⟨_, z1, z2, zr, h1, h2, h3, h4, _, _, _⟩
    exact ⟨z1, z2, zr, h1, h2, h3, h4⟩
  have hc_le := count_typeC_episodes_le hpot hε K c steps_c hSc_sub hSc_disj hSc
  have hSns_le : S_ns.card ≤ B := (Finset.card_le_card hSns_sub).trans
    (hSinc_card.trans (Nat.le_floor (by push_cast; linarith)))
  have hfilt_sub :
      Finset.filter (fun k ↦ (ΓSeq k).count < (ΓSeq (k + 1)).count) (Finset.range K) ⊆ S_ns := by
    intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkr, hlt⟩
    refine Finset.mem_filter.mpr ⟨hkr, fun hd ↦ ?_⟩; rcases hd with hdec | ⟨hcnt, _⟩ <;> omega
  refine ⟨⟨S_ns, hSns_le, fun k hk hnot ↦ by
      by_contra hnotd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hnotd⟩)⟩,
    (Finset.card_le_card hfilt_sub).trans hSns_le, ?_⟩
  have hprefix : ∀ n ≤ K, (ΓSeq n).count ≤ (ΓSeq 0).count + (S_ns ∩ Finset.range n).card * M := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      have hmK : m < K := Nat.lt_of_succ_le hn
      have hsub_r : S_ns ∩ Finset.range m ⊆ S_ns ∩ Finset.range (m + 1) :=
        Finset.inter_subset_inter_left (Finset.range_mono (Nat.le_succ m))
      by_cases hm : m ∈ S_ns
      · have hlt_c : (S_ns ∩ Finset.range m).card < (S_ns ∩ Finset.range (m + 1)).card :=
          Finset.card_lt_card ⟨hsub_r, fun hsub ↦ by
            have := Finset.mem_inter.mp
              (hsub (Finset.mem_inter.mpr ⟨hm, Finset.self_mem_range_succ m⟩))
            exact Nat.lt_irrefl m (Finset.mem_range.mp this.2)⟩
        have hinc := pSystemMFTStep_count_le hpot hε hκ (hstep_K m hmK)
        have hih := ih (Nat.le_of_succ_le hn); have hstep_m := Nat.mul_le_mul_right M hlt_c
        linarith [show ((S_ns ∩ Finset.range m).card + 1) * M =
          (S_ns ∩ Finset.range m).card * M + M by ring]
      · have hle : (ΓSeq (m + 1)).count ≤ (ΓSeq m).count := by
          have hd : (ΓSeq (m + 1)).count < (ΓSeq m).count ∨
              IsTwoInTwoOutStep (tSeq (m + 1)) (ΓSeq m) (ΓSeq (m + 1)) := by
            by_contra hnotd; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmK, hnotd⟩)
          rcases hd with hdec | ⟨hcnt, _⟩ <;> omega
        exact hle.trans ((ih (Nat.le_of_succ_le hn)).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right M (Finset.card_le_card hsub_r)) _))
  exact (hprefix K le_rfl).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right M ((Finset.card_le_card Finset.inter_subset_left).trans hSns_le)) _)

/-- **Finite bound on the number of waves (`lem:numwvs`)**: under `IsDecreasingGlimmPotential` and
the $p$-system mFT step classification `IsPSystemMFTStep`, the wave count `(ΓSeq k).count` is
uniformly bounded for all `k : ℕ`, with per-interaction split multiplicity derived from `κ > 0`. -/
theorem uniform_wave_count_bound {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {tSeq : ℕ → ℝ} {G₀ μ_w εr κ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    (hμ : 0 < μ_w) (hε : 0 < εr) (hκ : 0 < κ)
    (hstep : ∀ k : ℕ, IsPSystemMFTStep μ_w εr κ (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (hepisodes : ∀ K : ℕ, HasRarefactionSplitEpisodes ΓSeq tSeq μ_w εr κ K) :
    ∀ k : ℕ, ((ΓSeq k).count : ℝ) ≤
      ((ΓSeq 0).count : ℝ) +
        (P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr) *
          (((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)) := by
  intro K
  have hK := (prefix_wave_count_bounds hpot hμ hε hκ K (fun k _ ↦ hstep k) (hepisodes K)).2.2
  have hB_nn : 0 ≤ P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr := by
    have := hpot.1 0; positivity
  have hM_nn : 0 ≤ ((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr) := by
    have := hpot.1 0; have := (ΓSeq 0).variation_nonneg; positivity
  have hfloorB := Nat.floor_le hB_nn; have hfloorM := Nat.floor_le hM_nn
  calc ((ΓSeq K).count : ℝ)
      ≤ ((ΓSeq 0).count : ℝ) +
          (⌊P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr⌋₊ : ℝ) *
            (⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊ : ℝ) := by exact_mod_cast hK
    _ ≤ ((ΓSeq 0).count : ℝ) +
          (P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr) *
            (((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)) := by gcongr

end FiniteWaveCount

/-! ### 3. Asymptotic Two-In, Two-Out Regime (`cor:2in2out`) and $p$-System Producers -/

section TwoInTwoOut

/-- Any `ℕ`-valued sequence with bounded step increases and bounded increase count is eventually
constant. -/
theorem nat_seq_eventually_const_of_bounded_increases (f : ℕ → ℕ) (M B : ℕ)
    (hstep : ∀ k : ℕ, f (k + 1) ≤ f k + M)
    (hinc : ∀ K : ℕ, (Finset.filter (fun k ↦ f k < f (k + 1)) (Finset.range K)).card ≤ B) :
    ∃ K : ℕ, ∀ k > K, f (k + 1) = f k := by
  classical
  have htel : ∀ K : ℕ, f 0 + ∑ k ∈ Finset.range K, (f (k + 1) - f k) =
      f K + ∑ k ∈ Finset.range K, (f k - f (k + 1)) := fun K ↦ by
    induction K with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; have h1 := hstep n; omega
  have hsum_inc : ∀ K : ℕ, ∑ k ∈ Finset.range K, (f (k + 1) - f k) ≤ B * M := fun K ↦ by
    calc ∑ k ∈ Finset.range K, (f (k + 1) - f k)
        = ∑ k ∈ Finset.filter (fun k ↦ f k < f (k + 1)) (Finset.range K), (f (k + 1) - f k) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
          simp only [Finset.mem_filter] at hnot
          exact Nat.sub_eq_zero_of_le (Nat.not_lt.mp fun hlt ↦ hnot ⟨hk, hlt⟩)
      _ ≤ ∑ _k ∈ Finset.filter (fun k ↦ f k < f (k + 1)) (Finset.range K), M :=
          Finset.sum_le_sum fun k _ ↦ by have := hstep k; omega
      _ ≤ B * M := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M (hinc K)
  have hchg_le : ∀ K : ℕ,
      (Finset.filter (fun k ↦ f (k + 1) ≠ f k) (Finset.range K)).card ≤ B + (f 0 + B * M) := by
    intro K
    have h1 : (Finset.filter (fun k ↦ f (k + 1) < f k) (Finset.range K)).card ≤
        ∑ k ∈ Finset.range K, (f k - f (k + 1)) := by
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hlt := (Finset.mem_filter.mp hk).2; omega
    have hdec : (Finset.filter (fun k ↦ f (k + 1) < f k) (Finset.range K)).card ≤ f 0 + B * M := by
      have := htel K; have := hsum_inc K; linarith
    have hunion : Finset.filter (fun k ↦ f (k + 1) ≠ f k) (Finset.range K) ⊆
        Finset.filter (fun k ↦ f k < f (k + 1)) (Finset.range K) ∪
          Finset.filter (fun k ↦ f (k + 1) < f k) (Finset.range K) := fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨hkr, hne⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [Or.inr ⟨hkr, hlt⟩, Or.inl ⟨hkr, hgt⟩]
    exact (Finset.card_le_card hunion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hinc K) hdec))
  have hfin : {k : ℕ | f (k + 1) ≠ f k}.Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (B + (f 0 + B * M) + 1)
    have hS_range : S ⊆ Finset.filter (fun k ↦ f (k + 1) ≠ f k) (Finset.range (S.sup id + 1)) :=
      fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hS_sub hk⟩
    have := (Finset.card_le_card hS_range).trans (hchg_le (S.sup id + 1)); omega
  refine ⟨hfin.toFinset.sup id, fun k hk ↦ ?_⟩
  by_contra hne
  have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne); omega

/-- **Asymptotic two-in, two-out regime (`cor:2in2out`)**: under `IsDecreasingGlimmPotential` and
`IsPSystemMFTStep`, beyond a finite interaction index `K`, every step `k > K` is a two-in, two-out
opposite-family interaction. -/
theorem exists_twoInTwoOut_after {P : WaveSequence 2 → ℝ} {ΓSeq : ℕ → WaveSequence 2}
    {tSeq : ℕ → ℝ} {G₀ μ_w εr κ : ℝ} (hpot : IsDecreasingGlimmPotential P ΓSeq G₀)
    (hμ : 0 < μ_w) (hε : 0 < εr) (hκ : 0 < κ)
    (hstep : ∀ k : ℕ, IsPSystemMFTStep μ_w εr κ (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (hepisodes : ∀ K : ℕ, HasRarefactionSplitEpisodes ΓSeq tSeq μ_w εr κ K) :
    ∃ K : ℕ, ∀ k > K, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)) := by
  classical
  let B : ℕ := ⌊P (ΓSeq 0) / μ_w + 2 * P (ΓSeq 0) / εr + 5 * P (ΓSeq 0) / εr⌋₊
  let M : ℕ := ⌊((ΓSeq 0).variation + P (ΓSeq 0)) / (κ * εr)⌋₊
  obtain ⟨K₁, hconst⟩ := nat_seq_eventually_const_of_bounded_increases (fun k ↦ (ΓSeq k).count) M B
    (fun k ↦ pSystemMFTStep_count_le hpot hε hκ (hstep k))
    (fun K ↦ (prefix_wave_count_bounds hpot hμ hε hκ K (fun k _ ↦ hstep k) (hepisodes K)).2.1)
  have hfin_ns : {k : ℕ | ¬ ((ΓSeq (k + 1)).count < (ΓSeq k).count ∨
      IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))}.Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    obtain ⟨S_ns, hSns_card, hSns_cov⟩ := (prefix_wave_count_bounds hpot hμ hε hκ (S.sup id + 1)
      (fun k _ ↦ hstep k) (hepisodes (S.sup id + 1))).1
    have hS_sub_ns : S ⊆ S_ns := fun k hk ↦ by
      by_contra hnot
      exact hS_sub hk (hSns_cov k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hnot)
    have := (Finset.card_le_card hS_sub_ns).trans hSns_card; omega
  let K₂ : ℕ := hfin_ns.toFinset.sup id
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hns : (ΓSeq (k + 1)).count < (ΓSeq k).count ∨
      IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)) := by
    by_contra hnot
    have hle : k ≤ K₂ := Finset.le_sup (f := id) (hfin_ns.mem_toFinset.mpr hnot)
    have : K₂ < k := lt_of_le_of_lt (le_max_right K₁ K₂) hk; omega
  have heq := hconst k (lt_of_le_of_lt (le_max_left K₁ K₂) hk)
  rcases hns with hlt | h2
  · omega
  · exact h2

private noncomputable def isentropicFront (P : IsentropicPressureLaw) (fam : Fin 2)
    (wL wR : EuclideanSpace ℝ (Fin 2)) (ζ s xInt tInt : ℝ) : WaveFront 2 where
  strength := ζ; family := fam; leftLevel := wL; rightLevel := wR; speed := s
  width := 0; widthRefTime := tInt; centerPos := xInt; centerTime := tInt
  widthRate := (if fam = 0 then -P.impedance (wR 0) else P.impedance (wR 0)) -
    (if fam = 0 then -P.impedance (wL 0) else P.impedance (wL 0))
  nextInteractTime := ⊤; precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma split_pieces_variation {m_r : ℕ} {ζ_piece : Fin m_r → ℝ} {ζ_tot κ εr : ℝ}
    (hnn : ∀ j : Fin m_r, 0 ≤ ζ_piece j) (hlb : ∀ j : Fin m_r, κ * εr ≤ ζ_piece j)
    (hsum : ∑ j : Fin m_r, ζ_piece j = ζ_tot) (fLast : WaveFront 2)
    (fPiece : Fin m_r → WaveFront 2) (hstr : ∀ j : Fin m_r, (fPiece j).strength = ζ_piece j) :
    (WaveSequence.mk (m_r + 1) (Fin.lastCases fLast fPiece)).variation =
      ζ_tot + |fLast.strength| ∧ (m_r : ℝ) * (κ * εr) ≤ ζ_tot := by
  refine ⟨?_, by simpa [hsum] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hlb j⟩
  rw [WaveSequence.variation_def, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hstr]
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hnn j), hsum]

/-- Genuine $p$-system opposite-family crossing producer (Case (d)): any opposite-family wave
crossing `(w_l, w_m)` (forward) + `(w_m, w_r)` (backward) $\mapsto$ `(w_l, w_mn)` (backward) +
`(w_mn, w_r)` (forward) for `P : IsentropicPressureLaw` yields properly ordered approaching and
separating `WaveSequence 2` states satisfying `IsTwoInTwoOutStep` and `IsPSystemMFTStep`. -/
theorem IsentropicPressureLaw.twoInTwoOut_isPSystemMFTStep (P : IsentropicPressureLaw)
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)} {μ_w εr κ xInt tInt : ℝ}
    (h_in_1 : P.IsIsentropicWave 1 w_l w_m) (h_in_0 : P.IsIsentropicWave 0 w_m w_r)
    (h_out_0 : P.IsIsentropicWave 0 w_l w_mn) (h_out_1 : P.IsIsentropicWave 1 w_mn w_r) :
    ∃ Γ Γ' : WaveSequence 2, Γ.count = 2 ∧ Γ'.count = 2 ∧
      (∀ j : Fin Γ.count, (Γ.waves j).leftLevel ∈ (isentropicConservationLaw P).domain ∧
        (Γ.waves j).rightLevel ∈ (isentropicConservationLaw P).domain) ∧
      (∀ j : Fin Γ'.count, (Γ'.waves j).leftLevel ∈ (isentropicConservationLaw P).domain ∧
        (Γ'.waves j).rightLevel ∈ (isentropicConservationLaw P).domain) ∧
      (∀ (h0 : 0 < Γ.count) (h1 : 1 < Γ.count) (t : ℝ), t < tInt →
        (Γ.waves ⟨0, h0⟩).pos t < (Γ.waves ⟨1, h1⟩).pos t) ∧
      (∀ (h0 : 0 < Γ'.count) (h1 : 1 < Γ'.count) (t : ℝ), tInt < t →
        (Γ'.waves ⟨0, h0⟩).pos t < (Γ'.waves ⟨1, h1⟩).pos t) ∧
      IsTwoInTwoOutStep tInt Γ Γ' ∧ IsPSystemMFTStep μ_w εr κ tInt Γ Γ' := by
  have hpl : 0 < w_l 0 := h_in_1.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hpm : 0 < w_m 0 := h_in_0.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hpmn : 0 < w_mn 0 := h_out_0.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
  have hpr : 0 < w_r 0 := h_out_1.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
  let Γ : WaveSequence 2 := ⟨2, ![
    isentropicFront P 1 w_l w_m (P.waveStrength 1 w_l w_m) (P.impedance (w_l 0)) xInt tInt,
    isentropicFront P 0 w_m w_r (P.waveStrength 0 w_m w_r) (-P.impedance (w_r 0)) xInt tInt]⟩
  let Γ' : WaveSequence 2 := ⟨2, ![
    isentropicFront P 0 w_l w_mn (P.waveStrength 0 w_l w_mn) (-P.impedance (w_l 0)) xInt tInt,
    isentropicFront P 1 w_mn w_r (P.waveStrength 1 w_mn w_r) (P.impedance (w_r 0)) xInt tInt]⟩
  have h2 : IsTwoInTwoOutStep tInt Γ Γ' :=
    ⟨rfl, 0, by change 0 + 1 < 2; omega, xInt, fun ℓ hℓ h0 h1 ↦ by change ℓ < 2 at hℓ; omega,
      by rw [WaveFront.pos_apply]; change xInt + P.impedance (w_l 0) * (tInt - tInt) = xInt; ring,
      by rw [WaveFront.pos_apply]; change xInt + -P.impedance (w_r 0) * (tInt - tInt) = xInt; ring,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨Γ, Γ', rfl, rfl, fun j ↦ ?_, fun j ↦ ?_, fun _ _ t ht ↦ ?_, fun _ _ t ht ↦ ?_, h2,
    IsPSystemMFTStep.of_twoInTwoOut h2⟩
  · fin_cases j <;> simp [Γ, isentropicFront, hpl, hpm, hpr]
  · fin_cases j <;> simp [Γ', isentropicFront, hpl, hpmn, hpr]
  · simp only [WaveFront.pos_apply]
    change xInt + P.impedance (w_l 0) * (t - tInt) < xInt + -P.impedance (w_r 0) * (t - tInt)
    nlinarith [P.impedance_pos hpl, P.impedance_pos hpr]
  · simp only [WaveFront.pos_apply]
    change xInt + -P.impedance (w_l 0) * (t - tInt) < xInt + P.impedance (w_r 0) * (t - tInt)
    nlinarith [P.impedance_pos hpl, P.impedance_pos hpr]

/-- Concrete isothermal gas ($\gamma = 1$) opposite-family crossing witness producing an
`IsTwoInTwoOutStep` and `IsPSystemMFTStep` transition from `isothermalPressureLaw`. -/
theorem isothermal_twoInTwoOut_isPSystemMFTStep (μ_w εr κ : ℝ) :
    ∃ Γ Γ' : WaveSequence 2, Γ.count = 2 ∧ Γ'.count = 2 ∧
      IsTwoInTwoOutStep 0 Γ Γ' ∧ IsPSystemMFTStep μ_w εr κ 0 Γ Γ' := by
  obtain ⟨_, _, _, _, h1, h0, ho0, ho1, _, _⟩ := isothermal_crossing_shock_strength_unchanged
  obtain ⟨Γ, Γ', hc, hc', _, _, _, _, h2, hstep⟩ :=
    isothermalPressureLaw.twoInTwoOut_isPSystemMFTStep (μ_w := μ_w) (εr := εr) (κ := κ)
      (xInt := 0) (tInt := 0) (Or.inl h1) (Or.inr h0) (Or.inr ho0) (Or.inl ho1)
  exact ⟨Γ, Γ', hc, hc', h2, hstep⟩

/-- Genuine $p$-system compressive merge producer (Case (b)): two compressive forward waves
merging into a shock and reflected rarefaction (`≥ εr / 2`) split into `m_r` pieces (`≥ κ * εr`)
yield `IsPSystemMergeStep εr κ Γ Γ'` and `IsPSystemMFTStep μ_w εr κ tInt Γ Γ'`. -/
theorem IsentropicPressureLaw.compressiveMerge_isPSystemMFTStep (P : IsentropicPressureLaw)
    {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)} {μ_w εr κ xInt tInt : ℝ} {m_r : ℕ}
    {ζ_piece : Fin m_r → ℝ} (hw12 : P.IsIsentropicWave 1 w₁ w₂) (hw23 : P.IsIsentropicWave 1 w₂ w₃)
    (hcomp1 : P.waveStrength 1 w₁ w₂ < 0) (hcomp2 : P.waveStrength 1 w₂ w₃ < 0)
    (h_refl : P.IsSimpleWave 0 w₁ w_m) (h_trans : P.IsShockWave 1 w_m w₃)
    (hrefl_ge : εr / 2 ≤ P.waveStrength 0 w₁ w_m) (hpiece_nn : ∀ j : Fin m_r, 0 ≤ ζ_piece j)
    (hpiece_lb : ∀ j : Fin m_r, κ * εr ≤ ζ_piece j)
    (hpiece_sum : ∑ j : Fin m_r, ζ_piece j = P.waveStrength 0 w₁ w_m) :
    ∃ Γ Γ' : WaveSequence 2, Γ.count = 2 ∧ Γ'.count = m_r + 1 ∧ 0 < P.waveStrength 0 w₁ w_m ∧
      Γ'.variation = Γ.variation + P.waveStrength 0 w₁ w_m ∧
      IsPSystemMergeStep εr κ Γ Γ' ∧ IsPSystemMFTStep μ_w εr κ tInt Γ Γ' := by
  have hrefl_pos := P.merge_compressive_reflected_waveStrength_pos hw12 hw23 hcomp1 hcomp2 h_refl
    h_trans
  have hadd := (P.merge_waveStrength_eq_add (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) (w_m := w_m)).1 h_refl
  let fLast := isentropicFront P 1 w_m w₃ (P.waveStrength 1 w_m w₃) (P.impedance (w₃ 0)) xInt tInt
  let fP := fun j : Fin m_r ↦ isentropicFront P 0 w₁ w_m (ζ_piece j) (-P.impedance (w₁ 0)) xInt tInt
  let Γ : WaveSequence 2 := ⟨2, ![
    isentropicFront P 1 w₁ w₂ (P.waveStrength 1 w₁ w₂) (P.impedance (w₁ 0)) xInt tInt,
    isentropicFront P 1 w₂ w₃ (P.waveStrength 1 w₂ w₃) (P.impedance (w₂ 0)) xInt tInt]⟩
  let Γ' : WaveSequence 2 := ⟨m_r + 1, Fin.lastCases fLast fP⟩
  have hvar : Γ.variation = |P.waveStrength 1 w₁ w₂| + |P.waveStrength 1 w₂ w₃| := by
    simp [WaveSequence.variation_def, Γ, Fin.sum_univ_two, isentropicFront]
  obtain ⟨hvar', hp⟩ := split_pieces_variation hpiece_nn hpiece_lb hpiece_sum fLast fP fun _ ↦ rfl
  change Γ'.variation = P.waveStrength 0 w₁ w_m + |P.waveStrength 1 w_m w₃| at hvar'
  rw [hadd] at hvar'
  have hvar_eq : Γ'.variation = Γ.variation - (|P.waveStrength 1 w₁ w₂| +
      |P.waveStrength 1 w₂ w₃|) + (|P.waveStrength 1 w₁ w₂ + P.waveStrength 1 w₂ w₃| +
      P.waveStrength 0 w₁ w_m) := by linarith
  have hvar_add : Γ'.variation = Γ.variation + P.waveStrength 0 w₁ w_m := by
    rw [abs_of_neg hcomp1, abs_of_neg hcomp2, abs_of_neg (add_neg hcomp1 hcomp2)] at hvar_eq
    linarith
  have hmerge : IsPSystemMergeStep εr κ Γ Γ' :=
    ⟨m_r, P.waveStrength 1 w₁ w₂, P.waveStrength 1 w₂ w₃, P.waveStrength 0 w₁ w_m, hcomp1.le,
      hcomp2.le, hrefl_ge, hvar_eq, hp,
      by linarith [abs_nonneg (P.waveStrength 1 w₁ w₂ + P.waveStrength 1 w₂ w₃)],
      by change m_r + 1 ≤ 2 + m_r; omega⟩
  exact ⟨Γ, Γ', rfl, rfl, hrefl_pos, hvar_add, hmerge, Or.inr (Or.inl hmerge)⟩

/-- Genuine $p$-system compression collapse producer (Case (a)): collapsing a forward compression
into a shock and reflected rarefaction (`≥ μ_w`) split into `m_r` pieces (`≥ κ * εr`) yields
`IsPSystemCollapseStep` and `IsPSystemMFTStep`. -/
theorem IsentropicPressureLaw.compressionCollapse_isPSystemMFTStep (P : IsentropicPressureLaw)
    {w₁ w₂ w_m : EuclideanSpace ℝ (Fin 2)} {μ_w εr κ xInt tInt : ℝ} {m_r : ℕ}
    {ζ_piece : Fin m_r → ℝ} (hs : P.IsSimpleWave 1 w₁ w₂) (hr : P.IsSimpleWave 0 w₁ w_m)
    (ht : P.IsShockWave 1 w_m w₂) (hcomp : P.waveStrength 1 w₁ w₂ ≤ 0)
    (hμ_le : μ_w ≤ P.waveStrength 0 w₁ w_m) (hpiece_nn : ∀ j : Fin m_r, 0 ≤ ζ_piece j)
    (hpiece_lb : ∀ j : Fin m_r, κ * εr ≤ ζ_piece j)
    (hpiece_sum : ∑ j : Fin m_r, ζ_piece j = P.waveStrength 0 w₁ w_m) :
    ∃ Γ Γ' : WaveSequence 2, Γ.count = 1 ∧ Γ'.count = m_r + 1 ∧ 0 < P.waveStrength 0 w₁ w_m ∧
      Γ'.variation = Γ.variation + P.waveStrength 0 w₁ w_m ∧
      IsPSystemCollapseStep μ_w εr κ Γ Γ' ∧ IsPSystemMFTStep μ_w εr κ tInt Γ Γ' := by
  have hrefl_pos := (P.collapse_reflected_waveStrength_pos).1 hs hr ht
  have heq := (P.collapse_waveStrength_eq (w₁ := w₁) (w₂ := w₂) (w_m := w_m)).1 hr
  let fLast := isentropicFront P 1 w_m w₂ (P.waveStrength 1 w_m w₂) (P.impedance (w₂ 0)) xInt tInt
  let fP := fun j : Fin m_r ↦ isentropicFront P 0 w₁ w_m (ζ_piece j) (-P.impedance (w₁ 0)) xInt tInt
  let Γ : WaveSequence 2 := ⟨1, fun _ ↦
    isentropicFront P 1 w₁ w₂ (P.waveStrength 1 w₁ w₂) (P.impedance (w₁ 0)) xInt tInt⟩
  let Γ' : WaveSequence 2 := ⟨m_r + 1, Fin.lastCases fLast fP⟩
  have hvar : Γ.variation = |P.waveStrength 1 w₁ w₂| := by
    simp [WaveSequence.variation_def, Γ, isentropicFront]
  obtain ⟨hvar', hp⟩ := split_pieces_variation hpiece_nn hpiece_lb hpiece_sum fLast fP fun _ ↦ rfl
  change Γ'.variation = P.waveStrength 0 w₁ w_m + |P.waveStrength 1 w_m w₂| at hvar'
  rw [heq] at hvar'
  have hcol : IsPSystemCollapseStep μ_w εr κ Γ Γ' :=
    ⟨m_r, P.waveStrength 1 w₁ w₂, P.waveStrength 0 w₁ w_m, hcomp, hμ_le, by linarith, hp,
      by linarith [abs_nonneg (P.waveStrength 1 w₁ w₂)], by change m_r + 1 ≤ 1 + m_r; omega⟩
  exact ⟨Γ, Γ', rfl, rfl, hrefl_pos, by linarith, hcol, Or.inl hcol⟩

/-- Genuine $p$-system rarefaction-shock crossing split producer (Case (c)): under $c''(p) \le 0$,
a forward rarefaction crossing a backward shock to strength `> εr` and splitting into `m_r` pieces
(`≥ κ * εr`) yields `IsPSystemRarefactionSplitStep` and `IsPSystemMFTStep`. -/
theorem IsentropicPressureLaw.rarefactionCrossingShock_isPSystemMFTStep (P : IsentropicPressureLaw)
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)} {μ_w εr κ xInt tInt : ℝ} {m_r : ℕ}
    {ζ_piece : Fin m_r → ℝ} (hconc : ∀ p > 0, deriv (deriv P.impedance) p ≤ 0)
    (h_in_s : P.IsSimpleWave 1 w_l w_m) (h_in_sh : P.IsShockWave 0 w_m w_r)
    (h_out_sh : P.IsShockWave 0 w_l w_mn) (h_out_s : P.IsSimpleWave 1 w_mn w_r)
    (hpos_in : 0 ≤ P.waveStrength 1 w_l w_m) (hpos_out : 0 ≤ P.waveStrength 1 w_mn w_r)
    (hsplit : εr < P.waveStrength 1 w_mn w_r) (hpiece_nn : ∀ j : Fin m_r, 0 ≤ ζ_piece j)
    (hpiece_lb : ∀ j : Fin m_r, κ * εr ≤ ζ_piece j)
    (hpiece_sum : ∑ j : Fin m_r, ζ_piece j = P.waveStrength 1 w_mn w_r) :
    ∃ Γ Γ' : WaveSequence 2, Γ.count = 2 ∧ Γ'.count = m_r + 1 ∧
      IsRarefactionCrossingShockStep Γ Γ' (P.waveStrength 1 w_l w_m) (P.waveStrength 1 w_mn w_r) ∧
      IsPSystemRarefactionSplitStep εr κ Γ Γ' ∧ IsPSystemMFTStep μ_w εr κ tInt Γ Γ' := by
  have hsh_eq := P.crossing_simpleWave_strength_eq_left (k := 0) h_in_s h_out_s
  have hgrow := P.forwardSimpleWave_crossing_backwardShock_abs_strength_le hconc h_in_s h_in_sh
    h_out_sh h_out_s
  rw [abs_of_nonneg hpos_in, abs_of_nonneg hpos_out] at hgrow
  let fL := isentropicFront P 0 w_l w_mn (P.waveStrength 0 w_l w_mn)
    (-P.impedance (w_l 0)) xInt tInt
  let fP := fun j : Fin m_r ↦ isentropicFront P 1 w_mn w_r (ζ_piece j)
    (P.impedance (w_r 0)) xInt tInt
  let Γ : WaveSequence 2 := ⟨2, ![
    isentropicFront P 1 w_l w_m (P.waveStrength 1 w_l w_m) (P.impedance (w_l 0)) xInt tInt,
    isentropicFront P 0 w_m w_r (P.waveStrength 0 w_m w_r) (-P.impedance (w_r 0)) xInt tInt]⟩
  let Γ' : WaveSequence 2 := ⟨m_r + 1, Fin.lastCases fL fP⟩
  have hvar : Γ.variation = P.waveStrength 1 w_l w_m + |P.waveStrength 0 w_m w_r| := by
    simp [WaveSequence.variation_def, Γ, Fin.sum_univ_two, isentropicFront, abs_of_nonneg hpos_in]
  obtain ⟨hvar', hp⟩ := split_pieces_variation hpiece_nn hpiece_lb hpiece_sum fL fP fun _ ↦ rfl
  change Γ'.variation = P.waveStrength 1 w_mn w_r + |P.waveStrength 0 w_l w_mn| at hvar'
  rw [hsh_eq] at hvar'
  have hcross : IsRarefactionCrossingShockStep Γ Γ' (P.waveStrength 1 w_l w_m)
      (P.waveStrength 1 w_mn w_r) := ⟨hpos_in, hgrow, by linarith⟩
  have hsp : IsPSystemRarefactionSplitStep εr κ Γ Γ' :=
    ⟨m_r, P.waveStrength 1 w_l w_m, P.waveStrength 1 w_mn w_r, hcross, hsplit, hp,
      by linarith [abs_nonneg (P.waveStrength 0 w_m w_r)], by change m_r + 1 ≤ 2 + m_r; omega⟩
  exact ⟨Γ, Γ', rfl, rfl, hcross, hsp, Or.inr (Or.inr (Or.inl hsp))⟩

end TwoInTwoOut

/-! ### 4. Ordered Trajectories, Light-Cone Triangle, and No Finite Accumulation (`thm:noacc`) -/

section NoFiniteAccumulation

/-- Supremum interaction time `t_∞ := sup_k t_k` (`\eqref{tinf}`). -/
noncomputable def supremumInteractTime (tSeq : ℕ → ℝ) : ℝ := ⨆ k : ℕ, tSeq k

theorem tSeq_lt_supremumInteractTime {tSeq : ℕ → ℝ} (hmono : StrictMono tSeq)
    (hbdd : BddAbove (Set.range tSeq)) (k : ℕ) : tSeq k < supremumInteractTime tSeq :=
  (hmono (Nat.lt_succ_self k)).trans_le (le_ciSup hbdd (k + 1))

theorem tendsto_supremumInteractTime {tSeq : ℕ → ℝ} (hmono : StrictMono tSeq)
    (hbdd : BddAbove (Set.range tSeq)) : Tendsto tSeq atTop (nhds (supremumInteractTime tSeq)) :=
  tendsto_atTop_ciSup hmono.monotone hbdd

/-- Active interaction interval index `k ≥ K` with `tSeq k ≤ t < tSeq (k + 1)`. -/
noncomputable def activeStepIndex (tSeq : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, K ≤ m ∧ t < tSeq (m + 1) then Nat.find h else K

private lemma activeStepIndex_ge (tSeq : ℕ → ℝ) (K : ℕ) (t : ℝ) : K ≤ activeStepIndex tSeq K t := by
  classical
  dsimp only [activeStepIndex]; split_ifs with h
  exacts [(Nat.find_spec h).1, le_rfl]

private lemma activeStepIndex_spec {tSeq : ℕ → ℝ} (hmono : StrictMono tSeq)
    (_hbdd : BddAbove (Set.range tSeq)) {K : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq)) :
    let k := activeStepIndex tSeq K t; K ≤ k ∧ tSeq k ≤ t ∧ t < tSeq (k + 1) := by
  classical
  have hex : ∃ m : ℕ, K ≤ m ∧ t < tSeq (m + 1) := by
    obtain ⟨n, htn⟩ := exists_lt_of_lt_ciSup ht.2
    have hKn : K < n := hmono.lt_iff_lt.mp (ht.1.trans_lt htn)
    refine ⟨n - 1, by omega, ?_⟩; rwa [Nat.sub_add_cancel (by omega)]
  have hdef : activeStepIndex tSeq K t = Nat.find hex := by simp [activeStepIndex, hex]
  have hspec := Nat.find_spec hex
  rw [hdef]; refine ⟨hspec.1, ?_, hspec.2⟩
  rcases eq_or_lt_of_le hspec.1 with heq | hlt
  · exact heq ▸ ht.1
  · by_contra hnot
    have hlt' : t < tSeq ((Nat.find hex - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega)]; exact lt_of_not_ge hnot
    exact Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by omega, hlt'⟩

private lemma activeStepIndex_eq_of_mem_Ico {tSeq : ℕ → ℝ} (hmono : StrictMono tSeq)
    (hbdd : BddAbove (Set.range tSeq)) {K m : ℕ} (hKm : K ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ico (tSeq m) (tSeq (m + 1))) : activeStepIndex tSeq K t = m := by
  obtain ⟨_, hk_lo, hk_hi⟩ := activeStepIndex_spec hmono hbdd
    ⟨(hmono.monotone hKm).trans ht.1, ht.2.trans_le (le_ciSup hbdd (m + 1))⟩
  have h1 := hmono.lt_iff_lt.mp (hk_lo.trans_lt ht.2)
  have h2 := hmono.lt_iff_lt.mp (ht.1.trans_lt hk_hi); omega

/-- Front at stabilized index `ℓ : Fin N` in step `k ≥ K`. -/
def waveAt (ΓSeq : ℕ → WaveSequence 2) {K N : ℕ} (hN : ∀ k ≥ K, (ΓSeq k).count = N)
    {k : ℕ} (hk : K ≤ k) (ℓ : Fin N) : WaveFront 2 :=
  (ΓSeq k).waves ⟨ℓ.val, by rw [hN k hk]; exact ℓ.isLt⟩

private lemma waveAt_congr {ΓSeq : ℕ → WaveSequence 2} {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N) {k₁ k₂ : ℕ} (hk₁ : K ≤ k₁) (hk₂ : K ≤ k₂)
    (heq : k₁ = k₂) (ℓ : Fin N) : waveAt ΓSeq hN hk₁ ℓ = waveAt ΓSeq hN hk₂ ℓ := by subst heq; rfl

private lemma waveAt_eq_waves {ΓSeq : ℕ → WaveSequence 2} {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N) {k : ℕ} (hk : K ≤ k) (ℓ : Fin N)
    {j : ℕ} (hj : j < (ΓSeq k).count) (heq : ℓ.val = j) :
    waveAt ΓSeq hN hk ℓ = (ΓSeq k).waves ⟨j, hj⟩ := by
  dsimp only [waveAt]; congr 1; exact Fin.ext heq

/-- Piecewise-linear spatial position `x_ℓ^p(t)` of the `ℓ`-th ordered wave trajectory (`ℓ : Fin N`)
for `t ∈ [tSeq K, t_∞)` after the wave count stabilizes at `N`. -/
noncomputable def orderedTrajectoryPos (ΓSeq : ℕ → WaveSequence 2) (tSeq : ℕ → ℝ)
    (K N : ℕ) (hN : ∀ k ≥ K, (ΓSeq k).count = N) (ℓ : Fin N) (t : ℝ) : ℝ :=
  (waveAt ΓSeq hN (activeStepIndex_ge tSeq K t) ℓ).pos t

private lemma orderedTrajectoryPos_eq_of_mem_Icc {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (hmono : StrictMono tSeq) (hbdd : BddAbove (Set.range tSeq)) {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N)
    (h2in2out : ∀ k ≥ K, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (ℓ : Fin N) {k : ℕ} (hk : K ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (tSeq k) (tSeq (k + 1))) :
    orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t = (waveAt ΓSeq hN hk ℓ).pos t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hidx := activeStepIndex_eq_of_mem_Ico hmono hbdd (Nat.le_succ_of_le hk)
      ⟨le_rfl, hmono (Nat.lt_succ_self (k + 1))⟩
    rw [orderedTrajectoryPos,
      waveAt_congr hN (activeStepIndex_ge tSeq K (tSeq (k + 1))) (Nat.le_succ_of_le hk) hidx]
    obtain ⟨hcnt, i, hi, xInt, hkeep, hpos_i, hpos_i1, _, hc_i, ht_i, _, hc_i1, ht_i1⟩ :=
      h2in2out k hk
    by_cases hli : ℓ.val = i
    · have hl1 := (congrArg (fun γ ↦ γ.pos (tSeq (k + 1)))
        (waveAt_eq_waves hN hk ℓ _ hli)).trans hpos_i
      have hl2 : (waveAt ΓSeq hN (Nat.le_succ_of_le hk) ℓ).pos (tSeq (k + 1)) = xInt := by
        rw [waveAt_eq_waves hN (Nat.le_succ_of_le hk) ℓ (hcnt.symm ▸ Nat.lt_of_succ_lt hi) hli]
        simp [WaveFront.pos_apply, hc_i, ht_i]
      exact hl2.trans hl1.symm
    · by_cases hli1 : ℓ.val = i + 1
      · have hl1 := (congrArg (fun γ ↦ γ.pos (tSeq (k + 1)))
          (waveAt_eq_waves hN hk ℓ _ hli1)).trans hpos_i1
        have hl2 : (waveAt ΓSeq hN (Nat.le_succ_of_le hk) ℓ).pos (tSeq (k + 1)) = xInt := by
          rw [waveAt_eq_waves hN (Nat.le_succ_of_le hk) ℓ (hcnt.symm ▸ hi) hli1]
          simp [WaveFront.pos_apply, hc_i1, ht_i1]
        exact hl2.trans hl1.symm
      · dsimp only [waveAt]
        exact congrArg (fun γ ↦ γ.pos (tSeq (k + 1)))
          (hkeep ℓ.val (by rw [hN k hk]; exact ℓ.isLt) hli hli1)
  · have hidx := activeStepIndex_eq_of_mem_Ico hmono hbdd hk ⟨ht.1, hlt⟩
    rw [orderedTrajectoryPos, waveAt_congr hN (activeStepIndex_ge tSeq K t) hk hidx]

private lemma orderedTrajectoryPos_lipschitz {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (hmono : StrictMono tSeq) (hbdd : BddAbove (Set.range tSeq)) {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N)
    (h2in2out : ∀ k ≥ K, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    {Λ : ℝ} (hspd : ∀ k ≥ K, ∀ j : Fin (ΓSeq k).count, |((ΓSeq k).waves j).speed| ≤ Λ)
    (ℓ : Fin N) :
    ∀ t₁ ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq),
    ∀ t₂ ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq),
      |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₂ - orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₁| ≤
        Λ * |t₂ - t₁| := by
  have hsingle : ∀ {k : ℕ} (hk : K ≤ k) {t₁ t₂ : ℝ},
      t₁ ∈ Set.Icc (tSeq k) (tSeq (k + 1)) → t₂ ∈ Set.Icc (tSeq k) (tSeq (k + 1)) →
      |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₂ - orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₁| ≤
        Λ * |t₂ - t₁| := by
    intro k hk t₁ t₂ ht₁ ht₂
    rw [orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2in2out ℓ hk ht₁,
      orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2in2out ℓ hk ht₂]
    have hd : (waveAt ΓSeq hN hk ℓ).pos t₂ - (waveAt ΓSeq hN hk ℓ).pos t₁ =
        (waveAt ΓSeq hN hk ℓ).speed * (t₂ - t₁) := by simp only [WaveFront.pos_apply]; ring
    rw [hd, abs_mul]; exact mul_le_mul_of_nonneg_right (hspd k hk _) (abs_nonneg _)
  have hle_case : ∀ t₁ ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq),
      ∀ t₂ ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq), t₁ ≤ t₂ →
      |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₂ - orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₁| ≤
        Λ * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ h12
    obtain ⟨hk₁, ht₁_lo, ht₁_hi⟩ := activeStepIndex_spec hmono hbdd ht₁
    obtain ⟨hk₂, ht₂_lo, ht₂_hi⟩ := activeStepIndex_spec hmono hbdd ht₂
    set k₁ := activeStepIndex tSeq K t₁; set k₂ := activeStepIndex tSeq K t₂
    have hk12 : k₁ ≤ k₂ := by
      by_contra hlt
      have := hmono.monotone (Nat.succ_le_of_lt (Nat.not_le.mp hlt)); linarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk12
    have haux : ∀ (d : ℕ) (t₂ : ℝ) (k₂ : ℕ),
        t₂ ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq) →
        t₁ ≤ t₂ → K ≤ k₂ → tSeq k₂ ≤ t₂ → t₂ ≤ tSeq (k₂ + 1) → k₂ = k₁ + d →
        |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₂ - orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₁| ≤
          Λ * (t₂ - t₁) := by
      intro d; induction d with
      | zero =>
        intro t₂ k₂ _ h12 _ ht₂_lo ht₂_hi hd
        rw [Nat.add_zero] at hd
        exact (hsingle hk₁ ⟨ht₁_lo, ht₁_hi.le⟩ ⟨hd ▸ ht₂_lo, hd ▸ ht₂_hi⟩).trans_eq
          (by rw [abs_of_nonneg (sub_nonneg.mpr h12)])
      | succ d ih =>
        intro t₂ k₂ _ h12 hk₂ ht₂_lo ht₂_hi hd
        have hk_prev : K ≤ k₁ + d := hk₁.trans (Nat.le_add_right k₁ d)
        have hmid_mem : tSeq (k₁ + d + 1) ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq) :=
          ⟨hmono.monotone (by omega), tSeq_lt_supremumInteractTime hmono hbdd _⟩
        have hmid_le_t₂ : tSeq (k₁ + d + 1) ≤ t₂ := by
          rw [hd, ← Nat.add_assoc] at ht₂_lo; exact ht₂_lo
        have h1 := ih (tSeq (k₁ + d + 1)) (k₁ + d) hmid_mem
          (ht₁_hi.le.trans (hmono.monotone (by omega))) hk_prev
          (hmono.monotone (Nat.le_succ (k₁ + d))) le_rfl rfl
        have hk₂_eq : k₂ = k₁ + d + 1 := by omega
        have h2 := hsingle (k := k₂) hk₂
          ⟨le_rfl, (hmono (Nat.lt_succ_self k₂)).le⟩
          ⟨ht₂_lo, ht₂_hi⟩
        rw [hk₂_eq, abs_of_nonneg (sub_nonneg.mpr hmid_le_t₂)] at h2
        have htri := norm_add_le
          (orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₂ -
            orderedTrajectoryPos ΓSeq tSeq K N hN ℓ (tSeq (k₁ + d + 1)))
          (orderedTrajectoryPos ΓSeq tSeq K N hN ℓ (tSeq (k₁ + d + 1)) -
            orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t₁)
        simp only [Real.norm_eq_abs, sub_add_sub_cancel] at htri; linarith
    exact haux d t₂ k₂ ht₂ h12 hk₂ ht₂_lo ht₂_hi.le hd
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; exact hle_case t₁ ht₁ t₂ ht₂ h12
  · rw [abs_sub_comm, abs_sub_comm t₂, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hle_case t₂ ht₂ t₁ ht₁ h21

/-- Spatial ordering of `orderedTrajectoryPos` across all indices `ℓ₁ ≤ ℓ₂` at every time
`t ∈ [tSeq K, t_∞)`. -/
theorem orderedTrajectoryPos_monotone_index {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (hmono : StrictMono tSeq) (hbdd : BddAbove (Set.range tSeq)) {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N)
    (h2in2out : ∀ k ≥ K, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (hord : ∀ k ≥ K,
      Monotone (fun j : Fin (ΓSeq k).count ↦ ((ΓSeq k).waves j).pos (tSeq k)) ∧
      Monotone (fun j : Fin (ΓSeq k).count ↦ ((ΓSeq k).waves j).pos (tSeq (k + 1))))
    {t : ℝ} (ht : t ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq)) :
    Monotone (fun ℓ : Fin N ↦ orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t) := by
  intro ℓ₁ ℓ₂ hℓ; dsimp only
  obtain ⟨hk, ht_lo, ht_hi⟩ := activeStepIndex_spec hmono hbdd ht
  set k := activeStepIndex tSeq K t
  rw [orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2in2out ℓ₁ hk ⟨ht_lo, ht_hi.le⟩,
    orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2in2out ℓ₂ hk ⟨ht_lo, ht_hi.le⟩]
  have hdt : 0 < tSeq (k + 1) - tSeq k := sub_pos.mpr (hmono (Nat.lt_succ_self k))
  let θ := (t - tSeq k) / (tSeq (k + 1) - tSeq k)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_lo) hdt.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hdt).mpr (by linarith))
  have hlin : ∀ (γ : WaveFront 2),
      γ.pos t = (1 - θ) * γ.pos (tSeq k) + θ * γ.pos (tSeq (k + 1)) := fun γ ↦ by
    dsimp only [θ]; simp only [WaveFront.pos_apply]; have hne := hdt.ne'; field_simp; ring
  rw [hlin, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hord k hk).1 hℓ) hθ1)
    (mul_le_mul_of_nonneg_left ((hord k hk).2 hℓ) hθ0)

/-- Existence and uniform Lipschitz convergence of limiting trajectory positions `xInf ℓ` as
`t → t_∞⁻`. -/
theorem exists_orderedTrajectoryLimit {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (hmono : StrictMono tSeq) (hbdd : BddAbove (Set.range tSeq)) {K N : ℕ}
    (hN : ∀ k ≥ K, (ΓSeq k).count = N)
    (h2in2out : ∀ k ≥ K, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hspd : ∀ k ≥ K, ∀ j : Fin (ΓSeq k).count, |((ΓSeq k).waves j).speed| ≤ Λ) :
    ∃ xInf : Fin N → ℝ,
      (∀ ℓ : Fin N, Tendsto (fun m ↦ orderedTrajectoryPos ΓSeq tSeq K N hN ℓ (tSeq (m + K)))
        atTop (nhds (xInf ℓ))) ∧
      (∀ ℓ : Fin N, ∀ t ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq),
        |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t - xInf ℓ| ≤
          Λ * (supremumInteractTime tSeq - t)) ∧
      (∀ ℓ : Fin N, Tendsto (orderedTrajectoryPos ΓSeq tSeq K N hN ℓ)
        (nhdsWithin (supremumInteractTime tSeq) (Set.Iio (supremumInteractTime tSeq)))
        (nhds (xInf ℓ))) := by
  have ht_lim : Tendsto (fun m : ℕ ↦ tSeq (m + K)) atTop (nhds (supremumInteractTime tSeq)) :=
    (tendsto_supremumInteractTime hmono hbdd).comp (tendsto_add_atTop_nat K)
  have hmemK : ∀ m : ℕ, tSeq (m + K) ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq) := fun m ↦
    ⟨hmono.monotone (Nat.le_add_left K m), tSeq_lt_supremumInteractTime hmono hbdd _⟩
  have hex_l : ∀ ℓ : Fin N, ∃ x : ℝ,
      Tendsto (fun m ↦ orderedTrajectoryPos ΓSeq tSeq K N hN ℓ (tSeq (m + K))) atTop (nhds x) := by
    intro ℓ; have hlip := orderedTrajectoryPos_lipschitz hmono hbdd hN h2in2out hspd ℓ
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp ht_lim.cauchySeq (ε / (Λ + 1)) (by positivity)
    refine ⟨M₀, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have hd : |tSeq (m + K) - tSeq (n + K)| < ε / (Λ + 1) := by
      simpa [Real.dist_eq] using hM₀ m hm n hn
    calc _ ≤ (Λ + 1) * |tSeq (m + K) - tSeq (n + K)| :=
          (hlip _ (hmemK n) _ (hmemK m)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ < (Λ + 1) * (ε / (Λ + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  choose xInf hxInf using hex_l
  have hbound : ∀ ℓ : Fin N, ∀ t ∈ Set.Ico (tSeq K) (supremumInteractTime tSeq),
      |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t - xInf ℓ| ≤
        Λ * (supremumInteractTime tSeq - t) := by
    intro ℓ t ht; have hlip := orderedTrajectoryPos_lipschitz hmono hbdd hN h2in2out hspd ℓ
    obtain ⟨_, _, ht_hi⟩ := activeStepIndex_spec hmono hbdd ht
    set k := activeStepIndex tSeq K t
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hxInf ℓ)).norm
      (tendsto_const_nhds.mul (ht_lim.sub tendsto_const_nhds))
      (Filter.eventually_atTop.mpr ⟨k + 1, fun m hm ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]
        have ht_le : t ≤ tSeq (m + K) := ht_hi.le.trans (hmono.monotone (by omega))
        have htm := (hmemK m).2
        have hstep_m := hlip t ht _ (hmemK m)
        rw [abs_of_nonneg (sub_nonneg.mpr ht_le)] at hstep_m
        exact hstep_m.trans (mul_le_mul_of_nonneg_left (by linarith) hΛ)⟩)
  refine ⟨xInf, hxInf, hbound, fun ℓ ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  refine ⟨min (supremumInteractTime tSeq - tSeq K) (ε / (Λ + 1)),
    lt_min (sub_pos.mpr (tSeq_lt_supremumInteractTime hmono hbdd K)) (by positivity),
    fun {t} ht_iio hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_iio)] at hdist
  have htK : tSeq K ≤ t := by linarith [(lt_min_iff.mp hdist).1]
  rw [Real.dist_eq]
  calc |orderedTrajectoryPos ΓSeq tSeq K N hN ℓ t - xInf ℓ|
      ≤ (Λ + 1) * (supremumInteractTime tSeq - t) :=
        (hbound ℓ t ⟨htK, ht_iio⟩).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr ht_iio).le)
    _ < (Λ + 1) * (ε / (Λ + 1)) := mul_lt_mul_of_pos_left (lt_min_iff.mp hdist).2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Left gap index `m_- := max {ℓ | x_ℓ^p(t_∞) < x_∞}` in `ℤ`. -/
noncomputable def leftGapIndex {N : ℕ} (xInf : Fin N → ℝ) (xInf0 : ℝ) : ℤ :=
  if h : (Finset.univ.filter fun ℓ : Fin N ↦ xInf ℓ = xInf0).Nonempty then
    (((Finset.univ.filter fun ℓ : Fin N ↦ xInf ℓ = xInf0).min' h).val : ℤ) - 1
  else -1

/-- Right gap index `m_+ := min {ℓ | x_ℓ^p(t_∞) > x_∞}` in `ℤ`. -/
noncomputable def rightGapIndex {N : ℕ} (xInf : Fin N → ℝ) (xInf0 : ℝ) : ℤ :=
  if h : (Finset.univ.filter fun ℓ : Fin N ↦ xInf ℓ = xInf0).Nonempty then
    (((Finset.univ.filter fun ℓ : Fin N ↦ xInf ℓ = xInf0).max' h).val : ℤ) + 1
  else (N : ℤ)

/-- Backward light-cone triangle `D_Δ` (`\eqref{Ddel}`) with vertex `(xInf0, tInf0)`, base
time `t₀`, and characteristic slope bound `lamMax`. -/
def backwardLightCone (xInf0 tInf0 lamMax t₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ ≤ p.2 ∧ p.2 ≤ tInf0 ∧
    xInf0 - lamMax * (tInf0 - p.2) ≤ p.1 ∧ p.1 ≤ xInf0 + lamMax * (tInf0 - p.2)}

private lemma gapIndex_properties {N : ℕ} {xInf : Fin N → ℝ} (hmon : Monotone xInf)
    {xInf0 : ℝ} (hex : ∃ ℓ₀ : Fin N, xInf ℓ₀ = xInf0) :
    leftGapIndex xInf xInf0 + 1 < rightGapIndex xInf xInf0 ∧
    (∀ ℓ : Fin N, (ℓ.val : ℤ) ≤ leftGapIndex xInf xInf0 → xInf ℓ < xInf0) ∧
    (∀ ℓ : Fin N, rightGapIndex xInf xInf0 ≤ (ℓ.val : ℤ) → xInf0 < xInf ℓ) ∧
    (∀ ℓ : Fin N, leftGapIndex xInf xInf0 < (ℓ.val : ℤ) →
      (ℓ.val : ℤ) < rightGapIndex xInf xInf0 → xInf ℓ = xInf0) := by
  rcases hex with ⟨ℓ₀, hℓ₀⟩
  let S := Finset.univ.filter fun ℓ : Fin N ↦ xInf ℓ = xInf0
  have hS : S.Nonempty := ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₀, hℓ₀⟩⟩
  have hlo_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hhi_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hlo_le_hi := Finset.min'_le S _ (Finset.max'_mem S hS)
  rw [show leftGapIndex xInf xInf0 = ((S.min' hS).val : ℤ) - 1 by simp [leftGapIndex, S, hS],
    show rightGapIndex xInf xInf0 = ((S.max' hS).val : ℤ) + 1 by simp [rightGapIndex, S, hS]]
  have hlt_cast : ((S.min' hS).val : ℤ) < ((S.max' hS).val : ℤ) + 1 := by
    have : (S.min' hS).val < (S.max' hS).val + 1 := Nat.lt_succ_of_le hlo_le_hi; exact_mod_cast this
  refine ⟨by omega, fun ℓ hle ↦ ?_, fun ℓ hge ↦ ?_, fun ℓ hgt hlt ↦ ?_⟩
  · have hlt_lo : ℓ < S.min' hS := by rw [Fin.lt_def]; omega
    exact lt_of_le_of_ne (hlo_mem.2 ▸ hmon hlt_lo.le) fun heq ↦
      not_lt_of_ge (Finset.min'_le S ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, heq⟩)) hlt_lo
  · have hgt_hi : S.max' hS < ℓ := by rw [Fin.lt_def]; omega
    exact lt_of_le_of_ne (hhi_mem.2 ▸ hmon hgt_hi.le) fun heq ↦
      not_lt_of_ge (Finset.le_max' S ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, heq.symm⟩)) hgt_hi
  · exact le_antisymm (hhi_mem.2 ▸ hmon (by rw [Fin.le_def]; omega))
      (hlo_mem.2 ▸ hmon (by rw [Fin.le_def]; omega))

private lemma exists_time_above_of_tendsto_nhdsWithin {tSeq : ℕ → ℝ}
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto f (nhdsWithin (supremumInteractTime tSeq) (Set.Iio (supremumInteractTime tSeq)))
      (nhds L)) : ∃ M : ℕ, ∀ t ∈ Set.Ico (tSeq M) (supremumInteractTime tSeq), 0 < f t := by
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (L / 2) (half_pos hL)
  obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup (sub_lt_self (supremumInteractTime tSeq) hδ)
  refine ⟨M, fun t ht ↦ ?_⟩
  have hdist : dist t (supremumInteractTime tSeq) < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]; linarith [hM.trans_le ht.1]
  have hd := hδ_spec ht.2 hdist; rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]

private lemma exists_cone_threshold {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (ht_strict : StrictMono tSeq) {K₁ N : ℕ}
    (hN : ∀ k ≥ K₁, (ΓSeq k).count = N) {Λ : ℝ} {xInf : Fin N → ℝ} {xInf0 : ℝ}
    (hxInf_bd : ∀ ℓ : Fin N, ∀ t ∈ Set.Ico (tSeq K₁) (supremumInteractTime tSeq),
      |orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t - xInf ℓ| ≤ Λ * (supremumInteractTime tSeq - t))
    (hxInf_nhds : ∀ ℓ : Fin N, Tendsto (orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ)
      (nhdsWithin (supremumInteractTime tSeq) (Set.Iio (supremumInteractTime tSeq)))
        (nhds (xInf ℓ)))
    (hm_gap : leftGapIndex xInf xInf0 + 1 < rightGapIndex xInf xInf0)
    (hm_left : ∀ ℓ : Fin N, (ℓ.val : ℤ) ≤ leftGapIndex xInf xInf0 → xInf ℓ < xInf0)
    (hm_right : ∀ ℓ : Fin N, rightGapIndex xInf xInf0 ≤ (ℓ.val : ℤ) → xInf0 < xInf ℓ)
    (hm_eq : ∀ ℓ : Fin N, leftGapIndex xInf xInf0 < (ℓ.val : ℤ) →
      (ℓ.val : ℤ) < rightGapIndex xInf xInf0 → xInf ℓ = xInf0) :
    ∃ M_cone : ℕ, K₁ ≤ M_cone ∧
      (∀ ℓ : Fin N, (ℓ.val : ℤ) ≤ leftGapIndex xInf xInf0 →
        ∀ t ∈ Set.Ico (tSeq M_cone) (supremumInteractTime tSeq),
          orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t <
            xInf0 - (Λ + 1) * (supremumInteractTime tSeq - t)) ∧
      (∀ ℓ : Fin N, rightGapIndex xInf xInf0 ≤ (ℓ.val : ℤ) →
        ∀ t ∈ Set.Ico (tSeq M_cone) (supremumInteractTime tSeq),
          xInf0 + (Λ + 1) * (supremumInteractTime tSeq - t) <
            orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t) ∧
      (∀ ℓ : Fin N, leftGapIndex xInf xInf0 < (ℓ.val : ℤ) →
        (ℓ.val : ℤ) < rightGapIndex xInf xInf0 →
        ∀ t ∈ Set.Ico (tSeq M_cone) (supremumInteractTime tSeq),
          (orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t, t) ∈
            backwardLightCone xInf0 (supremumInteractTime tSeq) (Λ + 1) (tSeq M_cone)) := by
  set tInf0 := supremumInteractTime tSeq
  let mMinus := leftGapIndex xInf xInf0; let mPlus := rightGapIndex xInf xInf0
  have hcone_lim : Tendsto (fun t : ℝ ↦ (Λ + 1) * (tInf0 - t))
      (nhdsWithin tInf0 (Set.Iio tInf0)) (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Λ + 1) * (tInf0 - t))
        (nhdsWithin tInf0 (Set.Iio tInf0)) (nhds ((Λ + 1) * (tInf0 - tInf0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub ((tendsto_id (x := nhds tInf0)).mono_left nhdsWithin_le_nhds))
    simpa only [sub_self, mul_zero] using h1
  have hex : ∀ ℓ : Fin N, ∃ M_ℓ : ℕ,
      (∀ t ∈ Set.Ico (tSeq M_ℓ) tInf0, (ℓ.val : ℤ) ≤ mMinus →
        orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t < xInf0 - (Λ + 1) * (tInf0 - t)) ∧
      (∀ t ∈ Set.Ico (tSeq M_ℓ) tInf0, mPlus ≤ (ℓ.val : ℤ) →
        xInf0 + (Λ + 1) * (tInf0 - t) < orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ t) := by
    intro ℓ; by_cases hle : (ℓ.val : ℤ) ≤ mMinus
    · obtain ⟨M_ℓ, hM_ℓ⟩ := exists_time_above_of_tendsto_nhdsWithin (sub_pos.mpr (hm_left ℓ hle))
        (by simpa using (tendsto_const_nhds.sub hcone_lim).sub (hxInf_nhds ℓ))
      exact ⟨M_ℓ, fun t ht _ ↦ sub_pos.mp (hM_ℓ t ht), fun _ _ hge ↦ absurd hge (by omega)⟩
    · by_cases hge : mPlus ≤ (ℓ.val : ℤ)
      · obtain ⟨M_ℓ, hM_ℓ⟩ := exists_time_above_of_tendsto_nhdsWithin (sub_pos.mpr (hm_right ℓ hge))
          (by simpa using (hxInf_nhds ℓ).sub (tendsto_const_nhds.add hcone_lim))
        exact ⟨M_ℓ, fun _ _ hle' ↦ absurd hle' hle, fun t ht _ ↦ sub_pos.mp (hM_ℓ t ht)⟩
      · exact ⟨K₁, fun _ _ hle' ↦ absurd hle' hle, fun _ _ hge' ↦ absurd hge' hge⟩
  choose M_ℓ hM_ℓ using hex
  let M_cone := max K₁ (Finset.univ.sup M_ℓ)
  have hM_t : ∀ ℓ : Fin N, tSeq (M_ℓ ℓ) ≤ tSeq M_cone := fun ℓ ↦
    ht_strict.monotone ((Finset.le_sup (Finset.mem_univ ℓ)).trans (le_max_right _ _))
  refine ⟨M_cone, le_max_left _ _,
    fun ℓ hle t ht ↦ (hM_ℓ ℓ).1 t ⟨(hM_t ℓ).trans ht.1, ht.2⟩ hle,
    fun ℓ hge t ht ↦ (hM_ℓ ℓ).2 t ⟨(hM_t ℓ).trans ht.1, ht.2⟩ hge,
    fun ℓ hgt hlt t ht ↦ ?_⟩
  have hbd := hxInf_bd ℓ t ⟨(ht_strict.monotone (le_max_left _ _)).trans ht.1, ht.2⟩
  rw [hm_eq ℓ hgt hlt, abs_le] at hbd; have hdt : 0 < tInf0 - t := sub_pos.mpr ht.2
  refine ⟨ht.1, ht.2.le, ?_, ?_⟩ <;> nlinarith

private lemma twoInTwoOut_family_persist {ΓSeq : ℕ → WaveSequence 2}
    {K₁ N M_cone : ℕ} (hK₁ : K₁ ≤ M_cone) (hN : ∀ k ≥ K₁, (ΓSeq k).count = N)
    {ℓ : Fin N} {k₀ : ℕ} (hk₀ : M_cone ≤ k₀) {fam : Fin 2}
    (hinit : (waveAt ΓSeq hN ((hK₁.trans hk₀).trans (Nat.le_succ k₀)) ℓ).family = fam)
    (havoid : ∀ (m : ℕ) (hm : M_cone ≤ m),
      (waveAt ΓSeq hN ((hK₁.trans hm).trans (Nat.le_succ m)) ℓ).family = fam ∨
      ((ΓSeq (m + 1)).waves ⟨ℓ.val, by rw [hN (m + 1) (by omega)]; exact ℓ.isLt⟩ =
       (ΓSeq m).waves ⟨ℓ.val, by rw [hN m (hK₁.trans hm)]; exact ℓ.isLt⟩)) :
    ∀ (m : ℕ) (hm : k₀ + 1 ≤ m),
      (waveAt ΓSeq hN (hK₁.trans (hk₀.trans ((Nat.le_succ k₀).trans hm))) ℓ).family = fam := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base => exact hinit
  | succ m hm ih =>
    rcases havoid m (hk₀.trans (Nat.le_of_succ_le hm)) with hfam | hw
    · exact hfam
    · exact (congrArg WaveFront.family hw).trans ih

private lemma traj_drift_bounds {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ}
    (hmono : StrictMono tSeq) (hbdd : BddAbove (Set.range tSeq)) {K₁ N : ℕ}
    (hN : ∀ k ≥ K₁, (ΓSeq k).count = N)
    (h2out : ∀ k ≥ K₁, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    {k_start : ℕ} (hk_K₁ : K₁ ≤ k_start) (ℓ_min ℓ_max : Fin N) {c_min : ℝ}
    (hspd_min : ∀ (m : ℕ) (hm : k_start ≤ m),
      (waveAt ΓSeq hN (hk_K₁.trans hm) ℓ_min).speed ≤ -c_min)
    (hspd_max : ∀ (m : ℕ) (hm : k_start ≤ m),
      c_min ≤ (waveAt ΓSeq hN (hk_K₁.trans hm) ℓ_max).speed) :
    ∀ d : ℕ,
      orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ_min (tSeq (k_start + d)) ≤
        orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ_min (tSeq k_start) -
          c_min * (tSeq (k_start + d) - tSeq k_start) ∧
      orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ_max (tSeq k_start) +
          c_min * (tSeq (k_start + d) - tSeq k_start) ≤
        orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ_max (tSeq (k_start + d)) := by
  intro d; induction d with
  | zero => simp
  | succ d ih =>
    have hm : k_start ≤ k_start + d := Nat.le_add_right k_start d
    have hk_d : K₁ ≤ k_start + d := hk_K₁.trans hm
    have hdt : 0 ≤ tSeq (k_start + d + 1) - tSeq (k_start + d) :=
      sub_nonneg.mpr (hmono (Nat.lt_succ_self _)).le
    have step_eq : ∀ ℓ : Fin N,
        orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ (tSeq (k_start + d + 1)) -
          orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ (tSeq (k_start + d)) =
          (waveAt ΓSeq hN hk_d ℓ).speed * (tSeq (k_start + d + 1) - tSeq (k_start + d)) :=
            fun ℓ ↦ by
      rw [orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2out ℓ hk_d
          ⟨(hmono (Nat.lt_succ_self _)).le, le_rfl⟩,
        orderedTrajectoryPos_eq_of_mem_Icc hmono hbdd hN h2out ℓ hk_d
          ⟨le_rfl, (hmono (Nat.lt_succ_self _)).le⟩]
      simp only [WaveFront.pos_apply]; ring
    have hs1 := hspd_min (k_start + d) hm; have hs2 := hspd_max (k_start + d) hm
    have he1 := step_eq ℓ_min; have he2 := step_eq ℓ_max
    rw [← Nat.add_assoc]; exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩

/-- **No finite accumulation of interaction times (`thm:noacc`)**: fix `ε > 0` and `T > 0`; if
`IsDecreasingGlimmPotentialBefore` and the $p$-system mFT step hypotheses hold for `t < T`, then
the scheme extends past time `T` (`∃ k, T < tSeq k`). -/
theorem no_finite_accumulation_of_interactions {P : WaveSequence 2 → ℝ}
    {ΓSeq : ℕ → WaveSequence 2} {tSeq : ℕ → ℝ} {T G₀ μ_w εr κ Λ c_min : ℝ}
    (ht_strict : StrictMono tSeq)
    (hpot_before : IsDecreasingGlimmPotentialBefore P ΓSeq tSeq T G₀)
    (hμ : 0 < μ_w) (hε : 0 < εr) (hκ : 0 < κ) (hc_min : 0 < c_min) (hΛ : c_min ≤ Λ)
    (hstep_before : ∀ k : ℕ, tSeq (k + 1) < T →
      IsPSystemMFTStep μ_w εr κ (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)))
    (hepisodes_before : ∀ K : ℕ, (∀ k < K, tSeq (k + 1) < T) →
      HasRarefactionSplitEpisodes ΓSeq tSeq μ_w εr κ K)
    (hord : ∀ k : ℕ, tSeq (k + 1) < T →
      Monotone (fun j : Fin (ΓSeq k).count ↦ ((ΓSeq k).waves j).pos (tSeq k)) ∧
      Monotone (fun j : Fin (ΓSeq k).count ↦ ((ΓSeq k).waves j).pos (tSeq (k + 1))))
    (hspd : ∀ k : ℕ, tSeq k < T → ∀ j : Fin (ΓSeq k).count,
      |((ΓSeq k).waves j).speed| ≤ Λ ∧
      (((ΓSeq k).waves j).family = 0 → ((ΓSeq k).waves j).speed ≤ -c_min) ∧
      (((ΓSeq k).waves j).family = 1 → c_min ≤ ((ΓSeq k).waves j).speed)) :
    ∃ k : ℕ, T < tSeq k := by
  classical
  by_contra hnot_past; push Not at hnot_past
  have hbdd : BddAbove (Set.range tSeq) := ⟨T, Set.forall_mem_range.mpr hnot_past⟩
  set tInf0 := supremumInteractTime tSeq
  have ht_lt_T : ∀ k : ℕ, tSeq k < T := fun k ↦
    (tSeq_lt_supremumInteractTime ht_strict hbdd k).trans_le (ciSup_le hnot_past)
  obtain ⟨K₀, h2out_after⟩ := exists_twoInTwoOut_after (hpot_before.to_global ht_lt_T) hμ hε hκ
    (fun k ↦ hstep_before k (ht_lt_T (k + 1)))
    (fun K ↦ hepisodes_before K fun k _ ↦ ht_lt_T (k + 1))
  let K₁ := K₀ + 1; let N := (ΓSeq K₁).count
  have hN : ∀ k ≥ K₁, (ΓSeq k).count = N := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl | succ m hm ih => exact (h2out_after m (by omega)).1.trans ih
  have h2out_K₁ : ∀ k ≥ K₁, IsTwoInTwoOutStep (tSeq (k + 1)) (ΓSeq k) (ΓSeq (k + 1)) :=
    fun k hk ↦ h2out_after k (by omega)
  have hN_pos : 0 < N := by have := (h2out_K₁ K₁ le_rfl).2.choose_spec.choose; omega
  obtain ⟨xInf, hxInf_seq, hxInf_bd, hxInf_nhds⟩ := exists_orderedTrajectoryLimit ht_strict hbdd
    hN h2out_K₁ (hc_min.le.trans hΛ) (fun k _ j ↦ (hspd k (ht_lt_T k) j).1)
  have hxInf_mon : Monotone xInf := fun ℓ₁ ℓ₂ hℓ ↦
    le_of_tendsto_of_tendsto (hxInf_seq ℓ₁) (hxInf_seq ℓ₂) (Filter.Eventually.of_forall fun m ↦
      orderedTrajectoryPos_monotone_index ht_strict hbdd hN h2out_K₁
        (fun k _ ↦ hord k (ht_lt_T (k + 1)))
        ⟨ht_strict.monotone (Nat.le_add_left K₁ m),
          tSeq_lt_supremumInteractTime ht_strict hbdd _⟩ hℓ)
  let idxOf : ℕ → Fin N := fun k ↦ if hk : K₁ ≤ k then
    ⟨(h2out_K₁ k hk).2.choose,
      by rw [← hN k hk]; exact Nat.lt_of_succ_lt (h2out_K₁ k hk).2.choose_spec.choose⟩
    else ⟨0, hN_pos⟩
  have hidxOf_val : ∀ (k : ℕ) (hk : K₁ ≤ k), (idxOf k).val = (h2out_K₁ k hk).2.choose :=
    fun k hk ↦ by simp [idxOf, hk]
  obtain ⟨ℓ₀, hℓ₀_inf⟩ := Finite.exists_infinite_fiber idxOf
  let xInf0 := xInf ℓ₀; let mMinus := leftGapIndex xInf xInf0; let mPlus := rightGapIndex xInf xInf0
  obtain ⟨hm_gap, hm_left, hm_right, hm_eq⟩ :=
    gapIndex_properties hxInf_mon (xInf0 := xInf0) ⟨ℓ₀, rfl⟩
  obtain ⟨M_cone, hM_cone_K₁, houter_left, houter_right, hinner_cone⟩ := exists_cone_threshold
    ht_strict hN hxInf_bd hxInf_nhds hm_gap hm_left hm_right hm_eq
  let activeInner : Finset (Fin N) := Finset.univ.filter fun ℓ : Fin N ↦
    mMinus < (ℓ.val : ℤ) ∧ (ℓ.val : ℤ) < mPlus ∧
    ∃ k ≥ M_cone, (idxOf k).val = ℓ.val ∨ (idxOf k).val + 1 = ℓ.val
  have hactive_ne : activeInner.Nonempty := by
    obtain ⟨k, hk_eq0, hk_ge⟩ := (Set.infinite_coe_iff.mp hℓ₀_inf).exists_gt M_cone
    have hℓ₀_lo : mMinus < (ℓ₀.val : ℤ) := by by_contra h; linarith [hm_left ℓ₀ (not_lt.mp h)]
    have hℓ₀_hi : (ℓ₀.val : ℤ) < mPlus := by by_contra h; linarith [hm_right ℓ₀ (not_lt.mp h)]
    exact ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₀, hℓ₀_lo, hℓ₀_hi, k, hk_ge.le,
      Or.inl (congrArg Fin.val hk_eq0)⟩⟩
  let ℓ_min := activeInner.min' hactive_ne; let ℓ_max := activeInner.max' hactive_ne
  obtain ⟨_, hm_min_lo, hm_min_hi, k₁, hk₁_ge, hk₁_hit⟩ :=
    Finset.mem_filter.mp (Finset.min'_mem activeInner hactive_ne)
  obtain ⟨_, hm_max_lo, hm_max_hi, k₂, hk₂_ge, hk₂_hit⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem activeInner hactive_ne)
  have hstep_inner : ∀ k ≥ M_cone,
      (mMinus < ((idxOf k).val : ℤ) ∧ ((idxOf k).val : ℤ) < mPlus) ↔
      (mMinus < ((idxOf k).val + 1 : ℤ) ∧ ((idxOf k).val + 1 : ℤ) < mPlus) := by
    intro k hk; have hk_K₁ : K₁ ≤ k := hM_cone_K₁.trans hk
    have hi_eq := hidxOf_val k hk_K₁
    have hspec := (h2out_K₁ k hk_K₁).2.choose_spec.choose_spec
    have hi_succ : (idxOf k).val + 1 < N := by
      have hcnt_k := hN k hk_K₁; have hlt_k := (h2out_K₁ k hk_K₁).2.choose_spec.choose; omega
    let i' : Fin N := ⟨(idxOf k).val + 1, hi_succ⟩
    have ht_mem : tSeq (k + 1) ∈ Set.Ico (tSeq M_cone) tInf0 :=
      ⟨ht_strict.monotone (by omega), tSeq_lt_supremumInteractTime ht_strict hbdd (k + 1)⟩
    have hpos_eq : orderedTrajectoryPos ΓSeq tSeq K₁ N hN (idxOf k) (tSeq (k + 1)) =
        orderedTrajectoryPos ΓSeq tSeq K₁ N hN i' (tSeq (k + 1)) := by
      rw [orderedTrajectoryPos_eq_of_mem_Icc ht_strict hbdd hN h2out_K₁ (idxOf k) hk_K₁
          ⟨(ht_strict (Nat.lt_succ_self k)).le, le_rfl⟩,
        orderedTrajectoryPos_eq_of_mem_Icc ht_strict hbdd hN h2out_K₁ i' hk_K₁
          ⟨(ht_strict (Nat.lt_succ_self k)).le, le_rfl⟩]
      have h1 := (congrArg (fun γ ↦ γ.pos (tSeq (k + 1)))
        (waveAt_eq_waves hN hk_K₁ (idxOf k) _ hi_eq)).trans hspec.choose_spec.2.1
      have h2 := (congrArg (fun γ ↦ γ.pos (tSeq (k + 1)))
        (waveAt_eq_waves hN hk_K₁ i' _
          (show i'.val = (h2out_K₁ k hk_K₁).2.choose + 1 by dsimp [i']; omega))).trans
        hspec.choose_spec.2.2.1
      exact h1.trans h2.symm
    constructor
    · rintro ⟨hlo, hhi⟩; refine ⟨by omega, ?_⟩; by_contra hnot
      have hcone := hinner_cone (idxOf k) hlo hhi (tSeq (k + 1)) ht_mem
      have hout := houter_right i' (by dsimp [i']; omega) (tSeq (k + 1)) ht_mem
      linarith [hcone.2.2.2]
    · rintro ⟨hlo, hhi⟩; refine ⟨?_, by omega⟩; by_contra hnot
      have hcone := hinner_cone i' hlo hhi (tSeq (k + 1)) ht_mem
      have hout := houter_left (idxOf k) (by omega) (tSeq (k + 1)) ht_mem
      linarith [hcone.2.2.1]
  have hmin_not_right : ∀ k ≥ M_cone, (idxOf k).val + 1 ≠ ℓ_min.val := fun k hk heq ↦ by
    have hboth := (hstep_inner k hk).mpr ⟨by omega, by omega⟩
    have hle := Finset.min'_le activeInner (idxOf k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1, hboth.2, k, hk, Or.inl rfl⟩)
    rw [Fin.le_def] at hle; omega
  have hmax_not_left : ∀ k ≥ M_cone, (idxOf k).val ≠ ℓ_max.val := fun k hk heq ↦ by
    have hk_K₁ : K₁ ≤ k := hM_cone_K₁.trans hk
    have hi_eq := hidxOf_val k hk_K₁
    have hcnt_k := hN k hk_K₁
    have hlt_k := (h2out_K₁ k hk_K₁).2.choose_spec.choose
    have hboth := (hstep_inner k hk).mp ⟨by omega, by omega⟩
    let i' : Fin N := ⟨(idxOf k).val + 1, by omega⟩
    have hle := Finset.le_max' activeInner i'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1, hboth.2, k, hk, Or.inr rfl⟩)
    rw [Fin.le_def] at hle; dsimp [i'] at hle; omega
  have hk₁_K₁ : K₁ ≤ k₁ := hM_cone_K₁.trans hk₁_ge
  have hk₂_K₁ : K₁ ≤ k₂ := hM_cone_K₁.trans hk₂_ge
  have hℓ_min_left_eq : (idxOf k₁).val = ℓ_min.val :=
    hk₁_hit.resolve_right (hmin_not_right k₁ hk₁_ge)
  have hℓ_max_right_eq : (idxOf k₂).val + 1 = ℓ_max.val :=
    hk₂_hit.resolve_left (hmax_not_left k₂ hk₂_ge)
  have hmin_fam : ∀ (m : ℕ) (hm : k₁ + 1 ≤ m),
      (waveAt ΓSeq hN (hk₁_K₁.trans (Nat.le_of_succ_le hm)) ℓ_min).family = 0 := by
    refine twoInTwoOut_family_persist hM_cone_K₁ hN hk₁_ge ?_ fun m hm_M ↦ ?_
    · have hspec := (h2out_K₁ k₁ hk₁_K₁).2.choose_spec.choose_spec
      have hi₀_eq : ℓ_min.val = (h2out_K₁ k₁ hk₁_K₁).2.choose :=
        hℓ_min_left_eq.symm.trans (hidxOf_val k₁ hk₁_K₁)
      exact (congrArg WaveFront.family
        (waveAt_eq_waves hN _ ℓ_min _ hi₀_eq)).trans hspec.choose_spec.2.2.2.1
    · have hm_K₁ : K₁ ≤ m := hM_cone_K₁.trans hm_M
      have hspec := (h2out_K₁ m hm_K₁).2.choose_spec.choose_spec
      have hi₀_eq := hidxOf_val m hm_K₁
      by_cases hhit : ℓ_min.val = (h2out_K₁ m hm_K₁).2.choose
      · left; exact (congrArg WaveFront.family
          (waveAt_eq_waves hN _ ℓ_min _ hhit)).trans hspec.choose_spec.2.2.2.1
      · right; have hne1 : ℓ_min.val ≠ (h2out_K₁ m hm_K₁).2.choose + 1 := by
          have := hmin_not_right m hm_M; omega
        exact hspec.choose_spec.1 ℓ_min.val (by rw [hN m hm_K₁]; exact ℓ_min.isLt) hhit hne1
  have hmax_fam : ∀ (m : ℕ) (hm : k₂ + 1 ≤ m),
      (waveAt ΓSeq hN (hk₂_K₁.trans (Nat.le_of_succ_le hm)) ℓ_max).family = 1 := by
    refine twoInTwoOut_family_persist hM_cone_K₁ hN hk₂_ge ?_ fun m hm_M ↦ ?_
    · have hspec := (h2out_K₁ k₂ hk₂_K₁).2.choose_spec.choose_spec
      have hi₀_eq : ℓ_max.val = (h2out_K₁ k₂ hk₂_K₁).2.choose + 1 := by
        have h1 := hidxOf_val k₂ hk₂_K₁; omega
      exact (congrArg WaveFront.family
        (waveAt_eq_waves hN _ ℓ_max _ hi₀_eq)).trans hspec.choose_spec.2.2.2.2.2.2.1
    · have hm_K₁ : K₁ ≤ m := hM_cone_K₁.trans hm_M
      have hspec := (h2out_K₁ m hm_K₁).2.choose_spec.choose_spec
      have hi₀_eq := hidxOf_val m hm_K₁
      by_cases hhit : ℓ_max.val = (h2out_K₁ m hm_K₁).2.choose + 1
      · left; exact (congrArg WaveFront.family
          (waveAt_eq_waves hN _ ℓ_max _ hhit)).trans hspec.choose_spec.2.2.2.2.2.2.1
      · right; have hne0 : ℓ_max.val ≠ (h2out_K₁ m hm_K₁).2.choose := by
          have := hmax_not_left m hm_M; omega
        exact hspec.choose_spec.1 ℓ_max.val (by rw [hN m hm_K₁]; exact ℓ_max.isLt) hne0 hhit
  let kStar := max k₁ k₂ + 1
  have hkStar_K₁ : K₁ ≤ kStar := hk₁_K₁.trans (by omega)
  have hdrift := traj_drift_bounds ht_strict hbdd hN h2out_K₁ hkStar_K₁ ℓ_min ℓ_max
    (fun m hm ↦ (hspd m (ht_lt_T m) _).2.1 (hmin_fam m (by omega)))
    (fun m hm ↦ (hspd m (ht_lt_T m) _).2.2 (hmax_fam m (by omega)))
  have hlim_shift : ∀ ℓ : Fin N,
      Tendsto (fun d : ℕ ↦ orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ (tSeq (kStar + d)))
        atTop (nhds (xInf ℓ)) := fun ℓ ↦ by
    have hshift : (fun d : ℕ ↦ orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ (tSeq (kStar + d))) =
        (fun m : ℕ ↦ orderedTrajectoryPos ΓSeq tSeq K₁ N hN ℓ (tSeq (m + K₁))) ∘
          (fun d : ℕ ↦ d + (kStar - K₁)) := by ext d; simp; congr 2; omega
    rw [hshift]; exact (hxInf_seq ℓ).comp (tendsto_add_atTop_nat (kStar - K₁))
  have ht_shift : Tendsto (fun d : ℕ ↦ tSeq (kStar + d)) atTop (nhds tInf0) := by
    have hshift : (fun d : ℕ ↦ tSeq (kStar + d)) = tSeq ∘ (fun d : ℕ ↦ d + kStar) := by
      ext d; simp; congr 1; omega
    rw [hshift]
    exact (tendsto_supremumInteractTime ht_strict hbdd).comp (tendsto_add_atTop_nat kStar)
  have hfinal_min := le_of_tendsto_of_tendsto (hm_eq ℓ_min hm_min_lo hm_min_hi ▸ hlim_shift ℓ_min)
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (ht_shift.sub tendsto_const_nhds)))
    (Filter.Eventually.of_forall fun d ↦ (hdrift d).1)
  have hfinal_max := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht_shift.sub tendsto_const_nhds)))
    (hm_eq ℓ_max hm_max_lo hm_max_hi ▸ hlim_shift ℓ_max)
    (Filter.Eventually.of_forall fun d ↦ (hdrift d).2)
  have hord_kStar := orderedTrajectoryPos_monotone_index ht_strict hbdd hN h2out_K₁
    (fun k _ ↦ hord k (ht_lt_T (k + 1)))
    ⟨ht_strict.monotone hkStar_K₁, tSeq_lt_supremumInteractTime ht_strict hbdd kStar⟩
    (Finset.min'_le activeInner _ (Finset.max'_mem activeInner hactive_ne))
  have hdt_pos := mul_pos hc_min (sub_pos.mpr (tSeq_lt_supremumInteractTime ht_strict hbdd kStar))
  linarith

end NoFiniteAccumulation

/-! ### 5. Heavy-Passenger Weight (`\eqref{hp}`) -/

section HeavyPassengerWeight

/-- Total weight of heavy passengers `W_H(Γ, ε) := ∑_{b ∈ B_H} √(∑_{b_h = b} ζ_h^2)`
(`\eqref{hp}`). -/
noncomputable def heavyPassengerWeight {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ)
    (carrier : Fin m → Fin m) : ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦
      ∃ h : Fin m, carrier h = b ∧ IsHeavyPassenger Q ζ carrier h),
    Real.sqrt (∑ h ∈ Finset.univ.filter (fun h : Fin m ↦
      carrier h = b ∧ IsHeavyPassenger Q ζ carrier h), (ζ h) ^ 2)

/-- Definitional formula for `heavyPassengerWeight`. -/
theorem heavyPassengerWeight_def {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ)
    (carrier : Fin m → Fin m) :
    heavyPassengerWeight Q ζ carrier = by
      classical
      exact ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦
          ∃ h : Fin m, carrier h = b ∧ IsHeavyPassenger Q ζ carrier h),
        Real.sqrt (∑ h ∈ Finset.univ.filter (fun h : Fin m ↦
          carrier h = b ∧ IsHeavyPassenger Q ζ carrier h), (ζ h) ^ 2) := by
  rfl

theorem heavyPassengerWeight_nonneg {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ)
    (carrier : Fin m → Fin m) : 0 ≤ heavyPassengerWeight Q ζ carrier := by
  classical
  dsimp only [heavyPassengerWeight]; exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- When no composite waves are formed (`∀ j, carrier j = j`), `W_H` vanishes identically. -/
theorem heavyPassengerWeight_eq_zero_of_no_composite {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ)
    {carrier : Fin m → Fin m} (hno : ∀ j : Fin m, carrier j = j) :
    heavyPassengerWeight Q ζ carrier = 0 := by
  classical
  dsimp only [heavyPassengerWeight]
  have hempty : (Finset.univ.filter fun b : Fin m ↦
      ∃ h : Fin m, carrier h = b ∧ IsHeavyPassenger Q ζ carrier h) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_exists, not_and]
    intro h _ hh; exact ((isHeavyPassenger_iff Q ζ carrier h).mp hh).1 (hno h)
  simp [hempty]

end HeavyPassengerWeight

end Papers.arxiv_2411_09086
