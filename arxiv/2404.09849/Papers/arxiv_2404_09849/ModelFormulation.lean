module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2404_09849.OpinionFlow

/-!
# Consensus Characterizations, Root Thresholds, and Gap Barriers (`arXiv:2404.09849v1`)

This module formalizes the consensus definitions, target-in-interval characterization, root
threshold `r^*`, `r`-chain definitions, and cluster-separation barrier from Section 2 (*Model
Formulation*, `main.tex` lines 109–170) of Andrew Nugent, Susana N. Gomes, and Marie-Therese
Wolfram, *"Steering opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09849.ReachesConsensus`, `Papers.arxiv_2404_09849.ReachesConsensusAt`,
  `Papers.arxiv_2404_09849.reachesConsensus_iff_tendsto_opinionDiameter`, and
  `Papers.arxiv_2404_09849.reachesConsensusAt_iff_mem_Icc`: consensus predicates, diameter
  characterization, and necessary/sufficient interval condition for consensus at `x^*`.
- `Papers.arxiv_2404_09849.phiRoots`, `Papers.arxiv_2404_09849.rStar`,
  `Papers.arxiv_2404_09849.rStar_pos`, and
  `Papers.arxiv_2404_09849.lt_rStar_of_isSmoothedBoundedConfidence`: interaction root set and
  infimal root `r^* > 0`.
- `Papers.arxiv_2404_09849.IsRChain`,
  `Papers.arxiv_2404_09849.not_reachesConsensus_of_gap_gt_rStar`, and
  `Papers.arxiv_2404_09849.IsAdmissibleInitial`: `r`-chain profiles, impossibility of closing
  gaps exceeding `r^*` under antitone interactions, and standing initial-opinion assumptions.

## Source correspondence

- `main.tex` lines 109–125 (Definition 2.2): `ReachesConsensus`,
  `ReachesConsensusAt`, `reachesConsensus_iff_tendsto_opinionDiameter`.
- `main.tex` lines 127–135 (Proposition 2.1):
  `reachesConsensusAt_iff_mem_Icc`.
- `main.tex` lines 139–158 (Definitions 2.3–2.4 and Proposition 2.2): `phiRoots`, `rStar`,
  `rStar_pos`,
  `lt_rStar_of_isSmoothedBoundedConfidence`, `IsRChain`, `not_reachesConsensus_of_gap_gt_rStar`.
- `main.tex` lines 161–167 (Assumption 3):
  `IsAdmissibleInitial`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Consensus and Target-in-Interval Characterization -/

/-- The population reaches consensus if there exists a common limiting opinion `c ∈ ℝ` such that
`lim_{t → ∞} x_i(t) = c` for all `i ∈ Λ`. -/
def ReachesConsensus {N : ℕ} (x : ℝ → Fin N → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 c)

@[simp]
theorem reachesConsensus_iff {N : ℕ} {x : ℝ → Fin N → ℝ} :
    ReachesConsensus x ↔ ∃ c : ℝ, ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 c) := by rfl

/-- The population reaches consensus at a target point `x^*` if `lim_{t → ∞} x_i(t) = x^*`
for all `i ∈ Λ`. -/
def ReachesConsensusAt {N : ℕ} (x : ℝ → Fin N → ℝ) (x_star : ℝ) : Prop :=
  ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 x_star)

@[simp]
theorem reachesConsensusAt_iff {N : ℕ} {x : ℝ → Fin N → ℝ} {x_star : ℝ} :
    ReachesConsensusAt x x_star ↔ ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 x_star) := by
  rfl

theorem ReachesConsensusAt.reachesConsensus {N : ℕ} {x : ℝ → Fin N → ℝ} {x_star : ℝ}
    (h : ReachesConsensusAt x x_star) : ReachesConsensus x :=
  reachesConsensus_iff.mpr ⟨x_star, reachesConsensusAt_iff.mp h⟩

theorem Tendsto.minOpinion {N : ℕ} [NeZero N] {x : ℝ → Fin N → ℝ} {c : ℝ}
    (h : ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 c)) :
    Tendsto (minOpinion x) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_all : ∀ᶠ t in atTop, ∀ i : Fin N, |x t i - c| < ε :=
    eventually_all.mpr fun i ↦ ((tendsto_order.mp (h i)).1 (c - ε) (by linarith)).and
      ((tendsto_order.mp (h i)).2 (c + ε) (by linarith)) |>.mono fun t ht ↦
        abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp h_all
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨i_min, hi_min⟩ := exists_eq_minOpinion x t
  have hi₀ := abs_lt.mp (hT t ht (0 : Fin N))
  have him := abs_lt.mp (hT t ht i_min)
  exact ⟨by linarith [hi_min, him.1], by linarith [minOpinion_le x t 0, hi₀.2]⟩

theorem Tendsto.maxOpinion {N : ℕ} [NeZero N] {x : ℝ → Fin N → ℝ} {c : ℝ}
    (h : ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 c)) :
    Tendsto (maxOpinion x) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_all : ∀ᶠ t in atTop, ∀ i : Fin N, |x t i - c| < ε :=
    eventually_all.mpr fun i ↦ ((tendsto_order.mp (h i)).1 (c - ε) (by linarith)).and
      ((tendsto_order.mp (h i)).2 (c + ε) (by linarith)) |>.mono fun t ht ↦
        abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp h_all
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨i_max, hi_max⟩ := exists_eq_maxOpinion x t
  have hi₀ := abs_lt.mp (hT t ht (0 : Fin N))
  have him := abs_lt.mp (hT t ht i_max)
  exact ⟨by linarith [le_maxOpinion x t 0, hi₀.1], by linarith [hi_max, him.2]⟩

/-- Reaching consensus along a controlled ODE solution is equivalent to `opinionDiameter x → 0`
as `t → ∞`. -/
theorem reachesConsensus_iff_tendsto_opinionDiameter {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w) :
    ReachesConsensus x ↔ Tendsto (opinionDiameter x) atTop (𝓝 0) := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i₀, _⟩ := h
    have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i₀)⟩
    constructor
    · intro hcons
      obtain ⟨c, hc⟩ := reachesConsensus_iff.mp hcons
      have hEq : opinionDiameter x = fun t ↦ maxOpinion x t - minOpinion x t :=
        funext (opinionDiameter_eq_sub x)
      rw [hEq, ← sub_self c]
      exact (Tendsto.maxOpinion hc).sub (Tendsto.minOpinion hc)
    · intro hD
      let mClamped : ℝ → ℝ := fun t ↦ minOpinion x (max 0 t)
      have hm_mono : Monotone mClamped := fun t₁ t₂ ht₁₂ ↦
        monotoneOn_minOpinion hφ hsol (le_max_left 0 t₁) (le_max_left 0 t₂)
          (max_le_max_left 0 ht₁₂)
      have hm_bdd : BddAbove (range mClamped) := by
        refine ⟨maxOpinion x 0, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (minOpinion_le_maxOpinion x (max 0 t)).trans
          (antitoneOn_maxOpinion hφ hsol (le_refl (0 : ℝ)) (le_max_left 0 t) (le_max_left 0 t))
      have hm_clamped_lim : Tendsto mClamped atTop (𝓝 (⨆ t, mClamped t)) :=
        tendsto_atTop_ciSup hm_mono hm_bdd
      set c := ⨆ t, mClamped t
      have hm_lim : Tendsto (minOpinion x) atTop (𝓝 c) :=
        hm_clamped_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
          simp [mClamped, max_eq_right ht])
      have hM_lim : Tendsto (maxOpinion x) atTop (𝓝 c) := by
        have hEq : maxOpinion x = fun t ↦ minOpinion x t + opinionDiameter x t := by
          ext t; simp
        rw [hEq, ← add_zero c]
        exact hm_lim.add hD
      exact reachesConsensus_iff.mpr ⟨c, fun i ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le hm_lim hM_lim
          (fun t ↦ minOpinion_le x t i) (fun t ↦ le_maxOpinion x t i)⟩
  · have hne : ¬ (Finset.univ : Finset (Fin N)).Nonempty := h
    simp only [Finset.univ_nonempty_iff, not_nonempty_iff] at h
    constructor
    · intro _
      have hEq : opinionDiameter x = fun _ ↦ 0 := by
        ext t
        rw [opinionDiameter_apply, vecMax_of_not_nonempty hne, vecMin_of_not_nonempty hne,
          sub_self]
      rw [hEq]; exact tendsto_const_nhds
    · intro _
      exact reachesConsensus_iff.mpr ⟨0, fun i ↦ isEmptyElim i⟩

/-- Assuming the population reaches consensus along a controlled ODE solution, consensus occurs
at `x^*` if and only if `x^* ∈ [minOpinion x t, maxOpinion x t]` for every `t ≥ 0`. -/
theorem reachesConsensusAt_iff_mem_Icc {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w)
    (hcons : ReachesConsensus x) (x_star : ℝ) :
    ReachesConsensusAt x x_star ↔ ∀ t ≥ 0, x_star ∈ Icc (minOpinion x t) (maxOpinion x t) := by
  constructor
  · intro hstar t ht
    have hstar' := reachesConsensusAt_iff.mp hstar
    have hm_lim : Tendsto (minOpinion x) atTop (𝓝 x_star) := Tendsto.minOpinion hstar'
    have hM_lim : Tendsto (maxOpinion x) atTop (𝓝 x_star) := Tendsto.maxOpinion hstar'
    have hm_ev : ∀ᶠ s in atTop, minOpinion x t ≤ minOpinion x s := by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact monotoneOn_minOpinion hφ hsol ht (le_trans ht hs) hs
    have hM_ev : ∀ᶠ s in atTop, maxOpinion x s ≤ maxOpinion x t := by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact antitoneOn_maxOpinion hφ hsol ht (le_trans ht hs) hs
    exact ⟨ge_of_tendsto hm_lim hm_ev, le_of_tendsto hM_lim hM_ev⟩
  · intro hmem
    rw [reachesConsensusAt_iff]
    intro i
    obtain ⟨c, hc⟩ := reachesConsensus_iff.mp hcons
    have hm_lim : Tendsto (minOpinion x) atTop (𝓝 c) := Tendsto.minOpinion hc
    have hM_lim : Tendsto (maxOpinion x) atTop (𝓝 c) := Tendsto.maxOpinion hc
    have hle : x_star ≤ c := ge_of_tendsto hM_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hmem t ht).2)
    have hge : c ≤ x_star := le_of_tendsto hm_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hmem t ht).1)
    have hEq : x_star = c := le_antisymm hle hge
    rw [hEq]
    exact hc i

/-! ### 2. Interaction Roots `r^*`, `r`-Chains, and Cluster Separation -/

/-- Root set `{r ∈ [0, 2] : φ(r) = 0}` of an interaction function `φ`. -/
def phiRoots (φ : ℝ → ℝ) : Set ℝ :=
  {r ∈ Icc (0 : ℝ) 2 | φ r = 0}

@[simp]
theorem mem_phiRoots_iff {φ : ℝ → ℝ} {r : ℝ} :
    r ∈ phiRoots φ ↔ r ∈ Icc (0 : ℝ) 2 ∧ φ r = 0 := by rfl

/-- Critical interaction threshold `r^*`, equal to `sInf (phiRoots φ)` when `phiRoots φ` is
nonempty and `2` otherwise. -/
noncomputable def rStar (φ : ℝ → ℝ) : ℝ :=
  @ite _ (phiRoots φ).Nonempty (Classical.propDecidable _) (sInf (phiRoots φ)) 2

theorem rStar_of_nonempty {φ : ℝ → ℝ} (h : (phiRoots φ).Nonempty) :
    rStar φ = sInf (phiRoots φ) := by
  rw [rStar, ite_eq_left h]

theorem rStar_of_not_nonempty {φ : ℝ → ℝ} (h : ¬ (phiRoots φ).Nonempty) :
    rStar φ = 2 := by
  rw [rStar, ite_eq_right h]

theorem rStar_eq_two_of_empty {φ : ℝ → ℝ} (h : phiRoots φ = ∅) :
    rStar φ = 2 := by
  refine rStar_of_not_nonempty ?_
  rw [h]
  exact Set.not_nonempty_empty

@[simp]
theorem phiRoots_expInteraction : phiRoots expInteraction = ∅ := by
  ext r
  simp

@[simp]
theorem rStar_expInteraction : rStar expInteraction = 2 :=
  rStar_eq_two_of_empty phiRoots_expInteraction

theorem rStar_le_two (φ : ℝ → ℝ) : rStar φ ≤ 2 := by
  by_cases h : (phiRoots φ).Nonempty
  · rw [rStar_of_nonempty h]
    obtain ⟨r, hr⟩ := h
    have hr' := mem_phiRoots_iff.mp hr
    exact (csInf_le ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩ hr).trans hr'.1.2
  · rw [rStar_of_not_nonempty h]

theorem rStar_le_of_mem_phiRoots {φ : ℝ → ℝ} {r : ℝ} (hr : r ∈ phiRoots φ) :
    rStar φ ≤ r := by
  have hne : (phiRoots φ).Nonempty := ⟨r, hr⟩
  rw [rStar_of_nonempty hne]
  exact csInf_le ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩ hr

theorem phi_pos_of_lt_rStar {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < rStar φ) :
    0 < φ r := by
  have hr₂ : r ≤ 2 := hr.le.trans (rStar_le_two φ)
  have hnonneg : 0 ≤ φ r := hφ.nonneg ⟨hr₀, hr₂⟩
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hmem : r ∈ phiRoots φ := mem_phiRoots_iff.mpr ⟨⟨hr₀, hr₂⟩, hzero.symm⟩
  exact not_le_of_gt hr (rStar_le_of_mem_phiRoots hmem)

/-- On any compact interval `[0, d]` with `0 ≤ d < rStar φ`, an interaction function `φ` is
bounded below by a strictly positive constant `c > 0`. -/
theorem exists_pos_lower_bound_of_lt_rStar {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {d : ℝ} (hd₀ : 0 ≤ d) (hd : d < rStar φ) :
    ∃ c > 0, ∀ r ∈ Icc (0 : ℝ) d, c ≤ φ r := by
  have hd₂ : d ≤ 2 := hd.le.trans (rStar_le_two φ)
  have hcomp : IsCompact (Icc (0 : ℝ) d) := isCompact_Icc
  have hne : (Icc (0 : ℝ) d).Nonempty := nonempty_Icc.mpr hd₀
  have hcont : ContinuousOn φ (Icc (0 : ℝ) d) :=
    hφ.continuousOn.mono (Icc_subset_Icc_right hd₂)
  obtain ⟨r₀, hr₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨φ r₀, phi_pos_of_lt_rStar hφ hr₀.1 (hr₀.2.trans_lt hd), fun r hr ↦ hmin hr⟩

/-- Any interaction function satisfying `IsInteractionFunction` has strictly positive root
threshold `0 < rStar φ`. -/
theorem rStar_pos {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ) :
    0 < rStar φ := by
  by_cases hne : (phiRoots φ).Nonempty
  · rw [rStar_of_nonempty hne]
    have hclosed : IsClosed (phiRoots φ) := by
      rw [show phiRoots φ = Icc 0 2 ∩ φ ⁻¹' {0} from by ext r; simp [mem_phiRoots_iff]]
      exact hφ.continuousOn.preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_singleton
    have hmem := mem_phiRoots_iff.mp
      (hclosed.csInf_mem hne ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩)
    refine lt_of_le_of_ne hmem.1.1 fun hEq ↦ ?_
    have hzero : φ 0 = 0 := hEq ▸ hmem.2
    exact hφ.pos_zero.ne' hzero
  · rw [rStar_of_not_nonempty hne]
    norm_num

/-- A smoothed bounded confidence interaction function of radius `R < 2` satisfies `R < rStar φ`. -/
theorem lt_rStar_of_isSmoothedBoundedConfidence {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ}
    (hφ : IsSmoothedBoundedConfidence φ L_φ R) (hR₂ : R < 2) :
    R < rStar φ := by
  by_cases hne : (phiRoots φ).Nonempty
  · rw [rStar_of_nonempty hne]
    have hclosed : IsClosed (phiRoots φ) := by
      rw [show phiRoots φ = Icc 0 2 ∩ φ ⁻¹' {0} from by ext r; simp [mem_phiRoots_iff]]
      exact hφ.isInteractionFunction.continuousOn.preimage_isClosed_of_isClosed
        isCompact_Icc.isClosed isClosed_singleton
    have hmem := mem_phiRoots_iff.mp
      (hclosed.csInf_mem hne ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩)
    by_contra hle
    rw [not_lt] at hle
    have hone : φ (sInf (phiRoots φ)) = 1 := hφ.eq_one ⟨hmem.1.1, hle⟩
    linarith [hmem.2]
  · rw [rStar_of_not_nonempty hne]
    exact hR₂

/-- For `r > 0`, an opinion vector `x : Fin N → ℝ` is an `r`-chain if every consecutive gap
`|x_{i+1} - x_i|` is strictly less than `r`. -/
def IsRChain {N : ℕ} (r : ℝ) (x : Fin N → ℝ) : Prop :=
  0 < r ∧ ∀ (i : ℕ) (hi : i + 1 < N), |x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩| < r

@[simp]
theorem isRChain_iff {N : ℕ} {r : ℝ} {x : Fin N → ℝ} :
    IsRChain r x ↔
      0 < r ∧ ∀ (i : ℕ) (hi : i + 1 < N), |x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩| < r := by
  rfl

theorem phi_eq_zero_of_gt_rStar {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    (hanti : AntitoneOn φ (Icc (0 : ℝ) 2)) {r : ℝ} (hr : rStar φ < r) (hr₂ : r ≤ 2) :
    φ r = 0 := by
  have hne : (phiRoots φ).Nonempty := by
    by_contra hempty
    rw [rStar_of_not_nonempty hempty] at hr
    linarith
  have hclosed : IsClosed (phiRoots φ) := by
    rw [show phiRoots φ = Icc 0 2 ∩ φ ⁻¹' {0} from by ext s; simp [mem_phiRoots_iff]]
    exact hφ.continuousOn.preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_singleton
  have hmem : rStar φ ∈ phiRoots φ := by
    rw [rStar_of_nonempty hne]
    exact hclosed.csInf_mem hne ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩
  have hmem' := mem_phiRoots_iff.mp hmem
  have hr₀ : 0 ≤ r := hmem'.1.1.trans hr.le
  exact le_antisymm
    ((hanti hmem'.1 ⟨hr₀, hr₂⟩ hr.le).trans_eq hmem'.2)
    (hφ.nonneg ⟨hr₀, hr₂⟩)

/-- If `φ` is antitone on `[0, 2]` and the ordered initial profile `x 0` has a consecutive gap
`|x_{i+1}(0) - x_i(0)| > rStar φ`, then the population never reaches consensus. -/
theorem not_reachesConsensus_of_gap_gt_rStar {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hanti : AntitoneOn φ (Icc (0 : ℝ) 2))
    (hsol : IsControlledODESolution φ f u x w) (hord : IsOrderedOpinion (x 0))
    {i : ℕ} (hi : i + 1 < N)
    (hgap : rStar φ < |x 0 ⟨i + 1, hi⟩ - x 0 ⟨i, Nat.lt_of_succ_lt hi⟩|) :
    ¬ ReachesConsensus x := by
  have hord' : Monotone (x 0) := isOrderedOpinion_iff.mp hord
  set i₀ : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  set i₁ : Fin N := ⟨i + 1, hi⟩
  have hi₀₁ : i₀ ≤ i₁ := Fin.le_iff_val_le_val.mpr (Nat.le_succ i)
  have hord₀₁ : x 0 i₀ ≤ x 0 i₁ := hord' hi₀₁
  rw [abs_of_nonneg (sub_nonneg.mpr hord₀₁)] at hgap
  set δ : ℝ := (x 0 i₁ - x 0 i₀ - rStar φ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsep : ∀ t ≥ 0, (∀ j : Fin N, j ≤ i₀ → x t j ≤ x 0 i₀) ∧
      (∀ j : Fin N, i₁ ≤ j → x 0 i₁ ≤ x t j) := by
    intro t ht
    let ι := {j : Fin N // j ≤ i₀} ⊕ {j : Fin N // i₁ ≤ j}
    let g : ι → ℝ → ℝ := fun k s ↦
      match k with
      | Sum.inl j => x s j.1 - x 0 i₀
      | Sum.inr j => x 0 i₁ - x s j.1
    have hbar := finite_barrier_le_zero (ι := ι) (g := g) (t₁ := 0) (T := t) (δ := δ) hδ
      (fun k ↦ by
        cases k with
        | inl j => exact ((hsol.cont_x j.1).mono Icc_subset_Ici_self).sub continuousOn_const
        | inr j => exact continuousOn_const.sub ((hsol.cont_x j.1).mono Icc_subset_Ici_self))
      (fun k ↦ by
        cases k with
        | inl j => exact sub_nonpos.mpr (hord' j.2)
        | inr j => exact sub_nonpos.mpr (hord' j.2))
      (fun τ hτ k _ hmax hlt_δ ↦ by
        have hτ₀ : 0 ≤ τ := hτ.1.le
        have hwt := hsol.valid_w τ hτ₀
        have hxt := isBoundedOpinion_iff.mp (hsol.valid_x τ hτ₀)
        cases k with
        | inl j₀ =>
          have hj_le : ∀ j : Fin N, j ≤ i₀ → x τ j ≤ x τ j₀.1 := fun j hj ↦ by
            have := hmax (Sum.inl ⟨j, hj⟩); dsimp [g] at this; linarith
          have hj_ge : ∀ j : Fin N, i₁ ≤ j → rStar φ < x τ j - x τ j₀.1 := fun j hj ↦ by
            have h1 := hlt_δ (Sum.inl j₀)
            have h2 := hlt_δ (Sum.inr ⟨j, hj⟩)
            dsimp [g, δ] at h1 h2; linarith
          have hdrift : opinionDrift φ (w τ) (x τ) j₀.1 ≤ 0 := by
            rw [opinionDrift_apply]
            refine mul_nonpos_of_nonneg_of_nonpos
              (one_div_nonneg.mpr (hwt.inDegree_pos j₀.1).le) (Finset.sum_nonpos fun j _ ↦ ?_)
            by_cases hj : j ≤ i₀
            · have hdist : |x τ j - x τ j₀.1| ∈ Icc (0 : ℝ) 2 :=
                ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hxt j).1, (hxt j₀.1).2],
                  by linarith [(hxt j).2, (hxt j₀.1).1]⟩⟩
              exact mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (hwt.nonneg j₀.1 j) (hφ.nonneg hdist))
                (sub_nonpos.mpr (hj_le j hj))
            · have hj₁ : i₁ ≤ j := Fin.le_iff_val_le_val.mpr
                (Nat.succ_le_of_lt (lt_of_not_ge fun hle : j.val ≤ i ↦
                  hj (Fin.le_iff_val_le_val.mpr hle)))
              have hsep_j : rStar φ < |x τ j - x τ j₀.1| := by
                have h1 := hj_ge j hj₁
                rw [abs_of_pos (by linarith [rStar_pos hφ])]; exact h1
              have hdist₂ : |x τ j - x τ j₀.1| ≤ 2 :=
                abs_le.mpr ⟨by linarith [(hxt j).1, (hxt j₀.1).2],
                  by linarith [(hxt j).2, (hxt j₀.1).1]⟩
              rw [phi_eq_zero_of_gt_rStar hφ hanti hsep_j hdist₂]; simp
          refine ⟨opinionDrift φ (w τ) (x τ) j₀.1, hdrift, ?_⟩
          simpa [g] using ((hsol.deriv_x τ hτ₀ j₀.1).mono Icc_subset_Ici_self).sub_const (x 0 i₀)
        | inr j₁ =>
          have hj_ge : ∀ j : Fin N, i₁ ≤ j → x τ j₁.1 ≤ x τ j := fun j hj ↦ by
            have := hmax (Sum.inr ⟨j, hj⟩); dsimp [g] at this; linarith
          have hj_le : ∀ j : Fin N, j ≤ i₀ → rStar φ < x τ j₁.1 - x τ j := fun j hj ↦ by
            have h1 := hlt_δ (Sum.inl ⟨j, hj⟩)
            have h2 := hlt_δ (Sum.inr j₁)
            dsimp [g, δ] at h1 h2; linarith
          have hdrift : 0 ≤ opinionDrift φ (w τ) (x τ) j₁.1 := by
            rw [opinionDrift_apply]
            refine mul_nonneg (one_div_nonneg.mpr (hwt.inDegree_pos j₁.1).le)
              (Finset.sum_nonneg fun j _ ↦ ?_)
            by_cases hj : j ≤ i₀
            · have hsep_j : rStar φ < |x τ j - x τ j₁.1| := by
                have h1 := hj_le j hj
                rw [abs_sub_comm, abs_of_pos (by linarith [rStar_pos hφ])]; exact h1
              have hdist₂ : |x τ j - x τ j₁.1| ≤ 2 :=
                abs_le.mpr ⟨by linarith [(hxt j).1, (hxt j₁.1).2],
                  by linarith [(hxt j).2, (hxt j₁.1).1]⟩
              rw [phi_eq_zero_of_gt_rStar hφ hanti hsep_j hdist₂]; simp
            · have hj₁ : i₁ ≤ j := Fin.le_iff_val_le_val.mpr
                (Nat.succ_le_of_lt (lt_of_not_ge fun hle : j.val ≤ i ↦
                  hj (Fin.le_iff_val_le_val.mpr hle)))
              have hdist : |x τ j - x τ j₁.1| ∈ Icc (0 : ℝ) 2 :=
                ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hxt j).1, (hxt j₁.1).2],
                  by linarith [(hxt j).2, (hxt j₁.1).1]⟩⟩
              exact mul_nonneg
                (mul_nonneg (hwt.nonneg j₁.1 j) (hφ.nonneg hdist))
                (sub_nonneg.mpr (hj_ge j hj₁))
          refine ⟨-opinionDrift φ (w τ) (x τ) j₁.1, neg_nonpos.mpr hdrift, ?_⟩
          simpa [g] using ((hsol.deriv_x τ hτ₀ j₁.1).mono Icc_subset_Ici_self).const_sub (x 0 i₁))
      t ⟨ht, le_rfl⟩
    exact ⟨fun j hj ↦ by have := hbar (Sum.inl ⟨j, hj⟩); dsimp [g] at this; linarith,
      fun j hj ↦ by have := hbar (Sum.inr ⟨j, hj⟩); dsimp [g] at this; linarith⟩
  intro hcons
  obtain ⟨c, hc⟩ := reachesConsensus_iff.mp hcons
  have hdiff_lim : Tendsto (fun t ↦ x t i₁ - x t i₀) atTop (𝓝 0) := by
    simpa only [sub_self] using (hc i₁).sub (hc i₀)
  have hdiff_ge : ∀ᶠ t in atTop, x 0 i₁ - x 0 i₀ ≤ x t i₁ - x t i₀ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [(hsep t ht).1 i₀ le_rfl, (hsep t ht).2 i₁ le_rfl]
  have hle_zero : x 0 i₁ - x 0 i₀ ≤ 0 := ge_of_tendsto hdiff_lim hdiff_ge
  linarith [rStar_pos hφ]

/-- Standing admissibility conditions on ordered initial opinions `x₀ ∈ [-1, 1]^N` and consensus
target `x^*`: `x^* ∈ [vecMin x₀, vecMax x₀]` and `x₀` is an `rStar φ`-chain. -/
def IsAdmissibleInitial {N : ℕ} (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) (x_star : ℝ) : Prop :=
  IsBoundedOpinion x₀ ∧
    IsOrderedOpinion x₀ ∧
    x_star ∈ Icc (vecMin x₀) (vecMax x₀) ∧
    IsRChain (rStar φ) x₀

@[simp]
theorem isAdmissibleInitial_iff {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ} {x_star : ℝ} :
    IsAdmissibleInitial φ x₀ x_star ↔
      IsBoundedOpinion x₀ ∧
        IsOrderedOpinion x₀ ∧
        x_star ∈ Icc (vecMin x₀) (vecMax x₀) ∧
        IsRChain (rStar φ) x₀ := by rfl

end Papers.arxiv_2404_09849
