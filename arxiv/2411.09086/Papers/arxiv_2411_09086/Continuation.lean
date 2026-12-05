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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2411_09086.CompositeWave
public import Papers.arxiv_2411_09086.WaveBookkeeping
public import Papers.arxiv_2411_09086.WeakStar

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Continuation of the Modified Front Tracking Scheme

Piecewise-constant modified front tracking (mFT) realizations across interaction times, spatial
total-variation and time-derivative measure bounds, and weak* regularity space $\mathcal{Z}$
membership (`\label{thm:hatU}`, `\eqref{VMbd}`, `\eqref{space}`) from Section 6 of Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms. The
uniform $\alpha$-ray condition, backward light-cone triangle $D_\Delta$
(`\eqref{Ddel}`), non-accumulation, and contrapositive blowup
characterization reside in
`Papers/arxiv_2411_09086/AlphaRayContinuation.lean`.

## Main declarations

* Piecewise-constant mFT realization and time stepping: `waveSeqRealization`, `waveSeqLevels`,
  `IsChainedWaveSequence`, `waveSeqRealization_eq_piecewiseFromLevels`,
  `eVariationOn_waveSeqRealization_le`, `boundedVariationOn_waveSeqRealization`,
  `vectorMeasure_waveSeqRealization`, `boundedVariationOn_comp_waveSeqRealization`,
  `IsMFTTimeSequence`, `mftIntervalIndex`, `mftApprox`, `mftApprox_eq_of_mem_Ico`,
  `waveSeqRealization_ae_eq_of_point_riemann_step`.
* Regularity, interval-glued Gelfand time derivatives, and measure bounds:
  `waveSeqTimeDeriv`, `hasGelfandTimeDeriv_waveSeqRealization`, `waveSeqTimeDeriv_variation_le`,
  `hasGelfandTimeDeriv_mftApprox`, `hasGelfandTimeDeriv_comp_mftApprox`,
  `mftApprox_memBVWeakStarSpace_spatial`, `mftApprox_memBVWeakStarSpace`.

## Source correspondence

* Piecewise-constant mFT realization (`\eqref{Uhat}`) and interaction times (`\eqref{times}`):
  `waveSeqRealization`, `IsMFTTimeSequence`, `mftApprox`,
  `waveSeqRealization_ae_eq_of_point_riemann_step`.
* Regularity, measure-derivative bound (`\eqref{VMbd}`), and $\mathcal{Z}$ membership:
  `waveSeqTimeDeriv`, `hasGelfandTimeDeriv_waveSeqRealization`,
  `waveSeqTimeDeriv_variation_le`, `hasGelfandTimeDeriv_mftApprox`,
  `hasGelfandTimeDeriv_comp_mftApprox`, `mftApprox_memBVWeakStarSpace`.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Piecewise-Constant mFT Realization and Interaction-Time Stepping -/

section WaveSeqRealization

variable {N : ℕ}

/-- Piecewise-constant spatial realization
$U^\varepsilon(t, x) := u_0 + \sum_{j=1}^n (u_j - u_{j-1})\,H(x - x_j^p(t))$
of a wave sequence $\Gamma$ at time $t$ with leftmost state $u_0$. -/
noncomputable def waveSeqRealization (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  piecewiseStepSum uLeft (fun j : Fin Γ.count ↦ (Γ.waves j).pos t)
    (fun j : Fin Γ.count ↦ (Γ.waves j).rightLevel - (Γ.waves j).leftLevel) x

theorem waveSeqRealization_def (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (t x : ℝ) :
    waveSeqRealization uLeft Γ t x =
      uLeft + ∑ j : Fin Γ.count,
        heavisideMidpoint (x - (Γ.waves j).pos t) •
          ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) := by
  rw [waveSeqRealization, piecewiseStepSum_def]

theorem isBVMidpointNormalized_waveSeqRealization (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (t : ℝ) :
    IsBVMidpointNormalized (waveSeqRealization uLeft Γ t) :=
  isBVMidpointNormalized_piecewiseStepSum uLeft _ _

theorem eVariationOn_waveSeqRealization_le (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (t : ℝ) :
    eVariationOn (waveSeqRealization uLeft Γ t) Set.univ ≤
      ∑ j : Fin Γ.count, ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ₑ :=
  eVariationOn_piecewiseStepSum_le uLeft _ _

theorem boundedVariationOn_waveSeqRealization (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (t : ℝ) :
    BoundedVariationOn (waveSeqRealization uLeft Γ t) Set.univ :=
  boundedVariationOn_piecewiseStepSum uLeft _ _

theorem vectorMeasure_waveSeqRealization (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (t : ℝ) :
    (boundedVariationOn_waveSeqRealization uLeft Γ t).vectorMeasure =
      ∑ j : Fin Γ.count,
        VectorMeasure.dirac ((Γ.waves j).pos t)
          ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) :=
  vectorMeasure_piecewiseStepSum uLeft _ _

/-- Ordered state levels $u_0, u_1, \dots, u_n$ extracted from `uLeft` and `Γ`. -/
def waveSeqLevels (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (k : Fin (Γ.count + 1)) : EuclideanSpace ℝ (Fin N) :=
  if hk : k.val = 0 then uLeft
  else (Γ.waves ⟨k.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hk)
    (Nat.add_comm Γ.count 1 ▸ k.isLt)⟩).rightLevel

@[simp]
theorem waveSeqLevels_zero (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) :
    waveSeqLevels uLeft Γ 0 = uLeft := by simp [waveSeqLevels]

@[simp]
theorem waveSeqLevels_succ (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (j : Fin Γ.count) :
    waveSeqLevels uLeft Γ j.succ = (Γ.waves j).rightLevel := by simp [waveSeqLevels]

/-- Predicate expressing that adjacent front levels in `Γ` chain continuously from `uLeft`. -/
def IsChainedWaveSequence (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) : Prop :=
  (∀ h0 : 0 < Γ.count, (Γ.waves ⟨0, h0⟩).leftLevel = uLeft) ∧
  ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
    (Γ.waves j).rightLevel = (Γ.waves ⟨j.val + 1, hj⟩).leftLevel

theorem isChainedWaveSequence_def (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) :
    IsChainedWaveSequence uLeft Γ ↔
      (∀ h0 : 0 < Γ.count, (Γ.waves ⟨0, h0⟩).leftLevel = uLeft) ∧
      ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
        (Γ.waves j).rightLevel = (Γ.waves ⟨j.val + 1, hj⟩).leftLevel := by
  rw [IsChainedWaveSequence]

theorem IsChainedWaveSequence.leftLevel_eq {uLeft : EuclideanSpace ℝ (Fin N)}
    {Γ : WaveSequence N} (hchain : IsChainedWaveSequence uLeft Γ) (j : Fin Γ.count) :
    (Γ.waves j).leftLevel = waveSeqLevels uLeft Γ j.castSucc := by
  by_cases hj0 : j.val = 0
  · have hpos : 0 < Γ.count := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hj_eq : j = ⟨0, hpos⟩ := Fin.ext hj0
    have hcast : j.castSucc = 0 := Fin.ext (by simp [hj0])
    rw [hcast, waveSeqLevels_zero, hj_eq, hchain.1 hpos]
  · have hcast : (j.castSucc : Fin (Γ.count + 1)).val ≠ 0 := by simp [hj0]
    rw [waveSeqLevels, dite_eq_right hcast]
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hprev_lt : j.val - 1 + 1 < Γ.count := by
      rw [Nat.sub_add_cancel hj_pos]; exact j.isLt
    have hprev := hchain.2 ⟨j.val - 1, Nat.lt_trans (Nat.sub_lt hj_pos Nat.one_pos) j.isLt⟩
      hprev_lt
    have hidx : (⟨j.val - 1 + 1, hprev_lt⟩ : Fin Γ.count) = j :=
      Fin.ext (Nat.sub_add_cancel hj_pos)
    rw [hidx] at hprev
    exact hprev.symm

/-- When adjacent levels chain from `uLeft`, `waveSeqRealization` agrees with
`piecewiseFromLevels (waveSeqLevels uLeft Γ)`. -/
theorem waveSeqRealization_eq_piecewiseFromLevels {uLeft : EuclideanSpace ℝ (Fin N)}
    {Γ : WaveSequence N} (hchain : IsChainedWaveSequence uLeft Γ) (t : ℝ) :
    waveSeqRealization uLeft Γ t =
      piecewiseFromLevels (waveSeqLevels uLeft Γ) (fun j : Fin Γ.count ↦ (Γ.waves j).pos t) := by
  refine funext fun x ↦ ?_
  rw [waveSeqRealization_def, piecewiseFromLevels_def, waveSeqLevels_zero]
  refine congrArg (uLeft + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [waveSeqLevels_succ, hchain.leftLevel_eq j]

private lemma card_filter_fin_lt {m n : ℕ} (hn : n ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.val < n).card = n := by
  have heq : (Finset.univ.filter fun j : Fin m ↦ j.val < n) =
      (Finset.range n).attach.image fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hn⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ ↦ hja ▸ ha⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ hsub ↦ Subtype.ext (congrArg Fin.val hsub)]
  simp

private lemma monotone_partition_btwn {m : ℕ} (ξ : Fin m → ℝ) (hmono : Monotone ξ)
    {x : ℝ} (hx : x ∉ Set.range ξ) :
    ∃ k : Fin (m + 1), (∀ i : Fin m, i.val < k.val → ξ i < x) ∧
      (∀ i : Fin m, k.val ≤ i.val → x < ξ i) := by
  classical
  let s := Finset.univ.filter fun j : Fin m ↦ ξ j < x
  refine ⟨⟨s.card, Nat.lt_succ_of_le ((Finset.card_le_univ s).trans (by simp))⟩, ?_, ?_⟩
  · intro i hi; by_contra hnot
    have hsub : s ⊆ Finset.univ.filter fun j : Fin m ↦ j.val < i.val := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩; by_contra hji
      linarith [hmono (Fin.le_def.mpr (not_lt.mp hji)), (Finset.mem_filter.mp hj).2, not_lt.mp hnot]
    have hc := (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt i.isLt.le)
    change i.val < s.card at hi; omega
  · intro i hi; by_contra hnot
    have hlt : ξ i < x := lt_of_le_of_ne (not_lt.mp hnot) fun hmem ↦ hx ⟨i, hmem⟩
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val < i.val + 1) ⊆ s := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (hmono (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))).trans_lt hlt⟩
    have hc := (card_filter_fin_lt i.isLt) ▸ Finset.card_le_card hsub
    change s.card ≤ i.val at hi; omega

private lemma comp_waveSeqRealization_eq_off_range
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {uLeft : EuclideanSpace ℝ (Fin N)} {Γ : WaveSequence N}
    (hchain : IsChainedWaveSequence uLeft Γ) {t : ℝ}
    (hmono : Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos t)
    {x : ℝ} (hx : x ∉ Set.range fun j : Fin Γ.count ↦ (Γ.waves j).pos t) :
    F (waveSeqRealization uLeft Γ t x) =
      piecewiseFromLevels (F ∘ waveSeqLevels uLeft Γ)
        (fun j : Fin Γ.count ↦ (Γ.waves j).pos t) x := by
  obtain ⟨k, hlo, hhi⟩ := monotone_partition_btwn _ hmono hx
  rw [waveSeqRealization_eq_piecewiseFromLevels hchain t,
    piecewiseFromLevels_of_btwn (waveSeqLevels uLeft Γ) hlo hhi,
    piecewiseFromLevels_of_btwn (F ∘ waveSeqLevels uLeft Γ) hlo hhi, Function.comp_apply]

private lemma eVariationOn_vanishing_off_range {m : ℕ} (ξ : Fin m → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin N)) (hsupp : ∀ x, x ∉ Set.range ξ → h x = 0) :
    eVariationOn h Set.univ ≤ 2 * ∑ j : Fin m, ‖h (ξ j)‖ₑ := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]; refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
  have hbd : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ n) →
      ∑ r ∈ s, ‖h (u r)‖ₑ ≤ ∑ j : Fin m, ‖h (ξ j)‖ₑ := fun s hs ↦ by
    classical
    let s' := s.filter fun r ↦ u r ∈ Set.range ξ
    have hf : ∑ r ∈ s, ‖h (u r)‖ₑ = ∑ r ∈ s', ‖h (u r)‖ₑ := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ ↦ by
        by_cases hr : u r ∈ Set.range ξ <;> simp [hr, hsupp _]
    rw [hf, ← Finset.sum_image (f := fun y ↦ ‖h y‖ₑ)
      (hu_mono.injOn.mono fun r hr ↦ hs r (Finset.mem_filter.mp hr).1)]
    refine (Finset.sum_le_sum_of_subset fun y hy ↦ ?_).trans
      (Finset.sum_image_le_of_nonneg fun _ _ ↦ bot_le)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj⟩ :=
      (Finset.mem_filter.mp hr).2; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have h1 : ∑ r ∈ Finset.range n, ‖h (u (r + 1))‖ₑ ≤ ∑ j : Fin m, ‖h (ξ j)‖ₑ := by
    rw [← Finset.sum_image (f := fun r ↦ ‖h (u r)‖ₑ) fun _ _ _ _ hsub ↦ Nat.succ.inj hsub]
    exact hbd _ fun r hr ↦ by
      obtain ⟨j, hj, rfl⟩ :=
        Finset.mem_image.mp hr; exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  calc ∑ r ∈ Finset.range n, edist (h (u (r + 1))) (h (u r))
    _ ≤ (∑ r ∈ Finset.range n, ‖h (u (r + 1))‖ₑ) + ∑ r ∈ Finset.range n, ‖h (u r)‖ₑ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ ↦ by rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
    _ ≤ (∑ j : Fin m, ‖h (ξ j)‖ₑ) + ∑ j : Fin m, ‖h (ξ j)‖ₑ :=
        add_le_add h1 (hbd (Finset.range n) fun r hr ↦ (Finset.mem_range.mp hr).le)
    _ = 2 * ∑ j : Fin m, ‖h (ξ j)‖ₑ := (two_mul _).symm

/-- Composition $F \circ U^\varepsilon(t, \cdot)$ has bounded variation on $\mathbb{R}$ whenever
adjacent levels chain from `uLeft` and front positions are monotone. -/
theorem boundedVariationOn_comp_waveSeqRealization
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {uLeft : EuclideanSpace ℝ (Fin N)} {Γ : WaveSequence N}
    (hchain : IsChainedWaveSequence uLeft Γ) {t : ℝ}
    (hmono : Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos t) :
    BoundedVariationOn (F ∘ waveSeqRealization uLeft Γ t) Set.univ := by
  let ξ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).pos t
  let g := piecewiseFromLevels (F ∘ waveSeqLevels uLeft Γ) ξ
  let h := F ∘ waveSeqRealization uLeft Γ t - g
  have hbv_h : BoundedVariationOn h Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)).ne
      (eVariationOn_vanishing_off_range ξ h fun x hx ↦ by
        dsimp only [h, g, Pi.sub_apply, Function.comp_apply]
        rw [comp_waveSeqRealization_eq_off_range F hchain hmono hx, sub_self])
  have hbv_g : BoundedVariationOn g Set.univ := by
    have hg_eq : g = piecewiseStepSum ((F ∘ waveSeqLevels uLeft Γ) 0) ξ
        (fun j ↦ (F ∘ waveSeqLevels uLeft Γ) j.succ - (F ∘ waveSeqLevels uLeft Γ) j.castSucc) :=
      funext fun x ↦ by
        dsimp only [g]
        rw [piecewiseFromLevels_def, piecewiseStepSum_def]
    rw [hg_eq]; exact boundedVariationOn_piecewiseStepSum _ _ _
  exact (show F ∘ waveSeqRealization uLeft Γ t = h + g by ext x; simp [h]) ▸ hbv_h.add hbv_g

/-- Predicate characterizing an mFT interaction-time sequence $0 = t_0 < t_1 \le t_2 \le \dots$. -/
def IsMFTTimeSequence (t : ℕ → ℝ) : Prop := t 0 = 0 ∧ 0 < t 1 ∧ Monotone t

theorem isMFTTimeSequence_def (t : ℕ → ℝ) :
    IsMFTTimeSequence t ↔ t 0 = 0 ∧ 0 < t 1 ∧ Monotone t := by
  rw [IsMFTTimeSequence]

theorem IsMFTTimeSequence.pos_of_ne_zero {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    {i : ℕ} (hi : i ≠ 0) : 0 < t i :=
  lt_of_lt_of_le ht.2.1 (ht.2.2 (Nat.one_le_iff_ne_zero.mpr hi))

theorem IsMFTTimeSequence.exists_mem_Ico {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (i : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsi : s < t (i + 1)) :
    ∃ k ≤ i, t k ≤ s ∧ s < t (k + 1) := by
  induction i with
  | zero => exact ⟨0, le_rfl, ht.1 ▸ hs0, hsi⟩
  | succ i ih =>
    by_cases hlt : s < t (i + 1)
    · obtain ⟨k, hki, hk1, hk2⟩ := ih hlt; exact ⟨k, hki.trans (Nat.le_succ i), hk1, hk2⟩
    · exact ⟨i + 1, le_rfl, not_lt.mp hlt, hsi⟩

/-- Interval index $i$ with $t_i \le s < t_{i+1}$ (defaulting to $0$ outside $[0, t_\infty)$). -/
noncomputable def mftIntervalIndex (t : ℕ → ℝ) (s : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, t i ≤ s ∧ s < t (i + 1) then h.choose else 0

theorem mftIntervalIndex_eq_of_mem_Ico {t : ℕ → ℝ} (ht : Monotone t) {i : ℕ} {s : ℝ}
    (hs1 : t i ≤ s) (hs2 : s < t (i + 1)) : mftIntervalIndex t s = i := by
  classical
  have hex : ∃ k : ℕ, t k ≤ s ∧ s < t (k + 1) := ⟨i, hs1, hs2⟩
  have hdef : mftIntervalIndex t s =
      if h : ∃ k : ℕ, t k ≤ s ∧ s < t (k + 1) then h.choose else 0 := rfl
  rw [hdef, dite_eq_left hex]
  obtain ⟨hk1, hk2⟩ := hex.choose_spec
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [ht (Nat.succ_le_of_lt hlt)]
  · linarith [ht (Nat.succ_le_of_lt hgt)]

/-- Time-dependent piecewise-constant mFT approximation $U^\varepsilon(s, x)$ generated by the
interaction-time sequence $t_i$ and post-interaction wave sequences $\Gamma^{t_i+}$. -/
noncomputable def mftApprox (uLeft : EuclideanSpace ℝ (Fin N)) (t : ℕ → ℝ)
    (Γ : ℕ → WaveSequence N) (s x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  waveSeqRealization uLeft (Γ (mftIntervalIndex t s)) s x

theorem mftApprox_def (uLeft : EuclideanSpace ℝ (Fin N)) (t : ℕ → ℝ)
    (Γ : ℕ → WaveSequence N) (s x : ℝ) :
    mftApprox uLeft t Γ s x = waveSeqRealization uLeft (Γ (mftIntervalIndex t s)) s x := by
  rw [mftApprox]

theorem mftApprox_eq_of_mem_Ico (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : Monotone t)
    (Γ : ℕ → WaveSequence N) {i : ℕ} {s : ℝ} (hs1 : t i ≤ s) (hs2 : s < t (i + 1)) (x : ℝ) :
    mftApprox uLeft t Γ s x = waveSeqRealization uLeft (Γ i) s x := by
  rw [mftApprox_def, mftIntervalIndex_eq_of_mem_Ico ht hs1 hs2]

/-- Local Riemann conservation across a single interaction point $(x_*, t_*)$. -/
theorem waveSeqRealization_ae_eq_of_point_riemann_step (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ₁ Γ₂ : WaveSequence N) (hchain₁ : IsChainedWaveSequence uLeft Γ₁)
    (hchain₂ : IsChainedWaveSequence uLeft Γ₂)
    (hright : waveSeqLevels uLeft Γ₁ (Fin.last Γ₁.count) =
      waveSeqLevels uLeft Γ₂ (Fin.last Γ₂.count))
    (tStar xStar : ℝ)
    (hloc₁ : ∀ j : Fin Γ₁.count, (Γ₁.waves j).pos tStar = xStar)
    (hloc₂ : ∀ j : Fin Γ₂.count, (Γ₂.waves j).pos tStar = xStar) :
    (fun x ↦ waveSeqRealization uLeft Γ₁ tStar x) =ᵐ[volume]
      (fun x ↦ waveSeqRealization uLeft Γ₂ tStar x) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton xStar)] with x _
  have hsum_levels : ∀ (Γ : WaveSequence N), IsChainedWaveSequence uLeft Γ →
      uLeft + ∑ j : Fin Γ.count, ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) =
        waveSeqLevels uLeft Γ (Fin.last Γ.count) := by
    intro Γ hch
    have hrec : ∀ m (hm : m ≤ Γ.count),
        uLeft + ∑ j : Fin Γ.count,
          (if j.val < m then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0) =
          waveSeqLevels uLeft Γ ⟨m, Nat.lt_succ_of_le hm⟩ := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; let j₀ : Fin Γ.count := ⟨m, hm⟩
        have hsplit := (Finset.add_sum_erase (s := Finset.univ)
          (f := fun j : Fin Γ.count ↦
            if j.val < m + 1 then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0)
          (Finset.mem_univ j₀)).symm
        have hsplit0 := (Finset.add_sum_erase (s := Finset.univ)
          (f := fun j : Fin Γ.count ↦
            if j.val < m then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0)
          (Finset.mem_univ j₀)).symm
        have hrest : ∑ j ∈ Finset.univ.erase j₀,
            (if j.val < m + 1 then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0) =
            ∑ j ∈ Finset.univ.erase j₀,
              (if j.val < m then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hne : j.val ≠ m := fun hsub ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hsub)
            simp [show j.val < m + 1 ↔ j.val < m by omega]
        have h0 : ∑ j : Fin Γ.count,
            (if j.val < m then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0) =
            ∑ j ∈ Finset.univ.erase j₀,
              (if j.val < m then ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0) := by
          rw [hsplit0]; simp [j₀]
        have hj0_val : (if j₀.val < m + 1 then ((Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel)
            else 0) = (Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel := by simp [j₀]
        have hcast_eq : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (Γ.count + 1)) =
            j₀.castSucc := Fin.ext rfl
        have hsucc_eq : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (Γ.count + 1)) =
            j₀.succ := Fin.ext rfl
        rw [hsplit, hrest, ← h0, hj0_val,
          add_comm ((Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel), ← add_assoc,
          ih (Nat.le_of_succ_le hm), hcast_eq, ← hch.leftLevel_eq j₀, add_sub_cancel, hsucc_eq,
          waveSeqLevels_succ]
    have hlast : (⟨Γ.count, Nat.lt_succ_self Γ.count⟩ : Fin (Γ.count + 1)) =
        Fin.last Γ.count := Fin.ext rfl
    rw [← hlast]
    simpa using hrec Γ.count le_rfl
  rw [waveSeqRealization_def, waveSeqRealization_def]
  simp_rw [hloc₁, hloc₂, ← Finset.smul_sum]
  rw [eq_sub_of_add_eq' (hsum_levels Γ₁ hchain₁), eq_sub_of_add_eq' (hsum_levels Γ₂ hchain₂),
    hright]

end WaveSeqRealization

/-! ### 2. BV/Measure Bounds and Weak* Space Membership -/

section RegularityAndWeakStar

variable {N : ℕ}

/-- Instantaneous Gelfand time-derivative measure
$(U^\varepsilon)'(t, \cdot) = -\sum_{j=1}^n s_j\,[u]_j\,\delta_{x_j^p(t)}$
of a wave sequence $\Gamma$. -/
noncomputable def waveSeqTimeDeriv (Γ : WaveSequence N) (t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ j : Fin Γ.count,
    VectorMeasure.dirac ((Γ.waves j).pos t)
      (-((Γ.waves j).speed) • ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel))

theorem waveSeqTimeDeriv_def (Γ : WaveSequence N) (t : ℝ) :
    waveSeqTimeDeriv Γ t =
      ∑ j : Fin Γ.count,
        VectorMeasure.dirac ((Γ.waves j).pos t)
          (-((Γ.waves j).speed) • ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)) := by
  rw [waveSeqTimeDeriv]

theorem waveSeq_variation_lt_top (Γ : WaveSequence N) : ENNReal.ofReal Γ.variation < ⊤ :=
  ENNReal.ofReal_lt_top

theorem waveSeq_variation_bound_of_step_bound (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (t : ℝ) {C : ℝ}
    (hstep : ∀ j : Fin Γ.count,
      ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ C * |(Γ.waves j).strength|) :
    (∑ j : Fin Γ.count, ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖) ≤ C * Γ.variation ∧
    (eVariationOn (waveSeqRealization uLeft Γ t) Set.univ).toReal ≤ C * Γ.variation := by
  have hsum : (∑ j : Fin Γ.count, ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖) ≤
      C * Γ.variation := by
    rw [WaveSequence.variation_def, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hstep j
  refine ⟨hsum, ?_⟩
  have hfin : (∑ j : Fin Γ.count, ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ₑ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
  have hle := ENNReal.toReal_mono hfin (eVariationOn_waveSeqRealization_le uLeft Γ t)
  rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top] at hle
  simpa only [toReal_eNorm] using hle.trans hsum

private lemma abs_heavisideMidpoint_le_one (y : ℝ) : |heavisideMidpoint y| ≤ 1 := by
  rcases lt_trichotomy y 0 with h | h | h
  · simp [heavisideMidpoint_of_neg h]
  · norm_num [h, heavisideMidpoint_zero]
  · simp [heavisideMidpoint_of_pos h]

private lemma variation_finset_sum_le' {ι : Type*} (s : Finset ι)
    (μ : ι → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N))) (A : Set ℝ) :
    (∑ i ∈ s, μ i).variation A ≤ ∑ i ∈ s, (μ i).variation A := by
  have hsum : ∀ t : Finset ι, (∑ i ∈ t, (μ i).variation) A = ∑ i ∈ t, (μ i).variation A := by
    classical
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
        Pi.add_apply, ih]
  exact (VectorMeasure.variation_finsetSum_le s μ A).trans_eq (hsum s)

private lemma variation_dirac_univ (a : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    (VectorMeasure.dirac a v).variation Set.univ = ‖v‖ₑ := by
  rw [VectorMeasure.variation_dirac, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ a), mul_one]

private lemma integrable_heaviside_inner_prod {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ ⟪heavisideMidpoint (x - c) • v, φ x⟫) volume := by
  refine ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul ‖v‖).mono'
    (((monotone_heavisideMidpoint.measurable.comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable.smul_const _).inner
      hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have hn : ‖heavisideMidpoint (x - c) • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_heavisideMidpoint_le_one _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- On an inter-interaction open interval $(t_a, t_b)$, `waveSeqTimeDeriv Γ` is the Gelfand time
derivative of `waveSeqRealization uLeft Γ`. -/
theorem hasGelfandTimeDeriv_waveSeqRealization {t_a t_b : ℝ}
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) :
    HasGelfandTimeDeriv (waveSeqRealization uLeft Γ) (Ioo t_a t_b) (waveSeqTimeDeriv Γ) := by
  have hpos_eq : ∀ j : Fin Γ.count, (fun s ↦ (Γ.waves j).pos s) =
      fun s ↦ (Γ.waves j).centerPos + (Γ.waves j).speed * (s - (Γ.waves j).centerTime) :=
    fun j ↦ funext fun s ↦ WaveFront.pos_apply _ s
  have hpos_diff : ∀ j : Fin Γ.count, ∀ t, DifferentiableAt ℝ (fun s ↦ (Γ.waves j).pos s) t :=
    fun j t ↦ by rw [hpos_eq j]; fun_prop
  have hpos_deriv : ∀ j : Fin Γ.count, ∀ t,
      deriv (fun s ↦ (Γ.waves j).pos s) t = (Γ.waves j).speed := fun j t ↦ by
    have hd : HasDerivAt
        (fun s ↦ (Γ.waves j).centerPos + (Γ.waves j).speed * (s - (Γ.waves j).centerTime))
        ((Γ.waves j).speed * 1) t :=
      (((hasDerivAt_id t).sub_const _).const_mul _).const_add _
    rw [hpos_eq j, hd.deriv, mul_one]
  let M : ℝ≥0 := ∑ j : Fin Γ.count, ‖(Γ.waves j).speed‖₊ *
    ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖₊
  refine ⟨⟨M, fun t _ ↦ ?_⟩, fun φ hφ hcφ t₁ _ t₂ _ ht12 ↦ ?_⟩
  · calc (waveSeqTimeDeriv Γ t).variation Set.univ
      _ ≤ ∑ j : Fin Γ.count,
            ‖-((Γ.waves j).speed) • ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)‖ₑ := by
          rw [waveSeqTimeDeriv_def]
          exact (variation_finset_sum_le' _ _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [variation_dirac_univ])
      _ = (M : ℝ≥0∞) := by
          dsimp only [M]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eNorm_eq_nnNorm, nnNorm_smul, nnNorm_neg, ENNReal.coe_mul]
  · have hcont_pos : ∀ j : Fin Γ.count, Continuous (fun s ↦ (Γ.waves j).pos s) := fun j ↦
      continuous_iff_continuousAt.mpr fun s ↦ (hpos_diff j s).continuousAt
    have hii : ∀ j : Fin Γ.count, IntervalIntegrable
        (fun s ↦ -((Γ.waves j).speed) *
          ⟪φ ((Γ.waves j).pos s), (Γ.waves j).rightLevel - (Γ.waves j).leftLevel⟫)
        volume t₁ t₂ := fun j ↦
      (continuous_const.mul ((hφ.comp (hcont_pos j)).inner continuous_const)).intervalIntegrable
        t₁ t₂
    have heq_pair : (fun s ↦ measurePair (waveSeqTimeDeriv Γ s) φ) =
        fun s ↦ ∑ j : Fin Γ.count, -((Γ.waves j).speed) *
          ⟪φ ((Γ.waves j).pos s), (Γ.waves j).rightLevel - (Γ.waves j).leftLevel⟫ :=
      funext fun s ↦ by
        rw [waveSeqTimeDeriv_def, measurePair_finset_sum_left Finset.univ _ fun j _ ↦ by
          obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hcφ
          exact MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable C
            (Eventually.of_forall hC)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [measurePair_dirac, inner_smul_right]
    refine ⟨heq_pair ▸ ⟨integrable_finsetSum Finset.univ fun j _ ↦ (hii j).1,
      integrable_finsetSum Finset.univ fun j _ ↦ (hii j).2⟩, ?_⟩
    have hsub_eq : ∀ x,
        ⟪waveSeqRealization uLeft Γ t₂ x - waveSeqRealization uLeft Γ t₁ x, φ x⟫ =
          ∑ j : Fin Γ.count,
            ⟪heavisideMidpoint (x - (Γ.waves j).pos t₂) •
                ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) -
              heavisideMidpoint (x - (Γ.waves j).pos t₁) •
                ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel), φ x⟫ := fun x ↦ by
      rw [waveSeqRealization_def, waveSeqRealization_def, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, sum_inner]
    simp_rw [hsub_eq]
    rw [integral_finsetSum Finset.univ fun j _ ↦ by
        simp_rw [inner_sub_left]
        exact (integrable_heaviside_inner_prod hφ hcφ _ _).sub
          (integrable_heaviside_inner_prod hφ hcφ _ _),
      heq_pair, intervalIntegral.integral_finsetSum fun j _ ↦ hii j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hae_Ioi : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin N)),
        ∫ x, ⟪heavisideMidpoint (x - c) • v, φ x⟫ = ⟪v, ∫ x in Ioi c, φ x⟫ := fun c v ↦ by
      have hae : (fun x ↦ ⟪heavisideMidpoint (x - c) • v, φ x⟫) =ᵐ[volume]
          (Ioi c).indicator (fun x ↦ ⟪v, φ x⟫) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with x hx
        rcases lt_or_gt_of_ne hx with h | h
        · simp [heavisideMidpoint_of_neg (sub_neg.mpr h),
            indicator_of_notMem (show x ∉ Ioi c from not_lt.mpr h.le)]
        · simp [heavisideMidpoint_of_pos (sub_pos.mpr h), indicator_of_mem (show x ∈ Ioi c from h)]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, ← innerSL_apply_apply ℝ,
        ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
          (hφ.integrable_of_hasCompactSupport hcφ).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (innerSL_apply_apply ℝ v (φ x)).symm)
    simp_rw [inner_sub_left]
    rw [integral_sub (integrable_heaviside_inner_prod hφ hcφ _ _)
      (integrable_heaviside_inner_prod hφ hcφ _ _), hae_Ioi, hae_Ioi]
    obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M₀ : ℝ := max R (max ((Γ.waves j).pos t₁) ((Γ.waves j).pos t₂) + 1)
    have htail_eq : ∀ s ∈ Icc t₁ t₂,
        (∫ x in Ioi ((Γ.waves j).pos s), φ x) = ∫ x in ((Γ.waves j).pos s)..M₀, φ x :=
      fun s hs ↦ by
        have hpos_le : (Γ.waves j).pos s < M₀ := by
          have hlin : (Γ.waves j).pos s ≤ max ((Γ.waves j).pos t₁) ((Γ.waves j).pos t₂) := by
            rw [WaveFront.pos_apply, WaveFront.pos_apply, WaveFront.pos_apply]
            rcases le_total 0 ((Γ.waves j).speed) with hsp | hsp
            · exact le_sup_of_le_right (by nlinarith [hs.2])
            · exact le_sup_of_le_left (by nlinarith [hs.1])
          linarith [le_max_right R (max ((Γ.waves j).pos t₁) ((Γ.waves j).pos t₂) + 1)]
        rw [intervalIntegral.integral_of_le hpos_le.le, ← Ioc_union_Ioi_eq_Ioi hpos_le.le,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hφ.integrable_of_hasCompactSupport hcφ).integrableOn
            (hφ.integrable_of_hasCompactSupport hcφ).integrableOn]
        have htail : ∫ x in Ioi M₀, φ x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hx' ↦ by
            have hxR := (abs_le.mp (by simpa [Real.dist_eq] using hR hx')).2
            linarith [le_max_left R (max ((Γ.waves j).pos t₁) ((Γ.waves j).pos t₂) + 1), hx.out]
        rw [htail, add_zero]
    rw [htail_eq t₂ ⟨ht12, le_rfl⟩, htail_eq t₁ ⟨le_rfl, ht12⟩, ← inner_sub_right, inner_sub_right]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ ⟪(Γ.waves j).rightLevel - (Γ.waves j).leftLevel,
        ∫ x in ((Γ.waves j).pos s)..M₀, φ x⟫)
      (f' := fun s ↦ -((Γ.waves j).speed) *
        ⟪φ ((Γ.waves j).pos s), (Γ.waves j).rightLevel - (Γ.waves j).leftLevel⟫)
      (fun s _ ↦ by
        have hleft := intervalIntegral.integral_hasDerivAt_left
          (hφ.intervalIntegrable ((Γ.waves j).pos s) M₀)
          hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
        have hcomp := (hasDerivAt_const s ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)).inner
          ℝ (hleft.scomp s (hpos_diff j s).hasDerivAt)
        refine hcomp.congr_deriv ?_
        dsimp only [Function.comp_apply]
        rw [hpos_deriv, inner_zero_left, add_zero, inner_smul_right, inner_neg_right,
          real_inner_comm ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)]; ring)
      ((hii j).mono_set (by rw [uIcc_of_le ht12]))).symm

/-- Time-derivative measure bound `\eqref{VMbd}`: for $t \in (t_a, t_b)$ with monotone front
positions, speeds bounded by $\Lambda$, and jump norms bounded by $C |\zeta_j|$,
$\|(U^\varepsilon)'(t, \cdot)\|_M \le \Lambda \|U^\varepsilon(t, \cdot)\|_{BV} \le
\Lambda C \mathcal{V}(\Gamma)$. -/
theorem waveSeqTimeDeriv_variation_le {t_a t_b : ℝ}
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (hmono : ∀ t ∈ Ioo t_a t_b, Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos t)
    {Λ C : ℝ} (hΛ : 0 ≤ Λ)
    (hspd : ∀ j : Fin Γ.count, |(Γ.waves j).speed| ≤ Λ)
    (hstep : ∀ j : Fin Γ.count,
      ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ C * |(Γ.waves j).strength|)
    {t : ℝ} (ht : t ∈ Ioo t_a t_b) :
    (waveSeqTimeDeriv Γ t).variation.real Set.univ ≤
      Λ * (eVariationOn (waveSeqRealization uLeft Γ t) Set.univ).toReal ∧
    Λ * (eVariationOn (waveSeqRealization uLeft Γ t) Set.univ).toReal ≤
      Λ * (C * Γ.variation) := by
  refine ⟨?_, mul_le_mul_of_nonneg_left
    (waveSeq_variation_bound_of_step_bound uLeft Γ t hstep).2 hΛ⟩
  classical
  let pos_t : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).pos t
  let pts : Finset ℝ := Finset.univ.image pos_t
  have hspd_eq : ∀ j₁ j₂ : Fin Γ.count, pos_t j₁ = pos_t j₂ →
      (Γ.waves j₁).speed = (Γ.waves j₂).speed := by
    intro j₁ j₂ hpos
    wlog hle : j₁ ≤ j₂ with H
    · exact (H uLeft Γ hmono hΛ hspd hstep ht j₂ j₁ hpos.symm (le_of_not_ge hle)).symm
    obtain ⟨t₁, ht₁_a, ht₁_t⟩ := exists_between ht.1
    obtain ⟨t₂, ht_t₂, ht₂_b⟩ := exists_between ht.2
    have hm1 := hmono t₁ ⟨ht₁_a, ht₁_t.trans ht.2⟩ hle
    have hm2 := hmono t₂ ⟨ht.1.trans ht_t₂, ht₂_b⟩ hle
    dsimp only at hm1 hm2
    have hp : ∀ (j : Fin Γ.count) (s : ℝ),
        (Γ.waves j).pos s = pos_t j + (Γ.waves j).speed * (s - t) := fun j s ↦ by
      dsimp only [pos_t]; simp only [WaveFront.pos_apply]; ring
    rw [hp j₁ t₁, hp j₂ t₁, hpos] at hm1; rw [hp j₁ t₂, hp j₂ t₂, hpos] at hm2
    have h1 : (Γ.waves j₂).speed ≤ (Γ.waves j₁).speed := by nlinarith
    have h2 : (Γ.waves j₁).speed ≤ (Γ.waves j₂).speed := by nlinarith
    linarith
  let totalJump (y : ℝ) : EuclideanSpace ℝ (Fin N) :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ pos_t j = y),
      ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)
  let groupSpeed (y : ℝ) : ℝ :=
    if hy : ∃ j : Fin Γ.count, pos_t j = y then (Γ.waves hy.choose).speed else 0
  have hdirac_group : waveSeqTimeDeriv Γ t =
      ∑ y ∈ pts, VectorMeasure.dirac y (-(groupSpeed y) • totalJump y) := by
    rw [waveSeqTimeDeriv_def, (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := pts)
      (g := pos_t) (fun j _ ↦ Finset.mem_image_of_mem pos_t (Finset.mem_univ j))
      (f := fun j : Fin Γ.count ↦ VectorMeasure.dirac (pos_t j)
        (-((Γ.waves j).speed) • ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)))).symm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hex : ∃ j' : Fin Γ.count, pos_t j' = pos_t j₀ := ⟨j₀, rfl⟩
    have hgs : groupSpeed (pos_t j₀) = (Γ.waves j₀).speed := by
      simp only [groupSpeed, hex, ↓reduceDIte]; exact hspd_eq hex.choose j₀ hex.choose_spec
    rw [hgs, Finset.smul_sum]
    have hsum_dirac : ∀ (s : Finset (Fin Γ.count)) (v : Fin Γ.count → EuclideanSpace ℝ (Fin N)),
        ∑ j ∈ s, VectorMeasure.dirac (pos_t j₀) (v j) =
          VectorMeasure.dirac (pos_t j₀) (∑ j ∈ s, v j) := fun s v ↦ by
      induction s using Finset.induction_on with
      | empty => ext A _; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        ext A hA; by_cases hmem : pos_t j₀ ∈ A <;> simp [VectorMeasure.dirac_apply_of_mem,
          VectorMeasure.dirac_apply_of_notMem, hA, hmem]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      have hposj := (Finset.mem_filter.mp hj).2; rw [hposj, hspd_eq j j₀ hposj], hsum_dirac]
  have hvar_deriv : (waveSeqTimeDeriv Γ t).variation.real Set.univ ≤
      Λ * ∑ y ∈ pts, ‖totalJump y‖ := by
    rw [Measure.real_def, hdirac_group]
    have hle : (∑ y ∈ pts, VectorMeasure.dirac y (-(groupSpeed y) • totalJump y)).variation
        Set.univ ≤ ∑ y ∈ pts, ‖-(groupSpeed y) • totalJump y‖ₑ :=
      (variation_finset_sum_le' pts
        (fun y ↦ VectorMeasure.dirac y (-(groupSpeed y) • totalJump y)) Set.univ).trans
        (Finset.sum_le_sum fun y _ ↦
          (variation_dirac_univ y (-(groupSpeed y) • totalJump y)).le)
    have hfin : (∑ y ∈ pts, ‖-(groupSpeed y) • totalJump y‖ₑ) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
    calc ((∑ y ∈ pts,
      VectorMeasure.dirac y (-(groupSpeed y) • totalJump y)).variation Set.univ).toReal
      _ ≤ (∑ y ∈ pts, ‖-(groupSpeed y) • totalJump y‖ₑ).toReal := ENNReal.toReal_mono hfin hle
      _ = ∑ y ∈ pts, ‖-(groupSpeed y) • totalJump y‖ := by
          rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
          exact Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _
      _ ≤ ∑ y ∈ pts, Λ * ‖totalJump y‖ := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          have hex : ∃ j' : Fin Γ.count, pos_t j' = pos_t j := ⟨j, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_mul_of_nonneg_right
            (by simp only [groupSpeed, hex, ↓reduceDIte]; exact hspd _) (norm_nonneg _)
      _ = Λ * ∑ y ∈ pts, ‖totalJump y‖ := (Finset.mul_sum _ _ _).symm
  let k := pts.card
  let sortPt : Fin k ≃o pts := pts.orderIsoOfFin rfl
  let yOrd : Fin k → ℝ := fun r ↦ (sortPt r).1
  let jumpOrd : Fin k → EuclideanSpace ℝ (Fin N) := fun r ↦ totalJump (yOrd r)
  let uOrd : Fin (k + 1) → EuclideanSpace ℝ (Fin N) := fun r ↦
    uLeft + ∑ i : Fin k, (if i.val < r.val then (1 : ℝ) else 0) • jumpOrd i
  have hstep_r : ∀ r : Fin k, uOrd r.succ - uOrd r.castSucc = jumpOrd r := fun r ↦ by
    dsimp only [uOrd]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single r]
    · simp
    · intro i _ hir; have hne : i.val ≠ r.val := Fin.val_ne_of_ne hir
      simp [show i.val < r.val + 1 ↔ i.val < r.val by omega]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hreal_eq : waveSeqRealization uLeft Γ t = piecewiseFromLevels uOrd yOrd := by
    refine funext fun x ↦ ?_
    rw [waveSeqRealization_def, piecewiseFromLevels_def, show uOrd 0 = uLeft by simp [uOrd]]
    refine congrArg (uLeft + ·) ?_
    rw [(Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := pts)
      (g := pos_t) (fun j _ ↦ Finset.mem_image_of_mem pos_t (Finset.mem_univ j))
      (f := fun j : Fin Γ.count ↦ heavisideMidpoint (x - pos_t j) •
        ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel))).symm,
      ← Finset.sum_coe_sort pts, ← Equiv.sum_comp sortPt.toEquiv]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hstep_r]; dsimp only [yOrd, jumpOrd, totalJump]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have hbv_lower : ∑ y ∈ pts, ‖totalJump y‖ ≤
      (eVariationOn (waveSeqRealization uLeft Γ t) Set.univ).toReal := by
    rw [← Finset.sum_coe_sort pts, ← Equiv.sum_comp sortPt.toEquiv, hreal_eq,
      eVariationOn_piecewiseFromLevels uOrd (fun a b hab ↦ sortPt.strictMono hab),
      ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
    exact Finset.sum_le_sum fun r _ ↦ by rw [hstep_r, toReal_eNorm]; exact le_rfl
  exact hvar_deriv.trans (mul_le_mul_of_nonneg_left hbv_lower hΛ)

/-- Uniform time-independent spatial total-variation bound on `F ∘ waveSeqRealization uLeft Γ s`
for `s ∈ S` when states remain in a compact state set `K` containing all values of
`waveSeqRealization uLeft Γ s` on `S`. -/
theorem exists_uniform_comp_waveSeqRealization_eVariationOn_le
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hF : ContinuousOn F K)
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (hchain : IsChainedWaveSequence uLeft Γ) {S : Set ℝ}
    (hmemK : ∀ s ∈ S, ∀ x, waveSeqRealization uLeft Γ s x ∈ K) :
    ∃ V : ℝ≥0, ∀ s ∈ S,
      (Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos s) →
      eVariationOn (F ∘ waveSeqRealization uLeft Γ s) Set.univ ≤ V := by
  obtain ⟨BF, hBF⟩ := hK.exists_bound_of_continuousOn hF
  let B0 := max BF 0; let uLevel := waveSeqLevels uLeft Γ
  let MLevel := ∑ r : Fin (Γ.count + 1), ‖F (uLevel r)‖
  let V_real : ℝ := (∑ j : Fin Γ.count, ‖F (uLevel j.succ) - F (uLevel j.castSucc)‖) +
    2 * (Γ.count : ℝ) * (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel)
  refine ⟨⟨max V_real 0, le_max_right _ _⟩, fun s hs hmono ↦ ?_⟩
  let ξ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).pos s
  let g := piecewiseFromLevels (F ∘ uLevel) ξ
  let h := F ∘ waveSeqRealization uLeft Γ s - g
  have hgx_bd : ∀ x, ‖g x‖ ≤ (2 * (Γ.count : ℝ) + 1) * MLevel := fun x ↦ by
    dsimp only [g]; rw [piecewiseFromLevels_def, Function.comp_apply]
    have h0_le : ‖F (uLevel 0)‖ ≤ MLevel :=
      Finset.single_le_sum (f := fun r : Fin (Γ.count + 1) ↦ ‖F (uLevel r)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ 0)
    have hsum_le : ‖∑ j : Fin Γ.count, heavisideMidpoint (x - ξ j) •
        ((F ∘ uLevel) j.succ - (F ∘ uLevel) j.castSucc)‖ ≤ ∑ _ : Fin Γ.count, 2 * MLevel :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, Function.comp_apply, Function.comp_apply]
        have h1 : ‖F (uLevel j.succ)‖ ≤ MLevel :=
          Finset.single_le_sum (f := fun r : Fin (Γ.count + 1) ↦ ‖F (uLevel r)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j.succ)
        have h2 : ‖F (uLevel j.castSucc)‖ ≤ MLevel :=
          Finset.single_le_sum (f := fun r : Fin (Γ.count + 1) ↦ ‖F (uLevel r)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j.castSucc)
        calc |heavisideMidpoint (x - ξ j)| * ‖F (uLevel j.succ) - F (uLevel j.castSucc)‖
          _ ≤ 1 * (‖F (uLevel j.succ)‖ + ‖F (uLevel j.castSucc)‖) :=
              mul_le_mul (abs_heavisideMidpoint_le_one _) (norm_sub_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 2 * MLevel := by linarith)
    have hadd := norm_add_le (F (uLevel 0)) (∑ j : Fin Γ.count, heavisideMidpoint (x - ξ j) •
      ((F ∘ uLevel) j.succ - (F ∘ uLevel) j.castSucc))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  have hh_le : eVariationOn h Set.univ ≤
      ENNReal.ofReal (2 * (Γ.count : ℝ) * (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel)) := by
    refine (eVariationOn_vanishing_off_range ξ h fun x hx ↦ by
      dsimp only [h, g, Pi.sub_apply, Function.comp_apply]
      rw [comp_waveSeqRealization_eq_off_range F hchain hmono hx, sub_self]).trans ?_
    have hterm : ∀ j : Fin Γ.count,
        ‖h (ξ j)‖ₑ ≤ ENNReal.ofReal (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel) := fun j ↦ by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
        (add_le_add ((hBF _ (hmemK s hs (ξ j))).trans (le_max_left _ _)) (hgx_bd (ξ j))))
    calc 2 * ∑ j : Fin Γ.count, ‖h (ξ j)‖ₑ
      _ ≤ 2 * ∑ _ : Fin Γ.count, ENNReal.ofReal (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) zero_le_two
      _ = ENNReal.ofReal (2 * (Γ.count : ℝ) * (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hB0 : 0 ≤ B0 := le_max_right _ _
          have hML : 0 ≤ MLevel := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hg_le : eVariationOn g Set.univ ≤
      ENNReal.ofReal (∑ j : Fin Γ.count, ‖F (uLevel j.succ) - F (uLevel j.castSucc)‖) := by
    have hg_eq : g = piecewiseStepSum ((F ∘ uLevel) 0) ξ
        (fun j ↦ (F ∘ uLevel) j.succ - (F ∘ uLevel) j.castSucc) :=
      funext fun x ↦ by
        dsimp only [g]
        rw [piecewiseFromLevels_def, piecewiseStepSum_def]
    rw [hg_eq]
    refine (eVariationOn_piecewiseStepSum_le _ _ _).trans ?_
    have heq : ∀ j : Fin Γ.count, ‖(F ∘ uLevel) j.succ - (F ∘ uLevel) j.castSucc‖ₑ =
        ENNReal.ofReal ‖F (uLevel j.succ) - F (uLevel j.castSucc)‖ := fun j ↦ by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]; rfl
    simp_rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]; exact le_rfl
  rw [show F ∘ waveSeqRealization uLeft Γ s = h + g by ext x; simp [h]]
  refine (eVariationOn.add_le).trans ((add_le_add hh_le hg_le).trans ?_)
  have hB0 : 0 ≤ B0 := le_max_right _ _
  have hML : 0 ≤ MLevel := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hle_max : 2 * (Γ.count : ℝ) * (B0 + (2 * (Γ.count : ℝ) + 1) * MLevel) +
      ∑ j : Fin Γ.count, ‖F (uLevel j.succ) - F (uLevel j.castSucc)‖ ≤ max V_real 0 := by
    dsimp only [V_real]; linarith [le_max_left V_real 0]
  exact (ENNReal.ofReal_le_ofReal hle_max).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _))

/-- Post-composition of every wave front in `Γ` by a continuous map `F`. -/
def mapWaveSeqCont (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) : WaveSequence N where
  count := Γ.count
  waves j :=
    { Γ.waves j with
      leftLevel := F (Γ.waves j).leftLevel
      rightLevel := F (Γ.waves j).rightLevel }

private lemma comp_waveSeqRealization_ae_eq_mapWaveSeqCont
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {uLeft : EuclideanSpace ℝ (Fin N)} {Γ : WaveSequence N}
    (hchain : IsChainedWaveSequence uLeft Γ) {t : ℝ}
    (hmono : Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos t) :
    (fun x ↦ F (waveSeqRealization uLeft Γ t x)) =ᵐ[volume]
      fun x ↦ waveSeqRealization (F uLeft) (mapWaveSeqCont F Γ) t x := by
  classical
  let ξ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).pos t
  filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range ξ).measure_zero volume)] with x hx
  obtain ⟨k, hlo, hhi⟩ := monotone_partition_btwn ξ hmono hx
  have hch := (isChainedWaveSequence_def uLeft Γ).mp hchain
  have hchainF : IsChainedWaveSequence (F uLeft) (mapWaveSeqCont F Γ) :=
    (isChainedWaveSequence_def (F uLeft) (mapWaveSeqCont F Γ)).mpr
      ⟨fun h0 ↦ congrArg F (hch.1 h0), fun j hj ↦ congrArg F (hch.2 j hj)⟩
  let kF : Fin ((mapWaveSeqCont F Γ).count + 1) := ⟨k.val, k.isLt⟩
  have hlevF : waveSeqLevels (F uLeft) (mapWaveSeqCont F Γ) kF =
      F (waveSeqLevels uLeft Γ k) := by
    by_cases hk0 : k.val = 0
    · rw [show kF = 0 from Fin.ext hk0, show k = 0 from Fin.ext hk0,
        waveSeqLevels_zero, waveSeqLevels_zero]
    · obtain ⟨j, hj⟩ : ∃ j : Fin Γ.count, k = j.succ :=
        ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      let jF : Fin (mapWaveSeqCont F Γ).count := ⟨j.val, j.isLt⟩
      have hjF : kF = jF.succ := Fin.ext (by simp [kF, jF, hj])
      rw [hjF, hj, waveSeqLevels_succ, waveSeqLevels_succ]; rfl
  have hposF : (fun j : Fin (mapWaveSeqCont F Γ).count ↦
      ((mapWaveSeqCont F Γ).waves j).pos t) =
      fun j : Fin (mapWaveSeqCont F Γ).count ↦ ξ ⟨j.val, j.isLt⟩ :=
    funext fun ⟨jv, hjv⟩ ↦ by simp only [ξ, WaveFront.pos_apply, mapWaveSeqCont]
  rw [waveSeqRealization_eq_piecewiseFromLevels hchain t,
    waveSeqRealization_eq_piecewiseFromLevels hchainF t, hposF,
    piecewiseFromLevels_of_btwn (waveSeqLevels uLeft Γ) hlo hhi,
    piecewiseFromLevels_of_btwn (waveSeqLevels (F uLeft) (mapWaveSeqCont F Γ))
      (fun i hi ↦ hlo ⟨i.val, i.isLt⟩ hi) (fun i hi ↦ hhi ⟨i.val, i.isLt⟩ hi)]
  exact hlevF.symm

private lemma mftApprox_endpoints_ae_eq_prefix (uLeft : EuclideanSpace ℝ (Fin N))
    {t : ℕ → ℝ} (ht : IsMFTTimeSequence t) (Γ : ℕ → WaveSequence N)
    {i : ℕ}
    (hjump : ∀ k < i, (fun x ↦ waveSeqRealization uLeft (Γ k) (t (k + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (k + 1)) (t (k + 1)) x)
    {k : ℕ} (hki : k ≤ i) {a b : ℝ} (ha : t k ≤ a) (hab : a < b) (hb : b < t (i + 1))
    (hb_le : b ≤ t (k + 1)) :
    (fun x ↦ mftApprox uLeft t Γ a x) =ᵐ[volume] (fun x ↦ waveSeqRealization uLeft (Γ k) a x) ∧
    (fun x ↦ mftApprox uLeft t Γ b x) =ᵐ[volume] (fun x ↦ waveSeqRealization uLeft (Γ k) b x) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have ha_lt : a < t (k + 1) := hab.trans_le hb_le
  refine ⟨Eventually.of_forall fun x ↦ mftApprox_eq_of_mem_Ico uLeft ht'.2.2 _ ha ha_lt x, ?_⟩
  rcases hb_le.lt_or_eq with hlt | rfl
  · exact Eventually.of_forall fun x ↦
      mftApprox_eq_of_mem_Ico uLeft ht'.2.2 _ (ha.trans hab.le) hlt x
  · have ht_nn : 0 ≤ t (k + 1) := ht'.1 ▸ ht'.2.2 (Nat.zero_le _)
    obtain ⟨r, hri, hr1, hr2⟩ := ht.exists_mem_Ico i ht_nn hb
    have hkr : k + 1 ≤ r := by
      by_contra hlt; have hr1' : r + 1 ≤ k + 1 := Nat.lt_of_not_ge hlt; linarith [ht'.2.2 hr1', hr2]
    have hteq : ∀ m, k + 1 ≤ m → m ≤ r → t m = t (k + 1) := fun m hm1 hm2 ↦
      le_antisymm ((ht'.2.2 hm2).trans hr1) (ht'.2.2 hm1)
    have hchain_ae : ∀ d : ℕ, k + 1 + d ≤ r →
        (fun x ↦ waveSeqRealization uLeft (Γ k) (t (k + 1)) x) =ᵐ[volume]
          fun x ↦ waveSeqRealization uLeft (Γ (k + 1 + d)) (t (k + 1)) x := fun d ↦ by
      induction d with
      | zero => intro _; exact hjump k (by omega)
      | succ d ih =>
        intro hd
        have hd' := ih (by omega)
        have hstep := hjump (k + 1 + d) (by omega)
        rw [hteq (k + 1 + d + 1) (by omega) hd] at hstep
        exact hd'.trans hstep
    have hfinal := hchain_ae (r - (k + 1)) (by omega)
    rw [Nat.add_sub_cancel' hkr] at hfinal
    filter_upwards [hfinal] with x hx
    rw [mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hr1 hr2 x]
    exact hx.symm

/-- Gelfand time-derivative existence for $U^\varepsilon$ on $[0, t_{i+1})$ by interval gluing
across interaction times $0 = t_0 < t_1 \le \dots \le t_{i+1}$. -/
theorem hasGelfandTimeDeriv_mftApprox (uLeft : EuclideanSpace ℝ (Fin N))
    {t : ℕ → ℝ} (ht : IsMFTTimeSequence t) (Γ : ℕ → WaveSequence N)
    {i : ℕ}
    (hjump : ∀ k < i, (fun x ↦ waveSeqRealization uLeft (Γ k) (t (k + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (k + 1)) (t (k + 1)) x) :
    HasGelfandTimeDeriv (mftApprox uLeft t Γ) (Ico 0 (t (i + 1)))
      (fun s ↦ waveSeqTimeDeriv (Γ (mftIntervalIndex t s)) s) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  let U := mftApprox uLeft t Γ
  let U' : ℝ → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ waveSeqTimeDeriv (Γ (mftIntervalIndex t s)) s
  let M_k : ℕ → ℝ≥0 := fun k ↦
    ∑ j : Fin (Γ k).count,
      ‖((Γ k).waves j).speed‖₊ * ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖₊
  let M : ℝ≥0 := ∑ k ∈ Finset.range (i + 1), M_k k
  have hU_int : ∀ s ∈ Ico 0 (t (i + 1)), ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      Continuous φ → HasCompactSupport φ → Integrable (fun x ↦ ⟪U s x, φ x⟫) volume := by
    intro s hs φ hφ hcφ
    obtain ⟨k, _, hk1, hk2⟩ := ht.exists_mem_Ico i hs.1 hs.2
    have hmft : U s = waveSeqRealization uLeft (Γ k) s :=
      funext fun x ↦ mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hk1 hk2 x
    rw [hmft]
    have hbv : BoundedVariationOn (waveSeqRealization uLeft (Γ k) s) Set.univ :=
      boundedVariationOn_waveSeqRealization uLeft (Γ k) s
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖waveSeqRealization uLeft (Γ k) s x‖ ≤ C :=
      ⟨‖waveSeqRealization uLeft (Γ k) s 0‖ +
        (eVariationOn (waveSeqRealization uLeft (Γ k) s) Set.univ).toReal,
        fun x ↦ by
          have hd := hbv.dist_le (mem_univ (0 : ℝ)) (mem_univ x)
          rw [dist_comm, dist_eq_norm_sub] at hd
          exact (norm_le_norm_add_norm_sub' _ _).trans (by linarith)⟩
    have hsm : StronglyMeasurable (waveSeqRealization uLeft (Γ k) s) :=
      hbv.stronglyMeasurable
    exact ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul (max C 0)).mono'
      (hsm.aestronglyMeasurable.inner hφ.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ 0)) (norm_nonneg _)))
  refine ⟨⟨M, fun s hs ↦ ?_⟩, fun φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12 ↦ ?_⟩
  · obtain ⟨k, hki, hk1, hk2⟩ := ht.exists_mem_Ico i hs.1 hs.2
    have hidx : mftIntervalIndex t s = k := mftIntervalIndex_eq_of_mem_Ico ht'.2.2 hk1 hk2
    have hvar_k : (U' s).variation Set.univ ≤ M_k k := by
      dsimp only [U', M_k]
      rw [hidx, waveSeqTimeDeriv_def]
      refine (variation_finset_sum_le' _ _ _).trans ?_
      push_cast
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [variation_dirac_univ, eNorm_eq_nnNorm, nnNorm_smul, nnNorm_neg, ENNReal.coe_mul]
    have hsum_le : (M_k k : ℝ≥0∞) ≤ ∑ r ∈ Finset.range (i + 1), (M_k r : ℝ≥0∞) :=
      Finset.single_le_sum (f := fun r ↦ (M_k r : ℝ≥0∞)) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))
    have hM_coe : (M : ℝ≥0∞) = ∑ r ∈ Finset.range (i + 1), (M_k r : ℝ≥0∞) := by
      dsimp only [M]; push_cast; rfl
    exact hvar_k.trans (hM_coe ▸ hsum_le)
  · have hsingle : ∀ (k : ℕ) (hki : k ≤ i) (a b : ℝ),
        t k ≤ a → a ≤ b → b ≤ min t₂ (t (k + 1)) →
        IntervalIntegrable (fun s ↦ measurePair (U' s) φ) volume a b ∧
        ∫ x, ⟪U b x - U a x, φ x⟫ = ∫ s in a..b, measurePair (U' s) φ := by
      intro k hki a b ha hab hb
      rcases hab.eq_or_lt with rfl | hab_lt
      · exact ⟨IntervalIntegrable.refl, by simp⟩
      · obtain ⟨ha_ae, hb_ae⟩ :=
          mftApprox_endpoints_ae_eq_prefix uLeft ht Γ hjump hki ha hab_lt
            ((hb.trans (min_le_left _ _)).trans_lt ht₂.2) (hb.trans (min_le_right _ _))
        have hsub_gelf := (hasGelfandTimeDeriv_waveSeqRealization (t_a := a - 1) (t_b := b + 1)
          uLeft (Γ k)).2 φ hφ hcφ a (by constructor <;> linarith)
          b (by constructor <;> linarith) hab_lt.le
        have hae_pair : ∀ᵐ s ∂(volume.restrict (uIoc a b)),
            measurePair (waveSeqTimeDeriv (Γ k) s) φ = measurePair (U' s) φ := by
          rw [uIoc_of_le hab_lt.le]; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (t (k + 1)))]
            with s hs hsIoc
          dsimp only [U']
          rw [mftIntervalIndex_eq_of_mem_Ico ht'.2.2 (ha.trans hsIoc.1.le)
            (lt_of_le_of_ne (hsIoc.2.trans (hb.trans (min_le_right _ _))) hs)]
        refine ⟨intervalIntegrable_iff.mpr
          ((intervalIntegrable_iff.mp hsub_gelf.1).congr hae_pair), ?_⟩
        have hae_x : (fun x ↦ ⟪U b x - U a x, φ x⟫) =ᵐ[volume]
            fun x ↦ ⟪waveSeqRealization uLeft (Γ k) b x -
              waveSeqRealization uLeft (Γ k) a x, φ x⟫ := by
          filter_upwards [hb_ae, ha_ae] with x hx2 hx1; dsimp only [U]; rw [hx2, hx1]
        rw [integral_congr_ae hae_x, hsub_gelf.2]
        exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_pair)
    have hglue : ∀ (m : ℕ) (hmi : m ≤ i) (a b : ℝ),
        0 ≤ a → a ≤ b → b ≤ min t₂ (t (m + 1)) →
        IntervalIntegrable (fun s ↦ measurePair (U' s) φ) volume a b ∧
        ∫ x, ⟪U b x - U a x, φ x⟫ = ∫ s in a..b, measurePair (U' s) φ := by
      intro m
      induction m with
      | zero =>
        intro h0i a b ha hab hb
        exact hsingle 0 h0i a b (ht'.1 ▸ ha) hab hb
      | succ m ih =>
        intro hmi a b ha hab hb
        let c := min t₂ (t (m + 1))
        by_cases hbc : b ≤ c
        · exact ih (Nat.le_of_succ_le hmi) a b ha hab hbc
        · have hcb : c < b := lt_of_not_ge hbc
          have hc_eq : c = t (m + 1) :=
            min_eq_right (le_of_not_gt fun hlt ↦ (hcb.trans_le (hb.trans (min_le_left _ _))).ne
              (min_eq_left hlt.le))
          by_cases hac : c ≤ a
          · exact hsingle (m + 1) hmi a b (hc_eq ▸ hac) hab hb
          · have hac_lt : a < c := lt_of_not_ge hac
            have h1 := ih (Nat.le_of_succ_le hmi) a c ha hac_lt.le le_rfl
            have h2 := hsingle (m + 1) hmi c b hc_eq.ge hcb.le hb
            have hsplit_x : ∫ x, ⟪U b x - U a x, φ x⟫ =
                (∫ x, ⟪U b x - U c x, φ x⟫) + ∫ x, ⟪U c x - U a x, φ x⟫ := by
              have hc_mem : c ∈ Ico 0 (t (i + 1)) :=
                ⟨ha.trans hac_lt.le, (min_le_left _ _).trans_lt ht₂.2⟩
              have ha_mem : a ∈ Ico 0 (t (i + 1)) :=
                ⟨ha, ((hab.trans hb).trans (min_le_left _ _)).trans_lt ht₂.2⟩
              have hb_mem : b ∈ Ico 0 (t (i + 1)) :=
                ⟨ha.trans hab, (hb.trans (min_le_left _ _)).trans_lt ht₂.2⟩
              simp_rw [inner_sub_left]
              rw [integral_sub (hU_int b hb_mem φ hφ hcφ) (hU_int a ha_mem φ hφ hcφ),
                integral_sub (hU_int b hb_mem φ hφ hcφ) (hU_int c hc_mem φ hφ hcφ),
                integral_sub (hU_int c hc_mem φ hφ hcφ) (hU_int a ha_mem φ hφ hcφ)]
              ring
            refine ⟨h1.1.trans h2.1, ?_⟩
            rw [hsplit_x, h1.2, h2.2, add_comm,
              intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
    exact hglue i le_rfl t₁ t₂ ht₁.1 ht12 (le_min le_rfl ht₂.2.le)

/-- Gelfand time-derivative existence for `F ∘ mftApprox uLeft t Γ` on `[0, t_{i+1})` by
interval gluing across interaction times $0 = t_0 < t_1 \le \dots \le t_{i+1}$. -/
theorem hasGelfandTimeDeriv_comp_mftApprox
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (Γ : ℕ → WaveSequence N) {i : ℕ}
    (hchain : ∀ k ≤ i, IsChainedWaveSequence uLeft (Γ k))
    (hmono : ∀ k ≤ i, ∀ s ∈ Icc (t k) (t (k + 1)),
      Monotone fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (hjump : ∀ k < i, (fun x ↦ waveSeqRealization uLeft (Γ k) (t (k + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (k + 1)) (t (k + 1)) x) :
    HasGelfandTimeDeriv (fun s x ↦ F (mftApprox uLeft t Γ s x)) (Ico 0 (t (i + 1)))
      (fun s ↦ waveSeqTimeDeriv (mapWaveSeqCont F (Γ (mftIntervalIndex t s))) s) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have hjump_F : ∀ k < i,
      (fun x ↦ waveSeqRealization (F uLeft) (mapWaveSeqCont F (Γ k)) (t (k + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization (F uLeft) (mapWaveSeqCont F (Γ (k + 1))) (t (k + 1)) x := by
    intro k hk
    have hL := comp_waveSeqRealization_ae_eq_mapWaveSeqCont F (hchain k hk.le)
      (hmono k hk.le (t (k + 1)) ⟨ht'.2.2 (Nat.le_succ k), le_rfl⟩)
    have hR := comp_waveSeqRealization_ae_eq_mapWaveSeqCont F (hchain (k + 1) hk)
      (hmono (k + 1) hk (t (k + 1)) ⟨le_rfl, ht'.2.2 (Nat.le_succ (k + 1))⟩)
    exact (hL.symm.trans ((hjump k hk).fun_comp F)).trans hR
  have hgelf_F := hasGelfandTimeDeriv_mftApprox (F uLeft) ht (fun k ↦ mapWaveSeqCont F (Γ k))
    hjump_F
  refine ⟨hgelf_F.1, fun φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12 ↦ ?_⟩
  have hsub := hgelf_F.2 φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12
  have hae_slice : ∀ s ∈ Ico 0 (t (i + 1)),
      (fun x ↦ F (mftApprox uLeft t Γ s x)) =ᵐ[volume]
        fun x ↦ mftApprox (F uLeft) t (fun k ↦ mapWaveSeqCont F (Γ k)) s x := by
    intro s hs
    obtain ⟨k, hki, hk1, hk2⟩ := ht.exists_mem_Ico i hs.1 hs.2
    have h1 := comp_waveSeqRealization_ae_eq_mapWaveSeqCont F (hchain k hki)
      (hmono k hki s ⟨hk1, hk2.le⟩)
    filter_upwards [h1] with x hx
    rw [mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hk1 hk2 x,
      mftApprox_eq_of_mem_Ico (F uLeft) ht'.2.2 (fun k ↦ mapWaveSeqCont F (Γ k)) hk1 hk2 x, hx]
  have hae_x :
      (fun x ↦ ⟪F (mftApprox uLeft t Γ t₂ x) - F (mftApprox uLeft t Γ t₁ x), φ x⟫) =ᵐ[volume]
        fun x ↦ ⟪mftApprox (F uLeft) t (fun k ↦ mapWaveSeqCont F (Γ k)) t₂ x -
          mftApprox (F uLeft) t (fun k ↦ mapWaveSeqCont F (Γ k)) t₁ x, φ x⟫ := by
    filter_upwards [hae_slice t₂ ht₂, hae_slice t₁ ht₁] with x h2 h1
    rw [h2, h1]
  exact ⟨hsub.1, (integral_congr_ae hae_x).trans hsub.2⟩

/-- Uniform spatial total-variation bounds for $f \circ U^\varepsilon$ and $q \circ U^\varepsilon$
on $[0, t_{i+1})$ when states remain in a compact domain subset $K \subseteq \mathcal{U}$. -/
theorem mftApprox_memBVWeakStarSpace_spatial (L : ConservationLaw N)
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (Γ : ℕ → WaveSequence N) (i : ℕ)
    (hchain : ∀ k ≤ i, IsChainedWaveSequence uLeft (Γ k))
    (hmono : ∀ k ≤ i, ∀ s ∈ Ico (t k) (t (k + 1)),
      Monotone fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ k ≤ i, ∀ s ∈ Ico (t k) (t (k + 1)), ∀ x, waveSeqRealization uLeft (Γ k) s x ∈ K) :
    (∃ Vf : ℝ≥0, ∀ s ∈ Ico 0 (t (i + 1)),
      eVariationOn (L.flux ∘ mftApprox uLeft t Γ s) Set.univ ≤ Vf) ∧
    (∃ Vq : ℝ≥0, ∀ s ∈ Ico 0 (t (i + 1)),
      eVariationOn (L.conserved ∘ mftApprox uLeft t Γ s) Set.univ ≤ Vq) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have hunif : ∀ (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      ContinuousOn F K → ∃ VF : ℝ≥0, ∀ s ∈ Ico 0 (t (i + 1)),
        eVariationOn (F ∘ mftApprox uLeft t Γ s) Set.univ ≤ VF := fun F hF ↦ by
    have hex_k : ∀ k : ℕ, ∃ Vk : ℝ≥0, ∀ hki : k ≤ i, ∀ s ∈ Ico (t k) (t (k + 1)),
        eVariationOn (F ∘ waveSeqRealization uLeft (Γ k) s) Set.univ ≤ Vk := fun k ↦ by
      by_cases hki : k ≤ i
      · obtain ⟨Vk, hVk⟩ := exists_uniform_comp_waveSeqRealization_eVariationOn_le F hK hF
          uLeft (Γ k) (hchain k hki) (hmemK k hki)
        exact ⟨Vk, fun hki' s hs ↦ hVk s hs (hmono k hki' s hs)⟩
      · exact ⟨0, fun hki' ↦ absurd hki' hki⟩
    choose Vk hVk using hex_k
    refine ⟨∑ k ∈ Finset.range (i + 1), Vk k, fun s hs ↦ ?_⟩
    obtain ⟨k, hki, hk1, hk2⟩ := ht.exists_mem_Ico i hs.1 hs.2
    have hmft : mftApprox uLeft t Γ s = waveSeqRealization uLeft (Γ k) s :=
      funext fun x ↦ mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hk1 hk2 x
    rw [hmft]
    refine (hVk k hki s ⟨hk1, hk2⟩).trans ?_
    have hsum_le : (Vk k : ℝ≥0∞) ≤ ∑ r ∈ Finset.range (i + 1), (Vk r : ℝ≥0∞) :=
      Finset.single_le_sum (f := fun r ↦ (Vk r : ℝ≥0∞)) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))
    have hcoe : ((∑ r ∈ Finset.range (i + 1), Vk r : ℝ≥0) : ℝ≥0∞) =
        ∑ r ∈ Finset.range (i + 1), (Vk r : ℝ≥0∞) := by push_cast; rfl
    exact hcoe ▸ hsum_le
  exact ⟨hunif L.flux (L.contDiffOn_flux.continuousOn.mono hKL),
    hunif L.conserved (L.contDiffOn_conserved.continuousOn.mono hKL)⟩

/-- **Continuation regularity (`thm:hatU`, `\eqref{VMbd}`, `\eqref{space}`)**: for each
$\varepsilon > 0$ and $i \in \mathbb{N}$, $U^\varepsilon$ and $q \circ U^\varepsilon$ belong to
$W^{1,\infty}_*(0, t_{i+1}; BV_{loc}, M_{loc})$, $U^\varepsilon \in \mathcal{Z}$ on $[0, t_{i+1})$,
and for every $s \in (t_k, t_{k+1})$ ($k \le i$), $\|(U^\varepsilon)'(s, \cdot)\|_M \le
\Lambda \|U^\varepsilon(s, \cdot)\|_{BV} \le \Lambda C \mathcal{V}(\Gamma^{t_k+})$. -/
theorem mftApprox_memBVWeakStarSpace (L : ConservationLaw N)
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (Γ : ℕ → WaveSequence N) (i : ℕ)
    (hchain : ∀ k ≤ i, IsChainedWaveSequence uLeft (Γ k))
    (hmono : ∀ k ≤ i, ∀ s ∈ Icc (t k) (t (k + 1)),
      Monotone fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (hjump : ∀ k < i, (fun x ↦ waveSeqRealization uLeft (Γ k) (t (k + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (k + 1)) (t (k + 1)) x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ k ≤ i, ∀ s ∈ Ico (t k) (t (k + 1)), ∀ x, waveSeqRealization uLeft (Γ k) s x ∈ K)
    {Λ C : ℝ} (hΛ : 0 ≤ Λ)
    (hspd : ∀ k ≤ i, ∀ j : Fin (Γ k).count, |((Γ k).waves j).speed| ≤ Λ)
    (hstep : ∀ k ≤ i, ∀ j : Fin (Γ k).count,
      ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖ ≤
        C * |((Γ k).waves j).strength|) :
    HasGelfandTimeDeriv (mftApprox uLeft t Γ) (Ico 0 (t (i + 1)))
      (fun s ↦ waveSeqTimeDeriv (Γ (mftIntervalIndex t s)) s) ∧
    MemBVWeakStarSpace L.conserved L.flux (Ico 0 (t (i + 1))) (mftApprox uLeft t Γ) ∧
    ∀ k ≤ i, ∀ s ∈ Ioo (t k) (t (k + 1)),
      (waveSeqTimeDeriv (Γ k) s).variation.real Set.univ ≤
        Λ * (eVariationOn (mftApprox uLeft t Γ s) Set.univ).toReal ∧
      Λ * (eVariationOn (mftApprox uLeft t Γ s) Set.univ).toReal ≤
        Λ * (C * (Γ k).variation) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have hsp := mftApprox_memBVWeakStarSpace_spatial L uLeft ht Γ i hchain
    (fun k hki s hs ↦ hmono k hki s ⟨hs.1, hs.2.le⟩) hK hKL hmemK
  have hgelf_u := hasGelfandTimeDeriv_mftApprox uLeft ht Γ hjump
  have hgelf_q := hasGelfandTimeDeriv_comp_mftApprox L.conserved uLeft ht Γ hchain hmono hjump
  refine ⟨hgelf_u, ⟨hsp.1, hsp.2, _, hgelf_q⟩, fun k hki s hs ↦ ?_⟩
  have hmft : mftApprox uLeft t Γ s = waveSeqRealization uLeft (Γ k) s :=
    funext fun x ↦ mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hs.1.le hs.2 x
  rw [hmft]
  exact waveSeqTimeDeriv_variation_le uLeft (Γ k)
    (fun r hr ↦ hmono k hki r ⟨hr.1.le, hr.2.le⟩) hΛ (hspd k hki) (hstep k hki) hs

end RegularityAndWeakStar

end Papers.arxiv_2411_09086
