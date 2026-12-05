module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mordukhovich Subdifferential Sum Calculus Rules

Formalization of the Mordukhovich limiting subdifferential sum rule (Theorem 1, `\label{lemma3}`)
and its finite-sum extension for G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 2 (`main.tex` lines 212–223).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Binary and finite Mordukhovich sum rules (Theorem 1, `\label{lemma3}`)**:
  `hilbertMordukhovichSubdiffReal_add_subset`,
  `hilbertMordukhovichSubdiffReal_sum_subset`.

## Source correspondence

- `main.tex` lines 214–223 (`\label{lemma3}`, Theorem 1):
  `hilbertMordukhovichSubdiffReal_add_subset`, `hilbertMordukhovichSubdiffReal_sum_subset`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Weak compactness and smooth-variational Fréchet subgradient localization -/

section Helpers

lemma surjective_doubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let e := InnerProductSpace.toDual ℝ H
  let x : H := e.symm (Φ.comp e.toLinearIsometry.toContinuousLinearMap)
  have hx : e x = Φ.comp e.toLinearIsometry.toContinuousLinearMap := e.apply_symm_apply _
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change f x = Φ f
  conv_lhs => rw [← e.apply_symm_apply f]
  change ⟪e.symm f, x⟫_ℝ = Φ f
  rw [real_inner_comm]
  change (e x) (e.symm f) = Φ f
  rw [hx]; exact congrArg Φ (e.apply_symm_apply f)

lemma exists_subseq_tendsto_weak_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p q : ℕ → H} {C : ℝ} (_hC : 0 ≤ C)
    (hp : ∀ n, ‖p n‖ ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a b : H), StrictMono φ ∧ ‖a‖ ≤ C ∧ ‖b‖ ≤ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (p (φ n))) atTop (𝓝 (toWeakSpace ℝ H a)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (q (φ n))) atTop (𝓝 (toWeakSpace ℝ H b)) := by
  let enumVec : ℕ ⊕ ℕ → H
    | Sum.inl n => p n
    | Sum.inr n => q n
  let M : Set H := Metric.closedBall (0 : H) C ∩ closure (Submodule.span ℝ (range enumVec))
  have hM_compact : IsCompact (toWeakSpace ℝ H '' M) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_doubleDual_hilbert (Metric.isClosed_closedBall.inter isClosed_closure)
      ((convex_closedBall 0 C).inter (Submodule.span ℝ (range enumVec)).convex.closure)
      (Metric.isBounded_closedBall.subset inter_subset_left)
  have hp_M : ∀ n, p n ∈ M := fun n ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp n,
      subset_closure (Submodule.subset_span ⟨Sum.inl n, rfl⟩)⟩
  have hq_M : ∀ n, q n ∈ M := fun n ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hq n,
      subset_closure (Submodule.subset_span ⟨Sum.inr n, rfl⟩)⟩
  obtain ⟨_, ⟨a, haM, rfl⟩, φ₁, hφ₁, haW_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hM_compact
      (fun n ↦ mem_image_of_mem _ (hp_M n))
  obtain ⟨_, ⟨b, hbM, rfl⟩, φ₂, hφ₂, hbW_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hM_compact
      (fun n ↦ mem_image_of_mem _ (hq_M (φ₁ n)))
  have ha_norm : ‖a‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using haM.1
  have hb_norm : ‖b‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hbM.1
  exact ⟨φ₁ ∘ φ₂, a, b, hφ₁.comp hφ₂, ha_norm, hb_norm,
    haW_lim.comp hφ₂.tendsto_atTop, hbW_lim⟩

lemma exists_subseq_tendsto_weak_finset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {u : ℕ → ι → H} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ n, ∀ i ∈ s, ‖u n i‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : ι → H), StrictMono φ ∧ (∀ i ∈ s, ‖a i‖ ≤ C) ∧
      ∀ i ∈ s, Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n) i)) atTop (𝓝 (toWeakSpace ℝ H (a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ ↦ 0, strictMono_id, by simp, by simp⟩
  | @insert i₀ s hi₀ ih =>
    obtain ⟨φ₁, a₁, hφ₁, ha₁_norm, ha₁_lim⟩ :=
      ih fun n i hi ↦ hu n i (Finset.mem_insert_of_mem hi)
    obtain ⟨φ₂, b₀, _, hφ₂, hb₀_norm, _, hb₀_lim, _⟩ :=
      exists_subseq_tendsto_weak_pair (q := fun _ ↦ (0 : H)) hC
        (fun n ↦ hu (φ₁ n) i₀ (Finset.mem_insert_self i₀ s)) (fun _ ↦ by simpa using hC)
    refine ⟨φ₁ ∘ φ₂, fun i ↦ if i = i₀ then b₀ else a₁ i, hφ₁.comp hφ₂, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hb₀_norm
      · simp only [ne_of_mem_of_not_mem hi' hi₀, ↓reduceIte]; exact ha₁_norm i hi'
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa [Function.comp_def] using hb₀_lim
      · simp only [ne_of_mem_of_not_mem hi' hi₀, ↓reduceIte]
        exact (ha₁_lim i hi').comp hφ₂.tendsto_atTop

lemma exists_subseq_tendsto_Icc_finset {ι : Type*} (s : Finset ι) {μ : ℕ → ι → ℝ}
    (hμ_nn : ∀ n, ∀ i ∈ s, 0 ≤ μ n i) (hμ_le : ∀ n, ∀ i ∈ s, μ n i ≤ 1) :
    ∃ (φ : ℕ → ℕ) (a : ι → ℝ), StrictMono φ ∧ (∀ i ∈ s, 0 ≤ a i) ∧ (∀ i ∈ s, a i ≤ 1) ∧
      ∀ i ∈ s, Tendsto (fun n ↦ μ (φ n) i) atTop (𝓝 (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ ↦ 0, strictMono_id, by simp, by simp, by simp⟩
  | @insert i₀ s hi₀ ih =>
    obtain ⟨φ₁, a₁, hφ₁, ha₁_nn, ha₁_le, ha₁_lim⟩ :=
      ih (fun n i hi ↦ hμ_nn n i (Finset.mem_insert_of_mem hi))
        (fun n i hi ↦ hμ_le n i (Finset.mem_insert_of_mem hi))
    obtain ⟨b₀, hb₀_mem, φ₂, hφ₂, hb₀_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun n ↦
        ⟨hμ_nn (φ₁ n) i₀ (Finset.mem_insert_self i₀ s),
          hμ_le (φ₁ n) i₀ (Finset.mem_insert_self i₀ s)⟩
    refine ⟨φ₁ ∘ φ₂, fun i ↦ if i = i₀ then b₀ else a₁ i, hφ₁.comp hφ₂, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hb₀_mem.1
      · simp only [ne_of_mem_of_not_mem hi' hi₀, ↓reduceIte]; exact ha₁_nn i hi'
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hb₀_mem.2
      · simp only [ne_of_mem_of_not_mem hi' hi₀, ↓reduceIte]; exact ha₁_le i hi'
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa [Function.comp_def] using hb₀_lim
      · simp only [ne_of_mem_of_not_mem hi' hi₀, ↓reduceIte]
        exact (ha₁_lim i hi').comp hφ₂.tendsto_atTop

private lemma norm_fst_le_prodL2 {H : Type*} [NormedAddCommGroup H]
    (y : WithLp 2 (H × H)) : ‖y.fst‖ ≤ ‖y‖ := by
  have hsq : ‖y.fst‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖y.snd‖]
  nlinarith [norm_nonneg y.fst, norm_nonneg y]

private lemma norm_snd_le_prodL2 {H : Type*} [NormedAddCommGroup H]
    (y : WithLp 2 (H × H)) : ‖y.snd‖ ≤ ‖y‖ := by
  have hsq : ‖y.snd‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖y.fst‖]
  nlinarith [norm_nonneg y.snd, norm_nonneg y]

private lemma norm_toLp_zero_right {H : Type*} [NormedAddCommGroup H]
    (x : H) : ‖WithLp.toLp 2 (x, (0 : H))‖ = ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 (x, (0 : H))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : H))), norm_nonneg x]

private lemma norm_toLp_zero_left {H : Type*} [NormedAddCommGroup H]
    (x : H) : ‖WithLp.toLp 2 ((0 : H), x)‖ = ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : H), x)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : H), x)), norm_nonneg x]

private lemma isClosed_inter_le_of_lowerSemicontinuousAt {X : Type*} [TopologicalSpace X]
    {S : Set X} {h : X → ℝ} (hS : IsClosed S) (hh : ∀ x ∈ S, LowerSemicontinuousAt h x)
    (a : ℝ) : IsClosed (S ∩ {x | h x ≤ a}) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxS : x ∈ S
  · have hlt : a < h x := lt_of_not_ge fun hle ↦ hx ⟨hxS, hle⟩
    filter_upwards [(hh x hxS) a hlt] with y hy hmem
    exact not_le_of_gt hy hmem.2
  · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy hmem
    exact hy hmem.1

private lemma isClosed_inter_le_of_continuousOn {X : Type*} [TopologicalSpace X]
    {S : Set X} {h : X → ℝ} (hS : IsClosed S) (hh : ContinuousOn h S)
    (a : ℝ) : IsClosed (S ∩ {x | h x ≤ a}) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxS : x ∈ S
  · have hlt : a < h x := lt_of_not_ge fun hle ↦ hx ⟨hxS, hle⟩
    have hmem_nhds : h ⁻¹' Ioi a ∈ 𝓝[S] x := (hh x hxS) (isOpen_Ioi.mem_nhds hlt)
    rw [mem_nhdsWithin] at hmem_nhds
    obtain ⟨U, hU_open, hxU, hUS⟩ := hmem_nhds
    filter_upwards [hU_open.mem_nhds hxU] with y hyU hmem
    exact not_le_of_gt (hUS ⟨hyU, hmem.1⟩) hmem.2
  · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy hmem
    exact hy hmem.1

private lemma hasFDerivAt_sqrt_norm_sub_sq_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z₀ : H) {η : ℝ} (hη : 0 < η) (z : H) :
    ∃ g : H, HasFDerivAt (fun x : H ↦ Real.sqrt (‖x - z₀‖ ^ 2 + η ^ 2)) (innerSL ℝ g) z ∧
      ‖g‖ ≤ 1 := by
  let r : ℝ := Real.sqrt (‖z - z₀‖ ^ 2 + η ^ 2)
  have hpos : 0 < ‖z - z₀‖ ^ 2 + η ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
  let g : H := r⁻¹ • (z - z₀)
  refine ⟨g, ?_, ?_⟩
  · have hsub : HasFDerivAt (fun x : H ↦ x - z₀) (ContinuousLinearMap.id ℝ H) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀
    have hsq : HasFDerivAt (fun x : H ↦ ‖x - z₀‖ ^ 2 + η ^ 2)
        ((2 : ℝ) • innerSL ℝ (z - z₀)) z := by
      have h1 := ((hasStrictFDerivAt_norm_sq (z - z₀)).hasFDerivAt.comp z hsub).add_const (η ^ 2)
      rw [ContinuousLinearMap.comp_id] at h1
      have heq : ((2 : ℕ) • innerSL ℝ (z - z₀)) = ((2 : ℝ) • innerSL ℝ (z - z₀)) := by
        ext v; simp
      rw [heq] at h1
      exact h1
    convert hsq.sqrt hpos.ne' using 1
    ext v
    simp only [g, r, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp [hr_pos.ne']
  · dsimp [g, r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
    have hle : ‖z - z₀‖ ^ 2 ≤ (Real.sqrt (‖z - z₀‖ ^ 2 + η ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith [sq_nonneg η]
    nlinarith [norm_nonneg (z - z₀)]

/-- If `zBar ∈ Metric.ball z₀ r` minimizes `z ↦ φ z + ψ z` on `Metric.closedBall z₀ r` where
`HasFDerivAt ψ g zBar`, then
`-(InnerProductSpace.toDual ℝ H).symm g ∈ hilbertFrechetSubdiffReal φ zBar`. -/
private lemma neg_toDual_symm_mem_hilbertFrechetSubdiffReal_of_isMinOn_ball {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {φ ψ : H → ℝ}
    {g : StrongDual ℝ H} {z₀ zBar : H} {r : ℝ} (hzBar : zBar ∈ Metric.ball z₀ r)
    (hmin : ∀ z ∈ Metric.closedBall z₀ r, φ zBar + ψ zBar ≤ φ z + ψ z)
    (hψ : HasFDerivAt ψ g zBar) :
    -(InnerProductSpace.toDual ℝ H).symm g ∈ hilbertFrechetSubdiffReal φ zBar := by
  let w : H := (InnerProductSpace.toDual ℝ H).symm g
  have hw_eval : ∀ v : H, g v = ⟪w, v⟫_ℝ := fun v ↦ by
    have h1 : InnerProductSpace.toDual ℝ H w = g :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply g
    exact (DFunLike.congr_fun h1 v).symm.trans
      (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := w) (y := v))
  rw [mem_hilbertFrechetSubdiffReal_iff_eventually]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hzBar)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hψ.isLittleO.bound hε)
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball z₀ r := hball₁ (lt_of_lt_of_le hz (min_le_left _ _))
  have hz_rem : ‖ψ z - ψ zBar - g (z - zBar)‖ ≤ ε * ‖z - zBar‖ := by
    simpa [Real.norm_eq_abs] using hball₂ (lt_of_lt_of_le hz (min_le_right _ _))
  have h1 := hmin z (Metric.ball_subset_closedBall hz_ball)
  have h2 : ψ z - ψ zBar ≤ ⟪w, z - zBar⟫_ℝ + ε * ‖z - zBar‖ := by
    rw [← hw_eval]; linarith [(le_abs_self (ψ z - ψ zBar - g (z - zBar))).trans hz_rem]
  rw [inner_neg_left]
  linarith

/-- Smooth Borwein–Preiss localization converting an `ε`-Fréchet subgradient of a continuous
function on `Metric.closedBall z₀ r` into an exact Fréchet subgradient at a nearby point. -/
lemma exists_mem_hilbertFrechetSubdiffReal_near_of_approx {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {z₀ v : H}
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hcont : ContinuousOn φ (Metric.closedBall z₀ r))
    (happrox : ∀ z ∈ Metric.closedBall z₀ r, φ z₀ + ⟪v, z - z₀⟫_ℝ - ε * ‖z - z₀‖ ≤ φ z) :
    ∃ (z' v' : H), z' ∈ Metric.ball z₀ r ∧ ‖z' - z₀‖ ≤ ε / 2 ∧
      v' ∈ hilbertFrechetSubdiffReal φ z' ∧ ‖v' - v‖ ≤ 2 * ε := by
  classical
  let lam : ℝ := min (ε / 2) (r / 2)
  let εBP : ℝ := (ε * lam) / 16
  have hlam : 0 < lam := lt_min (half_pos hε) (half_pos hr)
  have hεBP : 0 < εBP := by dsimp [εBP]; positivity
  let η : ℝ := εBP / (2 * ε)
  have hη : 0 < η := by dsimp [η]; positivity
  let s : H → ℝ := fun z ↦ Real.sqrt (‖z - z₀‖ ^ 2 + η ^ 2)
  let base : H → ℝ := fun z ↦ φ z - ⟪v, z - z₀⟫_ℝ + ε * s z
  let Φ : H → EReal := fun z ↦ if z ∈ Metric.closedBall z₀ r then (base z : EReal) else ⊤
  have hbase_cont : ContinuousOn base (Metric.closedBall z₀ r) := by
    refine (hcont.sub
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn).add
      (continuousOn_const.mul ?_)
    exact (((continuous_id.sub continuous_const).norm.pow 2).add
      continuous_const).sqrt.continuousOn
  have hΦ_lsc : LowerSemicontinuous Φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    cases a using EReal.rec with
    | bot =>
      have hempty : Φ ⁻¹' Iic (⊥ : EReal) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, Φ]; split_ifs <;> simp
      rw [hempty]; exact isClosed_empty
    | top => simp
    | coe a =>
      have heq : Φ ⁻¹' Iic (a : EReal) = Metric.closedBall z₀ r ∩ {z | base z ≤ a} := by
        ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Φ]
        split_ifs with hz
        · simp only [Set.mem_Iic, EReal.coe_le_coe_iff, hz, true_and]; rfl
        · simp [hz]
      rw [heq]
      exact isClosed_inter_le_of_continuousOn Metric.isClosed_closedBall hbase_cont a
  have hΦ_bdd : ∃ m : ℝ, ∀ z : H, (m : EReal) ≤ Φ z := by
    refine ⟨φ z₀, fun z ↦ ?_⟩
    dsimp [Φ]; split_ifs with hz
    · rw [EReal.coe_le_coe_iff]
      have hs_ge : ‖z - z₀‖ ≤ s z := by
        dsimp [s]
        have h1 : ‖z - z₀‖ ^ 2 ≤ (Real.sqrt (‖z - z₀‖ ^ 2 + η ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg η]
        nlinarith [norm_nonneg (z - z₀), Real.sqrt_nonneg (‖z - z₀‖ ^ 2 + η ^ 2)]
      have hmul : ε * ‖z - z₀‖ ≤ ε * s z := mul_le_mul_of_nonneg_left hs_ge hε.le
      dsimp [base]; linarith [happrox z hz]
    · exact le_top
  have hz₀_mem : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have hΦ_z₀ : Φ z₀ = (base z₀ : EReal) := by simp only [Φ, hz₀_mem, ↓reduceIte]
  have hΦ_min : ∀ z : H, Φ z₀ ≤ Φ z + (εBP : EReal) := fun z ↦ by
    rw [hΦ_z₀]; dsimp [Φ]; split_ifs with hz
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hs0 : s z₀ = η := by simp [s, Real.sqrt_sq hη.le]
      have hbase0 : base z₀ = φ z₀ + ε * η := by simp [base, hs0]
      have hεη : ε * η ≤ εBP := by
        dsimp [η]; field_simp [hε.ne']; linarith
      have hs_ge : ‖z - z₀‖ ≤ s z := by
        dsimp [s]
        have h1 : ‖z - z₀‖ ^ 2 ≤ (Real.sqrt (‖z - z₀‖ ^ 2 + η ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg η]
        nlinarith [norm_nonneg (z - z₀), Real.sqrt_nonneg (‖z - z₀‖ ^ 2 + η ^ 2)]
      have hmul : ε * ‖z - z₀‖ ≤ ε * s z := mul_le_mul_of_nonneg_left hs_ge hε.le
      have hm_le : φ z₀ ≤ base z := by
        dsimp [base]; linarith [happrox z hz]
      linarith
    · simp
  obtain ⟨z', ψ, gBP, hz'_lam, _, _, hΦ_min', hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min zero_lt_one zero_lt_one
      (fun y ↦ ⟨by rw [one_mul], by rw [one_mul]⟩) norm_zero norm_neg norm_add_le
      (fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt)
      hΦ_lsc hΦ_bdd hεBP hlam (by rw [hΦ_z₀]; exact EReal.coe_ne_top _) hΦ_min
  have hz'_dist : ‖z' - z₀‖ ≤ ε / 2 := hz'_lam.trans (min_le_left _ _)
  have hz'_ball : z' ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlam_r : lam ≤ r / 2 := min_le_right _ _
    linarith
  have hz'_closed : z' ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz'_ball
  have hΦ_z' : Φ z' = (base z' : EReal) := by simp only [Φ, hz'_closed, ↓reduceIte]
  obtain ⟨gs, hgs_deriv, hgs_norm⟩ := hasFDerivAt_sqrt_norm_sub_sq_add z₀ hη z'
  let totalPert : H → ℝ := fun z ↦ -⟪v, z - z₀⟫_ℝ + ε * s z + ψ z
  let gTot : StrongDual ℝ H := -(innerSL ℝ v) + ε • innerSL ℝ gs + gBP
  have htot_deriv : HasFDerivAt totalPert gTot z' := by
    have hv_deriv : HasFDerivAt (fun z : H ↦ -⟪v, z - z₀⟫_ℝ) (-(innerSL ℝ v)) z' := by
      have h1 := ((innerSL ℝ v).hasFDerivAt.comp z'
        ((hasFDerivAt_id (𝕜 := ℝ) z').sub_const z₀)).neg
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    exact (hv_deriv.add (hgs_deriv.const_mul ε)).add hψ_deriv
  have hmin_ball : ∀ z ∈ Metric.closedBall z₀ r, φ z' + totalPert z' ≤ φ z + totalPert z := by
    intro z hz
    have h1 := hΦ_min' z
    simp only [hΦ_z', Φ, hz, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    dsimp [base, totalPert] at h1 ⊢; linarith
  let v' : H := -(InnerProductSpace.toDual ℝ H).symm gTot
  refine ⟨z', v', hz'_ball, hz'_dist,
    neg_toDual_symm_mem_hilbertFrechetSubdiffReal_of_isMinOn_ball hz'_ball hmin_ball htot_deriv, ?_⟩
  have hv'_eq : v' = v - ε • gs - (InnerProductSpace.toDual ℝ H).symm gBP := by
    apply (InnerProductSpace.toDual ℝ H).injective
    dsimp [v', gTot]
    rw [map_neg, LinearIsometryEquiv.apply_symm_apply]
    ext u
    simp only [neg_apply, add_apply, sub_apply, smul_apply, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have hdiff_eq : v' - v = -(ε • gs + (InnerProductSpace.toDual ℝ H).symm gBP) := by
    rw [hv'_eq]; abel
  rw [hdiff_eq, norm_neg]
  have h2 : ‖ε • gs + (InnerProductSpace.toDual ℝ H).symm gBP‖ ≤
      ‖ε • gs‖ + ‖(InnerProductSpace.toDual ℝ H).symm gBP‖ := norm_add_le _ _
  have h3 : ‖ε • gs‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le hgs_norm
  have h4 : ‖(InnerProductSpace.toDual ℝ H).symm gBP‖ ≤ ε := by
    rw [LinearIsometryEquiv.norm_map]
    have hcalc : (32 * 1 * εBP) / (3 * lam) = (2 / 3) * ε := by
      dsimp [εBP]; field_simp [hlam.ne']; norm_num
    linarith
  linarith

/-- Diagonal Borwein–Preiss variational minimization on `WithLp 2 (H × H)` for Theorem 1. -/
private lemma exists_borwein_preiss_diagonal_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {xBar z₀ v₀ : H} {K : ℝ≥0}
    {r₀ δ ρ₀ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hρ₀ : 0 < ρ₀)
    (hLip : LipschitzOnWith K f (Metric.closedBall xBar r₀))
    (hg_lsc : ∀ z ∈ Metric.closedBall xBar r₀, LowerSemicontinuousAt g z)
    (hz₀_ball : ‖z₀ - xBar‖ < r₀ / 2) (_hz₀_δ : ‖z₀ - xBar‖ < δ / 2)
    (hg_z₀ : g z₀ ≤ g xBar + δ / 2)
    (hball₀ : ∀ ⦃y : H⦄, dist y z₀ < ρ₀ →
      f z₀ + g z₀ + ⟪v₀, y - z₀⟫_ℝ - (δ / 4) * ‖y - z₀‖ ≤ f y + g y) :
    let ρ₁ := min (r₀ / 2) (min ρ₀ (δ / 2))
    let lamBP := min (ρ₁ / 4) (δ / (4 * ((K : ℝ) + ‖v₀‖ + 1)))
    let εBP := (δ * lamBP) / 32
    let M := ((K : ℝ) + ‖v₀‖ + δ / 4) ^ 2 / (4 * εBP) + 1
    let y₀ : WithLp 2 (H × H) := WithLp.toLp 2 (z₀, z₀)
    let base : WithLp 2 (H × H) → ℝ := fun y ↦
      f y.fst + g y.snd - ⟪v₀, y.fst - z₀⟫_ℝ + (δ / 4) * ‖y.fst - z₀‖ + M * ‖y.fst - y.snd‖ ^ 2
    ∃ (yBar : WithLp 2 (H × H)) (ψ : WithLp 2 (H × H) → ℝ)
      (gBP : StrongDual ℝ (WithLp 2 (H × H))),
      0 < ρ₁ ∧ 0 < lamBP ∧ 0 < εBP ∧ 0 < M ∧
      yBar ∈ Metric.ball y₀ (ρ₁ / 2) ∧
      yBar.fst ∈ Metric.ball xBar r₀ ∧ yBar.snd ∈ Metric.ball xBar r₀ ∧
      ‖yBar.fst - z₀‖ ≤ lamBP ∧ ‖yBar.snd - z₀‖ ≤ lamBP ∧
      g yBar.snd ≤ g xBar + δ ∧
      (∀ y ∈ Metric.closedBall y₀ (ρ₁ / 2), base yBar + ψ yBar ≤ base y + ψ y) ∧
      HasFDerivAt ψ gBP yBar ∧
      ‖gBP‖ ≤ 32 * 1 * εBP / (3 * lamBP) := by
  classical
  intro ρ₁ lamBP εBP M y₀ base
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hr₀) (lt_min hρ₀ (half_pos hδ))
  have hρ₁_r₀ : ρ₁ ≤ r₀ / 2 := min_le_left _ _
  have hρ₁_ρ₀ : ρ₁ ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁_δ : ρ₁ ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlamBP : 0 < lamBP := lt_min (by positivity) (by positivity)
  have hεBP : 0 < εBP := by dsimp [εBP]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let Y := WithLp 2 (H × H)
  have hy_mem_balls : ∀ y : Y, y ∈ Metric.closedBall y₀ (ρ₁ / 2) →
      y.fst ∈ Metric.ball xBar r₀ ∧ y.snd ∈ Metric.ball xBar r₀ ∧
      ‖y.fst - z₀‖ ≤ ρ₁ / 2 ∧ ‖y.snd - z₀‖ ≤ ρ₁ / 2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 : ‖y.fst - z₀‖ ≤ ρ₁ / 2 := (norm_fst_le_prodL2 (y - y₀)).trans hy
    have h2 : ‖y.snd - z₀‖ ≤ ρ₁ / 2 := (norm_snd_le_prodL2 (y - y₀)).trans hy
    refine ⟨?_, ?_, h1, h2⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y.fst - xBar‖ ≤ ‖y.fst - z₀‖ + ‖z₀ - xBar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y.snd - xBar‖ ≤ ‖y.snd - z₀‖ + ‖z₀ - xBar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  let Φ : Y → EReal := fun y ↦ if y ∈ Metric.closedBall y₀ (ρ₁ / 2) then (base y : EReal) else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    cases a using EReal.rec with
    | bot =>
      have hempty : Φ ⁻¹' Iic (⊥ : EReal) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, Φ]; split_ifs <;> simp
      rw [hempty]; exact isClosed_empty
    | top => simp
    | coe a =>
      have heq : Φ ⁻¹' Iic (a : EReal) = Metric.closedBall y₀ (ρ₁ / 2) ∩ {y | base y ≤ a} := by
        ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Φ]
        split_ifs with hy
        · simp only [Set.mem_Iic, EReal.coe_le_coe_iff, hy, true_and]; rfl
        · simp [hy]
      rw [heq]
      refine isClosed_inter_le_of_lowerSemicontinuousAt Metric.isClosed_closedBall
        (fun y hy ↦ ?_) a
      obtain ⟨hu_ball, hv_ball, _, _⟩ := hy_mem_balls y hy
      have hf_cont : ContinuousAt (fun z : Y ↦ f z.fst) y :=
        (hLip.continuousOn.continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu_ball)
            Metric.ball_subset_closedBall)).comp
          (WithLp.fstL 2 ℝ H H).continuous.continuousAt
      have hg_at : LowerSemicontinuousAt (fun z : Y ↦ g z.snd) y :=
        (hg_lsc y.snd (Metric.ball_subset_closedBall hv_ball)).comp
          (WithLp.sndL 2 ℝ H H).continuous.continuousAt
      have hrest_cont : ContinuousAt
          (fun z : Y ↦ -⟪v₀, z.fst - z₀⟫_ℝ + (δ / 4) * ‖z.fst - z₀‖ +
            M * ‖z.fst - z.snd‖ ^ 2) y := by
        have hfst : ContinuousAt (fun z : Y ↦ z.fst) y :=
          (WithLp.fstL 2 ℝ H H).continuous.continuousAt
        have hsnd : ContinuousAt (fun z : Y ↦ z.snd) y :=
          (WithLp.sndL 2 ℝ H H).continuous.continuousAt
        exact ((continuousAt_const.inner (hfst.sub continuousAt_const)).neg.add
          (continuousAt_const.mul (hfst.sub continuousAt_const).norm)).add
          (continuousAt_const.mul ((hfst.sub hsnd).norm.pow 2))
      convert (hf_cont.lowerSemicontinuousAt.add hg_at).add hrest_cont.lowerSemicontinuousAt using 1
      ext z; dsimp [base]; ring
  have hΦ_min : ∀ y : Y, Φ y₀ ≤ Φ y + (εBP : EReal) := fun y ↦ by
    have hy₀_mem : y₀ ∈ Metric.closedBall y₀ (ρ₁ / 2) :=
      Metric.mem_closedBall_self (half_pos hρ₁).le
    simp only [Φ, hy₀_mem, ↓reduceIte]
    split_ifs with hy
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      obtain ⟨hu_ball, hv_ball, hu_z₀, hv_z₀⟩ := hy_mem_balls y hy
      have hv_lt_ρ₀ : dist y.snd z₀ < ρ₀ := by
        rw [dist_eq_norm]; linarith [hρ₁_ρ₀]
      have hfrech := hball₀ hv_lt_ρ₀
      have hflip : f y.snd - f y.fst ≤ (K : ℝ) * ‖y.fst - y.snd‖ := by
        have hd₂ := (lipschitzOnWith_iff_dist_le_mul.mp hLip) y.snd
          (Metric.ball_subset_closedBall hv_ball) y.fst (Metric.ball_subset_closedBall hu_ball)
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd₂
        exact (le_abs_self _).trans hd₂
      have hinner_diff : ⟪v₀, y.fst - z₀⟫_ℝ - ⟪v₀, y.snd - z₀⟫_ℝ ≤ ‖v₀‖ * ‖y.fst - y.snd‖ := by
        have hsub : (y.fst - z₀) - (y.snd - z₀) = y.fst - y.snd := by abel
        rw [← inner_sub_right, hsub]
        exact real_inner_le_norm v₀ (y.fst - y.snd)
      have hnorm_tri : ‖y.snd - z₀‖ ≤ ‖y.fst - z₀‖ + ‖y.fst - y.snd‖ := by
        have hsub : y.snd - z₀ = (y.fst - z₀) - (y.fst - y.snd) := by abel
        rw [hsub]; exact norm_sub_le _ _
      have hamgm : ((K : ℝ) + ‖v₀‖ + δ / 4) * ‖y.fst - y.snd‖ ≤
          M * ‖y.fst - y.snd‖ ^ 2 + εBP := by
        have hsq : 0 ≤ (((K : ℝ) + ‖v₀‖ + δ / 4) - 2 * M * ‖y.fst - y.snd‖) ^ 2 := sq_nonneg _
        have hM_ge : ((K : ℝ) + ‖v₀‖ + δ / 4) ^ 2 ≤ 4 * M * εBP := by
          dsimp [M]; field_simp [hεBP.ne']; nlinarith
        nlinarith [norm_nonneg (y.fst - y.snd)]
      have hbase0 : base y₀ = f z₀ + g z₀ := by simp [base, y₀]
      rw [hbase0]
      have heps_mul := mul_le_mul_of_nonneg_left hnorm_tri (by positivity : (0 : ℝ) ≤ δ / 4)
      have hdist2 : (δ / 4) * (‖y.fst - z₀‖ + ‖y.fst - y.snd‖) =
          (δ / 4) * ‖y.fst - z₀‖ + (δ / 4) * ‖y.fst - y.snd‖ := by ring
      rw [hdist2] at heps_mul
      calc f z₀ + g z₀
          ≤ (f y.snd + g y.snd) - ⟪v₀, y.snd - z₀⟫_ℝ + (δ / 4) * ‖y.snd - z₀‖ := by linarith
        _ ≤ (f y.fst + (K : ℝ) * ‖y.fst - y.snd‖ + g y.snd) +
              (-⟪v₀, y.fst - z₀⟫_ℝ + ‖v₀‖ * ‖y.fst - y.snd‖) +
              ((δ / 4) * ‖y.fst - z₀‖ + (δ / 4) * ‖y.fst - y.snd‖) := by linarith
        _ = f y.fst + g y.snd - ⟪v₀, y.fst - z₀⟫_ℝ + (δ / 4) * ‖y.fst - z₀‖ +
              ((K : ℝ) + ‖v₀‖ + δ / 4) * ‖y.fst - y.snd‖ := by ring
        _ ≤ base y + εBP := by dsimp [base]; linarith
    · simp
  have hΦ_bdd : ∃ m : ℝ, ∀ y : Y, (m : EReal) ≤ Φ y := by
    refine ⟨f z₀ + g z₀ - εBP, fun y ↦ ?_⟩
    have h1 := hΦ_min y
    have hy₀_mem : y₀ ∈ Metric.closedBall y₀ (ρ₁ / 2) :=
      Metric.mem_closedBall_self (half_pos hρ₁).le
    simp only [Φ, hy₀_mem, ↓reduceIte] at h1 ⊢
    split_ifs at h1 ⊢ with hy
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [EReal.coe_le_coe_iff]; dsimp [base, y₀] at h1 ⊢; simp at h1; linarith
    · exact le_top
  obtain ⟨yBar, ψ, gBP, hyBar_lam, _, hΦ_le, hΦ_min', hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min zero_lt_one zero_lt_one
      (fun y ↦ ⟨by rw [one_mul], by rw [one_mul]⟩) norm_zero norm_neg norm_add_le
      (fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt)
      hΦ_lsc hΦ_bdd hεBP hlamBP (by
        have hy₀_mem : y₀ ∈ Metric.closedBall y₀ (ρ₁ / 2) :=
          Metric.mem_closedBall_self (half_pos hρ₁).le
        simp only [Φ, hy₀_mem, ↓reduceIte]; exact EReal.coe_ne_top _) hΦ_min
  have hyBar_ball : yBar ∈ Metric.ball y₀ (ρ₁ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : lamBP ≤ ρ₁ / 4 := min_le_left _ _
    linarith
  obtain ⟨huBar_ball, hvBar_ball, _, _⟩ :=
    hy_mem_balls yBar (Metric.ball_subset_closedBall hyBar_ball)
  have huBar_z₀ : ‖yBar.fst - z₀‖ ≤ lamBP := (norm_fst_le_prodL2 (yBar - y₀)).trans hyBar_lam
  have hvBar_z₀ : ‖yBar.snd - z₀‖ ≤ lamBP := (norm_snd_le_prodL2 (yBar - y₀)).trans hyBar_lam
  have hg_vBar : g yBar.snd ≤ g xBar + δ := by
    have hy₀_mem : y₀ ∈ Metric.closedBall y₀ (ρ₁ / 2) :=
      Metric.mem_closedBall_self (half_pos hρ₁).le
    have hyBar_mem : yBar ∈ Metric.closedBall y₀ (ρ₁ / 2) :=
      Metric.ball_subset_closedBall hyBar_ball
    simp only [Φ, hyBar_mem, hy₀_mem, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hΦ_le
    have hbase0 : base y₀ = f z₀ + g z₀ := by simp [base, y₀]
    rw [hbase0] at hΦ_le
    have hflip : f z₀ - f yBar.fst ≤ (K : ℝ) * ‖yBar.fst - z₀‖ := by
      have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLip) z₀
        (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)) yBar.fst
        (Metric.ball_subset_closedBall huBar_ball)
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
      exact (le_abs_self _).trans hd
    have hinner_u : ⟪v₀, yBar.fst - z₀⟫_ℝ ≤ ‖v₀‖ * ‖yBar.fst - z₀‖ := real_inner_le_norm _ _
    have hlam_bound : ((K : ℝ) + ‖v₀‖) * lamBP ≤ δ / 2 := by
      have h2 : lamBP ≤ δ / (4 * ((K : ℝ) + ‖v₀‖ + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have hmul_u : ((K : ℝ) + ‖v₀‖) * ‖yBar.fst - z₀‖ ≤ ((K : ℝ) + ‖v₀‖) * lamBP :=
      mul_le_mul_of_nonneg_left huBar_z₀ (by positivity)
    dsimp [base] at hΦ_le
    nlinarith [sq_nonneg ‖yBar.fst - yBar.snd‖, norm_nonneg (yBar.fst - z₀)]
  refine ⟨yBar, ψ, gBP, hρ₁, hlamBP, hεBP, hM_pos, hyBar_ball, huBar_ball, hvBar_ball,
    huBar_z₀, hvBar_z₀, hg_vBar, fun y hy ↦ ?_, hψ_deriv, hgBP_norm⟩
  have hyBar_mem : yBar ∈ Metric.closedBall y₀ (ρ₁ / 2) := Metric.ball_subset_closedBall hyBar_ball
  have h1 := hΦ_min' y
  simp only [Φ, hyBar_mem, hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  exact h1

/-- One diagonal approximation step for Theorem 1 (`\label{lemma3}`): given `z₀` near `xBar` and
`v₀ ∈ hilbertFrechetSubdiffReal (fun z ↦ f z + g z) z₀`, constructs nearby points `u', v'` and exact
Fréchet subgradients `p' ∈ hilbertFrechetSubdiffReal f u'`, `q' ∈ hilbertFrechetSubdiffReal g v'`
with `‖(p' + q') - v₀‖ ≤ 2 * δ` and `‖p'‖ ≤ K`. -/
private lemma exists_frechet_pair_approx_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {xBar z₀ v₀ : H} {K : ℝ≥0}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hLip : LipschitzOnWith K f (Metric.closedBall xBar r₀))
    (hg_lsc : ∀ z ∈ Metric.closedBall xBar r₀, LowerSemicontinuousAt g z)
    (hz₀_ball : ‖z₀ - xBar‖ < r₀ / 2) (hz₀_δ : ‖z₀ - xBar‖ < δ / 2)
    (hg_z₀ : g z₀ ≤ g xBar + δ / 2)
    (hv₀ : v₀ ∈ hilbertFrechetSubdiffReal (fun z ↦ f z + g z) z₀) :
    ∃ (u' v' p' q' : H), u' ∈ Metric.ball xBar r₀ ∧ v' ∈ Metric.ball xBar r₀ ∧
      ‖u' - xBar‖ < δ ∧ ‖v' - xBar‖ < δ ∧ g v' ≤ g xBar + δ ∧
      p' ∈ hilbertFrechetSubdiffReal f u' ∧ q' ∈ hilbertFrechetSubdiffReal g v' ∧
      ‖p'‖ ≤ K ∧ ‖(p' + q') - v₀‖ ≤ 2 * δ := by
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.eventually_nhds_iff.1
    ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv₀) (δ / 4) (by positivity))
  obtain ⟨yBar, ψ, gBP, hρ₁, hlamBP, hεBP, hM_pos, hyBar_ball, huBar_ball, hvBar_ball,
    huBar_z₀, hvBar_z₀, hg_vBar, hbase_min, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_diagonal_min hr₀ hδ hρ₀ hLip hg_lsc hz₀_ball hz₀_δ hg_z₀ hball₀
  set ρ₁ := min (r₀ / 2) (min ρ₀ (δ / 2))
  set lamBP := min (ρ₁ / 4) (δ / (4 * ((K : ℝ) + ‖v₀‖ + 1)))
  set εBP := (δ * lamBP) / 32
  set M := ((K : ℝ) + ‖v₀‖ + δ / 4) ^ 2 / (4 * εBP) + 1
  let Y := WithLp 2 (H × H)
  let y₀ : Y := WithLp.toLp 2 (z₀, z₀)
  let uBar : H := yBar.fst
  let vBar : H := yBar.snd
  have hρ₁_r₀ : ρ₁ ≤ r₀ / 2 := min_le_left _ _
  have hρ₁_δ : ρ₁ ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlamBP_δ : lamBP ≤ δ / 4 := by
    have h1 : lamBP ≤ ρ₁ / 4 := min_le_left _ _
    linarith
  have hvBar_xBar : ‖vBar - xBar‖ < δ := by
    have htri : ‖vBar - xBar‖ ≤ ‖vBar - z₀‖ + ‖z₀ - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have hy_mem_balls : ∀ y : Y, y ∈ Metric.closedBall y₀ (ρ₁ / 2) →
      y.fst ∈ Metric.ball xBar r₀ ∧ y.snd ∈ Metric.ball xBar r₀ := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 : ‖y.fst - z₀‖ ≤ ρ₁ / 2 := (norm_fst_le_prodL2 (y - y₀)).trans hy
    have h2 : ‖y.snd - z₀‖ ≤ ρ₁ / 2 := (norm_snd_le_prodL2 (y - y₀)).trans hy
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y.fst - xBar‖ ≤ ‖y.fst - z₀‖ + ‖z₀ - xBar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y.snd - xBar‖ ≤ ‖y.snd - z₀‖ + ‖z₀ - xBar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  obtain ⟨r_ball, hr_ball, hsub_ball⟩ :=
    Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hyBar_ball)
  let r_loc : ℝ := min (r_ball / 2) (δ / 4)
  have hr_loc : 0 < r_loc := lt_min (half_pos hr_ball) (by positivity)
  have h1_ball : ∀ u ∈ Metric.closedBall uBar r_loc,
      WithLp.toLp 2 (u, vBar) ∈ Metric.closedBall y₀ (ρ₁ / 2) := fun u hu ↦ by
    apply Metric.ball_subset_closedBall; apply hsub_ball; rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : WithLp.toLp 2 (u, vBar) - yBar = WithLp.toLp 2 (u - uBar, (0 : H)) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [vBar]))
    rw [hdiff, norm_toLp_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    linarith [min_le_left (r_ball / 2) (δ / 4)]
  have h2_ball : ∀ v ∈ Metric.closedBall vBar r_loc,
      WithLp.toLp 2 (uBar, v) ∈ Metric.closedBall y₀ (ρ₁ / 2) := fun v hv ↦ by
    apply Metric.ball_subset_closedBall; apply hsub_ball; rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : WithLp.toLp 2 (uBar, v) - yBar = WithLp.toLp 2 ((0 : H), v - vBar) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [uBar]) rfl)
    rw [hdiff, norm_toLp_zero_left]
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    linarith [min_le_left (r_ball / 2) (δ / 4)]
  let inR : H →L[ℝ] Y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H H)
  let gBP_v : StrongDual ℝ H := gBP.comp inR
  have hgBP_v_norm : ‖gBP_v‖ ≤ δ / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hinR_norm : ‖inR h‖ = ‖h‖ := norm_toLp_zero_left h
    have hcalc : (32 * 1 * εBP) / (3 * lamBP) = δ / 3 := by
      dsimp [εBP]; field_simp [hlamBP.ne']
    calc ‖gBP_v h‖ = ‖gBP (inR h)‖ := rfl
      _ ≤ ‖gBP‖ * ‖inR h‖ := gBP.le_opNorm _
      _ ≤ (δ / 3) * ‖h‖ := by
        rw [hinR_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  let pertV : H → ℝ := fun v ↦ M * ‖uBar - v‖ ^ 2 + ψ (WithLp.toLp 2 (uBar, v))
  let dPertV : StrongDual ℝ H := -((2 * M) • innerSL ℝ (uBar - vBar)) + gBP_v
  have hpertV_deriv : HasFDerivAt pertV dPertV vBar := by
    have hsq : HasFDerivAt (fun v : H ↦ M * ‖uBar - v‖ ^ 2)
        (-((2 * M) • innerSL ℝ (uBar - vBar))) vBar := by
      have hsub : HasFDerivAt (fun v : H ↦ uBar - v) (-ContinuousLinearMap.id ℝ H) vBar := by
        simpa [sub_eq_add_neg] using (hasFDerivAt_id (𝕜 := ℝ) vBar).neg.const_add uBar
      have h1 := ((hasStrictFDerivAt_norm_sq (uBar - vBar)).hasFDerivAt.comp vBar hsub).const_mul M
      convert h1 using 1
      · rfl
      · ext h
        simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul,
          nsmul_eq_mul, Nat.cast_ofNat]
        ring
    have hψ_v : HasFDerivAt (fun v : H ↦ ψ (WithLp.toLp 2 (uBar, v))) gBP_v vBar := by
      have haff : HasFDerivAt (fun v : H ↦ WithLp.toLp 2 (uBar, v)) inR vBar := by
        convert (inR.hasFDerivAt (x := vBar)).const_add (WithLp.toLp 2 (uBar, (0 : H))) using 1
        ext v
        exact WithLp.ofLp_injective 2 (Prod.ext (add_zero uBar).symm (zero_add v).symm)
      exact hψ_deriv.comp vBar haff
    exact hsq.add hψ_v
  have hmin_v : ∀ v ∈ Metric.closedBall vBar r_loc, g vBar + pertV vBar ≤ g v + pertV v := by
    intro v hv
    have h1 := hbase_min (WithLp.toLp 2 (uBar, v)) (h2_ball v hv)
    dsimp [pertV, uBar, vBar] at h1 ⊢
    have hyBar_eq : WithLp.toLp 2 (WithLp.fst yBar, WithLp.snd yBar) = yBar := rfl
    rw [hyBar_eq]
    linarith
  let q' : H := -(InnerProductSpace.toDual ℝ H).symm dPertV
  have hq'_frech : q' ∈ hilbertFrechetSubdiffReal g vBar :=
    neg_toDual_symm_mem_hilbertFrechetSubdiffReal_of_isMinOn_ball
      (Metric.mem_ball_self hr_loc) hmin_v hpertV_deriv
  have hq'_eq : q' = (2 * M) • (uBar - vBar) - (InnerProductSpace.toDual ℝ H).symm gBP_v := by
    apply (InnerProductSpace.toDual ℝ H).injective
    dsimp [q', dPertV]
    rw [map_neg, LinearIsometryEquiv.apply_symm_apply]
    ext h
    simp only [neg_apply, add_apply, sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul,
      LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply]
    ring
  let inL : H →L[ℝ] Y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H H)
  let gBP_u : StrongDual ℝ H := gBP.comp inL
  have hgBP_u_norm : ‖gBP_u‖ ≤ δ / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hinL_norm : ‖inL h‖ = ‖h‖ := norm_toLp_zero_right h
    have hcalc : (32 * 1 * εBP) / (3 * lamBP) = δ / 3 := by
      dsimp [εBP]; field_simp [hlamBP.ne']
    calc ‖gBP_u h‖ = ‖gBP (inL h)‖ := rfl
      _ ≤ ‖gBP‖ * ‖inL h‖ := gBP.le_opNorm _
      _ ≤ (δ / 3) * ‖h‖ := by
        rw [hinL_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  obtain ⟨ρ_ψ, hρ_ψ, hball_ψ⟩ :=
    Metric.mem_nhds_iff.1 (hψ_deriv.isLittleO.bound (by positivity : (0 : ℝ) < δ / 8))
  let p : H := v₀ - (2 * M) • (uBar - vBar) - (InnerProductSpace.toDual ℝ H).symm gBP_u
  let r_u : ℝ := min r_loc (min (δ / (8 * M)) (ρ_ψ / 2))
  have hr_u : 0 < r_u := lt_min hr_loc (lt_min (by positivity) (half_pos hρ_ψ))
  have hp_approx : ∀ u ∈ Metric.closedBall uBar r_u,
      f uBar + ⟪p, u - uBar⟫_ℝ - (δ / 2) * ‖u - uBar‖ ≤ f u := by
    intro u hu
    have hu_loc : u ∈ Metric.closedBall uBar r_loc :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hu
    have h1 := hbase_min (WithLp.toLp 2 (u, vBar)) (h1_ball u hu_loc)
    have htri_z₀ : ‖u - z₀‖ - ‖uBar - z₀‖ ≤ ‖u - uBar‖ := by
      have : u - z₀ = (uBar - z₀) + (u - uBar) := by abel
      rw [this]; linarith [norm_add_le (uBar - z₀) (u - uBar)]
    have hsq_expand : M * ‖u - vBar‖ ^ 2 - M * ‖uBar - vBar‖ ^ 2 =
        2 * M * ⟪uBar - vBar, u - uBar⟫_ℝ + M * ‖u - uBar‖ ^ 2 := by
      have : u - vBar = (uBar - vBar) + (u - uBar) := by abel
      rw [this, norm_add_sq_real]; ring
    have hquad_le : M * ‖u - uBar‖ ^ 2 ≤ (δ / 8) * ‖u - uBar‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hle : ‖u - uBar‖ ≤ δ / (8 * M) := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at hle
      nlinarith [norm_nonneg (u - uBar)]
    have hψ_le : ψ (WithLp.toLp 2 (u, vBar)) - ψ yBar ≤
        ⟪(InnerProductSpace.toDual ℝ H).symm gBP_u, u - uBar⟫_ℝ + (δ / 8) * ‖u - uBar‖ := by
      have hdiff : WithLp.toLp 2 (u, vBar) - yBar = inL (u - uBar) :=
        WithLp.ofLp_injective 2 (Prod.ext rfl (by dsimp [vBar]; exact sub_self yBar.snd))
      have hinL_u : ‖inL (u - uBar)‖ = ‖u - uBar‖ := norm_toLp_zero_right (u - uBar)
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hu_ρψ : dist (WithLp.toLp 2 (u, vBar)) yBar < ρ_ψ := by
        rw [dist_eq_norm, hdiff, hinL_u]
        linarith [hu.trans ((min_le_right _ _).trans (min_le_right _ _)), half_lt_self hρ_ψ]
      have hrem : ‖ψ (WithLp.toLp 2 (u, vBar)) - ψ yBar - gBP (inL (u - uBar))‖ ≤
          (δ / 8) * ‖u - uBar‖ := by
        have hrem' : ‖ψ (WithLp.toLp 2 (u, vBar)) - ψ yBar -
            gBP (WithLp.toLp 2 (u, vBar) - yBar)‖ ≤
            (δ / 8) * ‖WithLp.toLp 2 (u, vBar) - yBar‖ := hball_ψ hu_ρψ
        rw [hdiff, hinL_u] at hrem'
        exact hrem'
      have heval : gBP (inL (u - uBar)) =
          ⟪(InnerProductSpace.toDual ℝ H).symm gBP_u, u - uBar⟫_ℝ := by
        have h2 : InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm gBP_u) =
            gBP_u :=
          (InnerProductSpace.toDual ℝ H).apply_symm_apply gBP_u
        exact (DFunLike.congr_fun h2 (u - uBar)).symm.trans
          (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ))
      rw [← heval]
      have habs := (le_abs_self
        (ψ (WithLp.toLp 2 (u, vBar)) - ψ yBar - gBP (inL (u - uBar)))).trans hrem
      linarith
    have hp_inner : ⟪p, u - uBar⟫_ℝ = ⟪v₀, u - uBar⟫_ℝ - 2 * M * ⟪uBar - vBar, u - uBar⟫_ℝ -
        ⟪(InnerProductSpace.toDual ℝ H).symm gBP_u, u - uBar⟫_ℝ := by
      dsimp [p]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    have hv₀_split : ⟪v₀, u - z₀⟫_ℝ - ⟪v₀, uBar - z₀⟫_ℝ = ⟪v₀, u - uBar⟫_ℝ := by
      have : (u - z₀) - (uBar - z₀) = u - uBar := by abel
      rw [← inner_sub_right, this]
    change f uBar + g vBar - ⟪v₀, uBar - z₀⟫_ℝ + (δ / 4) * ‖uBar - z₀‖ + M * ‖uBar - vBar‖ ^ 2 +
      ψ yBar ≤ f u + g vBar - ⟪v₀, u - z₀⟫_ℝ + (δ / 4) * ‖u - z₀‖ + M * ‖u - vBar‖ ^ 2 +
        ψ (WithLp.toLp 2 (u, vBar)) at h1
    have heps_mul := mul_le_mul_of_nonneg_left htri_z₀ (by positivity : (0 : ℝ) ≤ δ / 4)
    linarith
  obtain ⟨u', p', hu'_ball_uBar, hu'_dist, hp'_frech, hp'_p⟩ :=
    exists_mem_hilbertFrechetSubdiffReal_near_of_approx (φ := f) (v := p) hr_u
      (by positivity : (0 : ℝ) < δ / 2)
      (hLip.continuousOn.mono fun u hu ↦
        Metric.ball_subset_closedBall
          (hy_mem_balls _ (h1_ball u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))).1)
      hp_approx
  have hu'_loc : u' ∈ Metric.closedBall uBar r_loc :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hu'_ball_uBar)
  have hu'_ball : u' ∈ Metric.ball xBar r₀ := (hy_mem_balls _ (h1_ball u' hu'_loc)).1
  have hu'_xBar : ‖u' - xBar‖ < δ := by
    have h1 : ‖u' - uBar‖ ≤ δ / 4 := by linarith [hu'_dist]
    have htri : ‖u' - xBar‖ ≤ ‖u' - uBar‖ + (‖uBar - z₀‖ + ‖z₀ - xBar‖) := by
      calc ‖u' - xBar‖ ≤ ‖u' - uBar‖ + ‖uBar - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖u' - uBar‖ + (‖uBar - z₀‖ + ‖z₀ - xBar‖) := by
          linarith [norm_sub_le_norm_sub_add_norm_sub uBar z₀ xBar]
    linarith
  have hp'_norm : ‖p'‖ ≤ K :=
    norm_le_of_mem_hilbertMordukhovichSubdiffReal (Metric.isOpen_ball.mem_nhds hu'_ball)
      (hLip.mono Metric.ball_subset_closedBall)
      (hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal f u' hp'_frech)
  have hpq_diff : ‖(p' + q') - v₀‖ ≤ 2 * δ := by
    have hsplit : (p' + q') - v₀ = (p' - p) -
        ((InnerProductSpace.toDual ℝ H).symm gBP_u +
          (InnerProductSpace.toDual ℝ H).symm gBP_v) := by
      dsimp [p]; rw [hq'_eq]; abel
    rw [hsplit]
    have h1 : ‖(p' - p) -
        ((InnerProductSpace.toDual ℝ H).symm gBP_u + (InnerProductSpace.toDual ℝ H).symm gBP_v)‖ ≤
        ‖p' - p‖ + ‖(InnerProductSpace.toDual ℝ H).symm gBP_u‖ +
          ‖(InnerProductSpace.toDual ℝ H).symm gBP_v‖ := by
      linarith [norm_sub_le (p' - p)
        ((InnerProductSpace.toDual ℝ H).symm gBP_u + (InnerProductSpace.toDual ℝ H).symm gBP_v),
        norm_add_le ((InnerProductSpace.toDual ℝ H).symm gBP_u)
          ((InnerProductSpace.toDual ℝ H).symm gBP_v)]
    have h2 : ‖p' - p‖ ≤ δ := by linarith [hp'_p, min_le_left (δ / 2) r_u]
    have h3 : ‖(InnerProductSpace.toDual ℝ H).symm gBP_u‖ ≤ δ / 3 := by
      rwa [LinearIsometryEquiv.norm_map]
    have h4 : ‖(InnerProductSpace.toDual ℝ H).symm gBP_v‖ ≤ δ / 3 := by
      rwa [LinearIsometryEquiv.norm_map]
    linarith
  exact ⟨u', vBar, p', q', hu'_ball, hvBar_ball, hu'_xBar, hvBar_xBar, hg_vBar,
    hp'_frech, hq'_frech, hp'_norm, hpq_diff⟩

end Helpers

/-! ### 2. Mordukhovich limiting subdifferential sum rules (Theorem 1, `\label{lemma3}`) -/

section SumRules

/-- **Binary Mordukhovich limiting subdifferential sum rule** (Theorem 1, `\label{lemma3}`,
`main.tex` line 214): in a complete real Hilbert space `H`, if `f` is locally Lipschitz around
`xBar` and `g` is lower semicontinuous around `xBar`, then
`hilbertMordukhovichSubdiffReal (fun z ↦ f z + g z) xBar ⊆
  hilbertMordukhovichSubdiffReal f xBar + hilbertMordukhovichSubdiffReal g xBar`. -/
theorem hilbertMordukhovichSubdiffReal_add_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {xBar : H} {s : Set H} {K : ℝ≥0}
    (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s)
    (hg_lsc : ∀ᶠ z in 𝓝 xBar, LowerSemicontinuousAt g z) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z + g z) xBar ⊆
      hilbertMordukhovichSubdiffReal f xBar + hilbertMordukhovichSubdiffReal g xBar := by
  intro w hw
  rw [Set.mem_add]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hg_lsc
  let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr₁) (half_pos hr₂)
  have hLip₀ : LipschitzOnWith K f (Metric.closedBall xBar r₀) :=
    hLip.mono fun z hz ↦ hball₁ ((Metric.mem_closedBall.1 hz).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₁)))
  have hg_lsc₀ : ∀ z ∈ Metric.closedBall xBar r₀, LowerSemicontinuousAt g z := fun z hz ↦
    hball₂ ((Metric.mem_closedBall.1 hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨zSeq, wSeq, hwSeq, hzSeq, hfgSeq, hwWeak⟩
  have hf_cont : ContinuousAt f xBar :=
    hLip₀.continuousOn.continuousAt (Metric.closedBall_mem_nhds xBar hr₀)
  have hgSeq : Tendsto (fun k ↦ g (zSeq k)) atTop (𝓝 (g xBar)) := by
    have hsub := hfgSeq.sub (hf_cont.tendsto.comp hzSeq)
    simpa [Function.comp_def] using hsub
  obtain ⟨Mw, hMw⟩ := isBounded_iff_forall_norm_le.mp hwWeak.isBounded_range_of_toWeakSpace
  let Mw' : ℝ := max Mw 0
  have hMw'_nn : 0 ≤ Mw' := le_max_right Mw 0
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun _ ↦ by dsimp [δ]; positivity
  have hex_idx : ∀ (n m : ℕ), ∃ k ≥ m,
      ‖zSeq k - xBar‖ < min (r₀ / 2) (δ n / 2) ∧ g (zSeq k) ≤ g xBar + δ n / 2 := fun n m ↦ by
    have hz_ev : ∀ᶠ k in atTop, ‖zSeq k - xBar‖ < min (r₀ / 2) (δ n / 2) := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hzSeq
        (min (r₀ / 2) (δ n / 2)) (lt_min (half_pos hr₀) (half_pos (hδ_pos n)))
    have hg_ev : ∀ᶠ k in atTop, g (zSeq k) ≤ g xBar + δ n / 2 := by
      have h1 := Metric.tendsto_nhds.1 hgSeq (δ n / 2) (half_pos (hδ_pos n))
      filter_upwards [h1] with k hk
      rw [Real.dist_eq] at hk; linarith [(le_abs_self (g (zSeq k) - g xBar)).trans_lt hk]
    obtain ⟨k, hk_ge, hk_z, hk_g⟩ := ((eventually_ge_atTop m).and (hz_ev.and hg_ev)).exists
    exact ⟨k, hk_ge, hk_z, hk_g⟩
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_idx 0 0))
    (fun n prev ↦ Classical.choose (hex_idx (n + 1) (prev + 1)))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex_idx (n + 1) (idx n + 1))).1
  have hidx_z : ∀ n, ‖zSeq (idx n) - xBar‖ < min (r₀ / 2) (δ n / 2) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex_idx 0 0)).2.1
    | succ n => exact (Classical.choose_spec (hex_idx (n + 1) (idx n + 1))).2.1
  have hidx_g : ∀ n, g (zSeq (idx n)) ≤ g xBar + δ n / 2 := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex_idx 0 0)).2.2
    | succ n => exact (Classical.choose_spec (hex_idx (n + 1) (idx n + 1))).2.2
  have happrox_step : ∀ n, ∃ (u' v' p' q' : H),
      u' ∈ Metric.ball xBar r₀ ∧ v' ∈ Metric.ball xBar r₀ ∧
      ‖u' - xBar‖ < δ n ∧ ‖v' - xBar‖ < δ n ∧ g v' ≤ g xBar + δ n ∧
      p' ∈ hilbertFrechetSubdiffReal f u' ∧ q' ∈ hilbertFrechetSubdiffReal g v' ∧
      ‖p'‖ ≤ K ∧ ‖(p' + q') - wSeq (idx n)‖ ≤ 2 * δ n := fun n ↦
    exists_frechet_pair_approx_add hr₀ (hδ_pos n) hLip₀ hg_lsc₀
      (lt_of_lt_of_le (hidx_z n) (min_le_left _ _))
      (lt_of_lt_of_le (hidx_z n) (min_le_right _ _))
      (hidx_g n) (hwSeq (idx n))
  choose u' v' p' q' hu'_ball hv'_ball hu'_xBar hv'_xBar hg_v' hp'_frech hq'_frech hp'_norm hpq_diff
    using happrox_step
  let C : ℝ := (K : ℝ) + Mw' + 2
  have hC : 0 ≤ C := by positivity
  have hp'_C : ∀ n, ‖p' n‖ ≤ C := fun n ↦ by dsimp [C]; linarith [hp'_norm n]
  have hq'_C : ∀ n, ‖q' n‖ ≤ C := fun n ↦ by
    have heq : q' n = ((p' n + q' n) - wSeq (idx n)) + wSeq (idx n) - p' n := by abel
    have h1 : ‖q' n‖ ≤ ‖(p' n + q' n) - wSeq (idx n)‖ + ‖wSeq (idx n)‖ + ‖p' n‖ := by
      calc ‖q' n‖ = ‖((p' n + q' n) - wSeq (idx n)) + wSeq (idx n) - p' n‖ := congrArg norm heq
        _ ≤ ‖((p' n + q' n) - wSeq (idx n)) + wSeq (idx n)‖ + ‖p' n‖ := norm_sub_le _ _
        _ ≤ ‖(p' n + q' n) - wSeq (idx n)‖ + ‖wSeq (idx n)‖ + ‖p' n‖ := by
          linarith [norm_add_le ((p' n + q' n) - wSeq (idx n)) (wSeq (idx n))]
    have h2 : ‖wSeq (idx n)‖ ≤ Mw' := (hMw _ (mem_range_self _)).trans (le_max_left Mw 0)
    have h3 : δ n ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
    dsimp [C]; linarith [hpq_diff n, hp'_norm n]
  obtain ⟨φ, w₁, w₂, hφ, _, _, hp'_weak, hq'_weak⟩ :=
    exists_subseq_tendsto_weak_pair hC hp'_C hq'_C
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hu'_lim : Tendsto (fun n ↦ u' (φ n)) atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hδn := hN (φ n) (hn.trans (hφ.id_le n))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
    exact (hu'_xBar (φ n)).trans hδn
  have hv'_lim : Tendsto (fun n ↦ v' (φ n)) atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hδn := hN (φ n) (hn.trans (hφ.id_le n))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
    exact (hv'_xBar (φ n)).trans hδn
  have hw₁_mem : w₁ ∈ hilbertMordukhovichSubdiffReal f xBar :=
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak
      (Metric.closedBall_mem_nhds xBar hr₀) hLip₀ hu'_lim
      (fun n ↦ hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal f _
        (hp'_frech (φ n)))
      hp'_weak
  have hgv'_lim : Tendsto (fun n ↦ g (v' (φ n))) atTop (𝓝 (g xBar)) := by
    refine tendsto_iff_forall_eventually_mem.2 fun U hU ↦ ?_
    obtain ⟨ε, hε, hball_U⟩ := Metric.mem_nhds_iff.1 hU
    have hlsc_xBar : LowerSemicontinuousAt g xBar :=
      hg_lsc₀ xBar (Metric.mem_closedBall_self hr₀.le)
    have hlow : ∀ᶠ n in atTop, g xBar - ε / 2 < g (v' (φ n)) :=
      hv'_lim.eventually (hlsc_xBar (g xBar - ε / 2) (by linarith))
    have hhigh : ∀ᶠ n in atTop, g (v' (φ n)) ≤ g xBar + ε / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim (ε / 2) (half_pos hε)
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hδn := hN (φ n) (hn.trans (hφ.id_le n))
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
      linarith [hg_v' (φ n)]
    filter_upwards [hlow, hhigh] with n h1 h2
    apply hball_U; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hw₂_mem : w₂ ∈ hilbertMordukhovichSubdiffReal g xBar :=
    mem_hilbertMordukhovichSubdiffReal_iff.2
      ⟨fun n ↦ v' (φ n), fun n ↦ q' (φ n), fun n ↦ hq'_frech (φ n), hv'_lim, hgv'_lim, hq'_weak⟩
  have hw_sum : w₁ + w₂ = w := by
    have hsum_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (p' (φ n) + q' (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H (w₁ + w₂))) := by
      simpa only [map_add] using hp'_weak.add hq'_weak
    have hdiff_zero : Tendsto (fun n ↦ toWeakSpace ℝ H ((p' (φ n) + q' (φ n)) - wSeq (idx (φ n))))
        atTop (𝓝 (toWeakSpace ℝ H 0)) := by
      refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ ?_
      rw [map_zero, Metric.tendsto_atTop]; intro ε hε
      have hL : 0 < ‖L‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_lim (ε / (2 * (‖L‖ + 1))) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hδn := hN (φ n) (hn.trans (hφ.id_le n))
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ n))] at hδn
      calc |L ((p' (φ n) + q' (φ n)) - wSeq (idx (φ n)))|
          ≤ ‖L‖ * ‖(p' (φ n) + q' (φ n)) - wSeq (idx (φ n))‖ := L.le_opNorm _
        _ ≤ (‖L‖ + 1) * (2 * δ (φ n)) := by
          nlinarith [norm_nonneg ((p' (φ n) + q' (φ n)) - wSeq (idx (φ n))), hpq_diff (φ n)]
        _ < (‖L‖ + 1) * (2 * (ε / (2 * (‖L‖ + 1)))) :=
          mul_lt_mul_of_pos_left (by linarith) hL
        _ = ε := by field_simp [hL.ne']
    have hw_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (wSeq (idx (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ H w)) :=
      hwWeak.comp (hidx_mono.comp hφ).tendsto_atTop
    have hsum_weak' : Tendsto (fun n ↦ toWeakSpace ℝ H (p' (φ n) + q' (φ n))) atTop
        (𝓝 (toWeakSpace ℝ H w)) := by
      have hadd := hdiff_zero.add hw_sub
      simpa only [← map_add, sub_add_cancel, zero_add] using hadd
    exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hsum_weak hsum_weak')
  exact ⟨w₁, hw₁_mem, w₂, hw₂_mem, hw_sum⟩

/-- **Finite Mordukhovich limiting subdifferential sum rule**: for any finite index set `s` and
functions `f i` locally Lipschitz around `xBar`, every element of
`hilbertMordukhovichSubdiffReal (fun z ↦ ∑ i ∈ s, f i z) xBar` decomposes as `∑ i ∈ s, u i`
with `u i ∈ hilbertMordukhovichSubdiffReal (f i) xBar`. -/
theorem hilbertMordukhovichSubdiffReal_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {xBar : H}
    (hLip : ∀ i ∈ s, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xBar ∧ LipschitzOnWith K (f i) U) :
    hilbertMordukhovichSubdiffReal (fun z ↦ ∑ i ∈ s, f i z) xBar ⊆
      {w : H | ∃ u : ι → H,
        (∀ i ∈ s, u i ∈ hilbertMordukhovichSubdiffReal (f i) xBar) ∧ ∑ i ∈ s, u i = w} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    have hzero : hilbertMordukhovichSubdiffReal (fun _ : H ↦ (0 : ℝ)) xBar = {0} := by
      have hstrict : HasStrictFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) xBar := by
        rw [map_zero]; exact hasStrictFDerivAt_const 0 xBar
      exact hstrict.hilbertMordukhovichSubdiffReal_eq_singleton
    simp only [Finset.sum_empty] at hw
    rw [hzero, mem_singleton_iff] at hw
    exact ⟨fun _ ↦ 0, by simp, by simp [hw]⟩
  | @insert a s ha ih =>
    intro w hw
    have heq_fn : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq_fn] at hw
    obtain ⟨Ka, Ua, hUa, hLipa⟩ := hLip a (Finset.mem_insert_self a s)
    have hsum_cont : ∀ᶠ z in 𝓝 xBar, LowerSemicontinuousAt (fun x ↦ ∑ i ∈ s, f i x) z := by
      have hall : ∀ i ∈ s, ∀ᶠ z in 𝓝 xBar, ContinuousAt (f i) z := fun i hi ↦ by
        obtain ⟨Ki, Ui, hUi, hLipi⟩ := hLip i (Finset.mem_insert_of_mem hi)
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hUi
        filter_upwards [Metric.ball_mem_nhds xBar hr] with z hz
        exact (hLipi.mono hball).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hfin : ∀ᶠ z in 𝓝 xBar, ∀ i ∈ s, ContinuousAt (f i) z :=
        (eventually_all_finset s).2 hall
      filter_upwards [hfin] with z hz
      suffices hcat : ∀ t : Finset ι, (∀ i ∈ t, ContinuousAt (f i) z) →
          ContinuousAt (fun x ↦ ∑ i ∈ t, f i x) z from
        (hcat s hz).lowerSemicontinuousAt
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using continuousAt_const
      | @insert b u hb iht =>
        intro hzt
        have h1 : (fun x ↦ ∑ i ∈ insert b u, f i x) = fun x ↦ f b x + ∑ i ∈ u, f i x := by
          ext x; exact Finset.sum_insert hb
        rw [h1]
        exact (hzt b (Finset.mem_insert_self b u)).add
          (iht (fun i hi ↦ hzt i (Finset.mem_insert_of_mem hi)))
    rcases hilbertMordukhovichSubdiffReal_add_subset hUa hLipa hsum_cont hw with
      ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨u, hu_mem, hu_sum⟩ := ih (fun i hi ↦ hLip i (Finset.mem_insert_of_mem hi)) hw₂
    refine ⟨fun i ↦ if i = a then w₁ else u i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hw₁
      · simp only [ne_of_mem_of_not_mem hi' ha, ↓reduceIte]; exact hu_mem i hi'
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
      have hsum_eq : ∑ i ∈ s, (if i = a then w₁ else u i) = ∑ i ∈ s, u i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi ha]
      rw [hsum_eq, hu_sum]

end SumRules

end Papers.arxiv_2403_09922
