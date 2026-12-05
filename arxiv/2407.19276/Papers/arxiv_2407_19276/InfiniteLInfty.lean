module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.ContinuousMap.NormParallelPreserver
public import Papers.arxiv_2407_19276.AMatrix
public import Papers.arxiv_2407_19276.FiniteL1
public import Papers.arxiv_2407_19276.InfiniteChar

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Infinite-Dimensional `c₀(Λ)` and `ℓ_∞(Λ)` Subspace Parallelism and `c₀(Λ)` Injectivity

Formalizes Lemma 3.3(a), Lemma 3.3(b)(i), and Lemma 3.3(b)(ii) + right-shift sharpness for
`c₀(Λ)` from Section 3 (`\label{s:inf-dim}`, `main.tex:980-1068`) of `arXiv:2407.19276v1` over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`). The companion module `InfiniteLInftyInjectivity` establishes
Lemma 3.3(b)(ii) and right-shift sharpness for `ℓ_∞(Λ)`. All results are proved under standard
Lean axioms.

## Main declarations

- Lemma 3.3(a):
  `lp.finrank_le_one_of_pairwise_isNormParallel_top`,
  `lp.rank_le_one_of_pairwise_isNormParallel_top`,
  `ZeroAtInftyContinuousMap.finrank_le_one_of_pairwise_isNormParallel`.
- Lemma 3.3(b)(i):
  `ZeroAtInftyContinuousMap.injective_of_preservesTEAPairs`,
  `lp.injective_of_preservesTEAPairs_top`.
- Lemma 3.3(b)(ii) for `c₀(Λ)`:
  `ZeroAtInftyContinuousMap.injective_of_preservesNormParallel_of_one_lt_rank`,
  `ZeroAtInftyContinuousMap.injective_of_preservesNormParallel_of_one_lt_finrank`.
- Right-shift non-surjective isometry sharpness (`main.tex:1064-1068`) for `c₀(ℕ)`:
  `ZeroAtInftyContinuousMap.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective`.

## Source correspondence

- Section 3 (`\label{s:inf-dim}`, `arXiv:2407.19276v1`, lines 980–1068):
  - `\label{lem:inf-par-1dim-F}` (Lemma 3.3):
    - Part (a): `lp.finrank_le_one_of_pairwise_isNormParallel_top`,
      `lp.rank_le_one_of_pairwise_isNormParallel_top`,
      `ZeroAtInftyContinuousMap.finrank_le_one_of_pairwise_isNormParallel`.
    - Part (b)(i): `ZeroAtInftyContinuousMap.injective_of_preservesTEAPairs`,
      `lp.injective_of_preservesTEAPairs_top`.
    - Part (b)(ii) for `c₀(Λ)`:
      `ZeroAtInftyContinuousMap.injective_of_preservesNormParallel_of_one_lt_rank`,
      `ZeroAtInftyContinuousMap.injective_of_preservesNormParallel_of_one_lt_finrank`.
  - Right-shift non-surjective isometry example for `c₀(ℕ)` (lines 1064–1068):
    `ZeroAtInftyContinuousMap.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Cardinal ENNReal ZeroAtInfty

namespace Papers.arxiv_2407_19276

section SharedHelpers

private lemma eq_of_norm_eq_one_of_norm_add_eq_two {𝕜 : Type*} [RCLike 𝕜] {a b : 𝕜}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a + b‖ = 2) : a = b := by
  have hadd : ‖a + b‖ = ‖a‖ + ‖b‖ := by rw [hab, ha, hb]; norm_num
  obtain ⟨r, hr, hst⟩ :=
    RCLike.isNonnegReal_iff.mp (RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp hadd)
  have hr1 : r = 1 := by
    have h := congrArg norm hst
    rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg hr, ha, hb, one_mul] at h
    exact h.symm
  have h1 : star a * b = 1 := by rw [hst, hr1, RCLike.ofReal_one]
  have ha_mul : a * star a = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, ha, RCLike.ofReal_one, one_pow]
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (star a * b) := by rw [h1]
    _ = (a * star a) * b := by ring
    _ = b := by rw [ha_mul, one_mul]

private lemma eq_left_of_mul_eq_of_le' {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hc0 : 0 < c) (hd0 : 0 < d) (hac : a ≤ c) (hbd : b ≤ d) (hprod : a * b = c * d) :
    a = c ∧ b = d := by
  have ha : a = c := by
    by_contra hne
    have hlt : a < c := lt_of_le_of_ne hac hne
    have hmul : a * b < c * d :=
      (mul_le_mul_of_nonneg_left hbd ha0).trans_lt (mul_lt_mul_of_pos_right hlt hd0)
    linarith
  have hb : b = d := by nlinarith
  exact ⟨ha, hb⟩

private lemma exists_ultrafilter_limit_closedBall_top {𝕜 Λ : Type*} [RCLike 𝕜]
    (x : lp (fun _ : Λ ↦ 𝕜) ∞) (U : Ultrafilter Λ) :
    ∃ a : 𝕜, ‖a‖ ≤ ‖x‖ ∧ Filter.Tendsto (fun l ↦ x l) ↑U (𝓝 a) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hmem : Metric.closedBall (0 : 𝕜) ‖x‖ ∈ (U.map (fun l ↦ x l) : Filter 𝕜) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    refine Filter.univ_mem' fun l ↦ ?_
    change x l ∈ Metric.closedBall (0 : 𝕜) ‖x‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x l
  obtain ⟨a, ha_mem, ha_lim⟩ :=
    (isCompact_closedBall (0 : 𝕜) ‖x‖).ultrafilter_le_nhds (U.map (fun l ↦ x l))
      (Filter.le_principal_iff.mpr hmem)
  rw [Metric.mem_closedBall, dist_zero_right] at ha_mem
  exact ⟨a, ha_mem, ha_lim⟩

private lemma norm_top_eq_of_le_of_tendsto_ultrafilter {𝕜 Λ : Type*} [RCLike 𝕜]
    {x : lp (fun _ : Λ ↦ 𝕜) ∞} {r : ℝ} (hr : 0 ≤ r)
    (hall : ∀ l : Λ, ‖x l‖ ≤ r) {U : Ultrafilter Λ}
    (htend : Filter.Tendsto (fun l ↦ ‖x l‖) ↑U (𝓝 r)) : ‖x‖ = r := by
  refine le_antisymm (lp.norm_le_of_forall_le hr hall) ?_
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun l ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero x l)

private lemma norm_c0_eq_of_le_of_apply_eq {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    {f : C₀(Λ, 𝕜)} {r : ℝ} (hr : 0 ≤ r) (hall : ∀ l : Λ, ‖f l‖ ≤ r) {l₀ : Λ}
    (hl₀ : ‖f l₀‖ = r) : ‖f‖ = r :=
  le_antisymm ((ZeroAtInftyContinuousMap.norm_le hr).mpr hall)
    (hl₀ ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm f l₀)

private noncomputable def c0ToLpTop {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ] :
    C₀(Λ, 𝕜) →ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞ where
  toFun f := ⟨fun l ↦ f l, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨l, rfl⟩
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f l⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg f) fun l ↦
        ZeroAtInftyContinuousMap.norm_coe_le_norm f l) ?_
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun l ↦ ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero
      (⟨fun i ↦ f i, memℓp_infty ⟨‖f‖, by
        rintro _ ⟨i, rfl⟩
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm f i⟩⟩ : lp (fun _ : Λ ↦ 𝕜) ∞) l

end SharedHelpers

/-! ### Lemma 3.3: Pairwise Parallel Subspaces and Injectivity in `ℓ_∞(Λ)` and `c₀(Λ)` -/

namespace lp

section SubspaceDimTop

private lemma linearDependent_of_pairwise_isNormParallel_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞)}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v)
    {u v : lp (fun _ : Λ ↦ 𝕜) ∞} (huV : u ∈ V) (hvV : v ∈ V) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : 𝕜, v = c • u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne_idx : Nonempty Λ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hu (by ext l; exact (hemp.false l).elim)
  let u' : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖u‖ : ℝ) : 𝕜)⁻¹) • u
  let v' : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
  have hu'V : u' ∈ V := V.smul_mem _ huV
  have hv'V : v' ∈ V := V.smul_mem _ hvV
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨U, hU⟩ := lp.isNormParallel_top_iff.mp (hpar u' hu'V v' hv'V)
  rw [hu'_norm, hv'_norm, mul_one] at hU
  obtain ⟨a, ha_le, ha_lim⟩ := exists_ultrafilter_limit_closedBall_top u' U
  obtain ⟨b, hb_le, hb_lim⟩ := exists_ultrafilter_limit_closedBall_top v' U
  rw [hu'_norm] at ha_le
  rw [hv'_norm] at hb_le
  have hab_norm : ‖star a * b‖ = 1 := tendsto_nhds_unique (ha_lim.star.mul hb_lim).norm hU
  rw [norm_mul, norm_star] at hab_norm
  obtain ⟨ha_eq, hb_eq⟩ :=
    eq_left_of_mul_eq_of_le' (norm_nonneg a) zero_lt_one zero_lt_one ha_le hb_le
      (hab_norm.trans (mul_one 1).symm)
  obtain ⟨α, hα_norm, hα_eq⟩ := RCLike.exists_unimodular_mul_eq_norm a
  obtain ⟨β, hβ_norm, hβ_eq⟩ := RCLike.exists_unimodular_mul_eq_norm b
  rw [ha_eq, RCLike.ofReal_one] at hα_eq
  rw [hb_eq, RCLike.ofReal_one] at hβ_eq
  let u₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := α • u'
  let v₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := β • v'
  have hu₁V : u₁ ∈ V := V.smul_mem α hu'V
  have hv₁V : v₁ ∈ V := V.smul_mem β hv'V
  have hu₁_norm : ‖u₁‖ = 1 := by rw [norm_smul, hα_norm, hu'_norm, mul_one]
  have hv₁_norm : ‖v₁‖ = 1 := by rw [norm_smul, hβ_norm, hv'_norm, mul_one]
  have hu₁_lim : Filter.Tendsto (fun l ↦ u₁ l) ↑U (𝓝 1) := by
    simpa [u₁, hα_eq] using (tendsto_const_nhds (x := α)).mul ha_lim
  have hv₁_lim : Filter.Tendsto (fun l ↦ v₁ l) ↑U (𝓝 1) := by
    simpa [v₁, hβ_eq] using (tendsto_const_nhds (x := β)).mul hb_lim
  have hadd_norm : ‖u₁ + v₁‖ = 2 := by
    refine norm_top_eq_of_le_of_tendsto_ultrafilter (U := U) (by norm_num) (fun l ↦ ?_) ?_
    · calc ‖(u₁ + v₁) l‖ ≤ ‖u₁ l‖ + ‖v₁ l‖ := norm_add_le _ _
        _ ≤ ‖u₁‖ + ‖v₁‖ := add_le_add
            (lp.norm_apply_le_norm ENNReal.top_ne_zero u₁ l)
            (lp.norm_apply_le_norm ENNReal.top_ne_zero v₁ l)
        _ = 2 := by rw [hu₁_norm, hv₁_norm]; norm_num
    · have h2 : ‖(1 : 𝕜) + 1‖ = 2 := by
        rw [← RCLike.ofReal_one, ← RCLike.ofReal_add, RCLike.norm_ofReal,
          abs_of_nonneg (by norm_num)]
        norm_num
      rw [← h2]
      exact (hu₁_lim.add hv₁_lim).norm
  have hsub_zero : ‖u₁ - v₁‖ = 0 := by
    by_contra hne_sub
    have hsub_pos : 0 < ‖u₁ - v₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_sub)
    obtain ⟨W, hW⟩ := lp.isNormParallel_top_iff.mp
      (hpar (u₁ + v₁) (V.add_mem hu₁V hv₁V) (u₁ - v₁) (V.sub_mem hu₁V hv₁V))
    rw [hadd_norm] at hW
    obtain ⟨a₁, ha₁_le, ha₁_lim⟩ := exists_ultrafilter_limit_closedBall_top u₁ W
    obtain ⟨b₁, hb₁_le, hb₁_lim⟩ := exists_ultrafilter_limit_closedBall_top v₁ W
    rw [hu₁_norm] at ha₁_le
    rw [hv₁_norm] at hb₁_le
    have hprod_W : ‖a₁ + b₁‖ * ‖a₁ - b₁‖ = 2 * ‖u₁ - v₁‖ := by
      have h1 := tendsto_nhds_unique ((ha₁_lim.add hb₁_lim).star.mul (ha₁_lim.sub hb₁_lim)).norm hW
      rw [norm_mul, norm_star] at h1
      exact h1
    have hadd₁_le : ‖a₁ + b₁‖ ≤ 2 := by
      calc ‖a₁ + b₁‖ ≤ ‖a₁‖ + ‖b₁‖ := norm_add_le a₁ b₁
        _ ≤ 1 + 1 := add_le_add ha₁_le hb₁_le
        _ = 2 := by norm_num
    have hsub₁_le : ‖a₁ - b₁‖ ≤ ‖u₁ - v₁‖ :=
      le_of_tendsto (ha₁_lim.sub hb₁_lim).norm (Filter.Eventually.of_forall fun l ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero (u₁ - v₁) l)
    obtain ⟨hadd₁_eq, hsub₁_eq⟩ := eq_left_of_mul_eq_of_le' (norm_nonneg _) (by norm_num)
      hsub_pos hadd₁_le hsub₁_le hprod_W
    have ha₁_eq1 : ‖a₁‖ = 1 := by linarith [norm_add_le a₁ b₁]
    have hb₁_eq1 : ‖b₁‖ = 1 := by linarith [norm_add_le a₁ b₁]
    have ha₁b₁ : a₁ = b₁ := eq_of_norm_eq_one_of_norm_add_eq_two ha₁_eq1 hb₁_eq1 hadd₁_eq
    rw [ha₁b₁, sub_self, norm_zero] at hsub₁_eq
    linarith
  have hu₁_eq_v₁ : u₁ = v₁ := sub_eq_zero.mp (norm_eq_zero.mp hsub_zero)
  have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ_norm]; exact one_ne_zero)
  let c : 𝕜 := ((‖v‖ : ℝ) : 𝕜) * β⁻¹ * α * (((‖u‖ : ℝ) : 𝕜)⁻¹)
  refine ⟨c, ?_⟩
  have hv_eq : v = ((‖v‖ : ℝ) : 𝕜) • (β⁻¹ • u₁) := by
    have h1 : β⁻¹ • v₁ = v' := inv_smul_smul₀ hβ_ne v'
    rw [hu₁_eq_v₁, h1]
    dsimp [v']
    rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
  rw [hv_eq]
  dsimp [u₁, u', c]
  rw [smul_smul, smul_smul, smul_smul]

/-- **Lemma 3.3(a)** for `ℓ_∞(Λ)`: if `V` is a subspace of
`lp (fun _ : Λ ↦ 𝕜) ∞` such that any two elements in `V` are norm-parallel, then
`Module.finrank 𝕜 V ≤ 1`. -/
theorem finrank_le_one_of_pairwise_isNormParallel_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞)}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v) :
    Module.finrank 𝕜 V ≤ 1 := by
  by_cases hbot : V = ⊥
  · rw [hbot, finrank_bot]
    exact zero_le_one
  · rw [← ne_eq, Submodule.ne_bot_iff] at hbot
    obtain ⟨u₀, hu₀V, hu₀_ne⟩ := hbot
    have hle : V ≤ Submodule.span 𝕜 ({u₀} : Set (lp (fun _ : Λ ↦ 𝕜) ∞)) := by
      intro w hwV
      by_cases hw_ne : w = 0
      · simp [hw_ne]
      · obtain ⟨c, hc⟩ := linearDependent_of_pairwise_isNormParallel_top hpar hu₀V hwV hu₀_ne hw_ne
        rw [hc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hu₀_ne).le

/-- **Lemma 3.3(a)** in `Cardinal` rank form for `ℓ_∞(Λ)`: if `V`
is a subspace of `lp (fun _ : Λ ↦ 𝕜) ∞` whose elements are pairwise norm-parallel, then
`Module.rank 𝕜 V ≤ 1`. -/
theorem rank_le_one_of_pairwise_isNormParallel_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞)}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v) :
    Module.rank 𝕜 V ≤ 1 := by
  classical
  rw [rank_le_one_iff]
  by_cases hbot : V = ⊥
  · refine ⟨0, fun ⟨w, hw⟩ ↦ ⟨0, Subtype.ext ?_⟩⟩
    rw [hbot, Submodule.mem_bot] at hw
    simp only [ZeroMemClass.coe_zero, zero_smul]
    exact hw.symm
  · rw [← ne_eq, Submodule.ne_bot_iff] at hbot
    obtain ⟨u₀, hu₀V, hu₀_ne⟩ := hbot
    refine ⟨⟨u₀, hu₀V⟩, fun ⟨w, hwV⟩ ↦ ?_⟩
    by_cases hw_ne : w = 0
    · exact ⟨0, Subtype.ext (by simp [hw_ne])⟩
    · obtain ⟨c, hc⟩ := linearDependent_of_pairwise_isNormParallel_top hpar hu₀V hwV hu₀_ne hw_ne
      exact ⟨c, Subtype.ext hc.symm⟩

end SubspaceDimTop

end lp

namespace ZeroAtInftyContinuousMap

section SubspaceDimC0

/-- **Lemma 3.3(a)** for `c₀(Λ)`: if `V` is a subspace of
`C₀(Λ, 𝕜)` such that any two elements in `V` are norm-parallel, then `Module.finrank 𝕜 V ≤ 1`. -/
theorem finrank_le_one_of_pairwise_isNormParallel {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    {V : Submodule 𝕜 C₀(Λ, 𝕜)}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v) :
    Module.finrank 𝕜 V ≤ 1 := by
  let ι := c0ToLpTop (𝕜 := 𝕜) (Λ := Λ)
  have hpar' : ∀ u ∈ Submodule.map ι.toLinearMap V,
      ∀ v ∈ Submodule.map ι.toLinearMap V, NormedSpace.IsNormParallel 𝕜 u v := by
    rintro _ ⟨u, huV, rfl⟩ _ ⟨v, hvV, rfl⟩
    exact (NormedSpace.isNormParallel_iff_of_linearIsometry ι u v).mpr (hpar u huV v hvV)
  have hfin : Module.finrank 𝕜 V = Module.finrank 𝕜 (Submodule.map ι.toLinearMap V) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι.toLinearMap ι.injective V)
  rw [hfin]
  exact lp.finrank_le_one_of_pairwise_isNormParallel_top hpar'

end SubspaceDimC0

section InjectivityTEA

private lemma eq_zero_of_ker_norm_lt_one_of_preservesTEAPairs {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesTEAPairs T)
    {v : C₀(Λ, 𝕜)} (hv_norm : ‖v‖ = 1) (hv_ker : T v = 0) {l' : Λ} (hl' : ‖v l'‖ < 1) :
    T = 0 := by
  classical
  have hden : 0 < 1 - ‖v l'‖ := sub_pos.mpr hl'
  let ξ : ℝ := 2 / (1 - ‖v l'‖) + 1
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hξ_l' : ξ * ‖v l'‖ + 1 ≤ ξ := by
    have hmul : (2 / (1 - ‖v l'‖)) * (1 - ‖v l'‖) = 2 := div_mul_cancel₀ _ hden.ne'
    dsimp [ξ]; nlinarith
  let e : C₀(Λ, 𝕜) := ZeroAtInftyContinuousMap.single l' 1
  have he_zero : T e = 0 := by
    let x : C₀(Λ, 𝕜) := ((ξ : ℝ) : 𝕜) • v + e
    let y : C₀(Λ, 𝕜) := ((ξ : ℝ) : 𝕜) • v - e
    have hx_le : ‖x‖ ≤ ξ := by
      refine (ZeroAtInftyContinuousMap.norm_le hξ_pos.le).mpr fun l ↦ ?_
      by_cases hll' : l = l'
      · subst hll'
        calc ‖(((ξ : ℝ) : 𝕜) • v + e) l‖ ≤ ‖(((ξ : ℝ) : 𝕜) • v) l‖ + ‖e l‖ := norm_add_le _ _
          _ = ξ * ‖v l‖ + 1 := by
              simp [e, norm_smul, abs_of_pos hξ_pos]
          _ ≤ ξ := hξ_l'
      · calc ‖(((ξ : ℝ) : 𝕜) • v + e) l‖ = ξ * ‖v l‖ := by
              simp [e, hll', norm_smul, abs_of_pos hξ_pos]
          _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
              (hv_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v l) hξ_pos.le
          _ = ξ := mul_one ξ
    have hy_le : ‖y‖ ≤ ξ := by
      refine (ZeroAtInftyContinuousMap.norm_le hξ_pos.le).mpr fun l ↦ ?_
      by_cases hll' : l = l'
      · subst hll'
        calc ‖(((ξ : ℝ) : 𝕜) • v - e) l‖ ≤ ‖(((ξ : ℝ) : 𝕜) • v) l‖ + ‖e l‖ := norm_sub_le _ _
          _ = ξ * ‖v l‖ + 1 := by
              simp [e, norm_smul, abs_of_pos hξ_pos]
          _ ≤ ξ := hξ_l'
      · calc ‖(((ξ : ℝ) : 𝕜) • v - e) l‖ = ξ * ‖v l‖ := by
              simp [e, hll', norm_smul, abs_of_pos hξ_pos]
          _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
              (hv_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v l) hξ_pos.le
          _ = ξ := mul_one ξ
    have hsum : x + y = (((2 * ξ : ℝ) : 𝕜)) • v := by
      dsimp [x, y]
      rw [RCLike.ofReal_mul, RCLike.ofReal_ofNat, mul_smul, two_smul]
      abel
    have hsum_norm : ‖x + y‖ = 2 * ξ := by
      rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), hv_norm, mul_one]
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have htea : NormedSpace.IsTEAPair x y := by rw [NormedSpace.isTEAPair_iff]; linarith
    have hTxy := hT x y htea
    have hTx : T x = T e := by simp [x, map_add, hv_ker]
    have hTy : T y = -T e := by simp [y, map_sub, hv_ker]
    rw [NormedSpace.isTEAPair_iff, hTx, hTy, add_neg_cancel, norm_zero, norm_neg] at hTxy
    exact norm_eq_zero.mp (by linarith [norm_nonneg (T e)])
  have hu_zero : ∀ u : C₀(Λ, 𝕜), u l' = 0 → T u = 0 := by
    intro u hul'
    let η : ℝ := ‖u‖ + 1
    have hη_pos : 0 < η := by dsimp [η]; positivity
    let x : C₀(Λ, 𝕜) := ((η : ℝ) : 𝕜) • e + u
    let y : C₀(Λ, 𝕜) := ((η : ℝ) : 𝕜) • e - u
    have hx_le : ‖x‖ ≤ η := by
      refine (ZeroAtInftyContinuousMap.norm_le hη_pos.le).mpr fun l ↦ ?_
      by_cases hll' : l = l'
      · subst hll'
        simp [x, e, hul', norm_smul, abs_of_pos hη_pos]
      · calc ‖(((η : ℝ) : 𝕜) • e + u) l‖ = ‖u l‖ := by simp [e, hll']
          _ ≤ ‖u‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm u l
          _ ≤ η := by dsimp [η]; linarith
    have hy_le : ‖y‖ ≤ η := by
      refine (ZeroAtInftyContinuousMap.norm_le hη_pos.le).mpr fun l ↦ ?_
      by_cases hll' : l = l'
      · subst hll'
        simp [y, e, hul', norm_smul, abs_of_pos hη_pos]
      · calc ‖(((η : ℝ) : 𝕜) • e - u) l‖ = ‖u l‖ := by simp [e, hll']
          _ ≤ ‖u‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm u l
          _ ≤ η := by dsimp [η]; linarith
    have hsum : x + y = (((2 * η : ℝ) : 𝕜)) • e := by
      dsimp [x, y]
      rw [RCLike.ofReal_mul, RCLike.ofReal_ofNat, mul_smul, two_smul]
      abel
    have hsum_norm : ‖x + y‖ = 2 * η := by
      rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity),
        ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one]
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have htea : NormedSpace.IsTEAPair x y := by rw [NormedSpace.isTEAPair_iff]; linarith
    have hTxy := hT x y htea
    have hTx : T x = T u := by simp [x, map_add, he_zero]
    have hTy : T y = -T u := by simp [y, map_sub, he_zero]
    rw [NormedSpace.isTEAPair_iff, hTx, hTy, add_neg_cancel, norm_zero, norm_neg] at hTxy
    exact norm_eq_zero.mp (by linarith [norm_nonneg (T u)])
  ext z l
  let u : C₀(Λ, 𝕜) := z - z l' • e
  have hul' : u l' = 0 := by simp [u, e]
  have hz_eq : z = z l' • e + u := by simp [u]
  rw [hz_eq, map_add, map_smul, he_zero, hu_zero u hul', smul_zero, add_zero, LinearMap.zero_apply,
    zero_apply]

/-- **Lemma 3.3(b)(i)** for `c₀(Λ)`: every nonzero linear map
`T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)` preserving TEA pairs on an infinite discrete index set `Λ` is
injective. -/
theorem injective_of_preservesTEAPairs {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] [Infinite Λ] {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT_ne : T ≠ 0)
    (hT : NormedSpace.PreservesTEAPairs T) : Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v₁ : C₀(Λ, 𝕜) := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
  have hlim := NormedAddGroup.tendsto_nhds_zero.mp v₁.tendsto_cofinite 1 zero_lt_one
  obtain ⟨l', hl'⟩ := hlim.exists
  exact hT_ne (eq_zero_of_ker_norm_lt_one_of_preservesTEAPairs hT hv₁_norm hv₁_ker hl')

end InjectivityTEA

end ZeroAtInftyContinuousMap

namespace lp

section InjectivityTEATop

private lemma eq_zero_of_ker_norm_lt_one_of_preservesTEAPairs_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞} (hT : NormedSpace.PreservesTEAPairs T)
    {v : lp (fun _ : Λ ↦ 𝕜) ∞} (hv_norm : ‖v‖ = 1) (hv_ker : T v = 0) {l' : Λ} (hl' : ‖v l'‖ < 1) :
    T = 0 := by
  classical
  have hden : 0 < 1 - ‖v l'‖ := sub_pos.mpr hl'
  let ξ : ℝ := 2 / (1 - ‖v l'‖) + 1
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hξ_l' : ξ * ‖v l'‖ + 1 ≤ ξ := by
    have hmul : (2 / (1 - ‖v l'‖)) * (1 - ‖v l'‖) = 2 := div_mul_cancel₀ _ hden.ne'
    dsimp [ξ]; nlinarith
  let e : lp (fun _ : Λ ↦ 𝕜) ∞ := lp.single ∞ l' 1
  have he_zero : T e = 0 := by
    let x : lp (fun _ : Λ ↦ 𝕜) ∞ := ((ξ : ℝ) : 𝕜) • v + e
    let y : lp (fun _ : Λ ↦ 𝕜) ∞ := ((ξ : ℝ) : 𝕜) • v - e
    have hx_le : ‖x‖ ≤ ξ := by
      refine lp.norm_le_of_forall_le hξ_pos.le fun l ↦ ?_
      change ‖((ξ : ℝ) : 𝕜) * v l + e l‖ ≤ ξ
      by_cases hll' : l = l'
      · subst hll'
        calc ‖((ξ : ℝ) : 𝕜) * v l + e l‖ ≤ ‖((ξ : ℝ) : 𝕜) * v l‖ + ‖e l‖ := norm_add_le _ _
          _ = ξ * ‖v l‖ + 1 := by
              simp [e, abs_of_pos hξ_pos]
          _ ≤ ξ := hξ_l'
      · calc ‖((ξ : ℝ) : 𝕜) * v l + e l‖ = ξ * ‖v l‖ := by
              simp [e, Pi.single_eq_of_ne hll', abs_of_pos hξ_pos]
          _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
              (hv_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v l) hξ_pos.le
          _ = ξ := mul_one ξ
    have hy_le : ‖y‖ ≤ ξ := by
      refine lp.norm_le_of_forall_le hξ_pos.le fun l ↦ ?_
      change ‖((ξ : ℝ) : 𝕜) * v l - e l‖ ≤ ξ
      by_cases hll' : l = l'
      · subst hll'
        calc ‖((ξ : ℝ) : 𝕜) * v l - e l‖ ≤ ‖((ξ : ℝ) : 𝕜) * v l‖ + ‖e l‖ := norm_sub_le _ _
          _ = ξ * ‖v l‖ + 1 := by
              simp [e, abs_of_pos hξ_pos]
          _ ≤ ξ := hξ_l'
      · calc ‖((ξ : ℝ) : 𝕜) * v l - e l‖ = ξ * ‖v l‖ := by
              simp [e, Pi.single_eq_of_ne hll', abs_of_pos hξ_pos]
          _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
              (hv_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v l) hξ_pos.le
          _ = ξ := mul_one ξ
    have hsum : x + y = (((2 * ξ : ℝ) : 𝕜)) • v := by
      dsimp [x, y]
      rw [RCLike.ofReal_mul, RCLike.ofReal_ofNat, mul_smul, two_smul]
      abel
    have hsum_norm : ‖x + y‖ = 2 * ξ := by
      rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), hv_norm, mul_one]
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have htea : NormedSpace.IsTEAPair x y := by rw [NormedSpace.isTEAPair_iff]; linarith
    have hTxy := hT x y htea
    have hTx : T x = T e := by simp [x, map_add, hv_ker]
    have hTy : T y = -T e := by simp [y, map_sub, hv_ker]
    rw [NormedSpace.isTEAPair_iff, hTx, hTy, add_neg_cancel, norm_zero, norm_neg] at hTxy
    exact norm_eq_zero.mp (by linarith [norm_nonneg (T e)])
  have hu_zero : ∀ u : lp (fun _ : Λ ↦ 𝕜) ∞, u l' = 0 → T u = 0 := by
    intro u hul'
    let η : ℝ := ‖u‖ + 1
    have hη_pos : 0 < η := by dsimp [η]; positivity
    let x : lp (fun _ : Λ ↦ 𝕜) ∞ := ((η : ℝ) : 𝕜) • e + u
    let y : lp (fun _ : Λ ↦ 𝕜) ∞ := ((η : ℝ) : 𝕜) • e - u
    have hx_le : ‖x‖ ≤ η := by
      refine lp.norm_le_of_forall_le hη_pos.le fun l ↦ ?_
      change ‖((η : ℝ) : 𝕜) * e l + u l‖ ≤ η
      by_cases hll' : l = l'
      · subst hll'
        simp [e, hul', abs_of_pos hη_pos]
      · calc ‖((η : ℝ) : 𝕜) * e l + u l‖ = ‖u l‖ := by
              simp [e, Pi.single_eq_of_ne hll']
          _ ≤ ‖u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero u l
          _ ≤ η := by dsimp [η]; linarith
    have hy_le : ‖y‖ ≤ η := by
      refine lp.norm_le_of_forall_le hη_pos.le fun l ↦ ?_
      change ‖((η : ℝ) : 𝕜) * e l - u l‖ ≤ η
      by_cases hll' : l = l'
      · subst hll'
        simp [e, hul', abs_of_pos hη_pos]
      · calc ‖((η : ℝ) : 𝕜) * e l - u l‖ = ‖u l‖ := by
              simp [e, Pi.single_eq_of_ne hll']
          _ ≤ ‖u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero u l
          _ ≤ η := by dsimp [η]; linarith
    have hsum : x + y = (((2 * η : ℝ) : 𝕜)) • e := by
      dsimp [x, y]
      rw [RCLike.ofReal_mul, RCLike.ofReal_ofNat, mul_smul, two_smul]
      abel
    have hsum_norm : ‖x + y‖ = 2 * η := by
      rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), lp.norm_single (by simp),
        norm_one, mul_one]
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have htea : NormedSpace.IsTEAPair x y := by rw [NormedSpace.isTEAPair_iff]; linarith
    have hTxy := hT x y htea
    have hTx : T x = T u := by simp [x, map_add, he_zero]
    have hTy : T y = -T u := by simp [y, map_sub, he_zero]
    rw [NormedSpace.isTEAPair_iff, hTx, hTy, add_neg_cancel, norm_zero, norm_neg] at hTxy
    exact norm_eq_zero.mp (by linarith [norm_nonneg (T u)])
  ext z l
  let u : lp (fun _ : Λ ↦ 𝕜) ∞ := z - z l' • e
  have hul' : u l' = 0 := by
    change z l' - z l' * e l' = 0
    simp [e]
  have hz_eq : z = z l' • e + u := by simp [u]
  rw [hz_eq, map_add, map_smul, he_zero, hu_zero u hul', smul_zero, add_zero]
  rfl

/-- **Lemma 3.3(b)(i)** for `ℓ_∞(Λ)`: every nonzero linear map
`T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞` preserving TEA pairs on an infinite index
set `Λ` is injective. -/
theorem injective_of_preservesTEAPairs_top {𝕜 Λ : Type*} [RCLike 𝕜] [Infinite Λ]
    {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞} (hT_ne : T ≠ 0)
    (hT : NormedSpace.PreservesTEAPairs T) : Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
  by_cases hex : ∃ l' : Λ, ‖v₁ l'‖ < 1
  · obtain ⟨l', hl'⟩ := hex
    exact hT_ne (eq_zero_of_ker_norm_lt_one_of_preservesTEAPairs_top hT hv₁_norm hv₁_ker hl')
  · push Not at hex
    have hall : ∀ l : Λ, ‖v₁ l‖ = 1 := fun l ↦
      le_antisymm (hv₁_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v₁ l) (hex l)
    let w (l : Λ) : lp (fun _ : Λ ↦ 𝕜) ∞ := v₁ l • lp.single ∞ l 1
    have hw_apply (l j : Λ) : w l j = if j = l then v₁ l else 0 := by
      change v₁ l * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l 1) j = _
      simp [Pi.single_apply]
    have hdiff_zero : ∀ l₁ l₂ : Λ, l₁ ≠ l₂ → T (v₁ - w l₁ - w l₂) = 0 := by
      have hineq : ∀ l₁ l₂ : Λ, l₁ ≠ l₂ →
          ‖T (w l₁)‖ = ‖T (w l₂)‖ + ‖T (v₁ - w l₁ - w l₂)‖ := by
        intro l₁ l₂ hl₁₂
        let x : lp (fun _ : Λ ↦ 𝕜) ∞ := v₁ - w l₂
        let y : lp (fun _ : Λ ↦ 𝕜) ∞ := w l₁ + w l₂
        have hx_apply (l : Λ) : x l = v₁ l - w l₂ l := rfl
        have hy_apply (l : Λ) : y l = w l₁ l + w l₂ l := rfl
        have hx_norm : ‖x‖ = 1 := by
          refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun l ↦ ?_) ?_
          · by_cases hll₂ : l = l₂
            · subst hll₂; simp [hx_apply, hw_apply]
            · simp [hx_apply, hw_apply, hll₂, hall l]
          · calc (1 : ℝ) = ‖x l₁‖ := by simp [hx_apply, hw_apply, hl₁₂, hall l₁]
              _ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x l₁
        have hy_norm : ‖y‖ = 1 := by
          refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun l ↦ ?_) ?_
          · by_cases hll₁ : l = l₁
            · subst hll₁; simp [hy_apply, hw_apply, hl₁₂, hall l]
            · by_cases hll₂ : l = l₂
              · subst hll₂; simp [hy_apply, hw_apply, hll₁, hall l]
              · simp [hy_apply, hw_apply, hll₁, hll₂]
          · calc (1 : ℝ) = ‖y l₁‖ := by simp [hy_apply, hw_apply, hl₁₂, hall l₁]
              _ ≤ ‖y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero y l₁
        have hxy_norm : ‖x + y‖ = 2 := by
          refine le_antisymm (lp.norm_le_of_forall_le (by norm_num) fun l ↦ ?_) ?_
          · calc ‖(x + y) l‖ ≤ ‖x l‖ + ‖y l‖ := norm_add_le _ _
              _ ≤ ‖x‖ + ‖y‖ := add_le_add
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero x l)
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero y l)
              _ = 2 := by rw [hx_norm, hy_norm]; norm_num
          · have hl₁_eq : (x + y) l₁ = (2 : 𝕜) * v₁ l₁ := by
              change x l₁ + y l₁ = (2 : 𝕜) * v₁ l₁
              simp only [hx_apply, hy_apply, hw_apply, ↓reduceIte, ite_eq_right_iff.mpr
                (fun h ↦ (hl₁₂ h).elim), sub_zero, add_zero]
              ring
            calc (2 : ℝ) = ‖(x + y) l₁‖ := by
                  rw [hl₁_eq, norm_mul, hall l₁, mul_one, ← RCLike.ofReal_ofNat (K := 𝕜),
                    RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
              _ ≤ ‖x + y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) l₁
        have htea : NormedSpace.IsTEAPair x y := by
          rw [NormedSpace.isTEAPair_iff, hx_norm, hy_norm, hxy_norm]; norm_num
        have hTxy := hT x y htea
        have hTx : T x = -T (w l₂) := by simp [x, map_sub, hv₁_ker]
        have hTy : T y = -T (v₁ - w l₁ - w l₂) := by
          have hy_eq : y = -(v₁ - w l₁ - w l₂) + v₁ := by dsimp [y]; abel
          rw [hy_eq, map_add, map_neg, hv₁_ker, add_zero]
        have hTsum : T x + T y = -T (v₁ - w l₁) := by
          have hsum_eq : x + y = -(v₁ - w l₁) + (2 : 𝕜) • v₁ := by
            rw [two_smul]; dsimp [x, y]; abel
          rw [← map_add, hsum_eq, map_add, map_neg, map_smul, hv₁_ker, smul_zero, add_zero]
        have hTw1 : T (v₁ - w l₁) = -T (w l₁) := by simp [map_sub, hv₁_ker]
        rw [NormedSpace.isTEAPair_iff, hTsum, hTw1, hTx, hTy, norm_neg, norm_neg] at hTxy
        simpa only [norm_neg] using hTxy
      intro l₁ l₂ hl₁₂
      have h1 := hineq l₁ l₂ hl₁₂
      have h2 := hineq l₂ l₁ hl₁₂.symm
      have hsame : v₁ - w l₂ - w l₁ = v₁ - w l₁ - w l₂ := by abel
      rw [hsame] at h2
      exact norm_eq_zero.mp (by linarith [norm_nonneg (T (v₁ - w l₁ - w l₂))])
    obtain ⟨l₁, _⟩ := Infinite.exists_notMem_finset (∅ : Finset Λ)
    obtain ⟨l₂, hl₂⟩ := Infinite.exists_notMem_finset ({l₁} : Finset Λ)
    obtain ⟨l₃, hl₃⟩ := Infinite.exists_notMem_finset ({l₁, l₂} : Finset Λ)
    have hl₁₂ : l₁ ≠ l₂ := by simpa [eq_comm] using hl₂
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl₃
    let v' : lp (fun _ : Λ ↦ 𝕜) ∞ := v₁ - w l₁ - w l₂
    have hv'_apply (l : Λ) : v' l = v₁ l - w l₁ l - w l₂ l := rfl
    have hv'_norm : ‖v'‖ = 1 := by
      refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun l ↦ ?_) ?_
      · by_cases hll₁ : l = l₁
        · simp [hv'_apply, hw_apply, hll₁, hl₁₂]
        · by_cases hll₂ : l = l₂
          · simp [hv'_apply, hw_apply, hll₂, Ne.symm hl₁₂]
          · simp [hv'_apply, hw_apply, hll₁, hll₂, hall l]
      · calc (1 : ℝ) = ‖v' l₃‖ := by simp [hv'_apply, hw_apply, hl₃.1, hl₃.2, hall l₃]
          _ ≤ ‖v'‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero v' l₃
    have hv'_l₁ : ‖v' l₁‖ < 1 := by simp [hv'_apply, hw_apply, hl₁₂]
    exact hT_ne (eq_zero_of_ker_norm_lt_one_of_preservesTEAPairs_top hT hv'_norm
      (hdiff_zero l₁ l₂ hl₁₂) hv'_l₁)

end InjectivityTEATop

end lp

section RankHelper

private lemma rank_range_le_one_of_le_span_singleton {𝕜 V W : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (T : V →ₗ[𝕜] W) (u₀ : W)
    (hle : LinearMap.range T ≤ Submodule.span 𝕜 ({u₀} : Set W)) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  rw [rank_le_one_iff]
  by_cases hu₀ : u₀ ∈ LinearMap.range T
  · refine ⟨⟨u₀, hu₀⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hw)
    exact ⟨c, Subtype.ext hc⟩
  · refine ⟨0, fun ⟨w, hw⟩ ↦ ⟨0, Subtype.ext ?_⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hw)
    by_cases hc0 : c = 0
    · simpa [hc0] using hc
    · exfalso
      apply hu₀
      have : u₀ = c⁻¹ • w := by rw [← hc, inv_smul_smul₀ hc0]
      rw [this]
      exact (LinearMap.range T).smul_mem c⁻¹ hw

private lemma one_lt_rank_of_one_lt_finrank {𝕜 V : Type*} [Ring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (h : 1 < Module.finrank 𝕜 V) :
    (1 : Cardinal) < Module.rank 𝕜 V := by
  by_contra hle
  push Not at hle
  have hto : Module.finrank 𝕜 V ≤ 1 := by
    rw [Module.finrank]
    have := Cardinal.toNat_le_toNat hle Cardinal.one_lt_aleph0
    simpa using this
  omega

end RankHelper

namespace ZeroAtInftyContinuousMap

section InjectivityParallelC0

private lemma linearDependent_of_pairwise_isNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] {V : Submodule 𝕜 C₀(Λ, 𝕜)}
    (hpar : ∀ u ∈ V, ∀ v ∈ V, NormedSpace.IsNormParallel 𝕜 u v)
    {u v : C₀(Λ, 𝕜)} (huV : u ∈ V) (hvV : v ∈ V) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : 𝕜, v = c • u := by
  let ι := c0ToLpTop (𝕜 := 𝕜) (Λ := Λ)
  have hpar' : ∀ x ∈ Submodule.map ι.toLinearMap V,
      ∀ y ∈ Submodule.map ι.toLinearMap V, NormedSpace.IsNormParallel 𝕜 x y := by
    rintro _ ⟨x, hxV, rfl⟩ _ ⟨y, hyV, rfl⟩
    exact (NormedSpace.isNormParallel_iff_of_linearIsometry ι x y).mpr (hpar x hxV y hyV)
  have hiu : ι u ≠ 0 := fun h ↦ hu (ι.injective (h.trans (map_zero ι).symm))
  have hiv : ι v ≠ 0 := fun h ↦ hv (ι.injective (h.trans (map_zero ι).symm))
  obtain ⟨c, hc⟩ := lp.linearDependent_of_pairwise_isNormParallel_top hpar'
    ⟨u, huV, rfl⟩ ⟨v, hvV, rfl⟩ hiu hiv
  change ι.toLinearMap v = c • ι.toLinearMap u at hc
  exact ⟨c, ι.injective hc⟩

private lemma rank_range_le_one_of_pairwise_isNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (T : V →ₗ[𝕜] C₀(Λ, 𝕜))
    (hpar : ∀ u ∈ LinearMap.range T, ∀ w ∈ LinearMap.range T, NormedSpace.IsNormParallel 𝕜 u w) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  by_cases hbot : LinearMap.range T = ⊥
  · refine rank_range_le_one_of_le_span_singleton T 0 ?_
    rw [hbot]
    exact bot_le
  · rw [← ne_eq, Submodule.ne_bot_iff] at hbot
    obtain ⟨u₀, hu₀R, hu₀_ne⟩ := hbot
    refine rank_range_le_one_of_le_span_singleton T u₀ ?_
    intro w hwR
    by_cases hw_ne : w = 0
    · simp [hw_ne]
    · obtain ⟨c, hc⟩ := linearDependent_of_pairwise_isNormParallel hpar hu₀R hwR hu₀_ne hw_ne
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))

private lemma rank_range_le_one_of_apply_single_eq_zero {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] [DecidableEq Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesNormParallel T)
    {l₀ : Λ} (hl₀ : T (ZeroAtInftyContinuousMap.single l₀ 1) = 0) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  refine rank_range_le_one_of_pairwise_isNormParallel T ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let e₀ : C₀(Λ, 𝕜) := ZeroAtInftyContinuousMap.single l₀ 1
  let M : ℝ := ‖x‖ + ‖y‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let x' : C₀(Λ, 𝕜) := x + (((M : ℝ) : 𝕜) - x l₀) • e₀
  let y' : C₀(Λ, 𝕜) := y + (((M : ℝ) : 𝕜) - y l₀) • e₀
  have hx'_l₀ : x' l₀ = ((M : ℝ) : 𝕜) := by simp [x', e₀]
  have hy'_l₀ : y' l₀ = ((M : ℝ) : 𝕜) := by simp [y', e₀]
  have hx'_norm : ‖x'‖ = M := by
    refine norm_c0_eq_of_le_of_apply_eq hM_pos.le (fun l ↦ ?_) (l₀ := l₀) ?_
    · by_cases hll₀ : l = l₀
      · subst hll₀; rw [hx'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
      · have hxl : x' l = x l := by simp [x', e₀, hll₀]
        rw [hxl]
        calc ‖x l‖ ≤ ‖x‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm x l
          _ ≤ M := by dsimp [M]; linarith [norm_nonneg y]
    · rw [hx'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
  have hy'_norm : ‖y'‖ = M := by
    refine norm_c0_eq_of_le_of_apply_eq hM_pos.le (fun l ↦ ?_) (l₀ := l₀) ?_
    · by_cases hll₀ : l = l₀
      · subst hll₀; rw [hy'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
      · have hyl : y' l = y l := by simp [y', e₀, hll₀]
        rw [hyl]
        calc ‖y l‖ ≤ ‖y‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm y l
          _ ≤ M := by dsimp [M]; linarith [norm_nonneg x]
    · rw [hy'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
  have hne : Nonempty Λ := ⟨l₀⟩
  have htea : NormedSpace.IsTEAPair x' y' := by
    rw [ZeroAtInftyContinuousMap.isTEAPair_iff]
    refine ⟨l₀, ?_⟩
    rw [hx'_l₀, hy'_l₀, hx'_norm, hy'_norm, RCLike.star_def, RCLike.conj_ofReal,
      ← RCLike.ofReal_mul]
  have hTx' : T x' = T x := by
    dsimp [x', e₀]
    rw [map_add, map_smul, hl₀, smul_zero, add_zero]
  have hTy' : T y' = T y := by
    dsimp [y', e₀]
    rw [map_add, map_smul, hl₀, smul_zero, add_zero]
  simpa only [hTx', hTy'] using hT x' y' htea.isNormParallel

private lemma rank_range_le_one_of_ker_unique_max {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesNormParallel T)
    {v : C₀(Λ, 𝕜)} (hv_ker : T v = 0) {j₀ : Λ} (hj₀ : ‖v j₀‖ = 1)
    {M : ℝ} (hM_lt : M < 1) (hother : ∀ l : Λ, l ≠ j₀ → ‖v l‖ ≤ M) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  let M' : ℝ := max M 0
  have hM'_lt : M' < 1 := max_lt hM_lt zero_lt_one
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hother' : ∀ l : Λ, l ≠ j₀ → ‖v l‖ ≤ M' :=
    fun l hl ↦ le_trans (hother l hl) (le_max_left M 0)
  let E : Submodule 𝕜 C₀(Λ, 𝕜) :=
    { carrier := {x | x j₀ = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a j₀ + b j₀ = 0
        rw [show a j₀ = 0 from ha, show b j₀ = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by
        change c * a j₀ = 0
        rw [show a j₀ = 0 from ha, mul_zero] }
  have hE_par : ∀ u ∈ Submodule.map T E, ∀ w ∈ Submodule.map T E,
      NormedSpace.IsNormParallel 𝕜 u w := by
    rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
    have h1M : 0 < 1 - M' := sub_pos.mpr hM'_lt
    let r : ℝ := (‖x‖ + ‖y‖ + 1) / (1 - M') + 1
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_bound : ∀ z : C₀(Λ, 𝕜), ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ∀ l : Λ, l ≠ j₀ → r * ‖v l‖ + ‖z‖ ≤ r := by
      intro z hz l hlj
      have hmul : ((‖x‖ + ‖y‖ + 1) / (1 - M')) * (1 - M') = ‖x‖ + ‖y‖ + 1 :=
        div_mul_cancel₀ _ h1M.ne'
      have hvl : ‖v l‖ ≤ M' := hother' l hlj
      have h1 : r * ‖v l‖ ≤ r * M' := mul_le_mul_of_nonneg_left hvl hr_pos.le
      dsimp [r] at h1 ⊢
      nlinarith
    have hnorm_rvz : ∀ z : C₀(Λ, 𝕜), z j₀ = 0 → ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ‖((r : ℝ) : 𝕜) • v + z‖ = r := by
      intro z hz0 hzle
      refine norm_c0_eq_of_le_of_apply_eq hr_pos.le (fun l ↦ ?_) (l₀ := j₀) ?_
      · by_cases hlj : l = j₀
        · subst hlj
          rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz0, add_zero, norm_mul,
            RCLike.norm_ofReal, abs_of_pos hr_pos, hj₀, mul_one]
        · calc ‖(((r : ℝ) : 𝕜) • v + z) l‖ ≤ ‖(((r : ℝ) : 𝕜) • v) l‖ + ‖z l‖ := norm_add_le _ _
            _ ≤ r * ‖v l‖ + ‖z‖ := by
              rw [_root_.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
              exact add_le_add le_rfl (ZeroAtInftyContinuousMap.norm_coe_le_norm z l)
            _ ≤ r := hr_bound z hzle l hlj
      · rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz0, add_zero, norm_mul,
          RCLike.norm_ofReal, abs_of_pos hr_pos, hj₀, mul_one]
    have hx_norm := hnorm_rvz x hxE (le_add_of_nonneg_right (norm_nonneg y))
    have hy_norm := hnorm_rvz y hyE (le_add_of_nonneg_left (norm_nonneg x))
    have hne : Nonempty Λ := ⟨j₀⟩
    have htea : NormedSpace.IsTEAPair (((r : ℝ) : 𝕜) • v + x) (((r : ℝ) : 𝕜) • v + y) := by
      rw [ZeroAtInftyContinuousMap.isTEAPair_iff]
      refine ⟨j₀, ?_⟩
      have hj0_x : (((r : ℝ) : 𝕜) • v + x) j₀ = ((r : ℝ) : 𝕜) * v j₀ := by
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, show x j₀ = 0 from hxE, add_zero]
      have hj0_y : (((r : ℝ) : 𝕜) • v + y) j₀ = ((r : ℝ) : 𝕜) * v j₀ := by
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, show y j₀ = 0 from hyE, add_zero]
      rw [hj0_x, hj0_y, hx_norm, hy_norm, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      calc (starRingEnd 𝕜) (v j₀) * ((r : ℝ) : 𝕜) * (((r : ℝ) : 𝕜) * v j₀)
          = ((r : ℝ) : 𝕜) * ((r : ℝ) : 𝕜) * (v j₀ * (starRingEnd 𝕜) (v j₀)) := by ring
        _ = ((r * r : ℝ) : 𝕜) := by
          rw [RCLike.mul_conj, hj₀, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_mul]
    have hTx : T (((r : ℝ) : 𝕜) • v + x) = T x := by simp [map_add, hv_ker]
    have hTy : T (((r : ℝ) : 𝕜) • v + y) = T y := by simp [map_add, hv_ker]
    simpa only [hTx, hTy] using hT _ _ htea.isNormParallel
  have hrange_eq : LinearMap.range T = Submodule.map T E := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hvj₀_ne : v j₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₀]; exact one_ne_zero)
      let c : 𝕜 := z j₀ * (v j₀)⁻¹
      refine ⟨z - c • v, ?_, ?_⟩
      · change z j₀ - c * v j₀ = 0
        simp [c, mul_assoc, inv_mul_cancel₀ hvj₀_ne]
      · simp [map_sub, map_smul, hv_ker]
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩
  refine rank_range_le_one_of_pairwise_isNormParallel T ?_
  intro u hu w hw
  rw [hrange_eq] at hu hw
  exact hE_par u hu w hw

private lemma rank_range_le_one_of_ker_two_unit {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesNormParallel T)
    {v : C₀(Λ, 𝕜)} (hv_ker : T v = 0) {j₁ j₂ : Λ} (hj₁₂ : j₁ ≠ j₂)
    (hj₁ : ‖v j₁‖ = 1) (hj₂ : ‖v j₂‖ = 1) (hzero : ∀ l : Λ, l ≠ j₁ → l ≠ j₂ → v l = 0) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  let w₁ : C₀(Λ, 𝕜) := v j₁ • ZeroAtInftyContinuousMap.single j₁ 1
  let w₂ : C₀(Λ, 𝕜) := v j₂ • ZeroAtInftyContinuousMap.single j₂ 1
  have hv_eq_w : v = w₁ + w₂ := by
    ext l
    by_cases hl1 : l = j₁
    · subst hl1; simp [w₁, w₂, hj₁₂]
    · by_cases hl2 : l = j₂
      · subst hl2; simp [w₁, w₂, hj₁₂.symm]
      · simp [w₁, w₂, hl1, hl2, hzero l hl1 hl2]
  have hTw₂ : T w₂ = -T w₁ := by
    have h1 : T w₁ + T w₂ = 0 := by rw [← map_add, ← hv_eq_w, hv_ker]
    exact eq_neg_of_add_eq_zero_right h1
  by_cases hTw1 : T w₁ = 0
  · have hvj1_ne : v j₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₁]; exact one_ne_zero)
    have hsingle : T (ZeroAtInftyContinuousMap.single j₁ 1) = 0 := by
      have h1 : v j₁ • T (ZeroAtInftyContinuousMap.single j₁ 1) = 0 := by
        simpa [w₁, map_smul] using hTw1
      exact (smul_eq_zero.mp h1).resolve_left hvj1_ne
    exact rank_range_le_one_of_apply_single_eq_zero hT hsingle
  · have hne : Nonempty Λ := ⟨j₁⟩
    have hdep_unit : ∀ u : C₀(Λ, 𝕜), ‖u‖ = 1 → u j₁ = 0 → u j₂ = 0 →
        ∃ c : 𝕜, T u = c • T w₁ := by
      intro u hu_norm huj1 huj2
      by_cases hTu0 : T u = 0
      · exact ⟨0, by simp [hTu0]⟩
      · let W : Submodule 𝕜 C₀(Λ, 𝕜) := Submodule.span 𝕜 ({w₁, u} : Set _)
        have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
            NormedSpace.IsNormParallel 𝕜 p q := by
          rintro _ ⟨x, hxW, rfl⟩ _ ⟨y, hyW, rfl⟩
          change x ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hxW
          change y ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hyW
          rw [Submodule.mem_span_pair] at hxW hyW
          obtain ⟨α, β, rfl⟩ := hxW
          obtain ⟨γ, δ, rfl⟩ := hyW
          obtain ⟨k₀, hk₀⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm u
          rw [hu_norm] at hk₀
          have hk₀j1 : k₀ ≠ j₁ := fun h ↦ by rw [h, huj1, norm_zero] at hk₀; norm_num at hk₀
          have hcombo_norm : ∀ a b : 𝕜, ‖a • w₁ + b • u‖ = max ‖a‖ ‖b‖ := by
            intro a b
            by_cases hba : ‖b‖ ≤ ‖a‖
            · rw [max_eq_left hba]
              refine norm_c0_eq_of_le_of_apply_eq (norm_nonneg a) (fun l ↦ ?_) (l₀ := j₁) ?_
              · by_cases hl1 : l = j₁
                · subst hl1; simp [w₁, huj1, norm_mul, hj₁]
                · simp only [w₁, _root_.add_apply, _root_.smul_apply,
                    ZeroAtInftyContinuousMap.single_apply, hl1, ↓reduceIte, mul_zero, zero_add,
                    smul_eq_mul, norm_mul]
                  exact le_trans (mul_le_of_le_one_right (norm_nonneg b)
                    (hu_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm u l)) hba
              · simp [w₁, huj1, norm_mul, hj₁]
            · push Not at hba
              rw [max_eq_right hba.le]
              refine norm_c0_eq_of_le_of_apply_eq (norm_nonneg b) (fun l ↦ ?_) (l₀ := k₀) ?_
              · by_cases hl1 : l = j₁
                · subst hl1; simp [w₁, huj1, norm_mul, hj₁, hba.le]
                · simp only [w₁, _root_.add_apply, _root_.smul_apply,
                    ZeroAtInftyContinuousMap.single_apply, hl1, ↓reduceIte, mul_zero, zero_add,
                    smul_eq_mul, norm_mul]
                  exact mul_le_of_le_one_right (norm_nonneg b)
                    (hu_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm u l)
              · simp only [w₁, _root_.add_apply, _root_.smul_apply,
                  ZeroAtInftyContinuousMap.single_apply, hk₀j1, ↓reduceIte, mul_zero,
                  zero_add, smul_eq_mul, norm_mul]
                rw [hk₀, mul_one]
          have hpar_at : ∀ (a b c d : 𝕜) (k : Λ),
              ‖(a • w₁ + b • u) k‖ = ‖a • w₁ + b • u‖ →
              ‖(c • w₁ + d • u) k‖ = ‖c • w₁ + d • u‖ →
              NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • u)) (T (c • w₁ + d • u)) := by
            intro a b c d k hk1 hk2
            refine hT _ _ (ZeroAtInftyContinuousMap.isNormParallel_iff.mpr ⟨k, ?_⟩)
            rw [norm_mul, norm_star, hk1, hk2]
          have hcombo_j1 : ∀ a b : 𝕜, ‖b‖ ≤ ‖a‖ →
              ‖(a • w₁ + b • u) j₁‖ = ‖a • w₁ + b • u‖ := by
            intro a b hba; rw [hcombo_norm, max_eq_left hba]; simp [w₁, huj1, norm_mul, hj₁]
          have hcombo_k₀ : ∀ a b : 𝕜, ‖a‖ ≤ ‖b‖ →
              ‖(a • w₁ + b • u) k₀‖ = ‖a • w₁ + b • u‖ := by
            intro a b hab
            rw [hcombo_norm, max_eq_right hab]
            simp only [w₁, _root_.add_apply, _root_.smul_apply,
              ZeroAtInftyContinuousMap.single_apply, hk₀j1, ↓reduceIte, mul_zero, zero_add,
              smul_eq_mul, norm_mul]
            rw [hk₀, mul_one]
          have par_of_lt_gt : ∀ a b c d : 𝕜, ‖b‖ < ‖a‖ → ‖c‖ < ‖d‖ →
              NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • u)) (T (c • w₁ + d • u)) := by
            intro a b c d hba hcd
            have ha_ne : a ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg b) hba))
            have hd_ne : d ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg c) hcd))
            let b' : 𝕜 := a⁻¹ * b
            let c' : 𝕜 := d⁻¹ * c
            have hb'_lt : ‖b'‖ < 1 := by
              dsimp [b']
              rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha_ne), mul_one]
              exact hba
            have hc'_lt : ‖c'‖ < 1 := by
              dsimp [c']
              rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hd_ne), mul_one]
              exact hcd
            have hx_smul : a⁻¹ • (a • w₁ + b • u) = w₁ + b' • u := by
              dsimp [b']; rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul]
            have hy_smul : d⁻¹ • (c • w₁ + d • u) = c' • w₁ + u := by
              dsimp [c']; rw [smul_add, smul_smul, inv_smul_smul₀ hd_ne]
            suffices hmain : NormedSpace.IsNormParallel 𝕜 (T (w₁ + b' • u)) (T (c' • w₁ + u)) by
              have h1 : T (w₁ + b' • u) = a⁻¹ • T (a • w₁ + b • u) := by rw [← map_smul, hx_smul]
              have h2 : T (c' • w₁ + u) = d⁻¹ • T (c • w₁ + d • u) := by rw [← map_smul, hy_smul]
              rw [h1, h2] at hmain
              have h3 := (hmain.smul_left a).smul_right d
              rwa [smul_inv_smul₀ ha_ne, smul_inv_smul₀ hd_ne] at h3
            have hx'_j1 : ‖(w₁ + b' • u) j₁‖ = 1 := by simp [w₁, huj1, hj₁]
            have hx'_norm : ‖w₁ + b' • u‖ = 1 := by
              simpa [max_eq_left hb'_lt.le] using hcombo_norm 1 b'
            by_cases hc'_ne : c' = 0
            · rw [hc'_ne, zero_smul, zero_add]
              let z : C₀(Λ, 𝕜) := u - v
              have hz_j1 : ‖z j₁‖ = 1 := by simp [z, huj1, hj₁]
              have hz_norm : ‖z‖ = 1 := by
                refine norm_c0_eq_of_le_of_apply_eq zero_le_one (fun l ↦ ?_) (l₀ := j₁) hz_j1
                by_cases hl1 : l = j₁
                · subst hl1; exact hz_j1.le
                · by_cases hl2 : l = j₂
                  · subst hl2; simp [z, huj2, hj₂]
                  · have h3 : z l = u l := by simp [z, hzero l hl1 hl2]
                    rw [h3]
                    exact hu_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm u l
              have hpar_xz : NormedSpace.IsNormParallel 𝕜 (w₁ + b' • u) z := by
                rw [ZeroAtInftyContinuousMap.isNormParallel_iff]
                refine ⟨j₁, ?_⟩
                rw [norm_mul, norm_star, hx'_j1, hz_j1, hx'_norm, hz_norm]
              have hTz : T z = T u := by simp [z, map_sub, hv_ker]
              simpa only [hTz] using hT _ _ hpar_xz
            · have hg_pos : 0 < ‖c'‖ := norm_pos_iff.mpr hc'_ne
              let s : ℝ := 1 / ‖c'‖ - 1
              have hs_pos : 0 < s := sub_pos.mpr ((one_lt_div hg_pos).mpr hc'_lt)
              let z : C₀(Λ, 𝕜) := (((s : ℝ) : 𝕜) * c') • v + (c' • w₁ + u)
              have hz_j1 : ‖z j₁‖ = 1 := by
                have h1 : z j₁ = ((((s : ℝ) : 𝕜) + 1) * c') * v j₁ := by
                  simp [z, w₁, huj1]; ring
                rw [h1, norm_mul, norm_mul, hj₁, mul_one, ← RCLike.ofReal_one, ← RCLike.ofReal_add,
                  RCLike.norm_ofReal, abs_of_pos (by linarith)]
                dsimp [s]
                have hmul : (1 / ‖c'‖) * ‖c'‖ = 1 := one_div_mul_cancel hg_pos.ne'
                linarith
              have hz_norm : ‖z‖ = 1 := by
                refine norm_c0_eq_of_le_of_apply_eq zero_le_one (fun l ↦ ?_) (l₀ := j₁) hz_j1
                by_cases hl1 : l = j₁
                · subst hl1; exact hz_j1.le
                · by_cases hl2 : l = j₂
                  · subst hl2
                    have h2 : z l = (((s : ℝ) : 𝕜) * c') * v l := by
                      simp [z, w₁, hj₁₂.symm, huj2]
                    rw [h2, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hs_pos, hj₂, mul_one]
                    dsimp [s]
                    have hmul : (1 / ‖c'‖) * ‖c'‖ = 1 := one_div_mul_cancel hg_pos.ne'
                    linarith
                  · have h3 : z l = u l := by simp [z, w₁, hl1, hzero l hl1 hl2]
                    rw [h3]
                    exact hu_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm u l
              have hpar_xz : NormedSpace.IsNormParallel 𝕜 (w₁ + b' • u) z := by
                rw [ZeroAtInftyContinuousMap.isNormParallel_iff]
                refine ⟨j₁, ?_⟩
                rw [norm_mul, norm_star, hx'_j1, hz_j1, hx'_norm, hz_norm]
              have hTz : T z = T (c' • w₁ + u) := by simp [z, map_add, map_smul, hv_ker]
              simpa only [hTz] using hT _ _ hpar_xz
          by_cases hba : ‖β‖ ≤ ‖α‖
          · by_cases hdc : ‖δ‖ ≤ ‖γ‖
            · exact hpar_at α β γ δ j₁ (hcombo_j1 α β hba) (hcombo_j1 γ δ hdc)
            · push Not at hdc
              by_cases hab_lt : ‖β‖ < ‖α‖
              · exact par_of_lt_gt α β γ δ hab_lt hdc
              · have heq : ‖β‖ = ‖α‖ := le_antisymm hba (not_lt.mp hab_lt)
                exact hpar_at α β γ δ k₀ (hcombo_k₀ α β heq.symm.le) (hcombo_k₀ γ δ hdc.le)
          · push Not at hba
            by_cases hcd : ‖γ‖ ≤ ‖δ‖
            · exact hpar_at α β γ δ k₀ (hcombo_k₀ α β hba.le) (hcombo_k₀ γ δ hcd)
            · push Not at hcd
              exact (par_of_lt_gt γ δ α β hcd hba).symm
        exact linearDependent_of_pairwise_isNormParallel hW_par
          ⟨w₁, Submodule.subset_span (by simp), rfl⟩
          ⟨u, Submodule.subset_span (by simp), rfl⟩ hTw1 hTu0
    refine rank_range_le_one_of_le_span_singleton T (T w₁) ?_
    rintro _ ⟨x, rfl⟩
    have hvj1_ne : v j₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₁]; exact one_ne_zero)
    have hvj2_ne : v j₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₂]; exact one_ne_zero)
    let u' : C₀(Λ, 𝕜) :=
      x - (x j₁ * (v j₁)⁻¹) • w₁ - (x j₂ * (v j₂)⁻¹) • w₂
    have hx_decomp : x = (x j₁ * (v j₁)⁻¹) • w₁ + (x j₂ * (v j₂)⁻¹) • w₂ + u' := by
      dsimp [u']; abel
    have hu'1 : u' j₁ = 0 := by simp [u', w₁, w₂, hj₁₂, mul_assoc, inv_mul_cancel₀ hvj1_ne]
    have hu'2 : u' j₂ = 0 := by simp [u', w₁, w₂, hj₁₂.symm, mul_assoc, inv_mul_cancel₀ hvj2_ne]
    have hTu'_mem : T u' ∈ Submodule.span 𝕜 ({T w₁} : Set _) := by
      by_cases hu'0 : u' = 0
      · simp [hu'0]
      · have hu'_pos : 0 < ‖u'‖ := norm_pos_iff.mpr hu'0
        let u₁ : C₀(Λ, 𝕜) := (((‖u'‖ : ℝ) : 𝕜)⁻¹) • u'
        have hu₁_norm : ‖u₁‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu'_pos,
            inv_mul_cancel₀ hu'_pos.ne']
        obtain ⟨c, hc⟩ := hdep_unit u₁ hu₁_norm (by simp [u₁, hu'1]) (by simp [u₁, hu'2])
        have hu'_eq : u' = ((‖u'‖ : ℝ) : 𝕜) • u₁ := by
          dsimp [u₁]
          rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hu'_pos.ne'), one_smul]
        have hT_smul : T (((‖u'‖ : ℝ) : 𝕜) • u₁) = ((‖u'‖ : ℝ) : 𝕜) • T u₁ :=
          T.map_smul ((‖u'‖ : ℝ) : 𝕜) u₁
        rw [hu'_eq, hT_smul, hc, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [hx_decomp]
    simp only [map_add, map_smul]
    rw [hTw₂]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))))
      hTu'_mem

/-- **Lemma 3.3(b)(ii)** for `c₀(Λ)`: every linear map
`T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)` on an infinite discrete index set `Λ` that preserves norm-parallel
pairs and has range of dimension greater than `1` is injective. -/
theorem injective_of_preservesNormParallel_of_one_lt_rank {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T)
    (hrank : (1 : Cardinal) < Module.rank 𝕜 (LinearMap.range T)) :
    Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv_ne
  have hle_one : Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
    by_cases hsingle : ∃ l₀ : Λ, T (ZeroAtInftyContinuousMap.single l₀ 1) = 0
    · obtain ⟨l₀, hl₀⟩ := hsingle
      exact rank_range_le_one_of_apply_single_eq_zero hT hl₀
    · push Not at hsingle
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let v₁ : C₀(Λ, 𝕜) := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
      have hv₁_norm : ‖v₁‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
      have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁_norm]; exact one_ne_zero)
      obtain ⟨l₁, hl₁⟩ := ZeroAtInftyContinuousMap.nonempty_peakSet hv₁_ne
      rw [ZeroAtInftyContinuousMap.mem_peakSet, hv₁_norm] at hl₁
      have hfin : {l : Λ | ¬ ‖v₁ l‖ < (1 / 2 : ℝ)}.Finite :=
        Filter.eventually_cofinite.mp
          (NormedAddGroup.tendsto_nhds_zero.mp v₁.tendsto_cofinite (1 / 2) (by norm_num))
      obtain ⟨l₂, hl₂_mem, hl₂_not⟩ := hfin.infinite_compl.exists_notMem_finset ({l₁} : Finset Λ)
      obtain ⟨l₃, hl₃_mem, hl₃_not⟩ :=
        hfin.infinite_compl.exists_notMem_finset ({l₁, l₂} : Finset Λ)
      have hl₂ : ‖v₁ l₂‖ < 1 / 2 := by
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hl₂_mem
      have hl₃ : ‖v₁ l₃‖ < 1 / 2 := by
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hl₃_mem
      have hl₁₂ : l₁ ≠ l₂ := by
        intro h; rw [← h, hl₁] at hl₂; norm_num at hl₂
      have hl₁₃ : l₁ ≠ l₃ := by
        intro h; rw [← h, hl₁] at hl₃; norm_num at hl₃
      have hl₂₃ : l₂ ≠ l₃ := by
        intro h
        apply hl₃_not
        simp [h]
      let e₂ : C₀(Λ, 𝕜) := ZeroAtInftyContinuousMap.single l₂ 1
      let e₃ : C₀(Λ, 𝕜) := ZeroAtInftyContinuousMap.single l₃ 1
      let W : Submodule 𝕜 C₀(Λ, 𝕜) := Submodule.span 𝕜 ({e₂, e₃} : Set _)
      have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
          NormedSpace.IsNormParallel 𝕜 p q := by
        rintro _ ⟨z₁, hz₁W, rfl⟩ _ ⟨z₂, hz₂W, rfl⟩
        change z₁ ∈ Submodule.span 𝕜 ({e₂, e₃} : Set _) at hz₁W
        change z₂ ∈ Submodule.span 𝕜 ({e₂, e₃} : Set _) at hz₂W
        have hsupp : ∀ z ∈ W, ∀ l : Λ, l ≠ l₂ → l ≠ l₃ → z l = 0 := by
          intro z hzW l h2 h3
          rw [Submodule.mem_span_pair] at hzW
          obtain ⟨a, b, rfl⟩ := hzW
          simp [e₂, e₃, h2, h3]
        let ξ : ℝ := 2 * (‖z₁‖ + ‖z₂‖ + 1) + 1
        have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
        have hnorm_ξ : ∀ z ∈ W, ‖z‖ ≤ ‖z₁‖ + ‖z₂‖ → ‖((ξ : ℝ) : 𝕜) • v₁ + z‖ = ξ := by
          intro z hzW hz_le
          refine norm_c0_eq_of_le_of_apply_eq hξ_pos.le (fun l ↦ ?_) (l₀ := l₁) ?_
          · by_cases h2 : l = l₂
            · subst h2
              calc ‖(((ξ : ℝ) : 𝕜) • v₁ + z) l‖
                  ≤ ‖(((ξ : ℝ) : 𝕜) • v₁) l‖ + ‖z l‖ := norm_add_le _ _
                _ ≤ ξ * (1 / 2) + ‖z‖ := by
                    rw [_root_.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
                      abs_of_pos hξ_pos]
                    exact add_le_add (mul_le_mul_of_nonneg_left hl₂.le hξ_pos.le)
                      (ZeroAtInftyContinuousMap.norm_coe_le_norm z l)
                _ ≤ ξ := by dsimp [ξ] at hz_le ⊢; linarith
            · by_cases h3 : l = l₃
              · subst h3
                calc ‖(((ξ : ℝ) : 𝕜) • v₁ + z) l‖
                    ≤ ‖(((ξ : ℝ) : 𝕜) • v₁) l‖ + ‖z l‖ := norm_add_le _ _
                  _ ≤ ξ * (1 / 2) + ‖z‖ := by
                      rw [_root_.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
                        abs_of_pos hξ_pos]
                      exact add_le_add (mul_le_mul_of_nonneg_left hl₃.le hξ_pos.le)
                        (ZeroAtInftyContinuousMap.norm_coe_le_norm z l)
                  _ ≤ ξ := by dsimp [ξ] at hz_le ⊢; linarith
              · have hz0 : z l = 0 := hsupp z hzW l h2 h3
                simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz0, add_zero,
                  norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
                exact mul_le_of_le_one_right hξ_pos.le
                  (hv₁_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v₁ l)
          · have hz0 : z l₁ = 0 := hsupp z hzW l₁ hl₁₂ hl₁₃
            rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz0, add_zero, norm_mul,
              RCLike.norm_ofReal, abs_of_pos hξ_pos, hl₁, mul_one]
        have hx_norm := hnorm_ξ z₁ hz₁W (le_add_of_nonneg_right (norm_nonneg z₂))
        have hy_norm := hnorm_ξ z₂ hz₂W (le_add_of_nonneg_left (norm_nonneg z₁))
        have hne : Nonempty Λ := ⟨l₁⟩
        have htea : NormedSpace.IsTEAPair (((ξ : ℝ) : 𝕜) • v₁ + z₁) (((ξ : ℝ) : 𝕜) • v₁ + z₂) := by
          rw [ZeroAtInftyContinuousMap.isTEAPair_iff]
          refine ⟨l₁, ?_⟩
          have hz1_0 : z₁ l₁ = 0 := hsupp z₁ hz₁W l₁ hl₁₂ hl₁₃
          have hz2_0 : z₂ l₁ = 0 := hsupp z₂ hz₂W l₁ hl₁₂ hl₁₃
          have hl1_1 : (((ξ : ℝ) : 𝕜) • v₁ + z₁) l₁ = ((ξ : ℝ) : 𝕜) * v₁ l₁ := by
            rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz1_0, add_zero]
          have hl1_2 : (((ξ : ℝ) : 𝕜) • v₁ + z₂) l₁ = ((ξ : ℝ) : 𝕜) * v₁ l₁ := by
            rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hz2_0, add_zero]
          rw [hl1_1, hl1_2, hx_norm, hy_norm, star_mul, RCLike.star_def, RCLike.conj_ofReal]
          calc (starRingEnd 𝕜) (v₁ l₁) * ((ξ : ℝ) : 𝕜) * (((ξ : ℝ) : 𝕜) * v₁ l₁)
              = ((ξ : ℝ) : 𝕜) * ((ξ : ℝ) : 𝕜) * (v₁ l₁ * (starRingEnd 𝕜) (v₁ l₁)) := by ring
            _ = ((ξ * ξ : ℝ) : 𝕜) := by
              rw [RCLike.mul_conj, hl₁, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_mul]
        have hTz1 : T (((ξ : ℝ) : 𝕜) • v₁ + z₁) = T z₁ := by simp [map_add, hv₁_ker]
        have hTz2 : T (((ξ : ℝ) : 𝕜) • v₁ + z₂) = T z₂ := by simp [map_add, hv₁_ker]
        simpa only [hTz1, hTz2] using hT _ _ htea.isNormParallel
      obtain ⟨c, hc⟩ := linearDependent_of_pairwise_isNormParallel hW_par
        ⟨e₂, Submodule.subset_span (by simp), rfl⟩
        ⟨e₃, Submodule.subset_span (by simp), rfl⟩ (hsingle l₂) (hsingle l₃)
      let vtilde : C₀(Λ, 𝕜) := e₃ - c • e₂
      have hvtilde_ne : vtilde ≠ 0 := by
        intro h0
        have h1 : vtilde l₃ = 0 := by simp [h0]
        simp [vtilde, e₂, e₃, hl₂₃.symm] at h1
      have hvtilde_ker : T vtilde = 0 := by simp [vtilde, map_sub, map_smul, hc]
      have hvtilde_pos : 0 < ‖vtilde‖ := norm_pos_iff.mpr hvtilde_ne
      let v' : C₀(Λ, 𝕜) := (((‖vtilde‖ : ℝ) : 𝕜)⁻¹) • vtilde
      have hv'_norm : ‖v'‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hvtilde_pos,
          inv_mul_cancel₀ hvtilde_pos.ne']
      have hv'_ker : T v' = 0 := by simp [v', map_smul, hvtilde_ker]
      have hv'_supp : ∀ l : Λ, l ≠ l₂ → l ≠ l₃ → v' l = 0 := by
        intro l h2 h3
        simp [v', vtilde, e₂, e₃, h2, h3]
      have hmax : max ‖v' l₂‖ ‖v' l₃‖ = 1 := by
        obtain ⟨k, hk⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm v'
        rw [hv'_norm] at hk
        by_cases hk2 : k = l₂
        · refine le_antisymm (max_le
            (hv'_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v' l₂)
            (hv'_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v' l₃)) ?_
          rw [← hk2, hk]; exact le_max_left _ _
        · by_cases hk3 : k = l₃
          · refine le_antisymm (max_le
              (hv'_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v' l₂)
              (hv'_norm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v' l₃)) ?_
            rw [← hk3, hk]; exact le_max_right _ _
          · exfalso
            rw [hv'_supp k hk2 hk3, norm_zero] at hk
            norm_num at hk
      rcases lt_trichotomy ‖v' l₂‖ ‖v' l₃‖ with hlt | heq | hgt
      · have h3_eq : ‖v' l₃‖ = 1 := by rwa [max_eq_right hlt.le] at hmax
        refine rank_range_le_one_of_ker_unique_max hT hv'_ker h3_eq (M := ‖v' l₂‖)
          (h3_eq ▸ hlt) (fun l hl3 ↦ ?_)
        by_cases hl2 : l = l₂
        · subst hl2; exact le_rfl
        · rw [hv'_supp l hl2 hl3, norm_zero]; exact norm_nonneg _
      · have h2_eq : ‖v' l₂‖ = 1 := by rwa [← heq, max_self] at hmax
        have h3_eq : ‖v' l₃‖ = 1 := heq.symm.trans h2_eq
        exact rank_range_le_one_of_ker_two_unit hT hv'_ker hl₂₃ h2_eq h3_eq hv'_supp
      · have h2_eq : ‖v' l₂‖ = 1 := by rwa [max_eq_left hgt.le] at hmax
        refine rank_range_le_one_of_ker_unique_max hT hv'_ker h2_eq (M := ‖v' l₃‖)
          (h2_eq ▸ hgt) (fun l hl2 ↦ ?_)
        by_cases hl3 : l = l₃
        · subst hl3; exact le_rfl
        · rw [hv'_supp l hl2 hl3, norm_zero]; exact norm_nonneg _
  exact not_lt_of_ge hle_one hrank

/-- **Lemma 3.3(b)(ii)** for `c₀(Λ)` (finite-rank hypothesis):
if `1 < Module.finrank 𝕜 (LinearMap.range T)` and `T` preserves norm-parallel pairs, then `T` is
injective. -/
theorem injective_of_preservesNormParallel_of_one_lt_finrank {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T)
    (hrank : 1 < Module.finrank 𝕜 (LinearMap.range T)) :
    Function.Injective T :=
  injective_of_preservesNormParallel_of_one_lt_rank hT (one_lt_rank_of_one_lt_finrank hrank)

end InjectivityParallelC0

section RightShiftC0

/-- Sharpness example for **Lemma 3.3** (`main.tex:1064-1068`) in `c₀(ℕ)`: the right shift
isometry `S : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C₀(ℕ, 𝕜)` sending `e_n ↦ e_{n+1}` preserves both TEA pairs and
norm-parallel pairs, yet is not surjective. -/
theorem exists_isometry_preservesTEAPairs_and_normParallel_not_surjective
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ S : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C₀(ℕ, 𝕜),
      NormedSpace.PreservesTEAPairs S.toLinearMap ∧
      NormedSpace.PreservesNormParallel S.toLinearMap ∧
      ¬ Function.Surjective S := by
  let shiftFun (f : C₀(ℕ, 𝕜)) : C₀(ℕ, 𝕜) :=
    ⟨⟨fun n ↦ if n = 0 then 0 else f (n - 1), continuous_of_discreteTopology⟩, by
      rw [cocompact_eq_cofinite, NormedAddGroup.tendsto_nhds_zero]
      intro ε hε
      have hf := NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε
      have hfin : {k : ℕ | ¬ ‖f k‖ < ε}.Finite := Filter.eventually_cofinite.mp hf
      rw [Filter.eventually_cofinite]
      refine ((hfin.image Nat.succ).insert 0).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      cases n with
      | zero => simp at hn; linarith
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hn
        exact Set.mem_insert_of_mem 0 ⟨m, hn, rfl⟩⟩
  let S : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := shiftFun
      map_add' := fun f g ↦ by
        ext n; cases n <;> simp [shiftFun]
      map_smul' := fun c f ↦ by
        ext n; cases n <;> simp [shiftFun]
      norm_map' := fun f ↦ by
        refine le_antisymm ?_ ?_
        · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
          cases n with
          | zero => simp [shiftFun]
          | succ m =>
            simpa [shiftFun] using ZeroAtInftyContinuousMap.norm_coe_le_norm f m
        · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (shiftFun f))).mpr fun m ↦ ?_
          have h1 : ‖shiftFun f (m + 1)‖ ≤ ‖shiftFun f‖ :=
            ZeroAtInftyContinuousMap.norm_coe_le_norm (shiftFun f) (m + 1)
          simpa [shiftFun] using h1 }
  have htea : NormedSpace.PreservesTEAPairs S.toLinearMap :=
    NormedSpace.preservesTEAPairs_of_smul_isometry (γ := 1) fun f ↦ by
      rw [one_mul]
      exact S.norm_map f
  refine ⟨S, htea, htea.preservesNormParallel, ?_⟩
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (ZeroAtInftyContinuousMap.single 0 1)
  have h0 := congrArg (fun g : C₀(ℕ, 𝕜) ↦ g 0) hf
  change shiftFun f 0 = ZeroAtInftyContinuousMap.single 0 (1 : 𝕜) 0 at h0
  simp [shiftFun] at h0

end RightShiftC0

end ZeroAtInftyContinuousMap

end Papers.arxiv_2407_19276
