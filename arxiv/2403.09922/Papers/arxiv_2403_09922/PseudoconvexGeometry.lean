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

public import Papers.arxiv_2403_09922.Pseudoconvexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Subgradient Monotonicity, Infinite-Dimensional Proximal Solvability, and Non-Convex Witnesses

Formalization of non-strict subgradient monotonicity, weak-cluster improvement-set membership,
infinite-dimensional proximal subproblem solvability under Mordukhovich pseudoconvexity, and the
smooth bounded non-convex witness `boundedQuadPseudoconvex` for G. C. Bento, J. X. Cruz Neto,
J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 4.2 (`main.tex` lines 551–627).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Non-strict subgradient monotonicity and weak-cluster improvement-set membership**:
  `IsMordukhovichPseudoconvex.inner_le_zero_of_le`,
  `IsMordukhovichPseudoconvex.inner_sub_nonneg_of_le`,
  `IsMordukhovichPseudoconvexVec.inner_sub_nonneg_of_le`,
  `IsMordukhovichPseudoconvexVec.div_mul_sum_inner_sub_nonneg_of_le`,
  `IsMordukhovichPseudoconvexVec.mem_improveSet_of_clusterPt_toWeakSpace`,
  `IsMordukhovichPseudoconvexVec.exists_isWeaklyEfficient_proximalObj`.
- **Smooth bounded non-convex Mordukhovich-pseudoconvex witness**: `boundedQuadPseudoconvex`,
  `boundedQuadPseudoconvex_def`, `boundedQuadPseudoconvex_apply`,
  `boundedQuadPseudoconvex_zero`, `one_le_boundedQuadPseudoconvex`,
  `boundedQuadPseudoconvex_lt_two`, `lipschitzWith_boundedQuadPseudoconvex`,
  `isLocallyLipschitzEverywhere_boundedQuadPseudoconvex`,
  `hasFDerivAt_boundedQuadPseudoconvex`,
  `hilbertMordukhovichSubdiffReal_boundedQuadPseudoconvex`,
  `isMordukhovichPseudoconvex_boundedQuadPseudoconvex`,
  `not_convexOn_boundedQuadPseudoconvex`,
  `exists_isMordukhovichPseudoconvex_lipschitzWith_not_convexOn`.

## Source correspondence

- `main.tex` lines 613–627 (Section 4.2 Steps 1–2, `\label{eq1theoquasiconvex}`):
  `IsMordukhovichPseudoconvex.inner_le_zero_of_le`,
  `IsMordukhovichPseudoconvex.inner_sub_nonneg_of_le`,
  `IsMordukhovichPseudoconvexVec.div_mul_sum_inner_sub_nonneg_of_le`,
  `IsMordukhovichPseudoconvexVec.mem_improveSet_of_clusterPt_toWeakSpace`.
- `main.tex` lines 377–390 and 551–561 (Proposition 2 under pseudoconvexity and non-convex
  pseudoconvexity witness):
  `IsMordukhovichPseudoconvexVec.exists_isWeaklyEfficient_proximalObj`,
  `boundedQuadPseudoconvex`, `exists_isMordukhovichPseudoconvex_lipschitzWith_not_convexOn`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Bornology Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped InnerProductSpace NNReal Pointwise

private lemma mem_of_isClosed_of_clusterPt {α : Type*} [TopologicalSpace α] {S : Set α}
    {a : α} {u : ℕ → α} (hS : IsClosed S) (hev : ∀ᶠ k in atTop, u k ∈ S)
    (hcl : ClusterPt a (map u atTop)) : a ∈ S := by
  by_contra ha
  have h1 : Sᶜ ∈ 𝓝 a := hS.isOpen_compl.mem_nhds ha
  have h2 : S ∈ map u atTop := hev
  have hbot : (∅ : Set α) ∈ 𝓝 a ⊓ map u atTop :=
    compl_inter_self S ▸ Filter.inter_mem_inf h1 h2
  exact hcl.neBot.ne (empty_mem_iff_bot.mp hbot)

/-! ### 1. Non-strict subgradient monotonicity and infinite-dimensional proximal solvability -/

section QuasiconvexAndMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Non-strict subgradient monotonicity (upper form)**: if `f : H → ℝ` is Mordukhovich
pseudoconvex and locally Lipschitz everywhere on a complete real Hilbert space `H`, `f y ≤ f x`, and
`u ∈ hilbertMordukhovichSubdiffReal f x`, then `⟪u, y - x⟫_ℝ ≤ 0`. -/
theorem IsMordukhovichPseudoconvex.inner_le_zero_of_le {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f)
    {x y u : H} (hle : f y ≤ f x) (hu : u ∈ hilbertMordukhovichSubdiffReal f x) :
    ⟪u, y - x⟫_ℝ ≤ 0 := by
  by_contra! hpos
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hu with ⟨xSeq, uSeq, huSeq, hxSeq, hfxSeq, hweak⟩
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have huSeq_norm : ∀ n, ‖uSeq n‖ ≤ M := fun n ↦
    (hM₀ (uSeq n) (mem_range_self n)).trans (le_max_left M₀ 1)
  have hlim_inner : Tendsto (fun n ↦ ⟪uSeq n, y - xSeq n⟫_ℝ) atTop (𝓝 ⟪u, y - x⟫_ℝ) := by
    have h1 : Tendsto (fun n ↦ ⟪uSeq n, y - x⟫_ℝ) atTop (𝓝 ⟪u, y - x⟫_ℝ) := by
      have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak (innerSL ℝ (y - x))
      change Tendsto (fun n ↦ ⟪y - x, uSeq n⟫_ℝ) atTop (𝓝 ⟪y - x, u⟫_ℝ) at hev
      rw [real_inner_comm u (y - x)] at hev
      exact hev.congr fun n ↦ real_inner_comm (uSeq n) (y - x)
    have h2 : Tendsto (fun n ↦ ⟪uSeq n, x - xSeq n⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun n ↦ (norm_inner_le_norm (uSeq n) (x - xSeq n)).trans
          (mul_le_mul_of_nonneg_right (huSeq_norm n) (norm_nonneg _)))
        (by simpa only [sub_self, norm_zero, mul_zero] using
          (((tendsto_const_nhds (x := x)).sub hxSeq).norm).const_mul M)
    have hsum := h1.add h2; rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by rw [← inner_add_right, sub_add_sub_cancel]
  set δ : ℝ := ⟪u, y - x⟫_ℝ / 2
  have hδ : 0 < δ := half_pos hpos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim_inner.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  let r : ℝ := δ / (2 * M)
  have hr : 0 < r := div_pos hδ (by positivity)
  have hball_le : ∀ n ≥ N, ∀ y' ∈ ball y r, f (xSeq n) ≤ f y' := by
    intro n hn y' hy'
    have hy'_norm : ‖y' - y‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy'
    have hpert : |⟪uSeq n, y' - y⟫_ℝ| ≤ δ / 2 :=
      (abs_real_inner_le_norm (uSeq n) (y' - y)).trans
        ((mul_le_mul (huSeq_norm n) hy'_norm.le (norm_nonneg _) hM_pos.le).trans_eq
          (by dsimp [r]; field_simp [hM_pos.ne']))
    have hge : 0 ≤ ⟪uSeq n, y' - xSeq n⟫_ℝ := by
      have hsplit : ⟪uSeq n, y' - xSeq n⟫_ℝ = ⟪uSeq n, y - xSeq n⟫_ℝ + ⟪uSeq n, y' - y⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel']
      have hn_gt : δ < ⟪uSeq n, y - xSeq n⟫_ℝ := hN n hn
      linarith [(abs_le.1 hpert).1]
    exact hf.le_of_inner_nonneg
      (hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal f (xSeq n) (huSeq n)) hge
  have hloc_min : IsLocalMin f y := by
    filter_upwards [ball_mem_nhds y hr] with y' hy'
    exact hle.trans (le_of_tendsto hfxSeq (eventually_atTop.2 ⟨N, fun n hn ↦ hball_le n hn y' hy'⟩))
  have hglob_min : IsMinOn f Set.univ y := hf.isMinOn_univ_of_isLocalMin hloc_min
  have hfy_eq : f (xSeq N) = f y :=
    le_antisymm (hball_le N le_rfl y (mem_ball_self hr)) (hglob_min (mem_univ (xSeq N)))
  set α : ℝ := ⟪uSeq N, y - xSeq N⟫_ℝ
  have hα : 0 < α := hδ.trans (hN N le_rfl)
  have hyx_ne : y - xSeq N ≠ 0 := fun h0 ↦ by
    simp only [α, h0, inner_zero_right, lt_self_iff_false] at hα
  have hyx_pos : 0 < ‖y - xSeq N‖ := norm_pos_iff.2 hyx_ne
  obtain ⟨ρ, hρ, hfrechet⟩ := Metric.eventually_nhds_iff.1
    ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 (huSeq N))
      (α / (2 * ‖y - xSeq N‖)) (div_pos hα (by positivity)))
  let t : ℝ := min (1 / 2) (ρ / (2 * ‖y - xSeq N‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hρ (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let z : H := (1 - t) • xSeq N + t • y
  have hz_sub : z - xSeq N = t • (y - xSeq N) := by
    dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hz_dist : dist z (xSeq N) < ρ := by
    rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y - xSeq N‖
        ≤ (ρ / (2 * ‖y - xSeq N‖)) * ‖y - xSeq N‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hyx_pos.le
      _ = ρ / 2 := by field_simp [hyx_pos.ne']
      _ < ρ := half_lt_self hρ
  have hz_gt : f y < f z := by
    have h1 := hfrechet hz_dist
    rw [hfy_eq, hz_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    have hcancel : α / (2 * ‖y - xSeq N‖) * (t * ‖y - xSeq N‖) = t * (α / 2) := by
      field_simp [hyx_pos.ne']
    rw [hcancel] at h1
    linarith [mul_pos ht_pos (half_pos hα)]
  have hz_le : f z ≤ f y :=
    hf.convex_sublevel hLip (f y) (by simp only [mem_ofPred_eq, hfy_eq, le_refl])
      (by simp only [mem_ofPred_eq, le_refl]) (by linarith) ht_pos.le (sub_add_cancel 1 t)
  exact hz_gt.not_ge hz_le

/-- **Non-strict subgradient monotonicity**: if `f : H → ℝ` is Mordukhovich pseudoconvex and locally
Lipschitz everywhere on a complete real Hilbert space `H`, `f y ≤ f x`, and
`u ∈ hilbertMordukhovichSubdiffReal f x`, then `0 ≤ ⟪u, x - y⟫_ℝ`. -/
theorem IsMordukhovichPseudoconvex.inner_sub_nonneg_of_le {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f)
    {x y u : H} (hle : f y ≤ f x) (hu : u ∈ hilbertMordukhovichSubdiffReal f x) :
    0 ≤ ⟪u, x - y⟫_ℝ := by
  have h := hf.inner_le_zero_of_le hLip hle hu
  rwa [← neg_sub x y, inner_neg_right, neg_nonpos] at h

/-- Coordinatewise non-strict subgradient monotonicity for `IsMordukhovichPseudoconvexVec`: if
`F xStar ≤ F xNext` and `u ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext`, then
`0 ≤ ⟪u, xNext - xStar⟫_ℝ`. -/
theorem IsMordukhovichPseudoconvexVec.inner_sub_nonneg_of_le {ι : Type*} {F : H → ι → ℝ}
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    {xNext xStar : H} (hle : F xStar ≤ F xNext) (i : ι) {u : H}
    (hu : u ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext) :
    0 ≤ ⟪u, xNext - xStar⟫_ℝ :=
  (hF i).inner_sub_nonneg_of_le (hLip i) (hle i) hu

/-- Weighted sum non-strict subgradient monotonicity (`[Fintype ι]`): under
`IsMordukhovichPseudoconvexVec F`, local Lipschitz continuity, `F xStar ≤ F xNext`, nonnegative
weights `w`, and `0 < θ`,
`0 ≤ (2 / θ) * ∑ i, w i * ⟪u i, xNext - xStar⟫_ℝ`. -/
theorem IsMordukhovichPseudoconvexVec.div_mul_sum_inner_sub_nonneg_of_le {ι : Type*} [Fintype ι]
    {F : H → ι → ℝ} (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    {xNext xStar : H} (hle : F xStar ≤ F xNext) {u : ι → H}
    (hu : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ (2 / θ) * ∑ i, w i * ⟪u i, xNext - xStar⟫_ℝ :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (hF.inner_sub_nonneg_of_le hLip hle i (hu i))

/-- **Weak-cluster improvement-set membership**: if `Ω` is closed and convex, `F` is locally
Lipschitz and Mordukhovich pseudoconvex, `x : ℕ → H` is an `Ω`-valued objective-nonincreasing
sequence (`∀ k, F (x (k + 1)) ≤ F (x k)`), and `xStar` is a weak cluster point of `x`, then
`xStar ∈ improveSet Ω F (x k)` for all `k : ℕ`. -/
theorem IsMordukhovichPseudoconvexVec.mem_improveSet_of_clusterPt_toWeakSpace {ι : Type*}
    {Ω : Set H} {F : H → ι → ℝ} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    {x : ℕ → H} {xStar : H} (hxΩ : ∀ k, x k ∈ Ω) (hmon : ∀ k, F (x (k + 1)) ≤ F (x k))
    (hcl : ClusterPt (toWeakSpace ℝ H xStar) (Filter.map (toWeakSpace ℝ H ∘ x) atTop)) (k : ℕ) :
    xStar ∈ improveSet Ω F (x k) := by
  have hΩ_wclosed : IsClosed (toWeakSpace ℝ H '' Ω) := by
    rw [← hΩ_closed.closure_eq, hΩ_conv.toWeakSpace_closure ℝ]; exact isClosed_closure
  have hxStar_Ω : xStar ∈ Ω := by
    rcases mem_of_isClosed_of_clusterPt hΩ_wclosed
        (Eventually.of_forall fun m ↦ mem_image_of_mem _ (hxΩ m)) hcl with ⟨z, hz, hzx⟩
    rwa [← (toWeakSpace ℝ H).injective hzx]
  have hanti : Antitone (fun m ↦ F (x m)) := antitone_nat_of_succ_le hmon
  refine mem_improveSet_iff.2 ⟨hxStar_Ω, fun i ↦ ?_⟩
  exact (hF i).le_of_clusterPt_toWeakSpace (hLip i)
    (eventually_atTop.2 ⟨k, fun m hm ↦ hanti hm i⟩) hcl

/-- **Infinite-dimensional proximal subproblem solvability under Mordukhovich pseudoconvexity**:
for closed convex `Ω ⊆ H`, `xk ∈ Ω`, locally Lipschitz Mordukhovich-pseudoconvex `F` nonnegative on
`Ω`, `0 < lam`, and `∀ i, 0 < eps i` (`[Nonempty ι]`), `proximalObj F xk lam eps` admits a weak
Pareto minimizer on `improveSet Ω F xk`. -/
theorem IsMordukhovichPseudoconvexVec.exists_isWeaklyEfficient_proximalObj {ι : Type*} [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hxk : xk ∈ Ω) (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (hF_nonneg : ∀ x ∈ Ω, ∀ i, 0 ≤ F x i) (hlam : 0 < lam) (heps : ∀ i, 0 < eps i) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext :=
  exists_isWeaklyEfficient_proximalObj_of_quasiconvex hΩ_closed hΩ_conv hxk
    (fun i ↦ (hLip i).lowerSemicontinuous) (fun i c ↦ (hF i).convex_sublevel (hLip i) c)
    hF_nonneg hlam heps

end QuasiconvexAndMonotone

/-! ### 2. Smooth Bounded Non-Convex Mordukhovich-Pseudoconvex Witness -/

section NonconvexWitnessNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- Smooth bounded rational radial function `boundedQuadPseudoconvex x = 2 - (1 + ‖x‖ ^ 2)⁻¹`,
serving as a `1`-Lipschitz Mordukhovich-pseudoconvex witness that is non-convex on `[Nontrivial H]`.
-/
noncomputable def boundedQuadPseudoconvex (x : H) : ℝ := 2 - (1 + ‖x‖ ^ 2)⁻¹
theorem boundedQuadPseudoconvex_def (x : H) :
    boundedQuadPseudoconvex x = 2 - (1 + ‖x‖ ^ 2)⁻¹ := rfl
@[simp, grind =] theorem boundedQuadPseudoconvex_apply (x : H) :
    boundedQuadPseudoconvex x = 2 - (1 + ‖x‖ ^ 2)⁻¹ := rfl

/-- At `0`, `boundedQuadPseudoconvex 0 = 1`. -/
theorem boundedQuadPseudoconvex_zero : boundedQuadPseudoconvex (0 : H) = 1 := by norm_num

/-- `1 ≤ boundedQuadPseudoconvex x` for every `x : H`. -/
theorem one_le_boundedQuadPseudoconvex (x : H) : 1 ≤ boundedQuadPseudoconvex x := by
  rw [boundedQuadPseudoconvex_apply]
  linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖] : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2)]

/-- `boundedQuadPseudoconvex x < 2` for every `x : H`. -/
theorem boundedQuadPseudoconvex_lt_two (x : H) : boundedQuadPseudoconvex x < 2 := by
  rw [boundedQuadPseudoconvex_apply]
  linarith [inv_pos.2 (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]

/-- `boundedQuadPseudoconvex` is globally `1`-Lipschitz on `H`. -/
theorem lipschitzWith_boundedQuadPseudoconvex :
    LipschitzWith 1 (boundedQuadPseudoconvex : H → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, boundedQuadPseudoconvex_apply,
    boundedQuadPseudoconvex_apply]
  set a : ℝ := ‖x‖; set b : ℝ := ‖y‖
  have ha1 : 0 < 1 + a ^ 2 := by positivity
  have hb1 : 0 < 1 + b ^ 2 := by positivity
  have hdiff : 2 - (1 + a ^ 2)⁻¹ - (2 - (1 + b ^ 2)⁻¹) =
      (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
    field_simp [ha1.ne', hb1.ne']; ring
  have hfrac_le : (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 :=
    (div_le_one (mul_pos ha1 hb1)).2 <| by
      nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), sq_nonneg (a * b)]
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)),
    abs_of_pos (mul_pos ha1 hb1), mul_div_assoc]
  calc |a - b| * ((a + b) / ((1 + a ^ 2) * (1 + b ^ 2)))
      ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    _ ≤ dist x y := by rw [mul_one, dist_eq_norm]; exact abs_norm_sub_norm_le x y

/-- `boundedQuadPseudoconvex` is locally Lipschitz everywhere on `H`. -/
theorem isLocallyLipschitzEverywhere_boundedQuadPseudoconvex :
    IsLocallyLipschitzEverywhere (boundedQuadPseudoconvex : H → ℝ) :=
  isLocallyLipschitzEverywhere_of_lipschitzWith lipschitzWith_boundedQuadPseudoconvex

end NonconvexWitnessNormed

section NonconvexWitnessInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma continuous_grad_boundedQuadPseudoconvex :
    Continuous (fun z : H ↦ (2 / (1 + ‖z‖ ^ 2) ^ 2) • z) :=
  (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
    (fun z ↦ pow_ne_zero 2 (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0))).smul continuous_id

/-- Exact Fréchet derivative of `boundedQuadPseudoconvex` at `x : H`. -/
theorem hasFDerivAt_boundedQuadPseudoconvex (x : H) :
    HasFDerivAt boundedQuadPseudoconvex (innerSL ℝ ((2 / (1 + ‖x‖ ^ 2) ^ 2) • x)) x := by
  have hg : HasFDerivAt (fun z : H ↦ 1 + ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).congr_fderiv <| by
      ext d; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
        nsmul_eq_mul, Nat.cast_ofNat]
  have hinv := (hasDerivAt_inv (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x hg
  exact (hinv.const_sub 2).congr_fderiv <| by
    ext d
    simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring

/-- The Mordukhovich subdifferential of `boundedQuadPseudoconvex` at `x` is the singleton
`{(2 / (1 + ‖x‖ ^ 2) ^ 2) • x}`. -/
theorem hilbertMordukhovichSubdiffReal_boundedQuadPseudoconvex (x : H) :
    hilbertMordukhovichSubdiffReal boundedQuadPseudoconvex x =
      {(2 / (1 + ‖x‖ ^ 2) ^ 2) • x} :=
  hilbertMordukhovichSubdiffReal_eq_singleton_of_hasFDerivAt_nhds
    (Eventually.of_forall hasFDerivAt_boundedQuadPseudoconvex)
    continuous_grad_boundedQuadPseudoconvex.continuousAt rfl

/-- `boundedQuadPseudoconvex` is Mordukhovich pseudoconvex on `H`. -/
theorem isMordukhovichPseudoconvex_boundedQuadPseudoconvex :
    IsMordukhovichPseudoconvex (boundedQuadPseudoconvex : H → ℝ) := by
  rw [isMordukhovichPseudoconvex_iff_of_hasFDerivAt hasFDerivAt_boundedQuadPseudoconvex
    continuous_grad_boundedQuadPseudoconvex]
  intro x y hinner
  rw [real_inner_smul_left] at hinner
  have hxy : 0 ≤ ⟪x, y - x⟫_ℝ := nonneg_of_mul_nonneg_right hinner (by positivity)
  have hnorm_sq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have heq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    nlinarith [sq_nonneg ‖y - x‖]
  rw [boundedQuadPseudoconvex_apply, boundedQuadPseudoconvex_apply]
  have hinv : (1 + ‖y‖ ^ 2)⁻¹ ≤ (1 + ‖x‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (add_le_add_right hnorm_sq 1)
  linarith

/-- On any `[Nontrivial H]`, `boundedQuadPseudoconvex` is not convex on `Set.univ`. -/
theorem not_convexOn_boundedQuadPseudoconvex [Nontrivial H] :
    ¬ ConvexOn ℝ Set.univ (boundedQuadPseudoconvex : H → ℝ) := by
  intro hconv
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hmid := hconv.2 (mem_univ u) (mem_univ ((3 : ℝ) • u))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • ((3 : ℝ) • u) = (2 : ℝ) • u := by
    rw [smul_smul (1 / 2 : ℝ) (3 : ℝ) u, ← add_smul]; norm_num
  have h2 : ‖(2 : ℝ) • u‖ = 2 := by rw [norm_smul, hu_norm]; norm_num
  have h3 : ‖(3 : ℝ) • u‖ = 3 := by rw [norm_smul, hu_norm]; norm_num
  rw [hcomb, smul_eq_mul, smul_eq_mul, boundedQuadPseudoconvex_apply,
    boundedQuadPseudoconvex_apply, boundedQuadPseudoconvex_apply, h2, hu_norm, h3] at hmid
  norm_num at hmid

/-- **Separation of Mordukhovich pseudoconvexity from convexity**: every nontrivial real inner
product space admits a `1`-Lipschitz function bounded in `[1, 2)` that is Mordukhovich pseudoconvex
yet not convex on `Set.univ`. -/
theorem exists_isMordukhovichPseudoconvex_lipschitzWith_not_convexOn [Nontrivial H] :
    ∃ f : H → ℝ, IsMordukhovichPseudoconvex f ∧ LipschitzWith 1 f ∧
      (∀ x, 1 ≤ f x ∧ f x < 2) ∧ ¬ ConvexOn ℝ Set.univ f :=
  ⟨boundedQuadPseudoconvex, isMordukhovichPseudoconvex_boundedQuadPseudoconvex,
    lipschitzWith_boundedQuadPseudoconvex,
    fun x ↦ ⟨one_le_boundedQuadPseudoconvex x, boundedQuadPseudoconvex_lt_two x⟩,
    not_convexOn_boundedQuadPseudoconvex⟩

end NonconvexWitnessInnerProduct

end Papers.arxiv_2403_09922
