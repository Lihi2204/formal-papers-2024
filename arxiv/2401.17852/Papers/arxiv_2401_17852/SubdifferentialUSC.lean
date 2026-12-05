module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.PartialClarke

import Mathlib.Analysis.Convex.Continuous

/-!
# Set-Valued Upper Semicontinuity and Partial Subdifferential Criteria

Metric upper semicontinuity (`IsSetUpperSemicontinuousOn`), compact-union boundedness, closed-graph
USC criteria, USC of `partialClarkeGradX` under smoothness, weak concavity, partial projection,
and joint convexity (Section 2 and Remark `\label{rem:uppersemicontinuity_partial_x_g}`), and an
unconditional non-degenerate witness (`witness_isSetUpperSemicontinuousOn`).
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma tendsto_atTop_of_dist_lt_inv {α : Type*} [PseudoMetricSpace α] {z : ℕ → α} {z₀ : α}
    {δ₀ : ℝ} (hdist : ∀ n : ℕ, dist (z n) z₀ < min δ₀ ((n + 1 : ℝ)⁻¹)) :
    Tendsto z atTop (𝓝 z₀) :=
  Metric.tendsto_atTop.2 fun r hr ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn ↦ (hdist n).trans_le ((min_le_right _ _).trans ?_)⟩
    have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hN.le)

section PartialClarkeAndUSC

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Metric upper semicontinuity of a set-valued map `Φ : α → Set M` on `S : Set α`. -/
def IsSetUpperSemicontinuousOn {α M : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup M]
    (Φ : α → Set M) (S : Set α) : Prop :=
  ∀ z₀ ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, dist z z₀ < δ → Φ z ⊆ Φ z₀ + Metric.ball 0 ε

/-- Equivalence characterizing `IsSetUpperSemicontinuousOn Φ S` in terms of `ε`-`δ` neighborhood
inclusion on `S`. -/
theorem isSetUpperSemicontinuousOn_iff {α M : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup M] {Φ : α → Set M} {S : Set α} :
    IsSetUpperSemicontinuousOn Φ S ↔
      ∀ z₀ ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, dist z z₀ < δ → Φ z ⊆ Φ z₀ + Metric.ball 0 ε :=
  Iff.rfl

/-- If `Φ` is upper semicontinuous on `S` and pointwise bounded on compact `K ⊆ S`, then
`⋃ z ∈ K, Φ z` is bounded. -/
theorem isBounded_biUnion_of_isSetUpperSemicontinuousOn {α M : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup M] {Φ : α → Set M} {S K : Set α}
    (husc : IsSetUpperSemicontinuousOn Φ S) (hKS : K ⊆ S) (hK : IsCompact K)
    (hbdd : ∀ z ∈ K, Bornology.IsBounded (Φ z)) :
    Bornology.IsBounded (⋃ z ∈ K, Φ z) := by
  have hex : ∀ z₀ : K, ∃ δ > 0, ∀ z ∈ S, dist z z₀.1 < δ →
      Φ z ⊆ Φ z₀.1 + Metric.ball (0 : M) 1 := fun z₀ ↦ husc z₀.1 (hKS z₀.2) 1 zero_lt_one
  choose δ hδ_pos hδ_sub using hex
  obtain ⟨t, ht_cov⟩ := (isCompact_iff_isCompact_univ.1 hK).elim_finite_subcover
    (fun z₀ : K ↦ (Subtype.val : K → α) ⁻¹' Metric.ball z₀.1 (δ z₀))
    (fun z₀ ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    fun z₀ _ ↦ mem_iUnion.2 ⟨z₀, Metric.mem_ball_self (hδ_pos z₀)⟩
  have hfin : Bornology.IsBounded (⋃ z₀ ∈ t, (Φ z₀.1 + Metric.ball (0 : M) 1)) :=
    (Bornology.isBounded_biUnion_finset t).mpr fun z₀ _ ↦
      (hbdd z₀.1 z₀.2).add (Metric.isBounded_ball (x := (0 : M)) (r := 1))
  refine hfin.subset fun ξ hξ ↦ ?_
  obtain ⟨z, hzK, hξz⟩ := mem_iUnion₂.1 hξ
  obtain ⟨z₀, hz₀t, hz_ball⟩ := mem_iUnion₂.1 (ht_cov (mem_univ (⟨z, hzK⟩ : K)))
  exact mem_iUnion₂.2 ⟨z₀, hz₀t, hδ_sub z₀ z (hKS hzK) hz_ball hξz⟩

/-- Closed-graph and local-boundedness criterion for `IsSetUpperSemicontinuousOn` in finite
dimensions. -/
theorem isSetUpperSemicontinuousOn_of_closed_graph {α M : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {Φ : α → Set M} {S : Set α}
    (hbdd : ∀ z₀ ∈ S, ∃ δ > 0, ∃ B : ℝ, ∀ z ∈ S, dist z z₀ < δ → ∀ ξ ∈ Φ z, ‖ξ‖ ≤ B)
    (hcg : ∀ ⦃z₀ : α⦄, z₀ ∈ S → ∀ (z : ℕ → α) (ξ : ℕ → M) (ξ₀ : M),
      (∀ k, z k ∈ S) → Tendsto z atTop (𝓝 z₀) → (∀ k, ξ k ∈ Φ (z k)) →
      Tendsto ξ atTop (𝓝 ξ₀) → ξ₀ ∈ Φ z₀) :
    IsSetUpperSemicontinuousOn Φ S := by
  intro z₀ hz₀ ε hε; obtain ⟨δ₀, hδ₀_pos, B, hB⟩ := hbdd z₀ hz₀
  by_contra hnot; push Not at hnot
  have hfail : ∀ n : ℕ, ∃ z ∈ S, dist z z₀ < min δ₀ ((n + 1 : ℝ)⁻¹) ∧
      ∃ ξ ∈ Φ z, ξ ∉ Φ z₀ + Metric.ball 0 ε := fun n ↦ by
    obtain ⟨z, hzS, hdist, hnsub⟩ := hnot (min δ₀ ((n + 1 : ℝ)⁻¹)) (lt_min hδ₀_pos (by positivity))
    obtain ⟨ξ, hξ, hξ_not⟩ := Set.not_subset.1 hnsub; exact ⟨z, hzS, hdist, ξ, hξ, hξ_not⟩
  choose z hzS hdist ξ hξ hξ_not using hfail
  have hξ_ball : ∀ n, ξ n ∈ Metric.closedBall (0 : M) B := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB (z n) (hzS n) ((hdist n).trans_le (min_le_left _ _)) (ξ n) (hξ n)
  obtain ⟨ξ₀, _, φ, hφ, hξ_lim⟩ := (isCompact_closedBall (0 : M) B).tendsto_subseq hξ_ball
  have hξ₀_mem : ξ₀ ∈ Φ z₀ := hcg hz₀ (z ∘ φ) (ξ ∘ φ) ξ₀ (fun k ↦ hzS (φ k))
    ((tendsto_atTop_of_dist_lt_inv hdist).comp hφ.tendsto_atTop) (fun k ↦ hξ (φ k)) hξ_lim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hξ_lim ε hε
  refine hξ_not (φ k) ⟨ξ₀, hξ₀_mem, ξ (φ k) - ξ₀, ?_, add_sub_cancel _ _⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hk k le_rfl

/-- In finite dimensions, `clarkeGradSubdiff φ` is USC wherever `φ` is locally Lipschitz. -/
theorem isSetUpperSemicontinuousOn_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} {S : Set H}
    (hlip : ∀ x ∈ S, VariationalAnalysis.IsLocallyLipschitzAt φ x) :
    IsSetUpperSemicontinuousOn (VariationalAnalysis.clarkeGradSubdiff φ) S := by
  refine isSetUpperSemicontinuousOn_of_closed_graph (fun x₀ hx₀ ↦ ?_)
    fun x₀ hx₀ z ξ ξ₀ _ hz hξ hξ_lim ↦
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto (hlip x₀ hx₀) hz hξ_lim
        (Eventually.of_forall hξ)
  obtain ⟨K, hK_nn, U, hU, hK⟩ := hlip x₀ hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr_pos, K, fun z _ hdist ξ hξ ↦ ?_⟩
  have hz_lip : VariationalAnalysis.IsLocallyLipschitzWithAt K φ z :=
    ⟨hK_nn, Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hdist,
      fun a ha b hb ↦ hK a (hr_sub ha) b (hr_sub hb)⟩
  exact hz_lip.norm_le_of_mem_clarkeGradSubdiff hξ

omit [InnerProductSpace ℝ F] in
/-- USC of `(x, y) ↦ partialClarkeGradX g x y` under a jointly continuous partial `x`-gradient. -/
theorem isSetUpperSemicontinuousOn_partialClarkeGradX_of_hasGradientAt [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) :
    IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y) := by
  have hsingle : ∀ x ∈ Ω, ∀ y ∈ Y, partialClarkeGradX g x y = {gx x y} := fun x hx y hy ↦ by
    have hc : ContinuousOn (fun x' ↦ gx x' y) Ω :=
      hgx_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x' hx' ↦ ⟨hx', hy⟩
    have hfderiv : ∀ᶠ x' in 𝓝 x,
        HasFDerivAt (fun u ↦ g (WithLp.toLp 2 (u, y))) (innerSL ℝ (gx x' y)) x' :=
      Filter.Eventually.mono (hΩ.mem_nhds hx) fun x' hx' ↦ by
        convert (hgrad x' hx' y hy).hasFDerivAt using 1
        ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hcl := HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hfderiv
      (ContinuousWithinAt.continuousAt (hc x hx) (hΩ.mem_nhds hx))
    exact Set.ext fun ξ ↦ by rw [mem_partialClarkeGradX_iff, hcl]
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hgx_cont (x₀, y₀) ⟨hx₀, hy₀⟩) ε hε
  refine ⟨δ, hδ_pos, ?_⟩; rintro ⟨x, y⟩ ⟨hx, hy⟩ hdist; dsimp only
  rw [hsingle x hx y hy, hsingle x₀ hx₀ y₀ hy₀, singleton_subset_iff]
  refine ⟨gx x₀ y₀, mem_singleton _, gx x y - gx x₀ y₀, ?_, add_sub_cancel _ _⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hδ ⟨hx, hy⟩ hdist

private lemma mem_clarkeGradSubdiff_iff_convexOn_open {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {Ω : Set H} (hΩ : IsOpen Ω) {x : H}
    (hx : x ∈ Ω) {ψ : H → ℝ} (hcvx : ConvexOn ℝ Ω ψ) {u : H} :
    u ∈ VariationalAnalysis.clarkeGradSubdiff ψ x ↔
      ∀ x' ∈ Ω, ψ x + ⟪u, x' - x⟫ ≤ ψ x' := by
  refine ⟨fun hsub ↦ ?_, fun hall ↦ mem_clarkeGradSubdiff_of_local_subgradient
    (hΩ.mem_nhds hx) hall⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hc_on : ContinuousOn ψ Ω := hΩ.interior_eq ▸ hcvx.continuousOn_interior
  have hlipOn : LocallyLipschitzOn Ω ψ := ((hcvx.continuousOn_tfae hΩ ⟨x, hx⟩).out 2 1).mp hc_on
  obtain ⟨K₀, U₀, hU₀_nhds, hK₀⟩ := hlipOn hx
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)] at hU₀_nhds
  have hlipAt : VariationalAnalysis.IsLocallyLipschitzWithAt K₀ ψ x :=
    ⟨K₀.coe_nonneg, U₀, hU₀_nhds, fun a ha b hb ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hK₀.dist_le_mul a ha b hb⟩
  have hloc : ∀ x' ∈ Metric.ball x r, ψ x + ⟪u, x' - x⟫ ≤ ψ x' := fun x' hx' ↦ by
    have hsec := toReal_clarkeDirDeriv_le_secant_of_convexOn_open hΩ hx hlipAt hcvx hc_on
      zero_lt_one (by rw [one_smul, add_sub_cancel]; exact hr_sub hx')
    have hin : ⟪u, x' - x⟫ ≤ (VariationalAnalysis.clarkeDirDeriv ψ x (x' - x)).toReal := by
      have h1 := (hsub (x' - x)).trans_eq (hlipAt.coe_toReal_clarkeDirDeriv (x' - x)).symm
      simpa [innerSL_apply_apply] using EReal.coe_le_coe_iff.1 h1
    rw [one_smul, add_sub_cancel, div_one] at hsec; linarith
  intro x' hx'
  set t : ℝ := min (1 / 2) (r / (2 * (‖x' - x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hdiff_eq : (1 - t) • x + t • x' - x = t • (x' - x) := by module
  have hxt_ball : (1 - t) • x + t • x' ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h2 : r / (2 * (‖x' - x‖ + 1)) * ‖x' - x‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (x' - x)]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt h2
  have h1 := hloc _ hxt_ball; rw [hdiff_eq, real_inner_smul_right] at h1
  have h2 := hcvx.2 hx hx' (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul] at h2
  exact le_of_mul_le_mul_left (show t * (ψ x + ⟪u, x' - x⟫) ≤ t * ψ x' by linarith) ht_pos

private lemma norm_le_two_div_of_ball_subgrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ : H → ℝ} {x u : H} {r C : ℝ} (hr_pos : 0 < r)
    (hosc : ∀ z ∈ Metric.closedBall x r, |ψ z - C| ≤ 1)
    (hsub : ∀ z ∈ Metric.closedBall x r, ψ x + ⟪u, z - x⟫ ≤ ψ z) : ‖u‖ ≤ 2 / r := by
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    let x' : H := x + (r / ‖u‖) • u
    have hx' : x' ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
    have hstep := hsub x' hx'
    have hinner : ⟪u, x' - x⟫ = r * ‖u‖ := by
      rw [show x' - x = (r / ‖u‖) • u from add_sub_cancel_left _ _, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [hu_pos.ne']
    rw [hinner] at hstep; rw [le_div_iff₀ hr_pos]
    linarith [abs_le.1 (hosc x' hx'), abs_le.1 (hosc x (Metric.mem_closedBall_self hr_pos.le))]

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
private lemma mem_partialClarkeGradX_iff_subgradient_of_isWeaklyConcaveOn
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {x ξ : E} (hx : x ∈ Ω) {y : F} {ρ : ℝ}
    {g : WithLp 2 (E × F) → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (fun u ↦ g (WithLp.toLp 2 (u, y)))) :
    ξ ∈ partialClarkeGradX g x y ↔
      ∀ x' ∈ Ω, (-g (WithLp.toLp 2 (x, y)) + (ρ / 2) * ‖x‖ ^ 2) + ⟪-ξ + ρ • x, x' - x⟫ ≤
        -g (WithLp.toLp 2 (x', y)) + (ρ / 2) * ‖x'‖ ^ 2 := by
  have heq_sub := clarkeGradSubdiff_neg_add_quad (fun u ↦ g (WithLp.toLp 2 (u, y))) ρ x
  have hξ_iff : ξ ∈ partialClarkeGradX g x y ↔
      -ξ + ρ • x ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun u ↦ -g (WithLp.toLp 2 (u, y)) + (ρ / 2) * ‖u‖ ^ 2) x := by
    rw [mem_partialClarkeGradX_iff, heq_sub]
    exact ⟨fun h ↦ ⟨-ξ, Set.neg_mem_neg.2 h, ρ • x, rfl, rfl⟩,
      fun ⟨u, hu, _, rfl, heq⟩ ↦ Set.neg_mem_neg.1 ((add_right_cancel heq) ▸ hu)⟩
  exact hξ_iff.trans (mem_clarkeGradSubdiff_iff_convexOn_open hΩ hx
    (NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hwc))

/-- USC of `(x, y) ↦ partialClarkeGradX g x y` on `Ω ×ˢ Y` in finite-dimensional `E` when `g` is
continuous on `Ω ×ˢ Y` and `x ↦ g (x, y)` is `ρ`-weakly concave on open `Ω`. -/
theorem isSetUpperSemicontinuousOn_partialClarkeGradX_of_isWeaklyConcaveOn [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {Y : Set F} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y) := by
  let φ : F → E → ℝ := fun y x ↦ -g (WithLp.toLp 2 (x, y)) + (ρ / 2) * ‖x‖ ^ 2
  have hφ_cont : ContinuousOn (fun p : E × F ↦ φ p.2 p.1) (Ω ×ˢ Y) :=
    (hg_cont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.continuousOn
      (mapsTo_image _ _)).neg.add (continuous_const.mul (continuous_fst.norm.pow 2)).continuousOn
  refine isSetUpperSemicontinuousOn_of_closed_graph ?_ ?_
  · rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1
      (hφ_cont (x₀, y₀) ⟨hx₀, hy₀⟩) 1 zero_lt_one
    set r : ℝ := min (r₀ / 3) (δ₁ / 3)
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨r, hr_pos, 2 / r + |ρ| * (‖x₀‖ + r), ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hdist ξ hξ
    have hsub := (mem_partialClarkeGradX_iff_subgradient_of_isWeaklyConcaveOn hΩ hx (hwc y hy)).1 hξ
    set u := -ξ + ρ • x
    have hcball_sub : ∀ z ∈ Metric.closedBall x r, z ∈ Ω ∧ dist (z, y) (x₀, y₀) < δ₁ :=
      fun z hz ↦ by
        have hzx : dist z x ≤ r := hz
        have hxx₀ : dist x x₀ < r := (le_max_left _ _).trans_lt hdist
        have hyy₀ : dist y y₀ < r := (le_max_right _ _).trans_lt hdist
        have hzx₀ : dist z x₀ < min r₀ δ₁ := lt_min
          (by linarith [dist_triangle z x x₀, min_le_left (r₀ / 3) (δ₁ / 3)])
          (by linarith [dist_triangle z x x₀, min_le_right (r₀ / 3) (δ₁ / 3)])
        exact ⟨hr₀_sub (hzx₀.trans_le (min_le_left _ _)),
          max_lt (hzx₀.trans_le (min_le_right _ _))
            (hyy₀.trans_le ((min_le_right _ _).trans (by linarith)))⟩
    have hu_le : ‖u‖ ≤ 2 / r := norm_le_two_div_of_ball_subgrad hr_pos
      (fun z hz ↦ le_of_lt (by
        simpa [Real.dist_eq] using @hδ₁ (z, y) ⟨(hcball_sub z hz).1, hy⟩ (hcball_sub z hz).2))
      fun z hz ↦ hsub z (hcball_sub z hz).1
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + r := by
      have h1 : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hdist
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + r := by linarith
    rw [show ξ = ρ • x - u by dsimp [u]; abel]
    calc ‖ρ • x - u‖ ≤ ‖u‖ + ‖ρ • x‖ := by
          rw [sub_eq_add_neg, add_comm]; exact (norm_add_le _ _).trans (by simp)
      _ ≤ 2 / r + |ρ| * (‖x₀‖ + r) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add hu_le (mul_le_mul_of_nonneg_left hx_norm (abs_nonneg ρ))
  · rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ z ξ ξ₀ hzS hz_lim hξ hξ_lim
    rw [mem_partialClarkeGradX_iff_subgradient_of_isWeaklyConcaveOn hΩ hx₀ (hwc y₀ hy₀)]
    intro x' hx'
    have hz1 := (continuous_fst.tendsto (x₀, y₀)).comp hz_lim
    have hz2 := (continuous_snd.tendsto (x₀, y₀)).comp hz_lim
    have hlim_lhs : Tendsto (fun k ↦ φ (z k).2 (z k).1 +
        ⟪-ξ k + ρ • (z k).1, x' - (z k).1⟫) atTop
        (𝓝 (φ y₀ x₀ + ⟪-ξ₀ + ρ • x₀, x' - x₀⟫)) :=
      ((hφ_cont (x₀, y₀) ⟨hx₀, hy₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hz_lim, Eventually.of_forall hzS⟩)).add
        ((hξ_lim.neg.add (hz1.const_smul ρ)).inner (tendsto_const_nhds.sub hz1))
    have hlim_rhs : Tendsto (fun k ↦ φ (z k).2 x') atTop (𝓝 (φ y₀ x')) :=
      (hφ_cont (x', y₀) ⟨hx', hy₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hz2,
          Eventually.of_forall fun k ↦ ⟨hx', (hzS k).2⟩⟩)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦
      (mem_partialClarkeGradX_iff_subgradient_of_isWeaklyConcaveOn hΩ (hzS k).1
        (hwc (z k).2 (hzS k).2)).1 (hξ k) x' hx')

/-- Sufficient condition for USC of `partialClarkeGradX` under partial subdifferential projection
(`Remark` `\label{rem:uppersemicontinuity_partial_x_g}`). -/
theorem isSetUpperSemicontinuousOn_partialClarkeGradX_of_prodLpFstSet_subset
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Ω : Set E} {O_Y Y : Set F} (hY : Y ⊆ O_Y) {g : WithLp 2 (E × F) → ℝ}
    (hlip : ∀ x ∈ Ω, ∀ y ∈ O_Y, VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x, y)))
    (hsub : ∀ x ∈ Ω, ∀ y ∈ Y,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x, y))) ⊆
        partialClarkeGradX g x y) :
    IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y) := by
  have husc_joint : IsSetUpperSemicontinuousOn (VariationalAnalysis.clarkeGradSubdiff g)
      (WithLp.toLp 2 '' (Ω ×ˢ O_Y)) :=
    isSetUpperSemicontinuousOn_clarkeGradSubdiff fun z hz ↦ by
      rcases hz with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hlip x hx y hy
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := husc_joint (WithLp.toLp 2 (x₀, y₀))
    ⟨(x₀, y₀), ⟨hx₀, hY hy₀⟩, rfl⟩ ε hε
  refine ⟨δ / 3, by positivity, ?_⟩; rintro ⟨x, y⟩ ⟨hx, hy⟩ hdist ξ hξ
  have hd_lp : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x₀, y₀)) < δ := by
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have h1 : ‖x - x₀‖ < δ / 3 := by simpa [dist_eq_norm] using hdist.1
    have h2 : ‖y - y₀‖ < δ / 3 := by simpa [dist_eq_norm] using hdist.2
    have hsub_lp : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y₀) =
        WithLp.toLp 2 (x - x₀, y - y₀) := prodLp_ext rfl rfl
    have hsq : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x₀, y₀)) ^ 2 < δ ^ 2 := by
      rw [dist_eq_norm, hsub_lp, prodLp_norm_sq, WithLp.toLp_fst, WithLp.toLp_snd]
      nlinarith [pow_le_pow_left₀ (norm_nonneg (x - x₀)) h1.le 2,
        pow_le_pow_left₀ (norm_nonneg (y - y₀)) h2.le 2]
    exact lt_of_pow_lt_pow_left₀ 2 hδ_pos.le hsq
  obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1
    (partialClarkeGradX_subset_prodLpFstSet_clarkeGradSubdiff (hlip x hx y (hY hy)) hξ)
  obtain ⟨ζ₀, hζ₀, b, hb, heq⟩ := hδ (WithLp.toLp 2 (x, y)) ⟨(x, y), ⟨hx, hY hy⟩, rfl⟩ hd_lp hζη
  have hb_norm : ‖b.fst‖ < ε := by
    rw [Metric.mem_ball, dist_zero_right] at hb
    have hle : ‖b.fst‖ ^ 2 ≤ ‖b‖ ^ 2 := by rw [prodLp_norm_sq]; linarith [sq_nonneg ‖b.snd‖]
    exact (Real.le_sqrt_of_sq_le hle).trans_lt (by rwa [Real.sqrt_sq (norm_nonneg b)])
  refine ⟨ζ₀.fst, hsub x₀ hx₀ y₀ hy₀ (mem_prodLpFstSet_iff.2 ⟨ζ₀.snd, by rwa [toLp_fst_snd]⟩),
    b.fst, ?_, congrArg (fun w : WithLp 2 (E × F) ↦ w.fst) heq⟩
  simpa [Metric.mem_ball, dist_zero_right] using hb_norm

/-- USC of `(x, y) ↦ partialClarkeGradX g x y` for globally convex `g` in finite dimensions. -/
theorem isSetUpperSemicontinuousOn_partialClarkeGradX_of_convexOn
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (Ω : Set E) (Y : Set F) {g : WithLp 2 (E × F) → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y) := by
  have hlip_all : ∀ p : WithLp 2 (E × F), VariationalAnalysis.IsLocallyLipschitzAt g p :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg.locallyLipschitz
  refine isSetUpperSemicontinuousOn_partialClarkeGradX_of_prodLpFstSet_subset (subset_univ Y)
    (fun x _ y _ ↦ hlip_all (WithLp.toLp 2 (x, y))) fun x _ y _ ↦ ?_
  refine prodLpFstSet_clarkeGradSubdiff_subset_partialClarkeGradX_of_convexOn isOpen_univ
    (mem_univ x) (hlip_all (WithLp.toLp 2 (x, y))) (Eventually.of_forall fun y' ↦ ?_)
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have h := hg.2 (mem_univ (WithLp.toLp 2 (x₁, y'))) (mem_univ (WithLp.toLp 2 (x₂, y'))) ha hb hab
  rwa [show a • WithLp.toLp 2 (x₁, y') + b • WithLp.toLp 2 (x₂, y') =
    WithLp.toLp 2 (a • x₁ + b • x₂, y') from prodLp_ext (by simp) (by simp [← add_smul, hab])] at h

/-- Unconditional non-degenerate witness for `IsSetUpperSemicontinuousOn`,
`isBounded_biUnion_of_isSetUpperSemicontinuousOn`, and
`isSetUpperSemicontinuousOn_partialClarkeGradX_of_convexOn` on `ℝ`: both the set-valued interval
map `x ↦ [-|x| - 1, |x| + 1]` on `Set.univ` and `partialClarkeGradX` of the convex objective
`g(x, y) = |x| + (x - y)^2` on `Set.univ ×ˢ [-1, 1]` are upper semicontinuous, have bounded unions
over `[-1, 1]` and `[-1, 1] × [-1, 1]`, take non-singleton values at `0`, and vary
non-constantly. -/
theorem witness_isSetUpperSemicontinuousOn :
    let Φ : ℝ → Set ℝ := fun x ↦ Icc (-|x| - 1) (|x| + 1)
    let Y : Set ℝ := Icc (-1 : ℝ) 1
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ |z.fst| + (z.fst - z.snd) ^ 2
    IsSetUpperSemicontinuousOn Φ univ ∧
      Bornology.IsBounded (⋃ x ∈ Icc (-1 : ℝ) 1, Φ x) ∧
      (-1 : ℝ) ∈ Φ 0 ∧ (1 : ℝ) ∈ Φ 0 ∧ (2 : ℝ) ∈ Φ 1 ∧ (2 : ℝ) ∉ Φ 0 ∧
      IsSetUpperSemicontinuousOn (fun p : ℝ × ℝ ↦ partialClarkeGradX g p.1 p.2) (univ ×ˢ Y) ∧
      Bornology.IsBounded (⋃ p ∈ (Icc (-1 : ℝ) 1 ×ˢ Y), partialClarkeGradX g p.1 p.2) ∧
      (-1 : ℝ) ∈ partialClarkeGradX g 0 0 ∧ (1 : ℝ) ∈ partialClarkeGradX g 0 0 ∧
      (3 : ℝ) ∈ partialClarkeGradX g 1 0 ∧ (3 : ℝ) ∉ partialClarkeGradX g 0 0 ∧
      (-3 : ℝ) ∈ partialClarkeGradX g 0 1 ∧ (-3 : ℝ) ∉ partialClarkeGradX g 0 0 := by
  dsimp only
  let Φ : ℝ → Set ℝ := fun x ↦ Icc (-|x| - 1) (|x| + 1)
  let Y : Set ℝ := Icc (-1 : ℝ) 1
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ |z.fst| + (z.fst - z.snd) ^ 2
  have husc_Φ : IsSetUpperSemicontinuousOn Φ univ := by
    intro x₀ _ ε hε
    refine ⟨ε, hε, fun x _ hx ξ hξ ↦ ?_⟩
    rw [Real.dist_eq] at hx
    have hdiff : |x| - |x₀| < ε := (abs_sub_abs_le_abs_sub x x₀).trans_lt hx
    rcases hξ with ⟨hlo, hhi⟩
    by_cases h1 : ξ ≤ -|x₀| - 1
    · refine ⟨-|x₀| - 1, ⟨le_rfl, by linarith [abs_nonneg x₀]⟩, ξ - (-|x₀| - 1), ?_, by ring⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases h2 : |x₀| + 1 ≤ ξ
      · refine ⟨|x₀| + 1, ⟨by linarith [abs_nonneg x₀], le_rfl⟩, ξ - (|x₀| + 1), ?_, by ring⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨ξ, ⟨by linarith, by linarith⟩, 0, Metric.mem_ball_self hε, add_zero ξ⟩
  have hbdd_Φ : Bornology.IsBounded (⋃ x ∈ Icc (-1 : ℝ) 1, Φ x) :=
    isBounded_biUnion_of_isSetUpperSemicontinuousOn husc_Φ (subset_univ _) isCompact_Icc
      fun x _ ↦ Metric.isBounded_Icc _ _
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have habs : |(a • z₁ + b • z₂).fst| ≤ a * |z₁.fst| + b * |z₂.fst| := by
      have hfst : (a • z₁ + b • z₂).fst = a * z₁.fst + b * z₂.fst := by simp
      rw [hfst]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hquad : ((a • z₁ + b • z₂).fst - (a • z₁ + b • z₂).snd) ^ 2 ≤
        a * (z₁.fst - z₁.snd) ^ 2 + b * (z₂.fst - z₂.snd) ^ 2 := by
      have hsub : (a • z₁ + b • z₂).fst - (a • z₁ + b • z₂).snd =
          a * (z₁.fst - z₁.snd) + b * (z₂.fst - z₂.snd) := by simp; ring
      rw [hsub]
      have hdiff_sq : 0 ≤ a * b * ((z₁.fst - z₁.snd) - (z₂.fst - z₂.snd)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : a * (z₁.fst - z₁.snd) ^ 2 + b * (z₂.fst - z₂.snd) ^ 2 -
          (a * (z₁.fst - z₁.snd) + b * (z₂.fst - z₂.snd)) ^ 2 =
          a * b * ((z₁.fst - z₁.snd) - (z₂.fst - z₂.snd)) ^ 2 := by
        calc
          a * (z₁.fst - z₁.snd) ^ 2 + b * (z₂.fst - z₂.snd) ^ 2 -
              (a * (z₁.fst - z₁.snd) + b * (z₂.fst - z₂.snd)) ^ 2
            = (a + b) * (a * (z₁.fst - z₁.snd) ^ 2 + b * (z₂.fst - z₂.snd) ^ 2) -
                (a * (z₁.fst - z₁.snd) + b * (z₂.fst - z₂.snd)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * ((z₁.fst - z₁.snd) - (z₂.fst - z₂.snd)) ^ 2 := by ring
      linarith
    exact (add_le_add habs hquad).trans_eq (by simp [g]; ring)
  have husc_g :
      IsSetUpperSemicontinuousOn (fun p : ℝ × ℝ ↦ partialClarkeGradX g p.1 p.2) (univ ×ˢ Y) :=
    isSetUpperSemicontinuousOn_partialClarkeGradX_of_convexOn univ Y hg_conv
  have hg_slice_conv : ∀ y : ℝ, ConvexOn ℝ univ (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', y))) := by
    intro y
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have h := hg_conv.2 (mem_univ (WithLp.toLp 2 (x₁, y))) (mem_univ (WithLp.toLp 2 (x₂, y)))
      ha hb hab
    rwa [show a • WithLp.toLp 2 (x₁, y) + b • WithLp.toLp 2 (x₂, y) =
      WithLp.toLp 2 (a * x₁ + b * x₂, y) from
      prodLp_ext (by simp) (by simp; linear_combination hab * y)] at h
  have hbdd_g :
      Bornology.IsBounded (⋃ p ∈ (Icc (-1 : ℝ) 1 ×ˢ Y), partialClarkeGradX g p.1 p.2) :=
    isBounded_biUnion_of_isSetUpperSemicontinuousOn husc_g (prod_mono (subset_univ _) Subset.rfl)
      (isCompact_Icc.prod isCompact_Icc) fun ⟨x, y⟩ _ ↦ by
        have hlip_all : ∀ x' : ℝ,
            VariationalAnalysis.IsLocallyLipschitzAt (fun u ↦ g (WithLp.toLp 2 (u, y))) x' :=
          VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
            (hg_slice_conv y).locallyLipschitz
        obtain ⟨L, hL⟩ := hlip_all x
        have hsub : partialClarkeGradX g x y =
            VariationalAnalysis.clarkeGradSubdiff (fun u ↦ g (WithLp.toLp 2 (u, y))) x :=
          Set.ext fun _ ↦ mem_partialClarkeGradX_iff
        rw [hsub]
        exact hL.isCompact_clarkeGradSubdiff.isBounded
  have hmem_neg1 : (-1 : ℝ) ∈ partialClarkeGradX g 0 0 :=
    mem_partialClarkeGradX_iff.2 <| mem_clarkeGradSubdiff_of_local_subgradient Filter.univ_mem
      fun x' _ ↦ by
        simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, abs_zero, sub_zero, zero_add,
          RCLike.inner_apply, conj_trivial]
        linarith [neg_le_abs x', sq_nonneg x']
  have hmem_pos1 : (1 : ℝ) ∈ partialClarkeGradX g 0 0 :=
    mem_partialClarkeGradX_iff.2 <| mem_clarkeGradSubdiff_of_local_subgradient Filter.univ_mem
      fun x' _ ↦ by
        simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, abs_zero, sub_zero, zero_add,
          RCLike.inner_apply, conj_trivial]
        linarith [le_abs_self x', sq_nonneg x']
  have hmem_pos3 : (3 : ℝ) ∈ partialClarkeGradX g 1 0 :=
    mem_partialClarkeGradX_iff.2 <| mem_clarkeGradSubdiff_of_local_subgradient Filter.univ_mem
      fun x' _ ↦ by
        simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, abs_one, sub_zero, one_pow,
          RCLike.inner_apply, conj_trivial]
        rcases le_or_gt 0 x' with hx' | hx'
        · rw [abs_of_nonneg hx']; nlinarith [sq_nonneg (x' - 1)]
        · rw [abs_of_neg hx']; nlinarith [sq_nonneg (x' - 2)]
  have hmem_neg3 : (-3 : ℝ) ∈ partialClarkeGradX g 0 1 :=
    mem_partialClarkeGradX_iff.2 <| mem_clarkeGradSubdiff_of_local_subgradient Filter.univ_mem
      fun x' _ ↦ by
        simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, abs_zero, zero_sub, zero_add,
          RCLike.inner_apply, conj_trivial]
        have h1 := neg_le_abs x'
        nlinarith [sq_nonneg x']
  have hconv_grad0 :
      VariationalAnalysis.clarkeGradSubdiff (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', 0))) 0 =
        {u : ℝ | ∀ y' : ℝ, g (WithLp.toLp 2 (0, 0)) + ⟪u, y' - 0⟫ ≤ g (WithLp.toLp 2 (y', 0))} :=
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn (hg_slice_conv 0)
      (continuous_abs.add ((continuous_id.sub continuous_const).pow 2)).continuousAt
  have hnot_pos3 : (3 : ℝ) ∉ partialClarkeGradX g 0 0 := fun h ↦ by
    have hsub := (Set.ext_iff.1 hconv_grad0 3).1 (mem_partialClarkeGradX_iff.1 h) 1
    simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, conj_trivial] at hsub
    norm_num at hsub
  have hnot_neg3 : (-3 : ℝ) ∉ partialClarkeGradX g 0 0 := fun h ↦ by
    have hsub := (Set.ext_iff.1 hconv_grad0 (-3)).1 (mem_partialClarkeGradX_iff.1 h) (-1)
    simp only [g, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, conj_trivial] at hsub
    norm_num at hsub
  exact ⟨husc_Φ, hbdd_Φ, by norm_num [Φ], by norm_num [Φ], by norm_num [Φ], by norm_num [Φ],
    husc_g, hbdd_g, hmem_neg1, hmem_pos1, hmem_pos3, hnot_pos3, hmem_neg3, hnot_neg3⟩

end PartialClarkeAndUSC

end Papers.arxiv_2401_17852
