module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09090.PrototypesAndSolutions

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Auxiliary Monotone Boundary-Value Solvers: Uniqueness, Dirichlet, and Neumann Problems

Shared calculus/compactness infrastructure, integration-by-parts uniqueness for
$[\mathcal{P}_\gamma(h)]$, and existence/uniqueness for the auxiliary Dirichlet and Neumann
problems $(\mathcal{D}_{x, y})$ and $(\mathcal{N}_{x, y})$ from Section 2 of Petru Jebelean,
*Potential systems with singular $\phi$-Laplacian*, `arXiv:2406.09090v2`
(`main.tex`, lines 167–245). All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Uniqueness (Proposition 2.1 & Remark 2.2)**: `prop_2_1_unique`.
- **Dirichlet and Neumann auxiliary problems (Proposition 2.3 & Remark 2.4)**:
  `prop_2_3_dirichlet_unique`, `prop_2_3_neumann_unique`,
  `remark_2_4_neumann_of_monotone_homeomorph`, `prop_2_3_neumann_existsUnique`,
  `prop_2_3_dirichlet_iff`, `monotoneOn_ball_of_scalar_increasing`,
  `remark_2_4_scalar_increasing_homeomorph`.

## Source correspondence

- Proposition 2.1 `\label{p1}` & Remark 2.2 `\label{remark1}` (`main.tex` lines 186–209):
  `prop_2_1_unique`.
- Proposition 2.3 `\label{teu}`, `\label{condex}` & Remark 2.4 `\label{remark2}`
  (`main.tex` lines 217–243): `prop_2_3_dirichlet_unique`, `prop_2_3_neumann_unique`,
  `remark_2_4_neumann_of_monotone_homeomorph`, `prop_2_3_neumann_existsUnique`,
  `prop_2_3_dirichlet_iff`, `monotoneOn_ball_of_scalar_increasing`,
  `remark_2_4_scalar_increasing_homeomorph`.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 0. Shared Calculus, Integrability, and Compactness Helpers -/

lemma monotoneOn_ball_phi {N : ℕ} {a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) ⦃u v : VecN N⦄
    (hu : u ∈ Metric.ball 0 a) (hv : v ∈ Metric.ball 0 a) :
    0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact (strictMono_phi hΦ hu hv huv).le

lemma intervalIntegrable_extIcc_sub {N : ℕ} {T : ℝ} (hT : 0 < T)
    (v h : PathSpace T N) (p q : ℝ) :
    IntervalIntegrable (fun τ ↦ extIcc T v τ - extIcc T h τ) volume p q :=
  ((continuous_extIcc hT.le v).sub (continuous_extIcc hT.le h)).intervalIntegrable p q

lemma integral_extIcc_sub_eq {N : ℕ} {T : ℝ} (hT : 0 < T) (u h : PathSpace T N)
    (p q : ℝ) : (∫ τ in p..q, (extIcc T u τ - extIcc T h τ)) =
      (∫ τ in p..q, extIcc T u τ) - ∫ τ in p..q, extIcc T h τ :=
  intervalIntegral.integral_sub ((continuous_extIcc hT.le u).intervalIntegrable p q)
    ((continuous_extIcc hT.le h).intervalIntegrable p q)

lemma intervalIntegrable_phiInv_comp {N : ℕ} {a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) {g : ℝ → VecN N}
    (hg : Continuous g) (p q : ℝ) : IntervalIntegrable (fun s ↦ phiInv hΦ (g s)) volume p q :=
  ((continuous_phiInv hΦ).comp hg).intervalIntegrable p q

lemma continuous_integral_sub_extIcc {N : ℕ} {T : ℝ} (hT : 0 < T)
    (v h : PathSpace T N) (a₀ : ℝ) :
    Continuous fun s ↦ ∫ τ in a₀..s, (extIcc T v τ - extIcc T h τ) :=
  intervalIntegral.continuous_primitive (fun p q ↦ intervalIntegrable_extIcc_sub hT v h p q) a₀

lemma continuous_integral_phiInv_add_sub {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T)
    (w h : PathSpace T N) (q : VecN N) (a₀ : ℝ) : Continuous fun t ↦
      ∫ s in a₀..t, phiInv hΦ (q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ)) :=
  intervalIntegral.continuous_primitive
    (fun p' q' ↦ intervalIntegrable_phiInv_comp hΦ
      ((continuous_const (y := q)).add (continuous_integral_sub_extIcc hT w h a₀)) p' q') a₀

lemma isC1Path_integral_pathDeriv_eq {N : ℕ} {T : ℝ} (hT : 0 < T) {u : PathSpace T N}
    (hu : IsC1Path T u) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) T) (hq : q ∈ Set.Icc (0 : ℝ) T)
    (hpq : p ≤ q) : extIcc T u q - extIcc T u p = ∫ s in p..q, pathDeriv T u s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (continuous_extIcc hT.le u).continuousOn
    (fun _ hs ↦ hu.hasDerivAt_of_mem_Ioo ⟨lt_of_le_of_lt hp.1 hs.1, lt_of_lt_of_le hs.2 hq.2⟩)
    ((hu.2.mono (Set.Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq)).symm

private lemma isCompact_lipschitz_closedBall {N : ℕ} (T : ℝ) (L : ℝ≥0) (R : ℝ) :
    IsCompact {v : PathSpace T N | LipschitzWith L v ∧ ∀ t : Set.Icc (0 : ℝ) T, ‖v t‖ ≤ R} := by
  let S : Set (PathSpace T N) :=
    {v : PathSpace T N | LipschitzWith L v ∧ ∀ t : Set.Icc (0 : ℝ) T, ‖v t‖ ≤ R}
  have h1 : IsClosed {v : PathSpace T N | LipschitzWith L v} := by
    rw [show {v : PathSpace T N | LipschitzWith L v} = ⋂ t₁ : Set.Icc (0 : ℝ) T,
        ⋂ t₂ : Set.Icc (0 : ℝ) T, {v | dist (v t₁) (v t₂) ≤ (L : ℝ) * dist t₁ t₂} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, lipschitzWith_iff_dist_le_mul]]
    exact isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
      isClosed_le ((continuous_eval_const t₁).dist (continuous_eval_const t₂)) continuous_const
  have h2 : IsClosed {v : PathSpace T N | ∀ t : Set.Icc (0 : ℝ) T, ‖v t‖ ≤ R} := by
    rw [show {v : PathSpace T N | ∀ t : Set.Icc (0 : ℝ) T, ‖v t‖ ≤ R} =
        ⋂ t : Set.Icc (0 : ℝ) T, {v | ‖v t‖ ≤ R} by ext v; simp]
    exact isClosed_iInter fun t ↦ isClosed_le (continuous_eval_const t).norm continuous_const
  have hequi : Equicontinuous fun v : S ↦ (v : Set.Icc (0 : ℝ) T → VecN N) := by
    intro t₁ U hU; obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    have hpos : 0 < ε / ((L : ℝ) + 1) := div_pos hε (by positivity)
    filter_upwards [Metric.ball_mem_nhds t₁ hpos] with t₂ ht₂ v
    refine hεU ?_; rw [Metric.mem_ball, dist_comm] at ht₂
    have := (v.2.1.dist_le_mul t₁ t₂).trans (mul_le_mul_of_nonneg_left ht₂.le L.coe_nonneg)
    nlinarith [L.coe_nonneg, mul_div_cancel₀ ε (show (L : ℝ) + 1 ≠ 0 by positivity)]
  have htb : ∀ t ∈ (Set.univ : Set (Set.Icc (0 : ℝ) T)),
      TotallyBounded ((fun v : PathSpace T N ↦ v t) '' S) := fun t _ ↦
    (isCompact_closedBall (0 : VecN N) R).totallyBounded.subset
      (by rintro _ ⟨v, hv, rfl⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hv.2 t)
  have hS_closed : IsClosed S := h1.inter h2
  change IsCompact S; rw [← hS_closed.closure_eq]
  exact ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ hequi htb

lemma exists_delta_of_continuous_on_closedBall {N : ℕ} {f : VecN N → VecN N}
    (hf : Continuous f) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : VecN N) R, ∀ y ∈ Metric.closedBall (0 : VecN N) R,
      ‖x - y‖ < δ → ‖f x - f y‖ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : VecN N) R).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  exact ⟨δ, hδ_pos, fun x hx y hy hxy ↦ by rw [← dist_eq_norm] at hxy ⊢; exact hδ x hx y hy hxy⟩

lemma exists_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {s : ℕ → E} {s₀ : E} (hs : Tendsto s atTop (𝓝 s₀)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖s n‖ ≤ M := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hs 1 zero_lt_one
  refine ⟨‖s₀‖ + 1 + ∑ i ∈ Finset.range N₁, ‖s i‖, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N₁
  · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (s i))
      (Finset.mem_range.mpr hn)).trans (by linarith [norm_nonneg s₀])
  · have h1 := hN₁ n (not_lt.mp hn); rw [dist_eq_norm] at h1
    have htri := norm_add_le (s n - s₀) s₀; rw [sub_add_cancel] at htri
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range N₁) ↦ norm_nonneg (s i)]

private lemma diff_and_derivWithin_of_eq_integral {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ → VecN N} (c : VecN N) {g : ℝ → VecN N} (hg : Continuous g)
    (heq : ∀ t ∈ Set.Icc 0 T, f t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    DifferentiableOn ℝ f (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin f (Set.Icc 0 T)) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, derivWithin f (Set.Icc 0 T) t = g t := by
  have hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (g t) (Set.Icc 0 T) t := fun t ht ↦
    ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_add c
      |>.hasDerivWithinAt).congr heq (heq t ht)
  have hdw : ∀ t ∈ Set.Icc 0 T, derivWithin f (Set.Icc 0 T) t = g t :=
    fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
    hg.continuousOn.congr fun t ht ↦ hdw t ht, hdw⟩

private lemma isC1Path_and_pathDeriv_of_eq_integral {N : ℕ} {T : ℝ} (hT : 0 < T)
    {u : PathSpace T N} (c : VecN N) {g : ℝ → VecN N} (hg : Continuous g)
    (heq : ∀ t ∈ Set.Icc 0 T, extIcc T u t = c + ∫ τ in (0 : ℝ)..t, g τ) :
    IsC1Path T u ∧ ∀ t ∈ Set.Icc 0 T, pathDeriv T u t = g t := by
  obtain ⟨hd, hc, hdw⟩ := diff_and_derivWithin_of_eq_integral hT c hg heq
  exact ⟨⟨hd, hc⟩, hdw⟩

lemma norm_integral_const_bound {N : ℕ} {T C : ℝ} (hC : 0 ≤ C) {a₀ b₀ : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) (hb₀ : b₀ ∈ Set.Icc (0 : ℝ) T) {f : ℝ → VecN N}
    (hf : ∀ s ∈ Set.uIoc a₀ b₀, ‖f s‖ ≤ C) : ‖∫ s in a₀..b₀, f s‖ ≤ T * C :=
  (intervalIntegral.norm_integral_le_of_norm_le_const hf).trans
    ((mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hb₀.1, ha₀.2], by linarith [hb₀.2, ha₀.1]⟩) hC).trans_eq
      (mul_comm _ _))

lemma norm_double_integral_le {N : ℕ} {T C : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) {g : ℝ → VecN N} (hg : ∀ s, ‖g s‖ ≤ C) :
    ‖∫ t in (0 : ℝ)..T, ∫ s in a₀..t, g s‖ ≤ T * (C * T) := by
  refine norm_integral_const_bound (mul_nonneg hC hT.le) (Set.left_mem_Icc.mpr hT.le)
    (Set.right_mem_Icc.mpr hT.le) fun t ht ↦ ?_
  rw [Set.uIoc_of_le hT.le] at ht
  simpa [mul_comm] using norm_integral_const_bound hC ha₀ ⟨ht.1.le, ht.2⟩ fun _ _ ↦ hg _

lemma norm_integral_sub_extIcc_le {N : ℕ} {T : ℝ} (hT : 0 < T) (v h : PathSpace T N)
    {a₀ s : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖∫ τ in a₀..s, (extIcc T v τ - extIcc T h τ)‖ ≤ T * (‖v‖ + ‖h‖) :=
  norm_integral_const_bound (by positivity) ha₀ hs fun τ _ ↦
    (norm_sub_le _ _).trans (add_le_add (norm_extIcc_le_norm hT.le v τ)
      (norm_extIcc_le_norm hT.le h τ))

private lemma norm_integral_extIcc_sub_diff_le {N : ℕ} {T : ℝ} (hT : 0 < T)
    (h v₁ v₂ : PathSpace T N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖(∫ τ in (0 : ℝ)..s, (extIcc T v₁ τ - extIcc T h τ)) -
      (∫ τ in (0 : ℝ)..s, (extIcc T v₂ τ - extIcc T h τ))‖ ≤ T * ‖v₁ - v₂‖ := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_extIcc_sub hT v₁ h 0 s)
    (intervalIntegrable_extIcc_sub hT v₂ h 0 s), intervalIntegral.integral_congr fun τ _ ↦ by
      rw [show extIcc T v₁ τ - extIcc T h τ - (extIcc T v₂ τ - extIcc T h τ) =
        extIcc T v₁ τ - extIcc T v₂ τ by abel, ← extIcc_sub]]
  exact norm_integral_const_bound (norm_nonneg _) (Set.left_mem_Icc.mpr hT.le) hs
    fun τ _ ↦ norm_extIcc_le_norm hT.le (v₁ - v₂) τ

/-! ### 1. Integration by Parts and Uniqueness for $[\mathcal{P}_\gamma(h)]$ -/

lemma integral_inner_derivWithin_sub_add_pathDeriv {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f₁ f₂ : ℝ → VecN N} (hf₁_diff : DifferentiableOn ℝ f₁ (Set.Icc 0 T))
    (hf₁_cont : ContinuousOn (derivWithin f₁ (Set.Icc 0 T)) (Set.Icc 0 T))
    (hf₂_diff : DifferentiableOn ℝ f₂ (Set.Icc 0 T))
    (hf₂_cont : ContinuousOn (derivWithin f₂ (Set.Icc 0 T)) (Set.Icc 0 T))
    {w : PathSpace T N} (hw : IsC1Path T w) : (∫ t in (0 : ℝ)..T,
        ⟪derivWithin f₁ (Set.Icc 0 T) t - derivWithin f₂ (Set.Icc 0 T) t, extIcc T w t⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪f₁ t - f₂ t, pathDeriv T w t⟫_ℝ) =
      ⟪f₁ T - f₂ T, endRight hT.le w⟫_ℝ - ⟪f₁ 0 - f₂ 0, endLeft hT.le w⟫_ℝ := by
  have h1 : ContinuousOn (fun t ↦
      ⟪derivWithin f₁ (Set.Icc 0 T) t - derivWithin f₂ (Set.Icc 0 T) t, extIcc T w t⟫_ℝ)
      (Set.Icc 0 T) := (hf₁_cont.sub hf₂_cont).inner (continuous_extIcc hT.le w).continuousOn
  have h2 : ContinuousOn (fun t ↦ ⟪f₁ t - f₂ t, pathDeriv T w t⟫_ℝ) (Set.Icc 0 T) :=
    (hf₁_diff.continuousOn.sub hf₂_diff.continuousOn).inner hw.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    ((hf₁_diff.continuousOn.sub hf₂_diff.continuousOn).inner
      (continuous_extIcc hT.le w).continuousOn)
    (fun t ht ↦ (((hf₁_diff t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).sub ((hf₂_diff t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))).inner ℝ (hw.hasDerivAt_of_mem_Ioo ht) |>.congr_deriv
      (add_comm _ _))
    ((h1.add h2).intervalIntegrable_of_Icc hT.le)
  simp only [Pi.sub_apply] at hftc
  rw [intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc hT.le)
    (h2.intervalIntegrable_of_Icc hT.le)] at hftc
  simpa [extIcc_of_mem hT.le w (Set.right_mem_Icc.mpr hT.le),
    extIcc_of_mem hT.le w (Set.left_mem_Icc.mpr hT.le)] using hftc

lemma aux_ode_l2_le {N : ℕ} {T a : ℝ} (hT : 0 < T) {ϕ : VecN N → VecN N}
    (hϕ_mono : ∀ ⦃x y : VecN N⦄, x ∈ Metric.ball 0 a → y ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ x - ϕ y, x - y⟫_ℝ)
    {h u₁ u₂ : PathSpace T N}
    (hc₁ : IsC1Path T u₁) (hb₁ : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u₁ t‖ < a)
    (hd₁ : DifferentiableOn ℝ (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T))
    (hcd₁ : ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T)) (Set.Icc 0 T))
    (heq₁ : ∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T) t + extIcc T u₁ t = extIcc T h t)
    (hc₂ : IsC1Path T u₂) (hb₂ : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u₂ t‖ < a)
    (hd₂ : DifferentiableOn ℝ (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T))
    (hcd₂ : ContinuousOn (derivWithin (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T)) (Set.Icc 0 T))
    (heq₂ : ∀ t ∈ Set.Icc 0 T,
      -derivWithin (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T) t + extIcc T u₂ t = extIcc T h t) :
    l2NormSq T (u₁ - u₂) ≤
      ⟪ϕ (pathDeriv T u₁ T) - ϕ (pathDeriv T u₂ T), endRight hT.le u₁ - endRight hT.le u₂⟫_ℝ -
        ⟪ϕ (pathDeriv T u₁ 0) - ϕ (pathDeriv T u₂ 0), endLeft hT.le u₁ - endLeft hT.le u₂⟫_ℝ := by
  have hibp := integral_inner_derivWithin_sub_add_pathDeriv hT hd₁ hcd₁ hd₂ hcd₂ (hc₁.sub hT hc₂)
  have hfirst_eq : (∫ t in (0 : ℝ)..T, ⟪derivWithin (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T) t -
          derivWithin (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T) t,
        extIcc T (u₁ - u₂) t⟫_ℝ) = l2NormSq T (u₁ - u₂) := by
    rw [l2NormSq_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hdiff : derivWithin (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T) t -
        derivWithin (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T) t = extIcc T (u₁ - u₂) t := by
      have h1 : extIcc T u₁ t =
          extIcc T h t + derivWithin (ϕ ∘ pathDeriv T u₁) (Set.Icc 0 T) t := by
        rw [← heq₁ t ht]; abel
      have h2 : extIcc T u₂ t =
          extIcc T h t + derivWithin (ϕ ∘ pathDeriv T u₂) (Set.Icc 0 T) t := by
        rw [← heq₂ t ht]; abel
      rw [extIcc_sub, h1, h2]; abel
    rw [hdiff, real_inner_self_eq_norm_sq]
  have hmid_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      ⟪(ϕ ∘ pathDeriv T u₁) t - (ϕ ∘ pathDeriv T u₂) t, pathDeriv T (u₁ - u₂) t⟫_ℝ := by
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
    rw [hc₁.pathDeriv_sub hT hc₂ ht]
    exact hϕ_mono (by simpa using hb₁ t ht) (by simpa using hb₂ t ht)
  simp only [Function.comp_apply, endRight_sub, endLeft_sub] at hibp hfirst_eq hmid_nonneg
  linarith

/-- **Proposition 2.1** (`\label{p1}`) and **Remark 2.2** (`\label{remark1}`): for any
monotone operator $\gamma$ on $\mathbb{R}^N \times \mathbb{R}^N$ and any mapping
$\phi : B_a \to \mathbb{R}^N$ monotone on $B_a$, the auxiliary problem $[\mathcal{P}_\gamma(h)]$
has at most one solution. -/
theorem prop_2_1_unique {N : ℕ} {T a : ℝ} {ϕ : VecN N → VecN N}
    (hϕ_mono : ∀ ⦃x y : VecN N⦄, x ∈ Metric.ball 0 a → y ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ x - ϕ y, x - y⟫_ℝ)
    {h : PathSpace T N} {γ : EndpointSpace N → Set (EndpointSpace N)}
    (hγ_mono : MonotoneOperator.IsSetMonotone γ) {u₁ u₂ : PathSpace T N}
    (hu₁ : IsAuxSolution T a ϕ h γ u₁) (hu₂ : IsAuxSolution T a ϕ h γ u₂) : u₁ = u₂ := by
  rw [isAuxSolution_def] at hu₁; obtain ⟨hT, hc₁, hb₁, hd₁, hcd₁, heq₁, hbc₁⟩ := hu₁
  obtain ⟨hc₂, hb₂, hd₂, hcd₂, heq₂, hbc₂⟩ := (isAuxSolution_iff_of_pos hT).mp hu₂
  have hl2 := aux_ode_l2_le hT hϕ_mono hc₁ hb₁ hd₁ hcd₁ heq₁ hc₂ hb₂ hd₂ hcd₂ heq₂
  have hω := hγ_mono hbc₁ hbc₂
  rw [endpointTrace_def, endpointTrace_def, ← endpointPair_sub, ← endpointPair_sub,
    inner_endpointPair, show -ϕ (pathDeriv T u₁ T) - -ϕ (pathDeriv T u₂ T) =
      -(ϕ (pathDeriv T u₁ T) - ϕ (pathDeriv T u₂ T)) by abel, inner_neg_right, ← sub_eq_add_neg,
    real_inner_comm _ (endLeft _ u₁ - endLeft _ u₂),
    real_inner_comm _ (endRight _ u₁ - endRight _ u₂)] at hω
  exact sub_eq_zero.mp ((l2NormSq_eq_zero_iff hT).mp
    (le_antisymm (by linarith) (l2NormSq_nonneg hT.le _)))

/-! ### 2. Auxiliary Dirichlet and Neumann Problems (Proposition 2.3 & Remark 2.4) -/

/-- Uniqueness for the auxiliary Dirichlet problem $(\mathcal{D}_{x, y})$
(**Proposition 2.3** (i), `\label{teu}`). -/
theorem prop_2_3_dirichlet_unique {N : ℕ} {T a : ℝ} {ϕ : VecN N → VecN N}
    (hϕ_mono : ∀ ⦃u v : VecN N⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ)
    {h : PathSpace T N} {x y : VecN N} {u₁ u₂ : PathSpace T N}
    (hu₁ : IsDirichletAuxSolution T a ϕ h x y u₁)
    (hu₂ : IsDirichletAuxSolution T a ϕ h x y u₂) : u₁ = u₂ :=
  prop_2_1_unique hϕ_mono (isSetMonotone_dirichletBC x y)
    ((isDirichletAuxSolution_iff_isAuxSolution T a ϕ h x y u₁).mp hu₁)
    ((isDirichletAuxSolution_iff_isAuxSolution T a ϕ h x y u₂).mp hu₂)

/-- Uniqueness for the auxiliary Neumann problem $(\mathcal{N}_{x, y})$
(**Proposition 2.3** (ii), `\label{teu}`). -/
theorem prop_2_3_neumann_unique {N : ℕ} {T a : ℝ} {ϕ : VecN N → VecN N}
    (hϕ_mono : ∀ ⦃u v : VecN N⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ)
    {h : PathSpace T N} {x y : VecN N} {u₁ u₂ : PathSpace T N}
    (hu₁ : IsNeumannAuxSolution T a ϕ h x y u₁)
    (hu₂ : IsNeumannAuxSolution T a ϕ h x y u₂) : u₁ = u₂ :=
  prop_2_1_unique hϕ_mono (isSetMonotone_neumannBC x y)
    ((isNeumannAuxSolution_iff_isAuxSolution T a ϕ h x y u₁).mp hu₁)
    ((isNeumannAuxSolution_iff_isAuxSolution T a ϕ h x y u₂).mp hu₂)

private lemma norm_le_add_one_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {a b : E} (hab : ‖a - b‖ ≤ 1) : ‖a‖ ≤ ‖b‖ + 1 := by
  have h := norm_add_le (a - b) b; rw [sub_add_cancel] at h; linarith

private noncomputable def intPath {N : ℕ} (T : ℝ) (c : VecN N) {g : ℝ → VecN N}
    (hg : Continuous g) : PathSpace T N :=
  ⟨fun t : Set.Icc (0 : ℝ) T ↦ c + ∫ s in (0 : ℝ)..(t : ℝ), g s,
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun p q ↦ hg.intervalIntegrable p q) 0).comp continuous_subtype_val)⟩

private lemma lipschitzWith_intPath {N : ℕ} {T a : ℝ} (ha : 0 ≤ a)
    (c : VecN N) {g : ℝ → VecN N} (hg_cont : Continuous g) (hg_bd : ∀ s, ‖g s‖ ≤ a) :
    LipschitzWith ⟨a, ha⟩ (intPath T c hg_cont) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [dist_eq_norm]
  change ‖(c + ∫ s in (0 : ℝ)..t₁, g s) - (c + ∫ s in (0 : ℝ)..t₂, g s)‖ ≤ a * dist t₁ t₂
  rw [add_sub_add_left_eq_sub, show (∫ s in (0 : ℝ)..t₁, g s) - (∫ s in (0 : ℝ)..t₂, g s) =
      ∫ s in (t₂ : ℝ)..t₁, g s by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 t₂) (hg_cont.intervalIntegrable t₂ t₁)]]
  simpa [Subtype.dist_eq, Real.dist_eq] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := a) (f := g)
      (a := (t₂ : ℝ)) (b := (t₁ : ℝ)) fun s _ ↦ hg_bd s

private lemma exists_fixedPt_lipschitz_integral_ball {N : ℕ} {T a : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (R : ℝ) (cOp : PathSpace T N → VecN N) (gOp : PathSpace T N → ℝ → VecN N)
    (hg_cont : ∀ v : PathSpace T N, Continuous (gOp v))
    (hg_bd : ∀ (v : PathSpace T N) (s : ℝ), ‖gOp v s‖ ≤ a)
    (hc_bd : ∀ v : PathSpace T N, ‖cOp v‖ + a * T ≤ R)
    (hcont : Continuous fun v : PathSpace T N ↦ intPath T (cOp v) (hg_cont v)) :
    ∃ u : PathSpace T N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      extIcc T u t = cOp u + ∫ s in (0 : ℝ)..t, gOp u s := by
  have hK := isCompact_lipschitz_closedBall (N := N) T ⟨a, ha⟩ R
  have hmem : ∀ v : PathSpace T N, LipschitzWith ⟨a, ha⟩ (intPath T (cOp v) (hg_cont v)) ∧
      ∀ t : Set.Icc (0 : ℝ) T, ‖intPath T (cOp v) (hg_cont v) t‖ ≤ R := fun v ↦ by
    refine ⟨lipschitzWith_intPath ha (cOp v) (hg_cont v) (hg_bd v), fun t ↦ ?_⟩
    have hint : ‖∫ s in (0 : ℝ)..(t : ℝ), gOp v s‖ ≤ a * T := by
      simpa [mul_comm] using norm_integral_const_bound ha (Set.left_mem_Icc.mpr hT.le) t.2
        fun s _ ↦ hg_bd v s
    exact (norm_add_le _ _).trans (by linarith [hc_bd v])
  obtain ⟨u, -, hu⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_univ convex_univ Set.univ_nonempty hcont.continuousOn (Set.mapsTo_univ _ _)
    (hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr fun v _ ↦ hmem v) hK.isClosed))
  refine ⟨u, fun t ht ↦ ?_⟩
  rw [extIcc_of_mem hT.le u ht]; exact (congrArg (fun w : PathSpace T N ↦ w ⟨t, ht⟩) hu.eq).symm

/-- **Remark 2.4** (`\label{remark2}`): existence and uniqueness of a solution to the auxiliary
Neumann problem $(\mathcal{N}_{x, y})$ hold for any monotone homeomorphism
$\phi : B_a \simeq \mathbb{R}^N$, without requiring a potential $\Phi$. -/
theorem remark_2_4_neumann_of_monotone_homeomorph {N : ℕ} {T a : ℝ} (ha : 0 < a)
    {ϕ : VecN N → VecN N} (e : Metric.ball (0 : VecN N) a ≃ₜ VecN N)
    (he : ∀ y : Metric.ball (0 : VecN N) a, e y = ϕ y)
    (hϕ_mono : ∀ ⦃u v : VecN N⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ)
    (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    ∃! u, IsNeumannAuxSolution T a ϕ h x y u := by
  let ψ : VecN N → VecN N := fun z ↦ (e.symm z : VecN N)
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp e.symm.continuous
  have hψ_norm : ∀ z : VecN N, ‖ψ z‖ < a := fun z ↦ by
    have hz := (e.symm z).2; rwa [Metric.mem_ball, dist_zero_right] at hz
  have hϕψ : ∀ z : VecN N, ϕ (ψ z) = z := fun z ↦ by
    rw [← he (e.symm z), Homeomorph.apply_symm_apply]
  let J : PathSpace T N → ℝ → VecN N := fun v s ↦
    x + ∫ τ in (0 : ℝ)..s, (extIcc T v τ - extIcc T h τ)
  have hJ_cont : ∀ v, Continuous (J v) := fun v ↦
    continuous_const.add (continuous_integral_sub_extIcc hT v h 0)
  let F : PathSpace T N → ℝ → VecN N := fun v t ↦ ∫ s in (0 : ℝ)..t, ψ (J v s)
  have hF_cont : ∀ v, Continuous (F v) := fun v ↦
    intervalIntegral.continuous_primitive
      (fun p q ↦ (hψ_cont.comp (hJ_cont v)).intervalIntegrable p q) 0
  let cN : PathSpace T N → VecN N := fun v ↦
    T⁻¹ • (y - x + (∫ τ in (0 : ℝ)..T, extIcc T h τ) - ∫ t in (0 : ℝ)..T, F v t)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := Set.left_mem_Icc.mpr hT.le
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT.le
  have hTN_cont : Continuous fun v : PathSpace T N ↦
      intPath T (cN v) (hψ_cont.comp (hJ_cont v)) := by
    rw [Metric.continuous_iff]; intro v₀ ε hε
    let M₀ : ℝ := ‖x‖ + T * (‖v₀‖ + 1 + ‖h‖)
    have hη_pos : 0 < ε / (2 * T + 1) := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall hψ_cont M₀ hη_pos
    refine ⟨min 1 (δ / (T + 1)),
      lt_min zero_lt_one (div_pos hδ_pos (by positivity)), fun v hv ↦ ?_⟩
    rw [dist_eq_norm, lt_min_iff] at hv
    have hv_norm : ‖v‖ ≤ ‖v₀‖ + 1 := norm_le_add_one_of_norm_sub_le hv.1.le
    have hJ_bd : ∀ w : PathSpace T N, ‖w‖ ≤ ‖v₀‖ + 1 → ∀ s ∈ Set.Icc (0 : ℝ) T,
        J w s ∈ Metric.closedBall (0 : VecN N) M₀ := fun w hw s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans
        (by nlinarith [norm_integral_sub_extIcc_le hT w h h0_mem hs, hT.le])
    have hF_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F v t - F v₀ t‖ ≤ T * (ε / (2 * T + 1)) := by
      intro t ht; rw [show F v t - F v₀ t = ∫ s in (0 : ℝ)..t, (ψ (J v s) - ψ (J v₀ s)) from
        (intervalIntegral.integral_sub ((hψ_cont.comp (hJ_cont v)).intervalIntegrable 0 t)
          ((hψ_cont.comp (hJ_cont v₀)).intervalIntegrable 0 t)).symm]
      refine norm_integral_const_bound hη_pos.le h0_mem ht fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.1] at hs; have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h2 : T * ‖v - v₀‖ < δ := by
        nlinarith [norm_nonneg (v - v₀), div_pos hδ_pos (show 0 < T + 1 by positivity),
          mul_div_cancel₀ δ (show T + 1 ≠ 0 by positivity), hv.2]
      exact (hδ _ (hJ_bd v hv_norm s hs') _ (hJ_bd v₀ (by linarith) s hs')
        (by simpa [J] using
          lt_of_le_of_lt (norm_integral_extIcc_sub_diff_le hT h v v₀ hs') h2)).le
    have hcN_diff : ‖cN v - cN v₀‖ ≤ T * (ε / (2 * T + 1)) := by
      rw [show cN v - cN v₀ = T⁻¹ • ∫ s in (0 : ℝ)..T, (F v₀ s - F v s) by
          dsimp [cN]; rw [← smul_sub, intervalIntegral.integral_sub
            ((hF_cont v₀).intervalIntegrable 0 T) ((hF_cont v).intervalIntegrable 0 T)]
          congr 1; abel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      have hint := norm_integral_const_bound (by positivity : 0 ≤ T * (ε / (2 * T + 1)))
        h0_mem hT_mem fun s hs ↦ by
          rw [Set.uIoc_of_le hT.le] at hs; rw [norm_sub_rev]; exact hF_diff s ⟨hs.1.le, hs.2⟩
      exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)).trans_eq
        (by field_simp [hT.ne'])
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro t
    change ‖(cN v + F v (t : ℝ)) - (cN v₀ + F v₀ (t : ℝ))‖ < ε
    rw [show (cN v + F v (t : ℝ)) - (cN v₀ + F v₀ (t : ℝ)) =
      (cN v - cN v₀) + (F v (t : ℝ) - F v₀ (t : ℝ)) by abel]
    have := norm_add_le (cN v - cN v₀) (F v (t : ℝ) - F v₀ (t : ℝ)); have := hF_diff t t.2
    have := mul_div_cancel₀ ε (show 2 * T + 1 ≠ 0 by positivity); nlinarith [hη_pos]
  obtain ⟨u, hu_eq⟩ := exists_fixedPt_lipschitz_integral_ball ha.le hT
    (T⁻¹ * (‖y - x‖ + ‖∫ τ in (0 : ℝ)..T, extIcc T h τ‖ + T * (a * T)) + a * T)
    cN (fun v s ↦ ψ (J v s)) (fun v ↦ hψ_cont.comp (hJ_cont v)) (fun _ _ ↦ (hψ_norm _).le)
    (fun v ↦ by
      have hintF := norm_double_integral_le ha.le hT h0_mem
        (g := fun s ↦ ψ (J v s)) fun _ ↦ (hψ_norm _).le
      dsimp [cN]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      have := norm_sub_le (y - x + ∫ τ in (0 : ℝ)..T, extIcc T h τ) (∫ s in (0 : ℝ)..T, F v s)
      have := norm_add_le (y - x) (∫ τ in (0 : ℝ)..T, extIcc T h τ)
      have := mul_le_mul_of_nonneg_left
        (by linarith : ‖y - x + (∫ τ in (0 : ℝ)..T, extIcc T h τ) - ∫ s in (0 : ℝ)..T, F v s‖ ≤
          ‖y - x‖ + ‖∫ τ in (0 : ℝ)..T, extIcc T h τ‖ + T * (a * T)) (inv_nonneg.mpr hT.le)
      linarith)
    hTN_cont
  obtain ⟨hu_c1, hu_deriv⟩ := isC1Path_and_pathDeriv_of_eq_integral hT (cN u)
    (hψ_cont.comp (hJ_cont u)) hu_eq
  have hϕ_eq : ∀ t ∈ Set.Icc 0 T,
      (ϕ ∘ pathDeriv T u) t = x + ∫ τ in (0 : ℝ)..t, (extIcc T u τ - extIcc T h τ) :=
    fun t ht ↦ by simp only [Function.comp_apply, hu_deriv t ht, hϕψ, J]
  obtain ⟨hϕ_diff, hϕ_cont, hϕ_deriv⟩ := diff_and_derivWithin_of_eq_integral hT x
    ((continuous_extIcc hT.le u).sub (continuous_extIcc hT.le h)) hϕ_eq
  have hint_u : (∫ t in (0 : ℝ)..T, extIcc T u t) = y - x + ∫ τ in (0 : ℝ)..T, extIcc T h τ := by
    rw [intervalIntegral.integral_congr (a := 0) (b := T)
        (fun t ht ↦ hu_eq t (Set.uIcc_of_le hT.le ▸ ht)),
      intervalIntegral.integral_add intervalIntegrable_const ((hF_cont u).intervalIntegrable 0 T)]
    simp only [intervalIntegral.integral_const, sub_zero, cN, F]
    rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_add_cancel]
  have hu_sol : IsNeumannAuxSolution T a ϕ h x y u := by
    rw [isNeumannAuxSolution_def]
    refine ⟨hT, hu_c1, fun t ht ↦ by rw [hu_deriv t ht]; exact hψ_norm _, hϕ_diff, hϕ_cont,
      fun t ht ↦ by rw [hϕ_deriv t ht]; simp only [Pi.sub_apply]; abel,
      by simpa using hϕ_eq 0 h0_mem, ?_⟩
    have hT_eq := hϕ_eq T hT_mem; simp only [Function.comp_apply] at hT_eq
    rw [hT_eq, integral_extIcc_sub_eq hT u h 0 T, hint_u]; abel
  exact ⟨u, hu_sol, fun v hv ↦ prop_2_3_neumann_unique hϕ_mono hv hu_sol⟩

/-- **Proposition 2.3** (ii) (`\label{teu}`): under $(H_\Phi)$, the auxiliary Neumann problem
$(\mathcal{N}_{x, y})$ has a unique solution for every $x, y \in \mathbb{R}^N$. -/
theorem prop_2_3_neumann_existsUnique {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    ∃! u, IsNeumannAuxSolution T a ϕ h x y u :=
  remark_2_4_neumann_of_monotone_homeomorph hΦ.1 (phiHomeomorph hΦ) (phiHomeomorph_apply hΦ)
    (monotoneOn_ball_phi hΦ) hT h x y

/-! #### Variational Multiplier $c(v)$ for the Auxiliary Dirichlet Problem -/

private noncomputable def dirichletI {N : ℕ} (T : ℝ) (h v : PathSpace T N) (s : ℝ) : VecN N :=
  ∫ τ in (0 : ℝ)..s, (extIcc T v τ - extIcc T h τ)

private lemma intervalIntegrable_phiInv_dirichletI {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h v : PathSpace T N)
    (c : VecN N) (p q : ℝ) :
    IntervalIntegrable (fun s ↦ phiInv hΦ (c + dirichletI T h v s)) volume p q :=
  intervalIntegrable_phiInv_comp hΦ
    ((continuous_const (y := c)).add (continuous_integral_sub_extIcc hT v h 0)) p q

private lemma norm_dirichletI_le {N : ℕ} {T : ℝ} (hT : 0 < T) (h v : PathSpace T N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : ‖dirichletI T h v s‖ ≤ T * (‖v‖ + ‖h‖) :=
  norm_integral_sub_extIcc_le hT v h (Set.left_mem_Icc.mpr hT.le) hs

private lemma continuous_phiConj_of_isSingularPhiPotential {N : ℕ} {a : ℝ}
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) :
    Continuous (phiConj hΦ) := by
  rw [show phiConj hΦ = fun z ↦ ⟪z, phiInv hΦ z⟫_ℝ - Φ (phiInv hΦ z) from funext (phiConj_def hΦ)]
  exact (continuous_id.inner (continuous_phiInv hΦ)).sub
    (hΦ.2.2.2.2.1.comp_continuous (continuous_phiInv hΦ) (phiInv_mem_closedBall hΦ))

private noncomputable def dirichletG {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) (c : VecN N) : ℝ :=
  (∫ s in (0 : ℝ)..T, phiConj hΦ (c + dirichletI T h v s)) - ⟪c, y - x⟫_ℝ

private noncomputable def dirichletGradG {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) (c : VecN N) : VecN N :=
  (∫ s in (0 : ℝ)..T, phiInv hΦ (c + dirichletI T h v s)) - (y - x)

private lemma intervalIntegrable_phiConj_dirichletI {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h v : PathSpace T N)
    (c : VecN N) (p q : ℝ) :
    IntervalIntegrable (fun s ↦ phiConj hΦ (c + dirichletI T h v s)) volume p q :=
  ((continuous_phiConj_of_isSingularPhiPotential hΦ).comp
    ((continuous_const (y := c)).add
      (continuous_integral_sub_extIcc hT v h 0))).intervalIntegrable p q

private lemma inner_integral_const_right {N : ℕ} {T : ℝ} {f : ℝ → VecN N}
    (hf : IntervalIntegrable f volume 0 T) (k : VecN N) :
    (∫ s in (0 : ℝ)..T, ⟪f s, k⟫_ℝ) = ⟪∫ s in (0 : ℝ)..T, f s, k⟫_ℝ := by
  simp_rw [real_inner_comm k _]; exact (innerSL ℝ k).intervalIntegral_comp_comm hf

private lemma dirichlet_hasGradientAt {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) (c : VecN N) :
    HasGradientAt (dirichletG hΦ h x y v) (dirichletGradG hΦ h x y v c) c := by
  have hlin : HasGradientAt (fun c' : VecN N ↦ ⟪c', y - x⟫_ℝ) (y - x) c := by
    rw [hasGradientAt_iff_hasFDerivAt, show (fun c' : VecN N ↦ ⟪c', y - x⟫_ℝ) =
      fun c' ↦ (innerSL ℝ (y - x)) c' from funext fun c' ↦ real_inner_comm (y - x) c']
    exact (innerSL ℝ (y - x)).hasFDerivAt.congr_fderiv
      (by ext w; simp [InnerProductSpace.toDual_apply_apply])
  have hmain : HasGradientAt (fun c' : VecN N ↦
      ∫ s in (0 : ℝ)..T, phiConj hΦ (c' + dirichletI T h v s))
      (∫ s in (0 : ℝ)..T, phiInv hΦ (c + dirichletI T h v s)) c := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε; have hη_pos : 0 < ε / (T + 1) := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall (continuous_phiInv hΦ)
      (‖c‖ + 1 + T * (‖v‖ + ‖h‖)) hη_pos
    filter_upwards [Metric.ball_mem_nhds (0 : VecN N) (lt_min zero_lt_one hδ_pos)] with k hk
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hk
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) T,
        0 ≤ phiConj hΦ (c + k + dirichletI T h v s) - phiConj hΦ (c + dirichletI T h v s) -
          ⟪phiInv hΦ (c + dirichletI T h v s), k⟫_ℝ ∧
        phiConj hΦ (c + k + dirichletI T h v s) - phiConj hΦ (c + dirichletI T h v s) -
          ⟪phiInv hΦ (c + dirichletI T h v s), k⟫_ℝ ≤ (ε / (T + 1)) * ‖k‖ := fun s hs ↦ by
      have hlow := le_phiConj hΦ (c + k + dirichletI T h v s)
        (phiInv_mem_closedBall hΦ (c + dirichletI T h v s))
      have hhigh := le_phiConj hΦ (c + dirichletI T h v s)
        (phiInv_mem_closedBall hΦ (c + k + dirichletI T h v s))
      have hdef1 := phiConj_def hΦ (c + dirichletI T h v s)
      have hdef2 := phiConj_def hΦ (c + k + dirichletI T h v s)
      rw [show c + k + dirichletI T h v s = (c + dirichletI T h v s) + k by abel, inner_add_left]
        at hlow hhigh hdef2
      rw [← inner_add_left] at hhigh
      have hm : ∀ d : VecN N, ‖d‖ ≤ 1 → c + d + dirichletI T h v s ∈
          Metric.closedBall (0 : VecN N) (‖c‖ + 1 + T * (‖v‖ + ‖h‖)) := fun d hd ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_add_le (c + d) (dirichletI T h v s); have := norm_add_le c d
        have := norm_dirichletI_le hT h v hs; linarith
      have hψ_lt := hδ _ (hm k hk.1.le) _ (by simpa using hm 0 (by norm_num))
        (by simpa [add_sub_add_right_eq_sub] using hk.2)
      rw [show c + k + dirichletI T h v s = (c + dirichletI T h v s) + k by abel] at hψ_lt
      have hkin := (real_inner_le_norm k
        (phiInv hΦ (c + dirichletI T h v s + k) - phiInv hΦ (c + dirichletI T h v s))).trans
        (mul_le_mul_of_nonneg_left hψ_lt.le (norm_nonneg k))
      rw [inner_sub_right, real_inner_comm (phiInv hΦ (c + dirichletI T h v s)) k,
        mul_comm ‖k‖] at hkin
      rw [real_inner_comm (phiInv hΦ (c + dirichletI T h v s)) k] at hlow
      rw [show c + k + dirichletI T h v s = (c + dirichletI T h v s) + k by abel]
      exact ⟨by linarith, by linarith⟩
    have hi3 : IntervalIntegrable (fun s ↦ ⟪phiInv hΦ (c + dirichletI T h v s), k⟫_ℝ)
        volume 0 T :=
      (((continuous_phiInv hΦ).comp
        (continuous_const.add (continuous_integral_sub_extIcc hT v h 0))).inner
        continuous_const).intervalIntegrable 0 T
    rw [← inner_integral_const_right (intervalIntegrable_phiInv_dirichletI hΦ hT h v c 0 T) k,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_phiConj_dirichletI hΦ hT h v (c + k) 0 T)
        (intervalIntegrable_phiConj_dirichletI hΦ hT h v c 0 T), ← intervalIntegral.integral_sub
        ((intervalIntegrable_phiConj_dirichletI hΦ hT h v (c + k) 0 T).sub
          (intervalIntegrable_phiConj_dirichletI hΦ hT h v c 0 T)) hi3,
      Real.norm_of_nonneg (intervalIntegral.integral_nonneg hT.le fun s hs ↦ (hpt s hs).1)]
    have hle_rhs := intervalIntegral.integral_mono_on hT.le
      (((intervalIntegrable_phiConj_dirichletI hΦ hT h v (c + k) 0 T).sub
        (intervalIntegrable_phiConj_dirichletI hΦ hT h v c 0 T)).sub hi3)
      intervalIntegrable_const fun s hs ↦ (hpt s hs).2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_rhs
    have hdiv : T / (T + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [mul_nonneg hε.le (norm_nonneg k),
      show ((ε / (T + 1)) * ‖k‖) * T = (T / (T + 1)) * (ε * ‖k‖) by ring]
  rw [hasGradientAt_iff_hasFDerivAt] at hmain hlin ⊢
  exact (hmain.sub hlin).congr_fderiv (by ext w; simp [dirichletGradG, map_sub])

private lemma dirichlet_convex {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) (c₁ c₂ : VecN N) :
    dirichletG hΦ h x y v c₂ + ⟪dirichletGradG hΦ h x y v c₂, c₁ - c₂⟫_ℝ ≤
      dirichletG hΦ h x y v c₁ := by
  have hi_conj := intervalIntegrable_phiConj_dirichletI hΦ hT h v c₂ 0 T
  have hi_lin : IntervalIntegrable
      (fun s ↦ ⟪phiInv hΦ (c₂ + dirichletI T h v s), c₁ - c₂⟫_ℝ) volume 0 T :=
    (((continuous_phiInv hΦ).comp
      (continuous_const.add (continuous_integral_sub_extIcc hT v h 0))).inner
      continuous_const).intervalIntegrable 0 T
  have hint_mono := intervalIntegral.integral_mono_on hT.le (hi_conj.add hi_lin)
    (intervalIntegrable_phiConj_dirichletI hΦ hT h v c₁ 0 T) fun s _ ↦ by
      have hle := le_phiConj hΦ (c₁ + dirichletI T h v s)
        (phiInv_mem_closedBall hΦ (c₂ + dirichletI T h v s))
      have hadd : c₁ + dirichletI T h v s = (c₂ + dirichletI T h v s) + (c₁ - c₂) := by abel
      rw [hadd, inner_add_left,
        real_inner_comm (phiInv hΦ (c₂ + dirichletI T h v s)) (c₁ - c₂)] at hle
      rw [← hadd] at hle; rw [phiConj_def hΦ (c₂ + dirichletI T h v s)]; linarith
  rw [intervalIntegral.integral_add hi_conj hi_lin,
    inner_integral_const_right
      (intervalIntegrable_phiInv_dirichletI hΦ hT h v c₂ 0 T)] at hint_mono
  dsimp only [dirichletG, dirichletGradG]
  rw [inner_sub_left, real_inner_comm (c₁ - c₂) (y - x), inner_sub_left]; linarith

private lemma dirichlet_strictMono {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) {c₁ c₂ : VecN N} (hc : c₁ ≠ c₂) :
    0 < ⟪c₁ - c₂, dirichletGradG hΦ h x y v c₁ - dirichletGradG hΦ h x y v c₂⟫_ℝ := by
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 < ⟪c₁ - c₂, phiInv hΦ (c₁ + dirichletI T h v s) -
        phiInv hΦ (c₂ + dirichletI T h v s)⟫_ℝ := fun s _ ↦ by
    have hne : phiInv hΦ (c₁ + dirichletI T h v s) ≠ phiInv hΦ (c₂ + dirichletI T h v s) :=
      fun heq ↦ hc <| add_right_cancel <| by
        have := congrArg ϕ heq; rwa [apply_phiInv hΦ, apply_phiInv hΦ] at this
    have hsm := strictMono_phi hΦ (phiInv_mem_ball hΦ (c₁ + dirichletI T h v s))
      (phiInv_mem_ball hΦ (c₂ + dirichletI T h v s)) hne
    rw [apply_phiInv hΦ, apply_phiInv hΦ,
      show (c₁ + dirichletI T h v s) - (c₂ + dirichletI T h v s) = c₁ - c₂ by abel] at hsm
    exact hsm
  have hpos := intervalIntegral.integral_pos hT
    (continuous_const.inner (((continuous_phiInv hΦ).comp
      (continuous_const.add (continuous_integral_sub_extIcc hT v h 0))).sub
      ((continuous_phiInv hΦ).comp
        (continuous_const.add (continuous_integral_sub_extIcc hT v h 0))))).continuousOn
    (fun s hs ↦ (hpt s ⟨hs.1.le, hs.2⟩).le)
    ⟨0, Set.left_mem_Icc.mpr hT.le, hpt 0 (Set.left_mem_Icc.mpr hT.le)⟩
  change 0 < ∫ s in (0 : ℝ)..T, (innerSL ℝ (c₁ - c₂))
    (phiInv hΦ (c₁ + dirichletI T h v s) - phiInv hΦ (c₂ + dirichletI T h v s)) at hpos
  rw [(innerSL ℝ (c₁ - c₂)).intervalIntegral_comp_comm
      ((intervalIntegrable_phiInv_dirichletI hΦ hT h v c₁ 0 T).sub
        (intervalIntegrable_phiInv_dirichletI hΦ hT h v c₂ 0 T)),
    intervalIntegral.integral_sub (intervalIntegrable_phiInv_dirichletI hΦ hT h v c₁ 0 T)
      (intervalIntegrable_phiInv_dirichletI hΦ hT h v c₂ 0 T)] at hpos
  dsimp [dirichletGradG]; rwa [sub_sub_sub_cancel_right]

private lemma dirichlet_lower {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N)
    (v : PathSpace T N) (c : VecN N) :
    (T * a - ‖y - x‖) * ‖c‖ - T * a * (T * (‖v‖ + ‖h‖)) ≤ dirichletG hΦ h x y v c := by
  have hint := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
    (intervalIntegrable_phiConj_dirichletI hΦ hT h v c 0 T)
    (f := fun _ ↦ a * (‖c‖ - T * (‖v‖ + ‖h‖)))
    (g := fun s ↦ phiConj hΦ (c + dirichletI T h v s)) fun s hs ↦ by
      have h1 := mul_norm_le_phiConj hΦ (c + dirichletI T h v s)
      have htri := norm_add_le (c + dirichletI T h v s) (-dirichletI T h v s)
      rw [add_neg_cancel_right, norm_neg] at htri
      have := norm_dirichletI_le hT h v hs; nlinarith [hΦ.1]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, phiConj_def] at hint
  have := real_inner_le_norm c (y - x); dsimp [dirichletG]; nlinarith

private lemma dirichlet_existsUnique_crit {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) {x y : VecN N}
    (hyx : ‖y - x‖ < T * a) (v : PathSpace T N) :
    ∃! c : VecN N, dirichletGradG hΦ h x y v c = 0 := by
  have hδ₀_pos : 0 < T * a - ‖y - x‖ := sub_pos.mpr hyx
  let Rv : ℝ := max 0
    ((dirichletG hΦ h x y v 0 + T * a * (T * (‖v‖ + ‖h‖)) + 1) / (T * a - ‖y - x‖))
  obtain ⟨c₀, _, hc₀_min⟩ := (isCompact_closedBall (0 : VecN N) Rv).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_max_left _ _)⟩
    (continuous_iff_continuousAt.mpr fun c ↦
      (dirichlet_hasGradientAt hΦ hT h x y v c).continuousAt).continuousOn
  have hglobal : IsMinOn (dirichletG hΦ h x y v) Set.univ c₀ := fun c _ ↦ by
    by_cases hc : c ∈ Metric.closedBall (0 : VecN N) Rv
    · exact hc₀_min hc
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc
      have hmul := (div_lt_iff₀ hδ₀_pos).mp (lt_of_le_of_lt (le_max_right _ _) hc)
      rw [mul_comm ‖c‖] at hmul
      calc dirichletG hΦ h x y v c₀ ≤ dirichletG hΦ h x y v 0 :=
            hc₀_min (Metric.mem_closedBall_self (le_max_left _ _))
        _ ≤ (T * a - ‖y - x‖) * ‖c‖ - T * a * (T * (‖v‖ + ‖h‖)) := by linarith
        _ ≤ dirichletG hΦ h x y v c := dirichlet_lower hΦ hT h x y v c
  have hgr0 : dirichletGradG hΦ h x y v c₀ = 0 :=
    (InnerProductSpace.toDual ℝ (VecN N)).map_eq_zero_iff.mp
      (IsLocalMin.hasFDerivAt_eq_zero
        ((isMinOn_univ_iff.mpr fun c ↦ hglobal (Set.mem_univ c)).isLocalMin Filter.univ_mem)
        (hasGradientAt_iff_hasFDerivAt.mp (dirichlet_hasGradientAt hΦ hT h x y v c₀)))
  refine ⟨c₀, hgr0, fun c₁ hc₁ ↦ by_contra fun hne ↦ ?_⟩
  have hpos := dirichlet_strictMono hΦ hT h x y v hne
  rw [hc₁, hgr0, sub_self, inner_zero_right] at hpos; exact lt_irrefl 0 hpos

private noncomputable def dirichletCrit {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) {x y : VecN N}
    (hyx : ‖y - x‖ < T * a) (v : PathSpace T N) : VecN N :=
  (dirichlet_existsUnique_crit hΦ hT h hyx v).choose

private lemma dirichletCrit_spec {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) {x y : VecN N}
    (hyx : ‖y - x‖ < T * a) (v : PathSpace T N) :
    dirichletGradG hΦ h x y v (dirichletCrit hΦ hT h hyx v) = 0 :=
  (dirichlet_existsUnique_crit hΦ hT h hyx v).choose_spec.1

private lemma phiInv_dirichletI_pert_le {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {v v₀ : PathSpace T N} {c c₀ : VecN N} {M' δ η : ℝ}
    (hδ : ∀ x' ∈ Metric.closedBall (0 : VecN N) M', ∀ y' ∈ Metric.closedBall (0 : VecN N) M',
      ‖x' - y'‖ < δ → ‖phiInv hΦ x' - phiInv hΦ y'‖ < η)
    (hM' : ‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖) ≤ M')
    (hc : ‖c - c₀‖ < min 1 (δ / 2)) (hv : ‖v - v₀‖ < min 1 (δ / (2 * T + 1)))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖phiInv hΦ (c + dirichletI T h v s) - phiInv hΦ (c₀ + dirichletI T h v₀ s)‖ ≤ η := by
  rw [lt_min_iff] at hc hv; have hδ_pos : 0 < δ := by linarith [hc.2, norm_nonneg (c - c₀)]
  have hc_n : ‖c‖ ≤ ‖c₀‖ + 1 := norm_le_add_one_of_norm_sub_le hc.1.le
  have hv_n : ‖v‖ ≤ ‖v₀‖ + 1 := norm_le_add_one_of_norm_sub_le hv.1.le
  have hm1 : c + dirichletI T h v s ∈ Metric.closedBall (0 : VecN N) M' := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_add_le c (dirichletI T h v s); have := norm_dirichletI_le hT h v hs
    nlinarith [hT.le]
  have hm2 : c₀ + dirichletI T h v₀ s ∈ Metric.closedBall (0 : VecN N) M' := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_add_le c₀ (dirichletI T h v₀ s); have := norm_dirichletI_le hT h v₀ hs
    nlinarith [hT.le]
  have hId : ‖dirichletI T h v s - dirichletI T h v₀ s‖ < δ / 2 := by
    have : (δ / (2 * T + 1)) * (2 * T + 1) = δ := div_mul_cancel₀ δ (by positivity)
    exact lt_of_le_of_lt (norm_integral_extIcc_sub_diff_le hT h v v₀ hs)
      (by nlinarith [norm_nonneg (v - v₀), div_pos hδ_pos (show 0 < 2 * T + 1 by positivity)])
  have harg : ‖(c + dirichletI T h v s) - (c₀ + dirichletI T h v₀ s)‖ < δ := by
    rw [show (c + dirichletI T h v s) - (c₀ + dirichletI T h v₀ s) =
      (c - c₀) + (dirichletI T h v s - dirichletI T h v₀ s) by abel]
    linarith [norm_add_le (c - c₀) (dirichletI T h v s - dirichletI T h v₀ s), hc.2]
  exact (hδ _ hm1 _ hm2 harg).le

private lemma continuous_dirichletCrit {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) {x y : VecN N}
    (hyx : ‖y - x‖ < T * a) : Continuous (dirichletCrit hΦ hT h hyx) := by
  rw [continuous_iff_seqContinuous]; intro vs v₀ hvs
  have hδ₀_pos : 0 < T * a - ‖y - x‖ := sub_pos.mpr hyx
  obtain ⟨Mv, hMv_nonneg, hvs_bd⟩ := exists_norm_le_of_tendsto hvs
  obtain ⟨MC, hMC⟩ := (isCompact_closedBall (0 : VecN N) (T * (Mv + ‖h‖))).bddAbove_image
    (continuous_phiConj_of_isSingularPhiPotential hΦ).continuousOn
  let Rstar : ℝ := max 0 ((T * max MC 0 + T * a * (T * (Mv + ‖h‖))) / (T * a - ‖y - x‖))
  have hcD_bd : ∀ n : ℕ,
      dirichletCrit hΦ hT h hyx (vs n) ∈ Metric.closedBall (0 : VecN N) Rstar := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hG0 : dirichletG hΦ h x y (vs n) 0 ≤ T * max MC 0 := by
      have hint : (∫ s in (0 : ℝ)..T, phiConj hΦ (0 + dirichletI T h (vs n) s)) ≤
          ∫ _ in (0 : ℝ)..T, max MC 0 := by
        refine intervalIntegral.integral_mono_on hT.le
          (intervalIntegrable_phiConj_dirichletI hΦ hT h (vs n) 0 0 T)
          intervalIntegrable_const fun s hs ↦ ?_
        have hmem : 0 + dirichletI T h (vs n) s ∈
            Metric.closedBall (0 : VecN N) (T * (Mv + ‖h‖)) := by
          rw [zero_add, Metric.mem_closedBall, dist_zero_right]
          exact (norm_dirichletI_le hT h (vs n) hs).trans
            (mul_le_mul_of_nonneg_left (by linarith [hvs_bd n]) hT.le)
        exact (hMC ⟨_, hmem, rfl⟩).trans (le_max_left _ _)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, phiConj_def] at hint
      dsimp [dirichletG]; simp only [inner_zero_left, sub_zero]; linarith
    have hcv := dirichlet_convex hΦ hT h x y (vs n) 0 (dirichletCrit hΦ hT h hyx (vs n))
    rw [dirichletCrit_spec, inner_zero_left, add_zero] at hcv
    have hlow := dirichlet_lower hΦ hT h x y (vs n) (dirichletCrit hΦ hT h hyx (vs n))
    have hcub : T * a * (T * (‖vs n‖ + ‖h‖)) ≤ T * a * (T * (Mv + ‖h‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hvs_bd n]) hT.le)
        (mul_nonneg hT.le hΦ.1.le)
    exact ((le_div_iff₀ hδ₀_pos).mpr (by linarith)).trans (le_max_right _ _)
  refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
  obtain ⟨cstar, -, ψ_sub, hψ_mono, hc_conv⟩ :=
    (isCompact_closedBall (0 : VecN N) Rstar).tendsto_subseq fun k ↦ hcD_bd (φ k)
  have hvs_sub : Tendsto (fun k ↦ vs ((φ ∘ ψ_sub) k)) atTop (𝓝 v₀) :=
    hvs.comp (hφ_mono.comp hψ_mono.tendsto_atTop)
  have hgrad_lim : dirichletGradG hΦ h x y v₀ cstar = 0 := by
    have hcont_pair : Tendsto (fun k ↦
        ∫ s in (0 : ℝ)..T, phiInv hΦ (dirichletCrit hΦ hT h hyx (vs ((φ ∘ ψ_sub) k)) +
          dirichletI T h (vs ((φ ∘ ψ_sub) k)) s))
        atTop (𝓝 (∫ s in (0 : ℝ)..T, phiInv hΦ (cstar + dirichletI T h v₀ s))) := by
      rw [Metric.tendsto_atTop] at hc_conv hvs_sub ⊢; intro ε hε
      have hη_pos : 0 < ε / (T + 1) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall (continuous_phiInv hΦ)
        (‖cstar‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) hη_pos
      obtain ⟨K₁, hK₁⟩ := hc_conv (min 1 (δ / 2)) (lt_min zero_lt_one (half_pos hδ_pos))
      obtain ⟨K₂, hK₂⟩ := hvs_sub (min 1 (δ / (2 * T + 1)))
        (lt_min zero_lt_one (div_pos hδ_pos (by positivity)))
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk1 := hK₁ k (le_of_max_le_left hk); have hk2 := hK₂ k (le_of_max_le_right hk)
      rw [dist_eq_norm] at hk1 hk2 ⊢; rw [← intervalIntegral.integral_sub
        (intervalIntegrable_phiInv_dirichletI hΦ hT h _ _ 0 T)
        (intervalIntegrable_phiInv_dirichletI hΦ hT h v₀ cstar 0 T)]
      have hint : ‖∫ s in (0 : ℝ)..T,
          (phiInv hΦ (dirichletCrit hΦ hT h hyx (vs ((φ ∘ ψ_sub) k)) +
            dirichletI T h (vs ((φ ∘ ψ_sub) k)) s) -
            phiInv hΦ (cstar + dirichletI T h v₀ s))‖ ≤ T * (ε / (T + 1)) := by
        refine norm_integral_const_bound hη_pos.le (Set.left_mem_Icc.mpr hT.le)
          (Set.right_mem_Icc.mpr hT.le) fun s hs ↦ ?_
        rw [Set.uIoc_of_le hT.le] at hs
        exact phiInv_dirichletI_pert_le hΦ hT h hδ le_rfl hk1 hk2 ⟨hs.1.le, hs.2⟩
      exact hint.trans_lt
        (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T + 1 ≠ 0 by positivity)])
    have hsub_tend := hcont_pair.sub (tendsto_const_nhds (x := y - x))
    change Tendsto (fun k ↦ dirichletGradG hΦ h x y (vs ((φ ∘ ψ_sub) k))
      (dirichletCrit hΦ hT h hyx (vs ((φ ∘ ψ_sub) k)))) atTop
      (𝓝 (dirichletGradG hΦ h x y v₀ cstar)) at hsub_tend
    rw [show (fun k ↦ dirichletGradG hΦ h x y (vs ((φ ∘ ψ_sub) k))
        (dirichletCrit hΦ hT h hyx (vs ((φ ∘ ψ_sub) k)))) = fun _ ↦ 0 from
      funext fun k ↦ dirichletCrit_spec hΦ hT h hyx _] at hsub_tend
    exact tendsto_nhds_unique hsub_tend tendsto_const_nhds
  rw [← (dirichlet_existsUnique_crit hΦ hT h hyx v₀).unique
    hgrad_lim (dirichletCrit_spec hΦ hT h hyx v₀)]
  exact ⟨ψ_sub, hc_conv⟩

/-- **Proposition 2.3** (i) (`\label{teu}`, `\label{condex}`): under $(H_\Phi)$, the auxiliary
Dirichlet problem $(\mathcal{D}_{x, y})$ admits a solution if and only if $\|y - x\| < T a$. -/
theorem prop_2_3_dirichlet_iff {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    (∃ u, IsDirichletAuxSolution T a ϕ h x y u) ↔ ‖y - x‖ < T * a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hyx ↦ ?_⟩
  · rw [isDirichletAuxSolution_def] at hu; obtain ⟨_, hc1, hderiv, _, _, _, hx, hy⟩ := hu
    rw [← hx, ← hy]; exact norm_endRight_sub_endLeft_lt hT hc1 hderiv
  · let cD := dirichletCrit hΦ hT h hyx
    have hcD_cont : Continuous cD := continuous_dirichletCrit hΦ hT h hyx
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := Set.left_mem_Icc.mpr hT.le
    have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT.le
    have hTD_cont : Continuous fun v : PathSpace T N ↦ (⟨fun t : Set.Icc (0 : ℝ) T ↦
            x + ∫ s in (0 : ℝ)..(t : ℝ), phiInv hΦ (cD v + dirichletI T h v s),
          continuous_const.add ((intervalIntegral.continuous_primitive
            (fun p q ↦ intervalIntegrable_phiInv_dirichletI hΦ hT h v (cD v) p q) 0).comp
            continuous_subtype_val)⟩ : PathSpace T N) := by
      rw [Metric.continuous_iff]; intro v₀ ε hε
      have hη_pos : 0 < ε / (T + 1) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall (continuous_phiInv hΦ)
        (‖cD v₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) hη_pos
      obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuous_iff.mp hcD_cont v₀ (min 1 (δ / 2))
        (lt_min zero_lt_one (half_pos hδ_pos))
      refine ⟨min δc (min 1 (δ / (2 * T + 1))),
        lt_min hδc_pos (lt_min zero_lt_one (div_pos hδ_pos (by positivity))), fun v hv ↦ ?_⟩
      rw [dist_eq_norm] at hv ⊢
      have hcd_lt := hδc v (by rw [dist_eq_norm]; exact (lt_min_iff.mp hv).1)
      rw [dist_eq_norm] at hcd_lt; rw [ContinuousMap.norm_lt_iff _ hε]; intro t
      change ‖(x + ∫ s in (0 : ℝ)..(t : ℝ), phiInv hΦ (cD v + dirichletI T h v s)) -
        (x + ∫ s in (0 : ℝ)..(t : ℝ), phiInv hΦ (cD v₀ + dirichletI T h v₀ s))‖ < ε
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_phiInv_dirichletI hΦ hT h v (cD v) 0 t)
        (intervalIntegrable_phiInv_dirichletI hΦ hT h v₀ (cD v₀) 0 t)]
      have hint := norm_integral_const_bound hη_pos.le h0_mem t.2 fun s hs ↦ by
        rw [Set.uIoc_of_le t.2.1] at hs
        exact phiInv_dirichletI_pert_le hΦ hT h hδ le_rfl hcd_lt
          (lt_min_iff.mp hv).2 ⟨hs.1.le, hs.2.trans t.2.2⟩
      exact hint.trans_lt
        (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T + 1 ≠ 0 by positivity)])
    obtain ⟨u, hu_eq⟩ := exists_fixedPt_lipschitz_integral_ball hΦ.1.le hT (‖x‖ + a * T)
      (fun _ ↦ x) (fun v s ↦ phiInv hΦ (cD v + dirichletI T h v s))
      (fun v ↦ (continuous_phiInv hΦ).comp ((continuous_const (y := cD v)).add
        (continuous_integral_sub_extIcc hT v h 0)))
      (fun _ _ ↦ (norm_phiInv_lt hΦ _).le) (fun _ ↦ le_rfl) hTD_cont
    obtain ⟨hu_c1, hu_deriv⟩ := isC1Path_and_pathDeriv_of_eq_integral hT x
      ((continuous_phiInv hΦ).comp
        (continuous_const.add (continuous_integral_sub_extIcc hT u h 0))) hu_eq
    have hϕ_eq : ∀ t ∈ Set.Icc 0 T,
        (ϕ ∘ pathDeriv T u) t = cD u + ∫ τ in (0 : ℝ)..t, (extIcc T u τ - extIcc T h τ) :=
      fun t ht ↦ by simp only [Function.comp_apply, hu_deriv t ht, apply_phiInv hΦ]; rfl
    obtain ⟨hϕ_diff, hϕ_cont, hϕ_deriv⟩ := diff_and_derivWithin_of_eq_integral hT
      (cD u) ((continuous_extIcc hT.le u).sub (continuous_extIcc hT.le h)) hϕ_eq
    refine ⟨u, ?_⟩
    rw [isDirichletAuxSolution_def]
    refine ⟨hT, hu_c1, fun t ht ↦ by rw [hu_deriv t ht]; exact norm_phiInv_lt hΦ _,
      hϕ_diff, hϕ_cont, fun t ht ↦ by rw [hϕ_deriv t ht]; simp only [Pi.sub_apply]; abel,
      by rw [endLeft_def, ← extIcc_of_mem hT.le u h0_mem, hu_eq 0 h0_mem]; simp, ?_⟩
    rw [endRight_def, ← extIcc_of_mem hT.le u hT_mem, hu_eq T hT_mem]
    have hcD_u := dirichletCrit_spec hΦ hT h hyx u; dsimp [dirichletGradG] at hcD_u
    rw [sub_eq_zero.mp hcD_u, add_sub_cancel]

/-- Monotonicity of a scalar map $\phi : \mathbb{R}^1 \to \mathbb{R}^1$ on $B_a$ from strict
coordinate monotonicity on $(-a, a)$. -/
lemma monotoneOn_ball_of_scalar_increasing {a : ℝ} {ϕ : VecN 1 → VecN 1}
    (hϕ_inc : ∀ ⦃u v : VecN 1⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      u.ofLp 0 < v.ofLp 0 → (ϕ u).ofLp 0 < (ϕ v).ofLp 0)
    ⦃u v : VecN 1⦄ (hu : u ∈ Metric.ball 0 a) (hv : v ∈ Metric.ball 0 a) :
    0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ := by
  have hinner : ⟪ϕ u - ϕ v, u - v⟫_ℝ =
      ((ϕ u).ofLp 0 - (ϕ v).ofLp 0) * (u.ofLp 0 - v.ofLp 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]; ring
  rw [hinner]
  rcases lt_trichotomy (u.ofLp 0) (v.ofLp 0) with hlt | heq | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hϕ_inc hu hv hlt).le)
      (sub_nonpos.mpr hlt.le)
  · simp [heq]
  · exact mul_nonneg (sub_nonneg.mpr (hϕ_inc hv hu hgt).le) (sub_nonneg.mpr hgt.le)

private lemma norm_vecN1_eq_abs (w : VecN 1) : ‖w‖ = |w.ofLp 0| := by
  have hsq : ‖w‖ ^ 2 = |w.ofLp 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (abs_nonneg (w.ofLp 0)), hsq]

private lemma vecN1_eq_smul_single (w : VecN 1) :
    w = (w.ofLp 0) • (EuclideanSpace.single 0 1 : VecN 1) := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

/-- **Remark 2.4** (Scalar case $N = 1$, `\label{remark2}`, `main.tex` lines 241–243): when
$\phi : (-a, a) \to \mathbb{R}$ is an increasing homeomorphism (without requiring a potential
$\Phi$ or $\phi(0) = 0$), both statements (i) and (ii) of Proposition 2.3 hold:
$(\mathcal{D}_{x, y})$ is solvable if and only if $\|y - x\| < T a$ (with uniqueness), and
$(\mathcal{N}_{x, y})$ is uniquely solvable for every $x, y \in \mathbb{R}^1$. -/
theorem remark_2_4_scalar_increasing_homeomorph {T a : ℝ} (ha : 0 < a)
    {ϕ : VecN 1 → VecN 1} (e : Metric.ball (0 : VecN 1) a ≃ₜ VecN 1)
    (he : ∀ y : Metric.ball (0 : VecN 1) a, e y = ϕ y)
    (hϕ_inc : ∀ ⦃u v : VecN 1⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      u.ofLp 0 < v.ofLp 0 → (ϕ u).ofLp 0 < (ϕ v).ofLp 0)
    (hT : 0 < T) (h : PathSpace T 1) (x y : VecN 1) :
    (((∃ u, IsDirichletAuxSolution T a ϕ h x y u) ↔ ‖y - x‖ < T * a) ∧
      ∀ u₁ u₂, IsDirichletAuxSolution T a ϕ h x y u₁ →
        IsDirichletAuxSolution T a ϕ h x y u₂ → u₁ = u₂) ∧
      ∃! u, IsNeumannAuxSolution T a ϕ h x y u := by
  have hmono := monotoneOn_ball_of_scalar_increasing hϕ_inc
  refine ⟨⟨⟨fun ⟨u, hu⟩ ↦ ?_, fun hyx ↦ ?_⟩,
    fun u₁ u₂ ↦ prop_2_3_dirichlet_unique hmono⟩,
    remark_2_4_neumann_of_monotone_homeomorph ha e he hmono hT h x y⟩
  · rw [isDirichletAuxSolution_def] at hu; obtain ⟨_, hc1, hderiv, _, _, _, hx, hy⟩ := hu
    rw [← hx, ← hy]; exact norm_endRight_sub_endLeft_lt hT hc1 hderiv
  · let e₀ : VecN 1 := EuclideanSpace.single 0 1
    let p₀ : VecN 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let ψ : VecN 1 → VecN 1 := fun z ↦ (e.symm z : VecN 1)
    have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
    have he₀_norm : ‖e₀‖ = 1 := by rw [norm_vecN1_eq_abs, he₀_0, abs_one]
    have hψ_cont : Continuous ψ := continuous_subtype_val.comp e.symm.continuous
    have hψ_mem : ∀ z : VecN 1, ψ z ∈ Metric.ball 0 a := fun z ↦ (e.symm z).2
    have hψ_norm : ∀ z : VecN 1, ‖ψ z‖ < a := fun z ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hψ_mem z
    have hϕψ : ∀ z : VecN 1, ϕ (ψ z) = z := fun z ↦ by
      rw [← he (e.symm z), Homeomorph.apply_symm_apply]
    have hψϕ : ∀ {w : VecN 1} (hw : w ∈ Metric.ball 0 a), ψ (ϕ w) = w := fun {w} hw ↦ by
      have h1 : e.symm (e ⟨w, hw⟩) = ⟨w, hw⟩ := e.symm_apply_apply ⟨w, hw⟩
      rw [he ⟨w, hw⟩] at h1
      exact congrArg Subtype.val h1
    have hψ_inc : ∀ ⦃z₁ z₂ : VecN 1⦄, z₁.ofLp 0 < z₂.ofLp 0 → (ψ z₁).ofLp 0 < (ψ z₂).ofLp 0 :=
      fun z₁ z₂ hz ↦ by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have h1 := hϕ_inc (hψ_mem z₂) (hψ_mem z₁) hlt; rw [hϕψ, hϕψ] at h1; linarith
        · have hz_eq : ψ z₂ = ψ z₁ := by
            rw [vecN1_eq_smul_single (ψ z₂), vecN1_eq_smul_single (ψ z₁), heq]
          have h1 := congrArg (fun w : VecN 1 ↦ (ϕ w).ofLp 0) hz_eq
          dsimp only at h1; rw [hϕψ, hϕψ] at h1; linarith
    have hψ_mono : ∀ ⦃z₁ z₂ : VecN 1⦄, z₁.ofLp 0 ≤ z₂.ofLp 0 → (ψ z₁).ofLp 0 ≤ (ψ z₂).ofLp 0 :=
      fun z₁ z₂ hz ↦ by
        rcases lt_or_eq_of_le hz with hlt | heq
        · exact (hψ_inc hlt).le
        · rw [show z₁ = z₂ by rw [vecN1_eq_smul_single z₁, vecN1_eq_smul_single z₂, heq]]
    have hint_ψ : ∀ (v : PathSpace T 1) (c : VecN 1) (p q : ℝ),
        IntervalIntegrable (fun s ↦ ψ (c + dirichletI T h v s)) volume p q := fun v c p q ↦
      (hψ_cont.comp ((continuous_const (y := c)).add
        (continuous_integral_sub_extIcc hT v h 0))).intervalIntegrable p q
    let V : PathSpace T 1 → VecN 1 → VecN 1 := fun v c ↦
      (∫ s in (0 : ℝ)..T, ψ (c + dirichletI T h v s)) - (y - x)
    have hV_coord : ∀ (v : PathSpace T 1) (c : VecN 1), (V v c).ofLp 0 =
        (∫ s in (0 : ℝ)..T, (ψ (c + dirichletI T h v s)).ofLp 0) - (y - x).ofLp 0 := fun v c ↦ by
      change p₀ (∫ s in (0 : ℝ)..T, ψ (c + dirichletI T h v s)) - (y - x).ofLp 0 = _
      rw [← p₀.intervalIntegral_comp_comm (hint_ψ v c 0 T)]; rfl
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := Set.left_mem_Icc.mpr hT.le
    have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT.le
    have hpert_le : ∀ {v v₀ : PathSpace T 1} {c c₀ : VecN 1} {δ η : ℝ},
        (∀ p ∈ Metric.closedBall (0 : VecN 1) (‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)),
          ∀ q ∈ Metric.closedBall (0 : VecN 1) (‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)),
          ‖p - q‖ < δ → ‖ψ p - ψ q‖ < η) →
        ‖c - c₀‖ < min 1 (δ / 2) → ‖v - v₀‖ < min 1 (δ / (2 * T + 1)) →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
        ‖ψ (c + dirichletI T h v s) - ψ (c₀ + dirichletI T h v₀ s)‖ ≤ η :=
      fun {v v₀ c c₀ δ η} hδ hc hv {s} hs ↦ by
        rw [lt_min_iff] at hc hv
        have hcn : ‖c‖ ≤ ‖c₀‖ + 1 := norm_le_add_one_of_norm_sub_le hc.1.le
        have hvn : ‖v‖ ≤ ‖v₀‖ + 1 := norm_le_add_one_of_norm_sub_le hv.1.le
        have hm1 : c + dirichletI T h v s ∈
            Metric.closedBall (0 : VecN 1) (‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have := norm_add_le c (dirichletI T h v s); have := norm_dirichletI_le hT h v hs
          nlinarith [hT.le]
        have hm2 : c₀ + dirichletI T h v₀ s ∈
            Metric.closedBall (0 : VecN 1) (‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have := norm_add_le c₀ (dirichletI T h v₀ s); have := norm_dirichletI_le hT h v₀ hs
          nlinarith [hT.le]
        have hδ_pos : 0 < δ := by linarith [norm_nonneg (c - c₀), hc.2]
        have hId : ‖dirichletI T h v s - dirichletI T h v₀ s‖ < δ / 2 := by
          have : (δ / (2 * T + 1)) * (2 * T + 1) = δ := div_mul_cancel₀ δ (by positivity)
          exact lt_of_le_of_lt (norm_integral_extIcc_sub_diff_le hT h v v₀ hs)
            (by nlinarith [norm_nonneg (v - v₀), div_pos hδ_pos (show 0 < 2 * T + 1 by positivity)])
        have harg : ‖(c + dirichletI T h v s) - (c₀ + dirichletI T h v₀ s)‖ < δ := by
          rw [show (c + dirichletI T h v s) - (c₀ + dirichletI T h v₀ s) =
            (c - c₀) + (dirichletI T h v s - dirichletI T h v₀ s) by abel]
          linarith [norm_add_le (c - c₀) (dirichletI T h v s - dirichletI T h v₀ s), hc.2]
        exact (hδ _ hm1 _ hm2 harg).le
    have hV_cont : Continuous fun p : PathSpace T 1 × VecN 1 ↦ V p.1 p.2 := by
      refine Continuous.sub ?_ continuous_const
      rw [Metric.continuous_iff]; rintro ⟨v₀, c₀⟩ ε hε
      have hη_pos : 0 < ε / (T + 1) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall hψ_cont
        (‖c₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) hη_pos
      refine ⟨min (min 1 (δ / (2 * T + 1))) (min 1 (δ / 2)),
        lt_min (lt_min zero_lt_one (div_pos hδ_pos (by positivity)))
          (lt_min zero_lt_one (half_pos hδ_pos)), fun ⟨v, c⟩ hp ↦ ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hp
      have hv_lt : ‖v - v₀‖ < min 1 (δ / (2 * T + 1)) := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le hp.1 (min_le_left _ _)
      have hc_lt : ‖c - c₀‖ < min 1 (δ / 2) := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le hp.2 (min_le_right _ _)
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint_ψ v c 0 T) (hint_ψ v₀ c₀ 0 T)]
      have hint := norm_integral_const_bound hη_pos.le h0_mem hT_mem fun s hs ↦ by
        rw [Set.uIoc_of_le hT.le] at hs; exact hpert_le hδ hc_lt hv_lt ⟨hs.1.le, hs.2⟩
      exact hint.trans_lt (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T + 1 ≠ 0 by positivity)])
    let g : PathSpace T 1 → ℝ → ℝ := fun v r ↦ (V v (r • e₀)).ofLp 0
    have hg_cont : ∀ v : PathSpace T 1, Continuous (g v) := fun v ↦
      p₀.continuous.comp (hV_cont.comp (continuous_const.prodMk (continuous_id.smul
        continuous_const)))
    have hg_strictMono : ∀ v : PathSpace T 1, StrictMono (g v) := fun v r₁ r₂ hr ↦ by
      let f₁ : ℝ → ℝ := fun s ↦ (ψ (r₁ • e₀ + dirichletI T h v s)).ofLp 0
      let f₂ : ℝ → ℝ := fun s ↦ (ψ (r₂ • e₀ + dirichletI T h v s)).ofLp 0
      have hf₁_cont : Continuous f₁ := p₀.continuous.comp (hψ_cont.comp
        ((continuous_const (y := r₁ • e₀)).add (continuous_integral_sub_extIcc hT v h 0)))
      have hf₂_cont : Continuous f₂ := p₀.continuous.comp (hψ_cont.comp
        ((continuous_const (y := r₂ • e₀)).add (continuous_integral_sub_extIcc hT v h 0)))
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
        (hf₂_cont.sub hf₁_cont).continuousOn
      have hd_pos : 0 < f₂ s₀ - f₁ s₀ := sub_pos.mpr (hψ_inc (by
        simp [e₀, EuclideanSpace.single]; linarith))
      have hint_le : (∫ s in (0 : ℝ)..T, (f₁ s + (f₂ s₀ - f₁ s₀))) ≤ ∫ s in (0 : ℝ)..T, f₂ s :=
        intervalIntegral.integral_mono_on hT.le
          ((hf₁_cont.intervalIntegrable 0 T).add intervalIntegrable_const)
          (hf₂_cont.intervalIntegrable 0 T) fun s hs ↦ by
            have hmin : f₂ s₀ - f₁ s₀ ≤ f₂ s - f₁ s := hs₀_min hs
            linarith
      rw [intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 T)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      dsimp only [g]; rw [hV_coord, hV_coord]
      change (∫ s in (0 : ℝ)..T, f₁ s) - (y - x).ofLp 0 <
        (∫ s in (0 : ℝ)..T, f₂ s) - (y - x).ofLp 0
      nlinarith
    let a' : ℝ := (‖y - x‖ / T + a) / 2
    have ha'_pos : 0 < a' := by
      dsimp [a']; have := div_nonneg (norm_nonneg (y - x)) hT.le; linarith
    have ha'_lt : a' < a := by
      dsimp [a']; have := (div_lt_iff₀ hT).mpr (by linarith : ‖y - x‖ < a * T); linarith
    have hyx_lt_a' : ‖y - x‖ < T * a' := by
      dsimp [a']
      have : T * ((‖y - x‖ / T + a) / 2) = (‖y - x‖ + T * a) / 2 := by field_simp [hT.ne']
      linarith
    have hmem_pos : a' • e₀ ∈ Metric.ball (0 : VecN 1) a := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg ha'_pos.le]; exact ha'_lt
    have hmem_neg : (-a') • e₀ ∈ Metric.ball (0 : VecN 1) a := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos ha'_pos]; exact ha'_lt
    let zPos : ℝ := (ϕ (a' • e₀)).ofLp 0
    let zNeg : ℝ := (ϕ ((-a') • e₀)).ofLp 0
    have hz_lt : zNeg < zPos :=
      hϕ_inc hmem_neg hmem_pos (by simp [e₀, EuclideanSpace.single]; linarith)
    let rLo : ℝ → ℝ := fun M ↦ zNeg - T * (M + ‖h‖)
    let rHi : ℝ → ℝ := fun M ↦ zPos + T * (M + ‖h‖)
    have hbracket : ∀ (v : PathSpace T 1) {M : ℝ}, 0 ≤ M → ‖v‖ ≤ M →
        rLo M ≤ rHi M ∧ g v (rLo M) < 0 ∧ 0 < g v (rHi M) := fun v {M} hM hvM ↦ by
      have hTM_nn : 0 ≤ T * (M + ‖h‖) := mul_nonneg hT.le (by positivity)
      have hyx_abs : |(y - x).ofLp 0| < T * a' := by rwa [← norm_vecN1_eq_abs]
      refine ⟨by dsimp [rLo, rHi]; linarith, ?_, ?_⟩
      · have hle_int : (∫ s in (0 : ℝ)..T, (ψ ((rLo M) • e₀ + dirichletI T h v s)).ofLp 0) ≤
            ∫ _ in (0 : ℝ)..T, (-a') := by
          refine intervalIntegral.integral_mono_on hT.le
            ((p₀.continuous.comp (hψ_cont.comp ((continuous_const (y := (rLo M) • e₀)).add
              (continuous_integral_sub_extIcc hT v h 0)))).intervalIntegrable 0 T)
            intervalIntegrable_const fun s hs ↦ ?_
          have hIs : |(dirichletI T h v s).ofLp 0| ≤ T * (M + ‖h‖) := by
            rw [← norm_vecN1_eq_abs]
            exact (norm_dirichletI_le hT h v hs).trans
              (mul_le_mul_of_nonneg_left (by linarith) hT.le)
          have hcoord_le : ((rLo M) • e₀ + dirichletI T h v s).ofLp 0 ≤
              (ϕ ((-a') • e₀)).ofLp 0 := by
            change (rLo M) * e₀.ofLp 0 + (dirichletI T h v s).ofLp 0 ≤ zNeg
            rw [he₀_0, mul_one]; dsimp only [rLo]
            linarith [(abs_le.mp hIs).2]
          have hmono_s := hψ_mono hcoord_le
          rw [hψϕ hmem_neg] at hmono_s
          exact hmono_s.trans_eq (by change (-a') * e₀.ofLp 0 = -a'; rw [he₀_0, mul_one])
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
        dsimp only [g]; rw [hV_coord]; linarith [(abs_lt.mp hyx_abs).1]
      · have hge_int : (∫ _ in (0 : ℝ)..T, a') ≤
            ∫ s in (0 : ℝ)..T, (ψ ((rHi M) • e₀ + dirichletI T h v s)).ofLp 0 := by
          refine intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
            ((p₀.continuous.comp (hψ_cont.comp ((continuous_const (y := (rHi M) • e₀)).add
              (continuous_integral_sub_extIcc hT v h 0)))).intervalIntegrable 0 T) fun s hs ↦ ?_
          have hIs : |(dirichletI T h v s).ofLp 0| ≤ T * (M + ‖h‖) := by
            rw [← norm_vecN1_eq_abs]
            exact (norm_dirichletI_le hT h v hs).trans
              (mul_le_mul_of_nonneg_left (by linarith) hT.le)
          have hcoord_ge : (ϕ (a' • e₀)).ofLp 0 ≤
              ((rHi M) • e₀ + dirichletI T h v s).ofLp 0 := by
            change zPos ≤ (rHi M) * e₀.ofLp 0 + (dirichletI T h v s).ofLp 0
            rw [he₀_0, mul_one]; dsimp only [rHi]
            linarith [(abs_le.mp hIs).1]
          have hmono_s := hψ_mono hcoord_ge
          rw [hψϕ hmem_pos] at hmono_s
          exact (by change a' = a' * e₀.ofLp 0; rw [he₀_0, mul_one] :
            a' = (a' • e₀).ofLp 0).trans_le hmono_s
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge_int
        dsimp only [g]; rw [hV_coord]; linarith [(abs_lt.mp hyx_abs).2]
    have hex_unique : ∀ v : PathSpace T 1, ∃! r : ℝ, g v r = 0 := fun v ↦ by
      obtain ⟨hlo_hi, hg_lo, hg_hi⟩ := hbracket v (norm_nonneg v) le_rfl
      obtain ⟨r, -, hr0⟩ := intermediate_value_Icc hlo_hi (hg_cont v).continuousOn
        ⟨hg_lo.le, hg_hi.le⟩
      exact ⟨r, hr0, fun r' hr' ↦ (hg_strictMono v).injective (hr'.trans hr0.symm)⟩
    let rCrit : PathSpace T 1 → ℝ := fun v ↦ (hex_unique v).choose
    have hrCrit_spec : ∀ v : PathSpace T 1, g v (rCrit v) = 0 :=
      fun v ↦ (hex_unique v).choose_spec.1
    have hrCrit_cont : Continuous rCrit := by
      rw [continuous_iff_seqContinuous]; intro vs v₀ hvs
      obtain ⟨Mv, hMv_nn, hvs_bd⟩ := exists_norm_le_of_tendsto hvs
      have hr_mem : ∀ n : ℕ, rCrit (vs n) ∈ Set.Icc (rLo Mv) (rHi Mv) := fun n ↦ by
        obtain ⟨_, hlo, hhi⟩ := hbracket (vs n) hMv_nn (hvs_bd n)
        have h0 := hrCrit_spec (vs n)
        exact ⟨((hg_strictMono (vs n)).lt_iff_lt.mp (by linarith)).le,
          ((hg_strictMono (vs n)).lt_iff_lt.mp (by linarith)).le⟩
      refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
      obtain ⟨rstar, -, ψ_sub, hψ_mono_sub, hr_conv⟩ :=
        (isCompact_Icc (a := rLo Mv) (b := rHi Mv)).tendsto_subseq fun k ↦ hr_mem (φ k)
      have hvs_sub : Tendsto (fun k ↦ vs ((φ ∘ ψ_sub) k)) atTop (𝓝 v₀) :=
        hvs.comp (hφ_mono.comp hψ_mono_sub.tendsto_atTop)
      have hg_tend : Tendsto (fun k ↦ g (vs ((φ ∘ ψ_sub) k)) (rCrit (vs ((φ ∘ ψ_sub) k))))
          atTop (𝓝 (g v₀ rstar)) :=
        p₀.continuous.continuousAt.tendsto.comp
          (hV_cont.continuousAt.tendsto.comp
            (hvs_sub.prodMk_nhds (hr_conv.smul (tendsto_const_nhds (x := e₀)))))
      have hg_zero : g v₀ rstar = 0 := tendsto_nhds_unique hg_tend
        (by simpa only [hrCrit_spec] using (tendsto_const_nhds (x := (0 : ℝ))))
      have hrstar : rstar = rCrit v₀ := (hex_unique v₀).choose_spec.2 rstar hg_zero
      rw [hrstar] at hr_conv
      exact ⟨ψ_sub, hr_conv⟩
    let cD : PathSpace T 1 → VecN 1 := fun v ↦ (rCrit v) • e₀
    have hcD_cont : Continuous cD := hrCrit_cont.smul continuous_const
    have hcD_spec : ∀ v : PathSpace T 1, V v (cD v) = 0 := fun v ↦ by
      rw [vecN1_eq_smul_single (V v (cD v)), show (V v (cD v)).ofLp 0 = g v (rCrit v) from rfl,
        hrCrit_spec v, zero_smul]
    have hTD_cont : Continuous fun v : PathSpace T 1 ↦ (⟨fun t : Set.Icc (0 : ℝ) T ↦
            x + ∫ s in (0 : ℝ)..(t : ℝ), ψ (cD v + dirichletI T h v s),
          continuous_const.add ((intervalIntegral.continuous_primitive
            (fun p q ↦ hint_ψ v (cD v) p q) 0).comp continuous_subtype_val)⟩ : PathSpace T 1) := by
      rw [Metric.continuous_iff]; intro v₀ ε hε
      have hη_pos : 0 < ε / (T + 1) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall hψ_cont
        (‖cD v₀‖ + 1 + T * (‖v₀‖ + 1 + ‖h‖)) hη_pos
      obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuous_iff.mp hcD_cont v₀ (min 1 (δ / 2))
        (lt_min zero_lt_one (half_pos hδ_pos))
      refine ⟨min δc (min 1 (δ / (2 * T + 1))),
        lt_min hδc_pos (lt_min zero_lt_one (div_pos hδ_pos (by positivity))), fun v hv ↦ ?_⟩
      rw [dist_eq_norm] at hv ⊢
      have hcd_lt := hδc v (by rw [dist_eq_norm]; exact (lt_min_iff.mp hv).1)
      rw [dist_eq_norm] at hcd_lt; rw [ContinuousMap.norm_lt_iff _ hε]; intro t
      change ‖(x + ∫ s in (0 : ℝ)..(t : ℝ), ψ (cD v + dirichletI T h v s)) -
        (x + ∫ s in (0 : ℝ)..(t : ℝ), ψ (cD v₀ + dirichletI T h v₀ s))‖ < ε
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hint_ψ v (cD v) 0 t) (hint_ψ v₀ (cD v₀) 0 t)]
      have hint := norm_integral_const_bound hη_pos.le h0_mem t.2 fun s hs ↦ by
        rw [Set.uIoc_of_le t.2.1] at hs
        exact hpert_le hδ hcd_lt (lt_min_iff.mp hv).2 ⟨hs.1.le, hs.2.trans t.2.2⟩
      exact hint.trans_lt
        (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T + 1 ≠ 0 by positivity)])
    obtain ⟨u, hu_eq⟩ := exists_fixedPt_lipschitz_integral_ball ha.le hT (‖x‖ + a * T)
      (fun _ ↦ x) (fun v s ↦ ψ (cD v + dirichletI T h v s))
      (fun v ↦ hψ_cont.comp ((continuous_const (y := cD v)).add
        (continuous_integral_sub_extIcc hT v h 0)))
      (fun _ _ ↦ (hψ_norm _).le) (fun _ ↦ le_rfl) hTD_cont
    obtain ⟨hu_c1, hu_deriv⟩ := isC1Path_and_pathDeriv_of_eq_integral hT x
      (hψ_cont.comp (continuous_const.add (continuous_integral_sub_extIcc hT u h 0))) hu_eq
    have hϕ_eq : ∀ t ∈ Set.Icc 0 T,
        (ϕ ∘ pathDeriv T u) t = cD u + ∫ τ in (0 : ℝ)..t, (extIcc T u τ - extIcc T h τ) :=
      fun t ht ↦ by simp only [Function.comp_apply, hu_deriv t ht, hϕψ]; rfl
    obtain ⟨hϕ_diff, hϕ_cont, hϕ_deriv⟩ := diff_and_derivWithin_of_eq_integral hT
      (cD u) ((continuous_extIcc hT.le u).sub (continuous_extIcc hT.le h)) hϕ_eq
    refine ⟨u, ?_⟩
    rw [isDirichletAuxSolution_def]
    refine ⟨hT, hu_c1, fun t ht ↦ by rw [hu_deriv t ht]; exact hψ_norm _,
      hϕ_diff, hϕ_cont, fun t ht ↦ by rw [hϕ_deriv t ht]; simp only [Pi.sub_apply]; abel,
      by rw [endLeft_def, ← extIcc_of_mem hT.le u h0_mem, hu_eq 0 h0_mem]; simp, ?_⟩
    rw [endRight_def, ← extIcc_of_mem hT.le u hT_mem, hu_eq T hT_mem]
    have hcD_u := hcD_spec u; dsimp only [V] at hcD_u
    rw [sub_eq_zero.mp hcD_u, add_sub_cancel]

end Papers.arxiv_2406_09090
