module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09869.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2.2 Lipschitz Characterization at Infinity (`pro52`) for `arXiv:2405.09869`

Formalizes the Lipschitz characterization at infinity (`pro52`, `main.tex:267-269`) of Nguyen Van
Tuyen, Kwan Deok Bae, and Do Sang Kim, *"Optimality conditions at infinity for nonsmooth minimax
programming"* (`arXiv:2405.09869`): a lower semicontinuous function `f : H → ℝ` on a nontrivial
finite-dimensional inner product space is Lipschitz at infinity if and only if its singular
subdifferential at infinity vanishes (`∂^∞ f(∞) = {0}`), and in this case `∂f(∞)` is nonempty
and compact.

## Main declarations

- `Papers.arxiv_2405_09869.prop52_lipschitzAtInfinity_iff`.
- `Papers.arxiv_2405_09869.prop52_nonempty_compact`.

## Source correspondence

- `main.tex:267-269`:
  `prop52_lipschitzAtInfinity_iff`, `prop52_nonempty_compact`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

section LipschitzAtInfinityCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lsc_coe_ereal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun z ↦ (f z : EReal)) := by
  intro x a ha
  cases a with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha not_top_lt
  | coe r =>
    have har : r < f x := EReal.coe_lt_coe_iff.1 ha
    filter_upwards [hf x r har] with z hz
    exact EReal.coe_lt_coe_iff.2 hz

private lemma local_lipschitz_of_bounded_subdiff [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : LowerSemicontinuous f) {x₀ : H} {L₀ r : ℝ} (hL₀ : 0 ≤ L₀) (hr : 0 < r)
    (hbdd : ∀ z ∈ Metric.ball x₀ r,
      ∀ d ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z, ‖d‖ ≤ L₀) :
    ∀ x₁ ∈ Metric.ball x₀ (r / 4), ∀ x₂ ∈ Metric.ball x₀ (r / 4),
      |f x₁ - f x₂| ≤ L₀ * ‖x₁ - x₂‖ := by
  have half_lip : ∀ x₁ ∈ Metric.ball x₀ (r / 4), ∀ x₂ ∈ Metric.ball x₀ (r / 4),
      f x₁ - f x₂ ≤ L₀ * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    by_contra hgt
    push Not at hgt
    have hne : x₁ ≠ x₂ := by
      rintro rfl
      simp at hgt
    let d₀ : ℝ := ‖x₁ - x₂‖
    have hd₀ : 0 < d₀ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let M : ℝ := (L₀ + (f x₁ - f x₂) / d₀) / 2
    have hM_gt : L₀ < M := by
      have hdiv : L₀ < (f x₁ - f x₂) / d₀ := (lt_div_iff₀ hd₀).2 hgt
      dsimp [M]
      linarith
    have hM_pos : 0 < M := lt_of_le_of_lt hL₀ hM_gt
    have hMd_lt : M * d₀ < f x₁ - f x₂ := by
      have hdiv : M < (f x₁ - f x₂) / d₀ := by
        have h1 : L₀ < (f x₁ - f x₂) / d₀ := (lt_div_iff₀ hd₀).2 hgt
        dsimp [M]
        linarith
      exact (lt_div_iff₀ hd₀).1 hdiv
    let v : H := (M * d₀⁻¹) • (x₁ - x₂)
    have hv_norm : ‖v‖ = M := by
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hd₀.ne',
        mul_one]
    have hv_inner : ⟪v, x₁ - x₂⟫_ℝ = M * d₀ := by
      dsimp [v]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (M * d₀⁻¹) * d₀ ^ 2 = M * d₀
      field_simp [hd₀.ne']
    let g : H → ℝ := fun u ↦ f u - ⟪v, u - x₂⟫_ℝ
    have hg_lsc : LowerSemicontinuous g := by
      have hlin : Continuous fun u : H ↦ -⟪v, u - x₂⟫_ℝ :=
        ((innerSL ℝ v).continuous.comp (continuous_id.sub continuous_const)).neg
      simpa [g, sub_eq_add_neg] using hf.add hlin.lowerSemicontinuous
    have hgx_lt : g x₂ < g x₁ := by
      dsimp [g]
      rw [sub_self, inner_zero_right, sub_zero, hv_inner]
      linarith
    let S : Set H := segment ℝ x₁ x₂
    have hS_ne : S.Nonempty := ⟨x₁, left_mem_segment ℝ x₁ x₂⟩
    have hS_cl : IsClosed S := by
      rw [show S = segment ℝ x₁ x₂ from rfl, segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have hS_conv : Convex ℝ S := convex_segment x₁ x₂
    have hS_ball : S ⊆ Metric.ball x₀ (r / 4) :=
      (convex_ball x₀ (r / 4)).segment_subset hx₁ hx₂
    let K : Set H := Metric.closedBall x₀ (r / 2)
    have hK_ne : K.Nonempty :=
      ⟨x₂, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₂)⟩
    have hK_cpt : IsCompact K := isCompact_closedBall x₀ (r / 2)
    have hx₂_in_K : x₂ ∈ K :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₂)
    obtain ⟨z₀, _, hz₀_min⟩ :=
      (hg_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_cpt
    let φ : ℕ → H → ℝ := fun k u ↦
      g u + 2 * ((k : ℝ) + 1) * VariationalAnalysis.halfInfDistSq S u
    have hφ_lsc : ∀ k : ℕ, LowerSemicontinuous (φ k) := fun k ↦
      hg_lsc.add (continuous_const.mul
        (continuous_const.mul ((Metric.continuous_infDist_pt S).pow 2))).lowerSemicontinuous
    have hex_min : ∀ k : ℕ, ∃ u ∈ K, IsMinOn (φ k) K u := fun k ↦
      ((hφ_lsc k).lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_cpt
    choose u huK hu_min using hex_min
    have hφ_le_x₂ : ∀ k : ℕ, φ k (u k) ≤ g x₂ := fun k ↦ by
      have h1 := hu_min k hx₂_in_K
      have h2 : VariationalAnalysis.halfInfDistSq S x₂ = 0 :=
        VariationalAnalysis.halfInfDistSq_of_mem (right_mem_segment ℝ x₁ x₂)
      simpa [φ, h2] using h1
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist (u k) S) atTop (𝓝 0) := by
      have hsq_le : ∀ k : ℕ,
          Metric.infDist (u k) S ^ 2 ≤ (g x₂ - g z₀) / ((k : ℝ) + 1) := fun k ↦ by
        have h1 : g z₀ ≤ g (u k) := hz₀_min (huK k)
        have h2 := hφ_le_x₂ k
        dsimp [φ] at h2
        rw [VariationalAnalysis.halfInfDistSq_def] at h2
        have h3 : ((k : ℝ) + 1) * Metric.infDist (u k) S ^ 2 ≤ g x₂ - g z₀ := by linarith
        exact (le_div_iff₀' (by positivity : 0 < (k : ℝ) + 1)).2 h3
      have hsq_lim : Tendsto (fun k ↦ Metric.infDist (u k) S ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le ?_
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := g x₂ - g z₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have hsqrt := hsq_lim.sqrt
      simpa [Real.sqrt_sq Metric.infDist_nonneg] using hsqrt
    obtain ⟨uBar, _, ψ, hψ_mono, hu_lim⟩ := hK_cpt.tendsto_subseq huK
    have huBar_S : uBar ∈ S := by
      have hdist0 : Metric.infDist uBar S = 0 := tendsto_nhds_unique
        ((Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hu_lim)
        (hinf_lim.comp hψ_mono.tendsto_atTop)
      exact (hS_cl.mem_iff_infDist_zero hS_ne).2 hdist0
    have huBar_ball : uBar ∈ Metric.ball x₀ (r / 4) := hS_ball huBar_S
    have hguBar_le : g uBar ≤ g x₂ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually (hg_lsc uBar (g x₂) hlt))
      have h1 : g x₂ < g (u (ψ N)) := hN N le_rfl
      have h2 : g (u (ψ N)) ≤ g x₂ := by
        have h3 := hφ_le_x₂ (ψ N)
        dsimp [φ] at h3
        have hnn :
            0 ≤ 2 * (((ψ N : ℕ) : ℝ) + 1) * VariationalAnalysis.halfInfDistSq S (u (ψ N)) :=
          mul_nonneg (by positivity) (VariationalAnalysis.halfInfDistSq_nonneg S _)
        linarith
      linarith
    have huBar_ne : uBar ≠ x₁ := fun h ↦ by rw [h] at hguBar_le; linarith
    have hunp : ∀ w : H, w ∈ Metric.unpSet S := fun w ↦ by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_cl hS_conv]; trivial
    let p : ℕ → H := fun n ↦ Metric.nearestPointProj S (u (ψ n))
    have hp_lim : Tendsto p atTop (𝓝 uBar) := by
      have hdist_lim : Tendsto (fun n ↦ dist (p n) uBar) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun n ↦ Metric.infDist (u (ψ n)) S + dist (u (ψ n)) uBar)
          (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
        · calc dist (p n) uBar ≤ dist (p n) (u (ψ n)) + dist (u (ψ n)) uBar :=
                dist_triangle _ _ _
            _ = Metric.infDist (u (ψ n)) S + dist (u (ψ n)) uBar := by
                rw [dist_comm (p n) (u (ψ n)), Metric.dist_nearestPointProj_of_mem_unpSet (hunp _)]
        · simpa using (hinf_lim.comp hψ_mono.tendsto_atTop).add
            (tendsto_iff_dist_tendsto_zero.1 hu_lim)
      exact tendsto_iff_dist_tendsto_zero.2 hdist_lim
    have hball_nhds : Metric.ball x₀ (r / 2) ∈ 𝓝 uBar :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) huBar_ball)
    have hne_nhds : ({x₁}ᶜ : Set H) ∈ 𝓝 uBar := isOpen_compl_singleton.mem_nhds huBar_ne
    obtain ⟨n, hn_ball, hn_ne⟩ :=
      ((hu_lim.eventually hball_nhds).and (hp_lim.eventually hne_nhds)).exists
    let y : H := u (ψ n)
    let py : H := p n
    let c : ℝ := 2 * (((ψ n : ℕ) : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hpy_S : py ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet (hunp y)
    have hpy_ne : py ≠ x₁ := hn_ne
    have hseg : ∃ b : ℝ, 0 < b ∧ x₁ - py = b • (x₁ - x₂) := by
      obtain ⟨a, b, _, hb, hab, hcomb⟩ := hpy_S
      have hb_ne : b ≠ 0 := by
        intro hb0
        have ha1 : a = 1 := by linarith
        apply hpy_ne
        rw [← hcomb, ha1, hb0, one_smul, zero_smul, add_zero]
      refine ⟨b, lt_of_le_of_ne hb (Ne.symm hb_ne), ?_⟩
      have h1a : 1 - a = b := by linarith
      calc x₁ - py = x₁ - (a • x₁ + b • x₂) := by rw [hcomb]
        _ = (1 - a) • x₁ - b • x₂ := by rw [sub_smul, one_smul]; abel
        _ = b • (x₁ - x₂) := by rw [h1a, smul_sub]
    obtain ⟨b, hb_pos, hseg_eq⟩ := hseg
    have hnor : ⟪y - py, x₁ - py⟫_ℝ ≤ 0 :=
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hS_ne hS_cl hS_conv y).2 x₁ (left_mem_segment ℝ x₁ x₂)
    have hxy_le : ⟪y - py, x₁ - x₂⟫_ℝ ≤ 0 := by
      rw [hseg_eq, inner_smul_right] at hnor
      exact nonpos_of_mul_nonpos_right hnor hb_pos
    have hv_le : ⟪v, y - py⟫_ℝ ≤ 0 := by
      dsimp [v]
      rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hxy_le
    let hfun : H → ℝ := fun z ↦ -⟪v, z - x₂⟫_ℝ + c * VariationalAnalysis.halfInfDistSq S z
    have hlin_fderiv : HasFDerivAt (fun z ↦ -⟪v, z - x₂⟫_ℝ) (innerSL ℝ (-v)) y := by
      have h1 : HasFDerivAt (fun z ↦ ⟪v, z - x₂⟫_ℝ) (innerSL ℝ v) y := by
        simpa [Function.comp_def, ContinuousLinearMap.comp_id] using
          (innerSL ℝ v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₂)
      exact h1.neg.congr_fderiv (by ext w; simp)
    have hdist_fderiv : HasFDerivAt (fun z ↦ c * VariationalAnalysis.halfInfDistSq S z)
        (innerSL ℝ (c • (y - py))) y := by
      have h1 := (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
        hS_ne hS_cl hS_conv y).hasFDerivAt.const_mul c
      have h2 : c • (InnerProductSpace.toDual ℝ H) (y - Metric.nearestPointProj S y) =
          innerSL ℝ (c • (y - py)) := by
        ext w
        dsimp [py, p, y]
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
          smul_eq_mul, real_inner_smul_left, inner_sub_left]
      exact h1.congr_fderiv h2
    have hh_fderiv : HasFDerivAt hfun (innerSL ℝ (-v + c • (y - py))) y := by
      have h2 : innerSL ℝ (-v) + innerSL ℝ (c • (y - py)) = innerSL ℝ (-v + c • (y - py)) := by
        ext w; simp
      exact (hlin_fderiv.add hdist_fderiv).congr_fderiv h2
    have hloc_min : IsLocalMin (fun z ↦ (f z : EReal) + (hfun z : EReal)) y := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Metric.isOpen_ball.mem_nhds hn_ball] with z hz
      have h1 : φ (ψ n) y ≤ φ (ψ n) z := hu_min (ψ n) (Metric.ball_subset_closedBall hz)
      have h2 : f y + hfun y ≤ f z + hfun z := by
        simpa [φ, g, hfun, c, y, sub_eq_add_neg, add_assoc] using h1
      simpa [EReal.coe_add] using EReal.coe_le_coe_iff.2 h2
    have h0_fre := (@lemma22_fermatRule H _ _ (fun z ↦ (f z : EReal) + (hfun z : EReal)) y
      (by simp [← EReal.coe_add]) (by simp [← EReal.coe_add]) hloc_min).1
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero,
      VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hh_fderiv] at h0_fre
    have hd_fre : v - c • (y - py) ∈
        VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) y := by
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
      have heq : innerSL ℝ (v - c • (y - py)) = 0 - innerSL ℝ (-v + c • (y - py)) := by
        ext w
        simp
        ring
      rwa [heq]
    have hd_lim : v - c • (y - py) ∈
        VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) y :=
      VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ hd_fre
    have hd_norm_le := hbdd y (Metric.ball_subset_ball (by linarith) hn_ball) _ hd_lim
    have hd_norm_ge : M ≤ ‖v - c • (y - py)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sub_sq_real, hv_norm, real_inner_smul_right]
      nlinarith [sq_nonneg ‖c • (y - py)‖]
    linarith
  intro x₁ hx₁ x₂ hx₂
  exact abs_sub_le_iff.2 ⟨half_lip x₁ hx₁ x₂ hx₂,
    by rw [norm_sub_rev]; exact half_lip x₂ hx₂ x₁ hx₁⟩

private lemma exists_unit_mem_orthogonal_of_two_le_finrank [FiniteDimensional ℝ H]
    (hdim : 2 ≤ Module.finrank ℝ H) (w : H) :
    ∃ e : H, ‖e‖ = 1 ∧ ⟪e, w⟫_ℝ = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w})
  have hle1 : Module.finrank ℝ (Submodule.span ℝ {w}) ≤ 1 :=
    (finrank_span_le_card ({w} : Set H)).trans (by simp)
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ {w})ᗮ := by omega
  have hne_bot : (Submodule.span ℝ {w})ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu_pos.ne'], ?_⟩
  rw [real_inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_singleton w)) hu_mem, mul_zero]

private lemma lipschitz_nonneg_inner_of_bounded_subdiff [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : LowerSemicontinuous f) {L₀ R₀ : ℝ} (hL₀ : 0 ≤ L₀) (hR₀ : 0 < R₀)
    (hbdd : ∀ z : H, R₀ < ‖z‖ →
      ∀ d ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z, ‖d‖ ≤ L₀) :
    let R : ℝ := 2 * (R₀ + 1)
    ∀ x y : H, R < ‖x‖ → R < ‖y‖ → 0 ≤ ⟪x, y⟫_ℝ → |f x - f y| ≤ L₀ * ‖x - y‖ := by
  intro R x y hx hy hxy_inner
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hseg_norm : ∀ z ∈ segment ℝ x y, R₀ < ‖z‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hsq : R₀ ^ 2 < ‖a • x + b • y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      have hx2 : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hx
      have hy2 : R ^ 2 < ‖y‖ ^ 2 := sq_lt_sq' (by linarith) hy
      have hterm1 : (a * ‖x‖) ^ 2 + (b * ‖y‖) ^ 2 ≥ (a ^ 2 + b ^ 2) * R ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      have hterm2 : 0 ≤ 2 * (a * (b * ⟪x, y⟫_ℝ)) := by positivity
      have hab_sq : (1 / 2 : ℝ) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hR_half : R₀ ^ 2 < (1 / 2 : ℝ) * R ^ 2 := by
        dsimp [R]; nlinarith
      nlinarith
    exact lt_of_not_ge fun hle ↦
      hsq.not_ge (sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hle)
  have hloc : ∀ z ∈ segment ℝ x y, VariationalAnalysis.IsLocallyLipschitzAt f z := fun z hz ↦ by
    have hz_gt := hseg_norm z hz
    have hball := local_lipschitz_of_bounded_subdiff hf hL₀ (sub_pos.2 hz_gt)
      (fun u hu ↦ hbdd u (by
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have htri : ‖z‖ ≤ ‖u‖ + ‖u - z‖ := by
          calc ‖z‖ = ‖u - (u - z)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖u‖ + ‖u - z‖ := norm_sub_le _ _
        linarith))
    exact ⟨L₀, hL₀, Metric.ball z ((‖z‖ - R₀) / 4),
      Metric.ball_mem_nhds z (by linarith), hball⟩
  obtain ⟨z, hz_open, g, hg_clarke, hdiff⟩ :=
    VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq hne hloc
  have hz_seg := openSegment_subset_segment ℝ x y hz_open
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hloc z hz_seg)]
    at hg_clarke
  have hg_norm : ‖g‖ ≤ L₀ := by
    have hsub : convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z) ⊆
        Metric.closedBall (0 : H) L₀ :=
      convexHull_min (fun d hd ↦ by
        rw [mem_closedBall_zero_iff]
        exact hbdd z (hseg_norm z hz_seg) d hd) (convex_closedBall (0 : H) L₀)
    simpa [mem_closedBall_zero_iff] using hsub hg_clarke
  calc |f x - f y| = |f y - f x| := abs_sub_comm _ _
    _ = |⟪g, y - x⟫_ℝ| := by rw [hdiff]
    _ ≤ ‖g‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    _ = ‖g‖ * ‖x - y‖ := by rw [norm_sub_rev]
    _ ≤ L₀ * ‖x - y‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)

/-- **Lipschitz at infinity characterization** (`pro52`, `main.tex:268`): for a lower
semicontinuous function `f : H → ℝ` on a nontrivial finite-dimensional inner product space,
`f` is Lipschitz at infinity iff `∂^∞ f(∞) = {0}`. -/
theorem prop52_lipschitzAtInfinity_iff [FiniteDimensional ℝ H] [Nontrivial H]
    {f : H → ℝ} (hf : LowerSemicontinuous f) :
    VariationalAnalysis.IsLipschitzAtInfinity f ↔
      VariationalAnalysis.horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0} := by
  constructor
  · exact
      VariationalAnalysis.horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity
  · intro hhor
    have hsub_bdd : ∃ L₀ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ z : H, R₀ < ‖z‖ →
        ∀ d ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z, ‖d‖ ≤ L₀ := by
      by_contra hno
      push Not at hno
      have hex : ∀ k : ℕ, ∃ z : H, (k : ℝ) + 1 < ‖z‖ ∧
          ∃ d ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z,
            (k : ℝ) + 1 < ‖d‖ := by
        intro k
        obtain ⟨z, hzn, d, hd, hdn⟩ :=
          hno ((k : ℝ) + 1) (by positivity) ((k : ℝ) + 1) (by positivity)
        exact ⟨z, hzn, d, hd, hdn⟩
      choose z hz d hd hdn using hex
      let r : ℕ → ℝ := fun k ↦ ‖d k‖⁻¹
      let e : ℕ → H := fun k ↦ r k • d k
      have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦
        inv_pos.2 (lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hdn k))
      have hr_lim : Tendsto r atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ (hr_pos k).le) (fun k ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [one_div]
        exact inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hdn k).le
      have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (hr_pos k).le,
          inv_mul_cancel₀ (lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hdn k)).ne']
      obtain ⟨e₀, he₀_sphere, φ, hφ_mono, he_lim⟩ :=
        (isCompact_sphere (0 : H) 1).tendsto_subseq he_sphere
      have hz_inf : Tendsto (fun k ↦ ‖z (φ k)‖) atTop atTop :=
        (tendsto_atTop_mono (fun k ↦ (hz k).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
      have he₀_mem : e₀ ∈ VariationalAnalysis.horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) :=
        (VariationalAnalysis.mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff
          (lsc_coe_ereal hf) (fun _ ↦ EReal.coe_ne_bot _)).2
          ⟨z ∘ φ, d ∘ φ, r ∘ φ, fun k ↦ hr_pos (φ k), hr_lim.comp hφ_mono.tendsto_atTop,
            fun k ↦ hd (φ k), hz_inf, he_lim⟩
      rw [hhor, mem_singleton_iff] at he₀_mem
      rw [mem_sphere_zero_iff_norm, he₀_mem, norm_zero] at he₀_sphere
      norm_num at he₀_sphere
    obtain ⟨L₀, hL₀, R₀, hR₀, hbdd⟩ := hsub_bdd
    let R : ℝ := 2 * (R₀ + 1)
    have hR : 0 < R := by positivity
    have hhalf := lipschitz_nonneg_inner_of_bounded_subdiff hf hL₀.le hR₀ hbdd
    by_cases hdim : 2 ≤ Module.finrank ℝ H
    · refine ⟨6 * L₀, by positivity, R, hR, fun x y hx hy ↦ ?_⟩
      by_cases hinner : 0 ≤ ⟪x, y⟫_ℝ
      · exact (hhalf x y hx hy hinner).trans (by nlinarith [norm_nonneg (x - y)])
      · push Not at hinner
        obtain ⟨e₀, he₀_norm, he₀_orth⟩ :=
          exists_unit_mem_orthogonal_of_two_le_finrank hdim (x - y)
        let e : H := if 0 ≤ ⟪e₀, x⟫_ℝ then e₀ else -e₀
        have he_norm : ‖e‖ = 1 := by dsimp [e]; split_ifs <;> simp [he₀_norm]
        have he_orth : ⟪e, x⟫_ℝ = ⟪e, y⟫_ℝ := by
          have hsub : ⟪e, x - y⟫_ℝ = 0 := by
            dsimp [e]; split_ifs <;> simp [he₀_orth]
          rw [inner_sub_right] at hsub
          linarith
        have hex_nn : 0 ≤ ⟪e, x⟫_ℝ := by
          dsimp [e]
          split_ifs with h
          · exact h
          · push Not at h; rw [inner_neg_left]; linarith
        have hey_nn : 0 ≤ ⟪e, y⟫_ℝ := he_orth ▸ hex_nn
        let m : H := (R + 1) • e
        have hm_norm : R < ‖m‖ := by
          dsimp [m]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]; linarith
        have hxm_nn : 0 ≤ ⟪x, m⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_comm]
          exact mul_nonneg (by positivity) hex_nn
        have hmy_nn : 0 ≤ ⟪m, y⟫_ℝ := by
          rw [real_inner_smul_left]
          exact mul_nonneg (by positivity) hey_nn
        have hm_le_2R : ‖m‖ ≤ R + 1 := by
          dsimp [m]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
        have hR1_lt_2x : ‖m‖ ≤ 2 * ‖x‖ := by
          have : R + 1 ≤ 2 * R := by dsimp [R]; linarith
          linarith
        have hR1_lt_2y : ‖m‖ ≤ 2 * ‖y‖ := by
          have : R + 1 ≤ 2 * R := by dsimp [R]; linarith
          linarith
        have hxm_le : ‖x - m‖ ≤ 3 * ‖x‖ := by
          calc ‖x - m‖ ≤ ‖x‖ + ‖m‖ := norm_sub_le x m
            _ ≤ ‖x‖ + 2 * ‖x‖ := add_le_add le_rfl hR1_lt_2x
            _ = 3 * ‖x‖ := by ring
        have hmy_le : ‖m - y‖ ≤ 3 * ‖y‖ := by
          calc ‖m - y‖ ≤ ‖m‖ + ‖y‖ := norm_sub_le m y
            _ ≤ 2 * ‖y‖ + ‖y‖ := add_le_add hR1_lt_2y le_rfl
            _ = 3 * ‖y‖ := by ring
        have hxy_sum_le : ‖x‖ + ‖y‖ ≤ 2 * ‖x - y‖ := by
          refine le_of_sq_le_sq ?_ (by positivity)
          have h1 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
            nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
          have h2 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
            rw [norm_sub_sq_real]; linarith
          nlinarith
        calc |f x - f y| ≤ |f x - f m| + |f m - f y| := abs_sub_le _ _ _
          _ ≤ L₀ * ‖x - m‖ + L₀ * ‖m - y‖ := add_le_add (hhalf x m hx hm_norm hxm_nn)
              (hhalf m y hm_norm hy hmy_nn)
          _ ≤ L₀ * (3 * ‖x‖) + L₀ * (3 * ‖y‖) := add_le_add
              (mul_le_mul_of_nonneg_left hxm_le hL₀.le) (mul_le_mul_of_nonneg_left hmy_le hL₀.le)
          _ = 3 * L₀ * (‖x‖ + ‖y‖) := by ring
          _ ≤ 3 * L₀ * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hxy_sum_le (by positivity)
          _ = 6 * L₀ * ‖x - y‖ := by ring
    · push Not at hdim
      obtain ⟨e₀, he₀_ne⟩ := exists_ne (0 : H)
      let u : H := ‖e₀‖⁻¹ • e₀
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg e₀)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 he₀_ne)]
      have hspan_top : Submodule.span ℝ {u} = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have h1 : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
          finrank_span_singleton (norm_ne_zero_iff.1 (by linarith [hu_norm]))
        have hpos : 0 < Module.finrank ℝ H := Module.finrank_pos
        omega)
      have hu_coord : ∀ z : H, ∃ α : ℝ, z = α • u := fun z ↦ by
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hspan_top ▸ Submodule.mem_top : z ∈ _)
        exact ⟨α, hα.symm⟩
      let mPos : H := (R + 1) • u
      let mNeg : H := -(R + 1) • u
      have hmPos_norm : R < ‖mPos‖ := by
        dsimp [mPos]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        linarith
      have hmNeg_norm : R < ‖mNeg‖ := by
        dsimp [mNeg]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hu_norm, mul_one]
        linarith
      let C₀ : ℝ := |f mPos - f mNeg|
      refine ⟨L₀ + C₀ / (2 * R), by positivity, R, hR, fun x y hx hy ↦ ?_⟩
      by_cases hinner : 0 ≤ ⟪x, y⟫_ℝ
      · exact (hhalf x y hx hy hinner).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
      · push Not at hinner
        obtain ⟨α, rfl⟩ := hu_coord x
        obtain ⟨β, rfl⟩ := hu_coord y
        have hα_abs : R < |α| := by
          rwa [norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at hx
        have hβ_abs : R < |β| := by
          rwa [norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at hy
        have hinner_ab : α * β < 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
            at hinner
          linarith
        have hsum_norm : ‖α • u - β • u‖ = |α| + |β| := by
          rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
          rcases mul_neg_iff.1 hinner_ab with ⟨hαp, hβn⟩ | ⟨hαn, hβp⟩
          · rw [abs_of_pos (sub_pos.2 (lt_trans hβn hαp)), abs_of_pos hαp, abs_of_neg hβn]; ring
          · rw [abs_of_neg (sub_neg.2 (lt_trans hαn hβp)), abs_of_neg hαn, abs_of_pos hβp]; ring
        have h2R_lt : 2 * R < ‖α • u - β • u‖ := by linarith [hsum_norm, hα_abs, hβ_abs]
        have hC₀_bound : C₀ ≤ (C₀ / (2 * R)) * ‖α • u - β • u‖ := by
          calc C₀ = (C₀ / (2 * R)) * (2 * R) := by field_simp [hR.ne']
            _ ≤ (C₀ / (2 * R)) * ‖α • u - β • u‖ :=
                mul_le_mul_of_nonneg_left h2R_lt.le (by positivity)
        rcases mul_neg_iff.1 hinner_ab with ⟨hαp, hβn⟩ | ⟨hαn, hβp⟩
        · have hα_gt : R < α := by rwa [abs_of_pos hαp] at hα_abs
          have hβ_lt : β < -R := by linarith [abs_of_neg hβn, hβ_abs]
          have hm1 : 0 ≤ ⟪α • u, mPos⟫_ℝ := by
            dsimp [mPos]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
            positivity
          have hm2 : 0 ≤ ⟪mNeg, β • u⟫_ℝ := by
            dsimp [mNeg]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
            nlinarith
          have hd1 : ‖α • u - mPos‖ ≤ |α| := by
            dsimp [mPos]
            rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos hαp]
            rw [abs_le]; constructor <;> linarith
          have hd2 : ‖mNeg - β • u‖ ≤ |β| := by
            dsimp [mNeg]
            rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_neg hβn]
            rw [abs_le]; constructor <;> linarith
          calc |f (α • u) - f (β • u)|
              ≤ |f (α • u) - f mPos| + (|f mPos - f mNeg| + |f mNeg - f (β • u)|) :=
                  (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
            _ ≤ L₀ * ‖α • u - mPos‖ + (C₀ + L₀ * ‖mNeg - β • u‖) := add_le_add
                  (hhalf _ mPos hx hmPos_norm hm1)
                  (add_le_add le_rfl (hhalf mNeg _ hmNeg_norm hy hm2))
            _ ≤ L₀ * |α| + (C₀ + L₀ * |β|) := add_le_add
                  (mul_le_mul_of_nonneg_left hd1 hL₀.le)
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd2 hL₀.le))
            _ = L₀ * ‖α • u - β • u‖ + C₀ := by rw [hsum_norm]; ring
            _ ≤ L₀ * ‖α • u - β • u‖ + (C₀ / (2 * R)) * ‖α • u - β • u‖ :=
                  add_le_add le_rfl hC₀_bound
            _ = (L₀ + C₀ / (2 * R)) * ‖α • u - β • u‖ := by ring
        · have hα_lt : α < -R := by linarith [abs_of_neg hαn, hα_abs]
          have hβ_gt : R < β := by rwa [abs_of_pos hβp] at hβ_abs
          have hm1 : 0 ≤ ⟪α • u, mNeg⟫_ℝ := by
            dsimp [mNeg]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
            nlinarith
          have hm2 : 0 ≤ ⟪mPos, β • u⟫_ℝ := by
            dsimp [mPos]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
            positivity
          have hd1 : ‖α • u - mNeg‖ ≤ |α| := by
            dsimp [mNeg]
            rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_neg hαn]
            rw [abs_le]; constructor <;> linarith
          have hd2 : ‖mPos - β • u‖ ≤ |β| := by
            dsimp [mPos]
            rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos hβp]
            rw [abs_le]; constructor <;> linarith
          calc |f (α • u) - f (β • u)|
              ≤ |f (α • u) - f mNeg| + (|f mNeg - f mPos| + |f mPos - f (β • u)|) :=
                  (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
            _ ≤ L₀ * ‖α • u - mNeg‖ + (C₀ + L₀ * ‖mPos - β • u‖) := add_le_add
                  (hhalf _ mNeg hx hmNeg_norm hm1)
                  (add_le_add (by simp [C₀, abs_sub_comm]) (hhalf mPos _ hmPos_norm hy hm2))
            _ ≤ L₀ * |α| + (C₀ + L₀ * |β|) := add_le_add
                  (mul_le_mul_of_nonneg_left hd1 hL₀.le)
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd2 hL₀.le))
            _ = L₀ * ‖α • u - β • u‖ + C₀ := by rw [hsum_norm]; ring
            _ ≤ L₀ * ‖α • u - β • u‖ + (C₀ / (2 * R)) * ‖α • u - β • u‖ :=
                  add_le_add le_rfl hC₀_bound
            _ = (L₀ + C₀ / (2 * R)) * ‖α • u - β • u‖ := by ring

/-- **Nonemptiness and compactness of `∂f(∞)`** (`pro52`, `main.tex:268-269`): when `f : H → ℝ` is
Lipschitz at infinity on a nontrivial finite-dimensional space, `∂f(∞)` is nonempty and compact. -/
theorem prop52_nonempty_compact [FiniteDimensional ℝ H] [Nontrivial H] {f : H → ℝ}
    (hf : VariationalAnalysis.IsLipschitzAtInfinity f) :
    (VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))).Nonempty ∧
      IsCompact (VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))) :=
  ⟨VariationalAnalysis.nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hf,
    VariationalAnalysis.isCompact_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hf⟩

end LipschitzAtInfinityCharacterization

end Papers.arxiv_2405_09869
