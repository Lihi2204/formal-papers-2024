module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
   general maps and an approximate inverse function result", arXiv:2412.05324,
   https://arxiv.org/abs/2412.05324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
general maps and an approximate inverse function result", arXiv:2412.05324 (v1),
https://arxiv.org/abs/2412.05324v1 (Archiv der Mathematik, 2024,
https://doi.org/10.1007/s00013-024-02035-4). Original paper copyright (c) 2024 Mario Amrein,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2412_05324/README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Residual Growth Control and Approximate Inverse Theorems in Normed Spaces

This module formalizes infinite-dimensional residual growth control along Lipschitz paths and
approximate inverse function theorems for nonlinear maps between real normed spaces under an
injective compact linear map $j : X \to \widetilde{X}$ and one-sided directional derivatives,
following Mario Amrein, *Residual growth control for general maps and an approximate inverse
function result* (arXiv:2412.05324v1, Section 2 and Subsection 2.1), under standard Lean axioms.

## Main declarations

- **Compact ball images, `j`-continuity transfer, and operator-norm extrema**:
  - `Papers.arxiv_2412_05324.tendsto_comap_closedBall_of_continuousOn_image`
  - `Papers.arxiv_2412_05324.sSup_norm_add_id_nonneg`
  - `Papers.arxiv_2412_05324.isCompact_image_closedBall_of_unit`
  - `Papers.arxiv_2412_05324.isGreatest_norm_add_id_on_closedBall`
  - `Papers.arxiv_2412_05324.bddAbove_norm_add_id_on_closedBall`
- **Incremental residual-control step lemmas**:
  - `Papers.arxiv_2412_05324.exists_closedBall_step_norm_le`
  - `Papers.arxiv_2412_05324.exists_ball_step_norm_le`
- **Infinite-dimensional Lipschitz residual-control paths and point bounds**:
  - `Papers.arxiv_2412_05324.exists_lipschitz_path_norm_sub_le`
  - `Papers.arxiv_2412_05324.exists_lipschitz_path_of_continuousOn_image`
  - `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_banach`
- **Infinite-dimensional approximate inverse function theorems**:
  - `Papers.arxiv_2412_05324.exists_approx_inverse_of_neg_slope`
  - `Papers.arxiv_2412_05324.exists_approx_inverse_of_sub_id`
  - `Papers.arxiv_2412_05324.exists_approx_inverse_of_hasLineDerivAt`

## Source correspondence

References to arXiv:2412.05324v1:
- Section 2:
  `Papers.arxiv_2412_05324.exists_closedBall_step_norm_le`,
  `Papers.arxiv_2412_05324.exists_ball_step_norm_le`.
- Subsection 2.1:
  `Papers.arxiv_2412_05324.exists_lipschitz_path_norm_sub_le`,
  `Papers.arxiv_2412_05324.exists_lipschitz_path_of_continuousOn_image`,
  `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_banach`.
- Subsection 2.1:
  `Papers.arxiv_2412_05324.exists_approx_inverse_of_neg_slope`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_of_sub_id`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_of_hasLineDerivAt`.

## Formalization Notes

- Subsection 2.1 writes the compact-embedding
  relation between $X$ and $\widetilde{X}$ in reverse in the introductory prose while invoking
  compactness of bounded subsets of $X$ inside $\widetilde{X}$, and writes $\mathcal{L}(X; Y)$
  where $\mathcal{A}(x)\mathcal{F}(x_0)$ and $\mathcal{A}(x) + \mathrm{Id}_Y$ require continuous
  endomorphisms `Y →L[ℝ] Y`. Here an injective continuous linear map `j : X →L[ℝ] X_tilde` maps the
  closed unit ball of `X` onto a compact subset of `X_tilde`, and `A : X → Y →L[ℝ] Y`.
- In `\label{theo:inverse_infinite}`, setting $\mathcal{F}(x) = \Psi(x) - g$ at $x_0 = 0$ with
  $\Psi(0) = 0$ gives $\mathcal{F}(0) = -g$, introducing a sign flip for one-sided right-hand
  directional derivatives. All three sharp formulations are proved: right-hand directional
  derivative `-(A x g)` with $\kappa = \sup \|\mathcal{A}(x) + \mathrm{Id}_Y\|$, right-hand
  directional derivative `A x g` with $\kappa = \sup \|\mathcal{A}(x) - \mathrm{Id}_Y\|$, and
  two-sided line derivative `HasLineDerivAt ℝ Ψ (A x g) x h` with
  $\kappa = \sup \|\mathcal{A}(x) + \mathrm{Id}_Y\|$.
-/

public section

namespace Papers.arxiv_2412_05324

section ContinuityTransfer

variable {X X_tilde : Type*} [NormedAddCommGroup X] [NormedAddCommGroup X_tilde]

/-- If `F : X → Z` agrees on `Metric.closedBall x₀ r` with `G ∘ j` for a map `G : X_tilde → Z`
that is continuous on `j '' Metric.closedBall x₀ r`, then `F` is continuous on
`Metric.closedBall x₀ r` with respect to the pullback topology induced by `j`. -/
theorem tendsto_comap_closedBall_of_continuousOn_image {Z : Type*} [TopologicalSpace Z]
    {j : X → X_tilde} {x₀ : X} {r : ℝ} {F : X → Z} {G : X_tilde → Z}
    (hG : ContinuousOn G (j '' Metric.closedBall x₀ r))
    (hEq : Set.EqOn F (G ∘ j) (Metric.closedBall x₀ r)) :
    ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)) := by
  intro x hx
  have hmap : Filter.map j
      (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r)) ≤
      nhdsWithin (j x) (j '' Metric.closedBall x₀ r) := by
    rw [nhdsWithin, le_inf_iff]
    exact ⟨(Filter.map_mono inf_le_left).trans Filter.map_comap_le,
      (Filter.map_mono inf_le_right).trans_eq Filter.map_principal⟩
  have hGj : Filter.Tendsto (G ∘ j)
      (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
      (nhds (G (j x))) :=
    Filter.tendsto_map' ((hG (j x) (Set.mem_image_of_mem j hx)).mono_left hmap)
  rw [hEq hx]
  exact hGj.congr' (Filter.eventually_inf_principal.mpr
    (Filter.Eventually.of_forall fun y hy ↦ (hEq hy).symm))

end ContinuityTransfer

section NonnegSup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For `0 ≤ r` and any `A : X → Y →L[ℝ] Y` whose shifted operator norms
`‖A x + ContinuousLinearMap.id ℝ Y‖` are bounded above on `Metric.closedBall x₀ r`, their supremum
on `Metric.closedBall x₀ r` is nonnegative. -/
theorem sSup_norm_add_id_nonneg {x₀ : X} {r : ℝ} (hr : 0 ≤ r) {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)) :
    0 ≤ sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) :=
  (norm_nonneg (A x₀ + ContinuousLinearMap.id ℝ Y)).trans
    (le_csSup hA_bdd (Set.mem_image_of_mem _ (Metric.mem_closedBall_self hr)))

end NonnegSup

section CompactExtrema

variable {X X_tilde Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X_tilde] [NormedSpace ℝ X_tilde]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If a continuous linear map `j : X →L[ℝ] X_tilde` maps the closed unit ball of `X` onto a
compact subset of `X_tilde`, then it maps every closed ball `Metric.closedBall z ρ` (`0 ≤ ρ`) onto
a compact subset of `X_tilde`. -/
theorem isCompact_image_closedBall_of_unit (j : X →L[ℝ] X_tilde)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) (z : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsCompact (j '' Metric.closedBall z ρ) := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp [Metric.closedBall_zero]
  · have hball : Metric.closedBall z ρ =
        (fun u : X ↦ z + ρ • u) '' Metric.closedBall (0 : X) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Set.mem_image]
      constructor
      · intro hx
        refine ⟨ρ⁻¹ • (x - z), ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
          exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hρ_pos.le)).trans_eq
            (inv_mul_cancel₀ hρ_pos.ne')
        · rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
      · rintro ⟨u, hu, rfl⟩
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        exact mul_le_of_le_one_right hρ_pos.le hu
    have himg : j '' Metric.closedBall z ρ =
        (fun v : X_tilde ↦ j z + ρ • v) '' (j '' Metric.closedBall (0 : X) 1) := by
      rw [hball, ← Set.image_comp, ← Set.image_comp]
      refine Set.image_congr fun u _ ↦ ?_
      simp
    rw [himg]
    exact hcomp.image (continuous_const.add (continuous_const.smul continuous_id))

/-- When `j : X →L[ℝ] X_tilde` maps the closed unit ball of `X` onto a compact set and
`A : X → Y →L[ℝ] Y` is continuous on `Metric.closedBall x₀ r` (`0 < r`) with respect to the
pullback topology along `j`, the operator-norm values `‖A x + ContinuousLinearMap.id ℝ Y‖` attain
their supremum on `Metric.closedBall x₀ r`. -/
theorem isGreatest_norm_add_id_on_closedBall {j : X →L[ℝ] X_tilde}
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) (x₀ : X) {r : ℝ} (hr : 0 < r)
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (A x))) :
    IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
      (sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)) := by
  let f : X → ℝ := fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖
  have hseq : IsSeqCompact (f '' Metric.closedBall x₀ r) := by
    intro z hz
    choose u hu_mem hu_eq using hz
    have hcomp_r : IsCompact (j '' Metric.closedBall x₀ r) :=
      isCompact_image_closedBall_of_unit j hcomp x₀ hr.le
    rcases hcomp_r.isSeqCompact (fun k ↦ Set.mem_image_of_mem j (hu_mem k)) with
      ⟨_, ⟨v, hv_mem, rfl⟩, φ, hφ, hlim_j⟩
    have hlim_u : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop
        (Filter.comap j (nhds (j v)) ⊓ Filter.principal (Metric.closedBall x₀ r)) :=
      Filter.tendsto_inf.mpr ⟨Filter.tendsto_comap_iff.mpr hlim_j,
        Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ hu_mem (φ n))⟩
    have hlim_A : Filter.Tendsto (fun n ↦ A (u (φ n))) Filter.atTop (nhds (A v)) :=
      (hA hv_mem).comp hlim_u
    have hlim_f : Filter.Tendsto (fun n ↦ f (u (φ n))) Filter.atTop (nhds (f v)) :=
      ((continuous_id.add continuous_const).norm.tendsto (A v)).comp hlim_A
    refine ⟨f v, Set.mem_image_of_mem f hv_mem, φ, hφ, ?_⟩
    simpa only [Function.comp_def, hu_eq] using hlim_f
  exact hseq.isCompact.isGreatest_sSup
    ⟨f x₀, Set.mem_image_of_mem f (Metric.mem_closedBall_self hr.le)⟩

/-- Under compactness of `j '' Metric.closedBall 0 1` and `j`-continuity of `A` on
`Metric.closedBall x₀ r` (`0 < r`), the set of operator norms `‖A x + ContinuousLinearMap.id ℝ Y‖`
on `Metric.closedBall x₀ r` is bounded above. -/
theorem bddAbove_norm_add_id_on_closedBall {j : X →L[ℝ] X_tilde}
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) (x₀ : X) {r : ℝ} (hr : 0 < r)
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (A x))) :
    BddAbove ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) :=
  (isGreatest_norm_add_id_on_closedBall hcomp x₀ hr hA).bddAbove

end CompactExtrema

section StepAndPath

variable {X X_tilde Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X_tilde] [NormedSpace ℝ X_tilde]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Incremental residual-control step on closed balls: under compactness of
`j '' Metric.closedBall 0 1`, `j`-continuity of `F` on `Metric.closedBall x₀ r`, boundedness above
of `‖A x + ContinuousLinearMap.id ℝ Y‖` on `Metric.closedBall x₀ r`, and existence of one-sided
directional derivatives equal to `A x (F x₀)` on `Metric.ball x₀ r`, for every `0 ≤ t`, `0 < s`
with `t + s ≤ 1`, `y ∈ Metric.closedBall x₀ (t * r)`, and `0 < ε`, there exists
`w ∈ Metric.closedBall y (r * s)` satisfying `‖F w - F y + s • F x₀‖ ≤ s * ε + s * κ * ‖F x₀‖`. -/
theorem exists_closedBall_step_norm_le {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    {t s ε : ℝ} {y : X} (ht : 0 ≤ t) (hs : 0 < s) (hts : t + s ≤ 1)
    (hy : y ∈ Metric.closedBall x₀ (t * r)) (hε : 0 < ε) :
    ∃ w ∈ Metric.closedBall y (r * s),
      ‖F w - F y + s • F x₀‖ ≤
        s * ε +
          s * sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
            ‖F x₀‖ := by
  let κ := sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
  let S : Set ℝ := {σ ∈ Set.Icc 0 s | ∃ w ∈ Metric.closedBall y (r * σ),
    ‖F w - F y + σ • F x₀‖ ≤ σ * ε + σ * κ * ‖F x₀‖}
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs.le⟩, y, by simp, by simp⟩
  have hS_bdd : BddAbove S := ⟨1, fun σ hσ ↦ hσ.1.2.trans (by linarith [ht, hts])⟩
  let m := sSup S
  have hm_nonneg : 0 ≤ m := le_csSup hS_bdd h0_mem
  have hm_le_s : m ≤ s := csSup_le ⟨0, h0_mem⟩ fun σ hσ ↦ hσ.1.2
  have hm_mem : m ∈ S := by
    have hσ_ex : ∀ k : ℕ, ∃ σ ∈ S, m - ((k : ℝ) + 1)⁻¹ < σ := fun k ↦
      exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self m (by positivity))
    choose σ hσ_S hσ_gt using hσ_ex
    have hσ_le : ∀ k : ℕ, σ k ≤ m := fun k ↦ le_csSup hS_bdd (hσ_S k)
    have hnat_top : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hlim_low : Filter.Tendsto (fun k : ℕ ↦ m - ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds m) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hnat_top)
    have hlim_σ : Filter.Tendsto σ Filter.atTop (nhds m) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds
        (fun k ↦ (hσ_gt k).le) hσ_le
    choose w hw_ball hw_est using fun k ↦ (hσ_S k).2
    have hw_in_m : ∀ k : ℕ, w k ∈ Metric.closedBall y (r * m) := fun k ↦
      Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hσ_le k) hr.le) (hw_ball k)
    have hsub_r : Metric.closedBall y (r * m) ⊆ Metric.closedBall x₀ r := by
      intro u hu
      rw [Metric.mem_closedBall] at hu hy ⊢
      calc dist u x₀ ≤ dist u y + dist y x₀ := dist_triangle u y x₀
        _ ≤ r * m + t * r := add_le_add hu hy
        _ ≤ r * s + t * r := add_le_add_left (mul_le_mul_of_nonneg_left hm_le_s hr.le) _
        _ = (t + s) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hts hr.le
        _ = r := one_mul r
    have hcomp_m : IsCompact (j '' Metric.closedBall y (r * m)) :=
      isCompact_image_closedBall_of_unit j hcomp y (mul_nonneg hr.le hm_nonneg)
    rcases hcomp_m.isSeqCompact (fun k ↦ Set.mem_image_of_mem j (hw_in_m k)) with
      ⟨_, ⟨w_lim, hw_lim_m, rfl⟩, φ, hφ, hlim_j⟩
    have hlim_w : Filter.Tendsto (fun n ↦ w (φ n)) Filter.atTop
        (Filter.comap j (nhds (j w_lim)) ⊓ Filter.principal (Metric.closedBall x₀ r)) :=
      Filter.tendsto_inf.mpr ⟨Filter.tendsto_comap_iff.mpr hlim_j,
        Filter.tendsto_principal.mpr
          (Filter.Eventually.of_forall fun n ↦ hsub_r (hw_in_m (φ n)))⟩
    have hlim_Fw : Filter.Tendsto (fun n ↦ F (w (φ n))) Filter.atTop (nhds (F w_lim)) :=
      (hF (hsub_r hw_lim_m)).comp hlim_w
    have hlim_σ_sub : Filter.Tendsto (fun n ↦ σ (φ n)) Filter.atTop (nhds m) :=
      hlim_σ.comp hφ.tendsto_atTop
    have hlim_lhs : Filter.Tendsto (fun n ↦ ‖F (w (φ n)) - F y + σ (φ n) • F x₀‖)
        Filter.atTop (nhds ‖F w_lim - F y + m • F x₀‖) :=
      ((hlim_Fw.sub_const (F y)).add (hlim_σ_sub.smul_const (F x₀))).norm
    have hlim_rhs : Filter.Tendsto (fun n ↦ σ (φ n) * ε + σ (φ n) * κ * ‖F x₀‖)
        Filter.atTop (nhds (m * ε + m * κ * ‖F x₀‖)) :=
      (hlim_σ_sub.mul_const ε).add ((hlim_σ_sub.mul_const κ).mul_const ‖F x₀‖)
    exact ⟨⟨hm_nonneg, hm_le_s⟩, w_lim, hw_lim_m,
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun n ↦ hw_est (φ n))⟩
  rcases hm_le_s.eq_or_lt with hms_eq | hm_lt_s
  · exact hms_eq ▸ hm_mem.2
  · exfalso
    rcases hm_mem.2 with ⟨w, hw_mem, hw_est⟩
    have hw_ball : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hw_mem hy
      calc dist w x₀ ≤ dist w y + dist y x₀ := dist_triangle w y x₀
        _ ≤ r * m + t * r := add_le_add hw_mem hy
        _ = (t + m) * r := by ring
        _ < 1 * r := mul_lt_mul_of_pos_right (by linarith) hr
        _ = r := one_mul r
    rcases hdir w hw_ball with ⟨h, hh_mem, hh_dir⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hh_dir ε hε with ⟨δ₀, hδ₀_pos, hδ₀⟩
    let δ := min (s - m) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hm_lt_s) (half_pos hδ₀_pos)
    have hδ_le_sub : δ ≤ s - m := min_le_left _ _
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    have hslope : ‖δ⁻¹ • (F (w + δ • h) - F w) - A w (F x₀)‖ ≤ ε := by
      have hdist : dist δ (0 : ℝ) < δ₀ := by
        rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      rw [← dist_eq_norm]
      exact (hδ₀ hδ_pos hdist).le
    have hstep_F : ‖F (w + δ • h) - F w - δ • A w (F x₀)‖ ≤ δ * ε := by
      have heq : F (w + δ • h) - F w - δ • A w (F x₀) =
          δ • (δ⁻¹ • (F (w + δ • h) - F w) - A w (F x₀)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      exact mul_le_mul_of_nonneg_left hslope hδ_pos.le
    have hw_A_le : ‖A w (F x₀) + F x₀‖ ≤ κ * ‖F x₀‖ := by
      have hw_cl : w ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hw_ball
      have hnorm_le : ‖A w + ContinuousLinearMap.id ℝ Y‖ ≤ κ :=
        le_csSup hA_bdd (Set.mem_image_of_mem _ hw_cl)
      calc ‖A w (F x₀) + F x₀‖ = ‖(A w + ContinuousLinearMap.id ℝ Y) (F x₀)‖ := rfl
        _ ≤ ‖A w + ContinuousLinearMap.id ℝ Y‖ * ‖F x₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ κ * ‖F x₀‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
    have hw'_mem : w + δ • h ∈ Metric.closedBall y (r * (m + δ)) := by
      rw [Metric.mem_closedBall] at hw_mem ⊢
      rw [Metric.mem_closedBall, dist_zero_right] at hh_mem
      calc dist (w + δ • h) y ≤ dist (w + δ • h) w + dist w y := dist_triangle _ w y
        _ = ‖δ • h‖ + dist w y := by rw [dist_eq_norm, add_sub_cancel_left]
        _ = δ * ‖h‖ + dist w y := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        _ ≤ δ * r + r * m :=
          add_le_add (mul_le_mul_of_nonneg_left hh_mem hδ_pos.le) hw_mem
        _ = r * (m + δ) := by ring
    have hw'_est : ‖F (w + δ • h) - F y + (m + δ) • F x₀‖ ≤
        (m + δ) * ε + (m + δ) * κ * ‖F x₀‖ := by
      have hdecomp : F (w + δ • h) - F y + (m + δ) • F x₀ =
          (F (w + δ • h) - F w - δ • A w (F x₀)) + (F w - F y + m • F x₀) +
            δ • (A w (F x₀) + F x₀) := by
        rw [add_smul, smul_add]
        abel
      rw [hdecomp]
      calc ‖(F (w + δ • h) - F w - δ • A w (F x₀)) + (F w - F y + m • F x₀) +
              δ • (A w (F x₀) + F x₀)‖
          ≤ ‖(F (w + δ • h) - F w - δ • A w (F x₀)) + (F w - F y + m • F x₀)‖ +
              ‖δ • (A w (F x₀) + F x₀)‖ := norm_add_le _ _
        _ ≤ ‖F (w + δ • h) - F w - δ • A w (F x₀)‖ + ‖F w - F y + m • F x₀‖ +
              δ * ‖A w (F x₀) + F x₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
            exact add_le_add_left (norm_add_le _ _) _
        _ ≤ δ * ε + (m * ε + m * κ * ‖F x₀‖) + δ * (κ * ‖F x₀‖) :=
            add_le_add (add_le_add hstep_F hw_est)
              (mul_le_mul_of_nonneg_left hw_A_le hδ_pos.le)
        _ = (m + δ) * ε + (m + δ) * κ * ‖F x₀‖ := by ring
    have hmδ_mem : m + δ ∈ S :=
      ⟨⟨by linarith, by linarith⟩, w + δ • h, hw'_mem, hw'_est⟩
    have hmδ_le : m + δ ≤ m := le_csSup hS_bdd hmδ_mem
    linarith

/-- Open-ball specialization of `exists_closedBall_step_norm_le` for `t ∈ Set.Ioo 0 1`,
`y ∈ Metric.ball x₀ (t * r)`, `s ∈ Set.Ioc 0 (1 - t)`, and `0 < ε`. -/
theorem exists_ball_step_norm_le {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {y : X} (hy : y ∈ Metric.ball x₀ (t * r))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 - t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.closedBall y (r * s),
      ‖F w - F y + s • F x₀‖ ≤
        s * ε +
          s * sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
            ‖F x₀‖ :=
  exists_closedBall_step_norm_le hr hcomp hF hA_bdd hdir ht.1.le hs.1 (by linarith [hs.2])
    (Metric.ball_subset_closedBall hy) hε

private def clampUnit (z : ℝ) : ℝ := min 1 (max 0 z)

private lemma clampUnit_mem_Icc (z : ℝ) : clampUnit z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 z), min_le_left 1 _⟩

private lemma clampUnit_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) : clampUnit z₁ ≤ clampUnit z₂ :=
  min_le_min_left 1 (max_le_max_left 0 hz)

private lemma clampUnit_of_le_zero {z : ℝ} (hz : z ≤ 0) : clampUnit z = 0 := by
  simp [clampUnit, max_eq_left hz]

private lemma clampUnit_of_one_le {z : ℝ} (hz : 1 ≤ z) : clampUnit z = 1 := by
  simp [clampUnit, max_eq_right (zero_le_one.trans hz), min_eq_left hz]

private lemma clampUnit_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : clampUnit z = z := by
  simp [clampUnit, max_eq_right hz0, min_eq_right hz1]

private lemma sum_clampUnit_sub_nat :
    ∀ (N : ℕ) {y : ℝ}, 0 ≤ y → y ≤ N →
      (∑ i ∈ Finset.range N, clampUnit (y - i)) = y
  | 0, y, hy0, hyN => by
      rw [Nat.cast_zero] at hyN
      simp [le_antisymm hyN hy0]
  | N + 1, y, hy0, hyN => by
      rw [Finset.sum_range_succ]
      by_cases hy : y ≤ N
      · rw [sum_clampUnit_sub_nat N hy0 hy, clampUnit_of_le_zero (sub_nonpos.mpr hy), add_zero]
      · push Not at hy
        have hsum : (∑ i ∈ Finset.range N, clampUnit (y - i)) = N := by
          trans ∑ _i ∈ Finset.range N, (1 : ℝ)
          · refine Finset.sum_congr rfl fun i hi ↦ clampUnit_of_one_le ?_
            have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
            linarith
          · simp
        have hlast : clampUnit (y - N) = y - N := by
          refine clampUnit_of_mem_Icc (by linarith) ?_
          push_cast at hyN
          linarith
        rw [hsum, hlast]
        ring

private def piecewiseInterp (N : ℕ) (w : ℕ → X) (t : ℝ) : X :=
  w 0 + ∑ i ∈ Finset.range N, clampUnit ((N : ℝ) * t - i) • (w (i + 1) - w i)

private lemma piecewiseInterp_node {N : ℕ} (hN : 0 < N) (w : ℕ → X) {k : ℕ} (hk : k ≤ N) :
    piecewiseInterp N w ((k : ℝ) * (N : ℝ)⁻¹) = w k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (N : ℝ) * ((k : ℝ) * (N : ℝ)⁻¹) = k := by
    rw [mul_comm (k : ℝ), ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  unfold piecewiseInterp
  rw [hmul]
  have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) hk]
  rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun i hi j hj hij ↦ by
    subst hij; exact absurd (Finset.mem_range.mp hi) (not_lt.mpr (Finset.mem_Ico.mp hj).1))]
  have hleft : (∑ i ∈ Finset.range k, clampUnit ((k : ℝ) - i) • (w (i + 1) - w i)) =
      w k - w 0 := by
    trans ∑ i ∈ Finset.range k, (w (i + 1) - w i)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      rw [clampUnit_of_one_le (by linarith), one_smul]
    · exact Finset.sum_range_sub w k
  have hright : (∑ i ∈ Finset.Ico k N, clampUnit ((k : ℝ) - i) • (w (i + 1) - w i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : (k : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    rw [clampUnit_of_le_zero (sub_nonpos.mpr hki), zero_smul]
  rw [hleft, hright, add_zero, add_sub_cancel]

private lemma piecewiseInterp_norm_sub_le {N : ℕ} (hN : 0 < N) {w : ℕ → X} {r : ℝ}
    (hw_step : ∀ i < N, ‖w (i + 1) - w i‖ ≤ r * (N : ℝ)⁻¹)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖piecewiseInterp N w t - piecewiseInterp N w s‖ ≤ r * |t - s| := by
  have haux : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      ‖piecewiseInterp N w v - piecewiseInterp N w u‖ ≤ r * (v - u) := by
    intro u v hu hv huv
    have hdiff : piecewiseInterp N w v - piecewiseInterp N w u =
        ∑ i ∈ Finset.range N,
          (clampUnit ((N : ℝ) * v - i) - clampUnit ((N : ℝ) * u - i)) • (w (i + 1) - w i) := by
      unfold piecewiseInterp
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc ‖∑ i ∈ Finset.range N,
            (clampUnit ((N : ℝ) * v - i) - clampUnit ((N : ℝ) * u - i)) • (w (i + 1) - w i)‖
        ≤ ∑ i ∈ Finset.range N,
            ‖(clampUnit ((N : ℝ) * v - i) - clampUnit ((N : ℝ) * u - i)) • (w (i + 1) - w i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N,
            (clampUnit ((N : ℝ) * v - i) - clampUnit ((N : ℝ) * u - i)) * (r * (N : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmon : 0 ≤ clampUnit ((N : ℝ) * v - i) - clampUnit ((N : ℝ) * u - i) :=
            sub_nonneg.mpr (clampUnit_mono (sub_le_sub_right
              (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg N)) _))
          rw [norm_smul, Real.norm_of_nonneg hmon]
          exact mul_le_mul_of_nonneg_left (hw_step i (Finset.mem_range.mp hi)) hmon
      _ = ((∑ i ∈ Finset.range N, clampUnit ((N : ℝ) * v - i)) -
            (∑ i ∈ Finset.range N, clampUnit ((N : ℝ) * u - i))) * (r * (N : ℝ)⁻¹) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ((N : ℝ) * v - (N : ℝ) * u) * (r * (N : ℝ)⁻¹) := by
          rw [sum_clampUnit_sub_nat N (mul_nonneg (Nat.cast_nonneg N) hv.1)
                (mul_le_of_le_one_right (Nat.cast_nonneg N) hv.2),
              sum_clampUnit_sub_nat N (mul_nonneg (Nat.cast_nonneg N) hu.1)
                (mul_le_of_le_one_right (Nat.cast_nonneg N) hu.2)]
      _ = r * (v - u) := by
          have : ((N : ℝ) * v - (N : ℝ) * u) * (r * (N : ℝ)⁻¹) =
              r * ((N : ℝ) * (N : ℝ)⁻¹) * (v - u) := by ring
          rw [this, mul_inv_cancel₀ hN0, mul_one]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact haux hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact haux ht hs hts

private lemma exists_approx_path {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    (N : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ → X,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Metric.closedBall x₀ r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x t - x s‖ ≤ r * |t - s|) ∧
      ∀ i ≤ N,
        ‖F (x ((i : ℝ) * (N : ℝ)⁻¹)) - (1 - (i : ℝ) * (N : ℝ)⁻¹) • F x₀‖ ≤
          (i : ℝ) * (N : ℝ)⁻¹ * ε +
            (i : ℝ) * (N : ℝ)⁻¹ *
              sSup ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
              ‖F x₀‖ := by
  let δ : ℝ := (N : ℝ)⁻¹
  let κ := sSup ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
  have hδ_pos : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hchain_nodes : ∀ m ≤ N, ∃ w : ℕ → X,
      w 0 = x₀ ∧
      (∀ i < m, ‖w (i + 1) - w i‖ ≤ r * δ) ∧
      ∀ i ≤ m,
        w i ∈ Metric.closedBall x₀ (((i : ℝ) * δ) * r) ∧
        ‖F (w i) - (1 - (i : ℝ) * δ) • F x₀‖ ≤
          (i : ℝ) * δ * ε + (i : ℝ) * δ * κ * ‖F x₀‖ := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨fun _ ↦ x₀, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ ?_⟩
        rw [Nat.le_zero.mp hi]
        simp
    | succ m ih =>
        intro hm1N
        have hm_lt : m < N := Nat.lt_of_succ_le hm1N
        rcases ih hm_lt.le with ⟨w, hw0, hw_step, hw_est⟩
        have hwm_ball : w m ∈ Metric.closedBall x₀ (((m : ℝ) * δ) * r) := (hw_est m le_rfl).1
        have hts : (m : ℝ) * δ + δ ≤ 1 := by
          have hm1 : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm1N
          calc (m : ℝ) * δ + δ = ((m : ℝ) + 1) * δ := by ring
            _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hδ_pos.le
            _ = 1 := mul_inv_cancel₀ hN0
        rcases exists_closedBall_step_norm_le hr hcomp hF hA_bdd hdir
            (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le) hδ_pos hts hwm_ball hε with
          ⟨u, hu_ball, hu_est⟩
        let w' : ℕ → X := fun i ↦ if i ≤ m then w i else u
        have hw'_le : ∀ k, k ≤ m → w' k = w k := fun k hk ↦ by simp [w', hk]
        have hw'_succ : w' (m + 1) = u := by
          have hm1_not_le : ¬ (m + 1 ≤ m) := Nat.not_succ_le_self m
          simp [w', hm1_not_le]
        refine ⟨w', hw'_le 0 (Nat.zero_le m) ▸ hw0, ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
          · rw [hw'_le (i + 1) hi_lt, hw'_le i hi_lt.le]
            exact hw_step i hi_lt
          · rw [hi_eq, hw'_succ, hw'_le m le_rfl, ← dist_eq_norm]
            exact Metric.mem_closedBall.mp hu_ball
        · intro i hi
          rcases Nat.of_le_succ hi with hi_le | hi_eq
          · rw [hw'_le i hi_le]
            exact hw_est i hi_le
          · rw [hi_eq, hw'_succ]
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_closedBall] at hwm_ball hu_ball ⊢
              calc dist u x₀ ≤ dist u (w m) + dist (w m) x₀ := dist_triangle u (w m) x₀
                _ ≤ r * δ + ((m : ℝ) * δ) * r := add_le_add hu_ball hwm_ball
                _ = (((m + 1 : ℕ) : ℝ) * δ) * r := by push_cast; ring
            · have hdecomp : F u - (1 - ((m + 1 : ℕ) : ℝ) * δ) • F x₀ =
                  (F u - F (w m) + δ • F x₀) + (F (w m) - (1 - (m : ℝ) * δ) • F x₀) := by
                push_cast
                rw [add_mul, one_mul, sub_smul, sub_smul, add_smul, one_smul]
                abel
              rw [hdecomp]
              calc ‖(F u - F (w m) + δ • F x₀) + (F (w m) - (1 - (m : ℝ) * δ) • F x₀)‖
                  ≤ ‖F u - F (w m) + δ • F x₀‖ +
                      ‖F (w m) - (1 - (m : ℝ) * δ) • F x₀‖ := norm_add_le _ _
                _ ≤ (δ * ε + δ * κ * ‖F x₀‖) +
                      ((m : ℝ) * δ * ε + (m : ℝ) * δ * κ * ‖F x₀‖) :=
                    add_le_add hu_est (hw_est m le_rfl).2
                _ = ((m + 1 : ℕ) : ℝ) * δ * ε + ((m + 1 : ℕ) : ℝ) * δ * κ * ‖F x₀‖ := by
                    push_cast; ring
  rcases hchain_nodes N le_rfl with ⟨w, hw0, hw_step, hw_est⟩
  have hinterp0 : piecewiseInterp N w 0 = x₀ := by
    have h0 := piecewiseInterp_node hN w (Nat.zero_le N)
    simpa [hw0] using h0
  refine ⟨piecewiseInterp N w, hinterp0, ?_, ?_, ?_⟩
  · intro t ht
    have hlip := piecewiseInterp_norm_sub_le hN hw_step ht ⟨le_rfl, zero_le_one⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← hinterp0]
    exact hlip.trans (by rw [sub_zero, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right hr.le ht.2)
  · intro t ht s hs
    exact piecewiseInterp_norm_sub_le hN hw_step ht hs
  · intro i hi
    rw [piecewiseInterp_node hN w hi]
    exact (hw_est i hi).2

/-- Infinite-dimensional residual-growth path theorem: if `j : X →L[ℝ] X_tilde` is injective and
maps the closed unit ball of `X` onto a compact subset of `X_tilde`, `F : X → Y` is `j`-continuous
on `Metric.closedBall x₀ r` (`0 < r`), `‖A x + ContinuousLinearMap.id ℝ Y‖` is bounded above on
`Metric.closedBall x₀ r`, and `F` admits one-sided directional derivatives equal to `A x (F x₀)` in
directions from `Metric.closedBall 0 r` at every point of `Metric.ball x₀ r`, then there exists an
`r`-Lipschitz (hence norm-continuous) path `x : ℝ → X` on `[0, 1]` starting at `x₀`, remaining in
`Metric.closedBall x₀ r`, and satisfying `‖F (x t) - (1 - t) • F x₀‖ ≤ κ * t * ‖F x₀‖` on `[0, 1]`.
-/
theorem exists_lipschitz_path_norm_sub_le {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ x : ℝ → X,
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          sSup ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
            t * ‖F x₀‖ := by
  classical
  let κ := sSup ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
  have hchain : ∀ k : ℕ, ∃ x_k : ℝ → X,
      x_k 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x_k t ∈ Metric.closedBall x₀ r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x_k t - x_k s‖ ≤ r * |t - s|) ∧
      ∀ i ≤ k + 1,
        ‖F (x_k ((i : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹)) -
            (1 - (i : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) • F x₀‖ ≤
          (i : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ +
            (i : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ * κ * ‖F x₀‖ := fun k ↦
    exists_approx_path hr hcomp hF hA_bdd hdir (k + 1) (Nat.succ_pos k) (by positivity)
  choose x_seq hx0 hx_ball hx_lip hx_node using hchain
  let I := Set.Icc (0 : ℝ) 1
  have hK : IsCompact (j '' Metric.closedBall x₀ r) :=
    isCompact_image_closedBall_of_unit j hcomp x₀ hr.le
  have hx_seq_cont : ∀ k : ℕ, Continuous fun t : I ↦ j (x_seq k t.1) := by
    intro k
    have hlip_k : LipschitzOnWith (Real.toNNReal r) (x_seq k) I := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro t ht s hs
      rw [Real.coe_toNNReal r hr.le, dist_eq_norm, Real.dist_eq]
      exact hx_lip k t ht s hs
    exact j.continuous.comp (hlip_k.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2)
  let f : ℕ → BoundedContinuousFunction I X_tilde := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t : I ↦ j (x_seq k t.1), hx_seq_cont k⟩
  have hf_in : ∀ (g : BoundedContinuousFunction I X_tilde) (t : I), g ∈ Set.range f →
      g t ∈ j '' Metric.closedBall x₀ r := by
    rintro _ t ⟨k, rfl⟩
    exact Set.mem_image_of_mem j (hx_ball k t.1 t.2)
  have hf_lip_j : ∀ k : ℕ, ∀ t₁ t₂ : I, dist (f k t₁) (f k t₂) ≤ (‖j‖ * r) * dist t₁ t₂ := by
    intro k t₁ t₂
    change dist (j (x_seq k t₁.1)) (j (x_seq k t₂.1)) ≤ (‖j‖ * r) * dist t₁ t₂
    rw [dist_eq_norm, ← map_sub, Subtype.dist_eq, Real.dist_eq]
    calc ‖j (x_seq k t₁.1 - x_seq k t₂.1)‖
        ≤ ‖j‖ * ‖x_seq k t₁.1 - x_seq k t₂.1‖ := j.le_opNorm _
      _ ≤ ‖j‖ * (r * |t₁.1 - t₂.1|) :=
          mul_le_mul_of_nonneg_left (hx_lip k t₁.1 t₁.2 t₂.1 t₂.2) (norm_nonneg j)
      _ = (‖j‖ * r) * |t₁.1 - t₂.1| := by ring
  have hf_eq : Equicontinuous (fun (p : Set.range f) (t : I) ↦ p.1 t) :=
    Metric.equicontinuous_of_continuity_modulus (fun d ↦ (‖j‖ * r) * d)
      (by simpa using (continuous_id.const_mul (‖j‖ * r)).tendsto 0) _
      fun t₁ t₂ p ↦ by rcases p.2 with ⟨k, hk⟩; rw [← hk]; exact hf_lip_j k t₁ t₂
  rcases (BoundedContinuousFunction.arzela_ascoli _ hK (Set.range f) hf_in hf_eq).isSeqCompact
      (fun k ↦ subset_closure (Set.mem_range_self k)) with ⟨g, -, φ, hφ, hlim⟩
  have hlim_eval : ∀ t : I,
      Filter.Tendsto (fun p : ℕ ↦ j (x_seq (φ p) t.1)) Filter.atTop (nhds (g t)) := fun t ↦
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ BoundedContinuousFunction.dist_coe_le_dist (f := f (φ p)) (g := g) t)
      (tendsto_iff_dist_tendsto_zero.mp hlim))
  have hg_mem : ∀ t : I, g t ∈ j '' Metric.closedBall x₀ r := fun t ↦
    hK.isClosed.mem_of_tendsto (hlim_eval t)
      (Filter.Eventually.of_forall fun p ↦ Set.mem_image_of_mem j (hx_ball (φ p) t.1 t.2))
  let x_I : I → X := fun t ↦ Classical.choose (hg_mem t)
  have hx_I_ball : ∀ t : I, x_I t ∈ Metric.closedBall x₀ r := fun t ↦
    (Classical.choose_spec (hg_mem t)).1
  have hj_x_I : ∀ t : I, j (x_I t) = g t := fun t ↦
    (Classical.choose_spec (hg_mem t)).2
  let toI : ℝ → I := fun t ↦ ⟨clampUnit t, clampUnit_mem_Icc t⟩
  have htoI_eq : ∀ {t : ℝ} (ht : t ∈ I), toI t = ⟨t, ht⟩ := fun ht ↦
    Subtype.ext (clampUnit_of_mem_Icc ht.1 ht.2)
  let x : ℝ → X := fun t ↦ x_I (toI t)
  have hx_eq : ∀ {t : ℝ} (ht : t ∈ I), x t = x_I ⟨t, ht⟩ := fun ht ↦
    congrArg x_I (htoI_eq ht)
  have hx_zero : x 0 = x₀ := by
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [hx_eq h0I]
    apply hj_inj
    rw [hj_x_I ⟨0, h0I⟩]
    have hconst : Filter.Tendsto (fun p : ℕ ↦ j (x_seq (φ p) 0)) Filter.atTop (nhds (j x₀)) := by
      simpa only [hx0] using tendsto_const_nhds
    exact tendsto_nhds_unique (hlim_eval ⟨0, h0I⟩) hconst
  have hlip_x : LipschitzOnWith (Real.toNNReal r) x I := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [Real.coe_toNNReal r hr.le, hx_eq ht₁, hx_eq ht₂, dist_eq_norm, Real.dist_eq]
    have hK_diff : IsCompact (j '' Metric.closedBall (0 : X) (r * |t₁ - t₂|)) :=
      isCompact_image_closedBall_of_unit j hcomp 0 (mul_nonneg hr.le (abs_nonneg _))
    have hlim_diff : Filter.Tendsto
        (fun p : ℕ ↦ j (x_seq (φ p) t₁ - x_seq (φ p) t₂)) Filter.atTop
        (nhds (j (x_I ⟨t₁, ht₁⟩ - x_I ⟨t₂, ht₂⟩))) := by
      simp_rw [map_sub]
      rw [hj_x_I ⟨t₁, ht₁⟩, hj_x_I ⟨t₂, ht₂⟩]
      exact (hlim_eval ⟨t₁, ht₁⟩).sub (hlim_eval ⟨t₂, ht₂⟩)
    have hmem_diff : j (x_I ⟨t₁, ht₁⟩ - x_I ⟨t₂, ht₂⟩) ∈
        j '' Metric.closedBall (0 : X) (r * |t₁ - t₂|) :=
      hK_diff.isClosed.mem_of_tendsto hlim_diff (Filter.Eventually.of_forall fun p ↦ by
        refine Set.mem_image_of_mem j ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx_lip (φ p) t₁ ht₁ t₂ ht₂)
    rcases hmem_diff with ⟨v, hv_ball, hv_eq⟩
    rw [← hj_inj hv_eq]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv_ball
  have hmaps_x : Set.MapsTo x I (Metric.closedBall x₀ r) := fun _ _ ↦ hx_I_ball _
  refine ⟨x, hx_zero, hlip_x, hlip_x.continuousOn, hmaps_x, ?_⟩
  intro t ht
  let idx : ℕ → ℕ := fun p ↦ ⌊((φ p + 1 : ℕ) : ℝ) * t⌋₊
  let τ : ℕ → ℝ := fun p ↦ (idx p : ℝ) * ((φ p + 1 : ℕ) : ℝ)⁻¹
  have hidx_le : ∀ p : ℕ, idx p ≤ φ p + 1 := by
    intro p
    exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2)
  have hτ_le_t : ∀ p : ℕ, τ p ≤ t := by
    intro p
    have hpos : (0 : ℝ) < (φ p + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hfl : (idx p : ℝ) ≤ ((φ p + 1 : ℕ) : ℝ) * t :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ht.1)
    exact (mul_le_mul_of_nonneg_right hfl (inv_nonneg.mpr hpos.le)).trans_eq
      (by rw [mul_comm _ t, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one])
  have ht_lt_τ : ∀ p : ℕ, t ≤ τ p + ((φ p + 1 : ℕ) : ℝ)⁻¹ := by
    intro p
    have hpos : (0 : ℝ) < (φ p + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlt : ((φ p + 1 : ℕ) : ℝ) * t ≤ (idx p : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    calc t = (((φ p + 1 : ℕ) : ℝ) * t) * ((φ p + 1 : ℕ) : ℝ)⁻¹ := by
            rw [mul_comm _ t, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ ((idx p : ℝ) + 1) * ((φ p + 1 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hlt (inv_nonneg.mpr hpos.le)
      _ = τ p + ((φ p + 1 : ℕ) : ℝ)⁻¹ := by rw [add_mul, one_mul]
  have hτ_mem : ∀ p : ℕ, τ p ∈ I := fun p ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)), (hτ_le_t p).trans ht.2⟩
  have hinv_tendsto : Filter.Tendsto (fun p : ℕ ↦ ((φ p + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun p : ℕ ↦ ((φ p + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      push_cast
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).atTop_add
        tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hnat
  have hτ_tendsto : Filter.Tendsto τ Filter.atTop (nhds t) := by
    have hlow : Filter.Tendsto (fun p : ℕ ↦ t - ((φ p + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds t) := by
      simpa using tendsto_const_nhds.sub hinv_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun p ↦ by linarith [ht_lt_τ p]) hτ_le_t
  have hτ_I_tendsto : Filter.Tendsto (fun p : ℕ ↦ (⟨τ p, hτ_mem p⟩ : I))
      Filter.atTop (nhds (⟨t, ht⟩ : I)) :=
    tendsto_subtype_rng.mpr hτ_tendsto
  have hj_τ_tendsto : Filter.Tendsto (fun p : ℕ ↦ j (x_seq (φ p) (τ p)))
      Filter.atTop (nhds (j (x t))) := by
    rw [hx_eq ht, hj_x_I ⟨t, ht⟩, Metric.tendsto_nhds]
    intro ε hε
    have hdist_f : Filter.Tendsto (fun p : ℕ ↦ dist (f (φ p)) g) Filter.atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim
    have hdist_g : Filter.Tendsto (fun p : ℕ ↦ dist (g ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩))
        Filter.atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp ((g.continuous.tendsto ⟨t, ht⟩).comp hτ_I_tendsto)
    have hsum_zero : Filter.Tendsto
        (fun p : ℕ ↦ dist (f (φ p)) g + dist (g ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩))
        Filter.atTop (nhds 0) := by
      simpa using hdist_f.add hdist_g
    filter_upwards [(Metric.tendsto_nhds.mp hsum_zero) ε hε] with p hp
    rw [Real.dist_eq, sub_zero] at hp
    have hnonneg : 0 ≤ dist (f (φ p)) g + dist (g ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩) :=
      add_nonneg dist_nonneg dist_nonneg
    rw [abs_of_nonneg hnonneg] at hp
    calc dist (j (x_seq (φ p) (τ p))) (g ⟨t, ht⟩)
        = dist (f (φ p) ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩) := rfl
      _ ≤ dist (f (φ p) ⟨τ p, hτ_mem p⟩) (g ⟨τ p, hτ_mem p⟩) +
            dist (g ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩) := dist_triangle _ _ _
      _ ≤ dist (f (φ p)) g + dist (g ⟨τ p, hτ_mem p⟩) (g ⟨t, ht⟩) :=
          add_le_add_left (BoundedContinuousFunction.dist_coe_le_dist _) _
      _ < ε := hp
  have hx_τ_tendsto : Filter.Tendsto (fun p : ℕ ↦ x_seq (φ p) (τ p)) Filter.atTop
      (Filter.comap j (nhds (j (x t))) ⊓ Filter.principal (Metric.closedBall x₀ r)) :=
    Filter.tendsto_inf.mpr ⟨Filter.tendsto_comap_iff.mpr hj_τ_tendsto,
      Filter.tendsto_principal.mpr
        (Filter.Eventually.of_forall fun p ↦ hx_ball (φ p) (τ p) (hτ_mem p))⟩
  have hF_τ_tendsto : Filter.Tendsto (fun p : ℕ ↦ F (x_seq (φ p) (τ p)))
      Filter.atTop (nhds (F (x t))) :=
    (hF (hmaps_x ht)).comp hx_τ_tendsto
  have hlhs_tendsto : Filter.Tendsto
      (fun p : ℕ ↦ ‖F (x_seq (φ p) (τ p)) - (1 - τ p) • F x₀‖)
      Filter.atTop (nhds ‖F (x t) - (1 - t) • F x₀‖) :=
    (hF_τ_tendsto.sub ((tendsto_const_nhds.sub hτ_tendsto).smul_const (F x₀))).norm
  have hrhs_tendsto : Filter.Tendsto
      (fun p : ℕ ↦ τ p * ((φ p + 1 : ℕ) : ℝ)⁻¹ + τ p * κ * ‖F x₀‖)
      Filter.atTop (nhds (κ * t * ‖F x₀‖)) := by
    have h0 : t * 0 + t * κ * ‖F x₀‖ = κ * t * ‖F x₀‖ := by ring
    rw [← h0]
    exact (hτ_tendsto.mul hinv_tendsto).add ((hτ_tendsto.mul_const κ).mul_const ‖F x₀‖)
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Filter.Eventually.of_forall fun p ↦ hx_node (φ p) (idx p) (hidx_le p))

/-- Specialization of `exists_lipschitz_path_norm_sub_le` when `F` factors on
`Metric.closedBall x₀ r` through a map `F_tilde : X_tilde → Y` that is continuous on
`j '' Metric.closedBall x₀ r`. -/
theorem exists_lipschitz_path_of_continuousOn_image {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1))
    {F : X → Y} {F_tilde : X_tilde → Y}
    (hF_tilde : ContinuousOn F_tilde (j '' Metric.closedBall x₀ r))
    (hF_eq : Set.EqOn F (F_tilde ∘ j) (Metric.closedBall x₀ r))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ x : ℝ → X,
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          sSup ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
            t * ‖F x₀‖ :=
  exists_lipschitz_path_norm_sub_le hr hj_inj hcomp
    (tendsto_comap_closedBall_of_continuousOn_image hF_tilde hF_eq) hA_bdd hdir

/-- Endpoint evaluation (`t = 1`) of `exists_lipschitz_path_norm_sub_le`: under the hypotheses of
`exists_lipschitz_path_norm_sub_le`, there exists `u ∈ Metric.closedBall x₀ r` with
`‖F u‖ ≤ κ * ‖F x₀‖`. -/
theorem exists_mem_closedBall_norm_le_banach {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ u ∈ Metric.closedBall x₀ r,
      ‖F u‖ ≤
        sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) *
          ‖F x₀‖ := by
  rcases exists_lipschitz_path_norm_sub_le hr hj_inj hcomp hF hA_bdd hdir with
    ⟨x, -, -, -, hmaps, hest⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨x 1, hmaps h1, ?_⟩
  simpa using hest 1 h1

end StepAndPath

section ApproximateInverse

variable {X X_tilde Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X_tilde] [NormedSpace ℝ X_tilde]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Infinite-dimensional approximate inverse function theorem under negated one-sided directional
derivatives: if `Ψ 0 = 0`, `Ψ` is `j`-continuous on `Metric.closedBall 0 r` (`0 < r`) for an
injective `j : X →L[ℝ] X_tilde` with compact unit-ball image, `‖A x + ContinuousLinearMap.id ℝ Y‖`
is bounded above on `Metric.closedBall 0 r`, and at each `x ∈ Metric.ball 0 r` there is
`h ∈ Metric.closedBall 0 r` along which the right-hand directional derivative of `Ψ` equals
`-(A x g)`, then there exists `u ∈ Metric.closedBall 0 r` with `‖Ψ u - g‖ ≤ κ * ‖g‖`. -/
theorem exists_approx_inverse_of_neg_slope {j : X →L[ℝ] X_tilde} {r : ℝ} (hr : 0 < r)
    (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Ψ (x + τ • h) - Ψ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(A x g)))) :
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) *
          ‖g‖ := by
  let F : X → Y := fun x ↦ Ψ x - g
  have hF0 : F 0 = -g := by simp [F, hΨ0]
  have hF_cont : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (F x)) := fun x hx ↦ (hΨ hx).sub_const g
  have hF_dir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F 0))) := by
    intro x hx
    rcases hdir x hx with ⟨h, hh_mem, hh_lim⟩
    refine ⟨h, hh_mem, ?_⟩
    rw [hF0, map_neg]
    simpa only [F, sub_sub_sub_cancel_right] using hh_lim
  rcases exists_mem_closedBall_norm_le_banach hr hj_inj hcomp hF_cont hA_bdd hF_dir with
    ⟨u, hu_mem, hu_est⟩
  refine ⟨u, hu_mem, ?_⟩
  simpa only [F, hF0, norm_neg] using hu_est

/-- Infinite-dimensional approximate inverse function theorem with subtracted identity in the
contraction constant: if `Ψ 0 = 0`, `Ψ` is `j`-continuous on `Metric.closedBall 0 r` (`0 < r`) for
an injective `j : X →L[ℝ] X_tilde` with compact unit-ball image,
`‖A x - ContinuousLinearMap.id ℝ Y‖` is bounded above on `Metric.closedBall 0 r`, and at each
`x ∈ Metric.ball 0 r` there is `h ∈ Metric.closedBall 0 r` along which the right-hand directional
derivative of `Ψ` equals `A x g`, then there exists `u ∈ Metric.closedBall 0 r` with
`‖Ψ u - g‖ ≤ κ * ‖g‖` where `κ = sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' ...)`. -/
theorem exists_approx_inverse_of_sub_id {j : X →L[ℝ] X_tilde} {r : ℝ} (hr : 0 < r)
    (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Ψ (x + τ • h) - Ψ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x g))) :
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) *
          ‖g‖ := by
  have hnorm_eq : (fun x : X ↦ ‖-A x + ContinuousLinearMap.id ℝ Y‖) =
      (fun x : X ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) := by
    ext x
    have hsub : -A x + ContinuousLinearMap.id ℝ Y = -(A x - ContinuousLinearMap.id ℝ Y) := by abel
    rw [hsub, norm_neg]
  have hA'_bdd : BddAbove
      ((fun x ↦ ‖-A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) :=
    hnorm_eq.symm ▸ hA_bdd
  have hdir' : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Ψ (x + τ • h) - Ψ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-((-A x) g))) := by
    intro x hx
    rcases hdir x hx with ⟨h, hh_mem, hh_lim⟩
    refine ⟨h, hh_mem, ?_⟩
    simpa using hh_lim
  rcases exists_approx_inverse_of_neg_slope hr hj_inj hcomp hΨ0 hΨ hA'_bdd hdir' with
    ⟨u, hu_mem, hu_est⟩
  exact ⟨u, hu_mem, hnorm_eq ▸ hu_est⟩

/-- Infinite-dimensional approximate inverse function theorem under two-sided line derivatives: if
`Ψ 0 = 0`, `Ψ` is `j`-continuous on `Metric.closedBall 0 r` (`0 < r`) for an injective
`j : X →L[ℝ] X_tilde` with compact unit-ball image, `‖A x + ContinuousLinearMap.id ℝ Y‖` is bounded
above on `Metric.closedBall 0 r`, and at each `x ∈ Metric.ball 0 r` there is
`h ∈ Metric.closedBall 0 r` with `HasLineDerivAt ℝ Ψ (A x g) x h`, then there exists
`u ∈ Metric.closedBall 0 r` with `‖Ψ u - g‖ ≤ κ * ‖g‖`. -/
theorem exists_approx_inverse_of_hasLineDerivAt {j : X →L[ℝ] X_tilde} {r : ℝ} (hr : 0 < r)
    (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA_bdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      HasLineDerivAt ℝ Ψ (A x g) x h) :
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) *
          ‖g‖ := by
  refine exists_approx_inverse_of_neg_slope hr hj_inj hcomp hΨ0 hΨ hA_bdd fun x hx ↦ ?_
  rcases hdir x hx with ⟨h, hh_mem, hh_deriv⟩
  refine ⟨-h, by simpa [Metric.mem_closedBall, dist_zero_right] using hh_mem, ?_⟩
  have hneg : HasLineDerivAt ℝ Ψ (-(A x g)) x (-h) := by simpa using hh_deriv.smul (-1 : ℝ)
  exact hneg.tendsto_slope_zero_right

end ApproximateInverse

end Papers.arxiv_2412_05324

end
