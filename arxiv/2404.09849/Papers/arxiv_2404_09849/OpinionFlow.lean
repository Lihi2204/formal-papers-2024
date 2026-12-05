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

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2404_09849.Defs

/-!
# Global Opinion Flow, Monotonicity Barriers, and Grönwall Stability (`arXiv:2404.09849v1`)

This module establishes global existence, forward box invariance, uniqueness, monotonicity of
population extrema, and Grönwall weight-perturbation bounds for the coupled opinion-network ODE
system in Section 2 of Andrew Nugent, Susana N. Gomes, and Marie-Therese Wolfram, *"Steering
opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09849.finite_barrier_le_zero`,
  `Papers.arxiv_2404_09849.monotoneOn_minOpinion`,
  `Papers.arxiv_2404_09849.antitoneOn_maxOpinion`, and
  `Papers.arxiv_2404_09849.antitoneOn_opinionDiameter`: differential barrier principle and
  monotonicity of minimum opinion, maximum opinion, and opinion diameter.
- `Papers.arxiv_2404_09849.opinionTrajectory`,
  `Papers.arxiv_2404_09849.isBoundedOpinion_opinionTrajectory`,
  `Papers.arxiv_2404_09849.hasDerivAt_opinionTrajectory`,
  `Papers.arxiv_2404_09849.isControlledODESolution_opinionTrajectory`, and
  `Papers.arxiv_2404_09849.eq_opinionTrajectory_of_isControlledODESolution`: global existence,
  forward invariance of `[-1, 1]^N`, and uniqueness of opinion trajectories via
  `ODE.nonautFlowGlobal`.
- `Papers.arxiv_2404_09849.norm_opinionTrajectory_sub_le`: finite-horizon Grönwall perturbation
  bound comparing trajectories under perturbed network weight histories.

## Source correspondence

- `main.tex` lines 91, 134, 195: forward invariance of `[-1, 1]^N`, monotonicity of `x_m(t)`,
  antitonicity of `x^M(t)` and `D(t)`, and global well-posedness of `\label{eqn: ODE system}`.
- `main.tex` lines 598–758 (used in Lemma A.1 and Lemma A.2): continuous dependence on weight
  trajectories via `norm_opinionTrajectory_sub_le`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Finite-Family Differential Barrier and Monotonicity of Extrema -/

/-- Finite-family differential barrier principle: if a finite family of continuous functions
`g : ι → ℝ → ℝ` on `[t₁, T]` starts nonpositive at `t₁` and has nonpositive left-hand derivative
at any `τ ∈ (t₁, T]` and maximizing index `k` with `0 ≤ g k τ` and `∀ j, g j τ < δ` (`δ > 0`),
then `g k t ≤ 0` throughout `[t₁, T]`. -/
theorem finite_barrier_le_zero {ι : Type*} [Finite ι] {g : ι → ℝ → ℝ} {t₁ T δ : ℝ}
    (hδ : 0 < δ)
    (hcont : ∀ k : ι, ContinuousOn (g k) (Icc t₁ T))
    (hinit : ∀ k : ι, g k t₁ ≤ 0)
    (hderiv : ∀ τ ∈ Ioc t₁ T, ∀ k : ι, 0 ≤ g k τ → (∀ j : ι, g j τ ≤ g k τ) →
      (∀ j : ι, g j τ < δ) → ∃ d ≤ 0, HasDerivWithinAt (g k) d (Icc t₁ τ) τ) :
    ∀ t ∈ Icc t₁ T, ∀ k : ι, g k t ≤ 0 := by
  intro t ht k
  by_contra hgt
  rw [not_le] at hgt
  have hden_t : 0 < t - t₁ + 1 := by linarith [ht.1]
  have hden_T : 0 < 2 * (T - t₁ + 1) := by linarith [ht.1, ht.2]
  set ε : ℝ := min (δ / (2 * (T - t₁ + 1))) (g k t / (t - t₁ + 1))
  have hε : 0 < ε := lt_min (div_pos hδ hden_T) (div_pos hgt hden_t)
  let h : ι → ℝ → ℝ := fun j s ↦ g j s - ε * (s - t₁ + 1)
  have hh_cont : ∀ j : ι, ContinuousOn (h j) (Icc t₁ T) := fun j ↦
    (hcont j).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add continuousOn_const))
  let K : Set ℝ := ⋃ j : ι, Icc t₁ T ∩ {s : ℝ | 0 ≤ h j s}
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun j ↦
      (hh_cont j).preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_Ici
  have hK_sub : K ⊆ Icc t₁ T := iUnion_subset fun j s hs ↦ hs.1
  have ht_mem : t ∈ K := mem_iUnion.mpr ⟨k, ht, by
    dsimp [h]
    have hle : ε * (t - t₁ + 1) ≤ (g k t / (t - t₁ + 1)) * (t - t₁ + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hden_t.le
    rw [div_mul_cancel₀ _ hden_t.ne'] at hle
    linarith⟩
  have hK_nonempty : K.Nonempty := ⟨t, ht_mem⟩
  have hK_bdd : BddBelow K := ⟨t₁, fun s hs ↦ (hK_sub hs).1⟩
  set τ : ℝ := sInf K
  have hτ_mem : τ ∈ K := hK_closed.csInf_mem hK_nonempty hK_bdd
  have hτ_Icc : τ ∈ Icc t₁ T := hK_sub hτ_mem
  obtain ⟨k₀, _, hk₀_nonneg⟩ := mem_iUnion.mp hτ_mem
  change 0 ≤ h k₀ τ at hk₀_nonneg
  have hτ_ne : τ ≠ t₁ := by
    intro hEq
    rw [hEq] at hk₀_nonneg
    dsimp [h] at hk₀_nonneg
    linarith [hinit k₀]
  have hτ_gt : t₁ < τ := lt_of_le_of_ne hτ_Icc.1 (Ne.symm hτ_ne)
  have hτ_Ioc : τ ∈ Ioc t₁ T := ⟨hτ_gt, hτ_Icc.2⟩
  have hbefore : ∀ s ∈ Ico t₁ τ, ∀ j : ι, h j s < 0 := by
    intro s hs j
    by_contra hge
    rw [not_lt] at hge
    have hs_mem : s ∈ K := mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans hτ_Icc.2⟩, hge⟩
    exact not_le_of_gt hs.2 (csInf_le hK_bdd hs_mem)
  have hle_at_τ : ∀ j : ι, h j τ ≤ 0 := by
    intro j
    have hEv : ∀ᶠ s in 𝓝[<] τ, h j s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hτ_gt] with s hs
      exact (hbefore s ⟨hs.1.le, hs.2⟩ j).le
    have hlim : Tendsto (h j) (𝓝[<] τ) (𝓝 (h j τ)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hτ_gt]
      exact ((hh_cont j τ hτ_Icc).mono (fun s (hs : s ∈ Ioo t₁ τ) ↦
        ⟨hs.1.le, hs.2.le.trans hτ_Icc.2⟩)).tendsto
    exact le_of_tendsto hlim hEv
  have hk₀_zero : h k₀ τ = 0 := le_antisymm (hle_at_τ k₀) hk₀_nonneg
  have hg_pos : 0 ≤ g k₀ τ := by
    have : g k₀ τ = ε * (τ - t₁ + 1) := by dsimp [h] at hk₀_zero; linarith
    rw [this]
    have : 0 ≤ τ - t₁ + 1 := by linarith [hτ_gt]
    positivity
  have hg_max : ∀ j : ι, g j τ ≤ g k₀ τ := by
    intro j
    have hj := hle_at_τ j
    dsimp [h] at hj hk₀_zero
    linarith
  have hg_lt_δ : ∀ j : ι, g j τ < δ := by
    intro j
    have hj := hg_max j
    have hk₀_eq : g k₀ τ = ε * (τ - t₁ + 1) := by dsimp [h] at hk₀_zero; linarith
    have hτ_le_T : τ - t₁ + 1 ≤ T - t₁ + 1 := by linarith [hτ_Icc.2]
    have hε_le : ε * (T - t₁ + 1) ≤ (δ / (2 * (T - t₁ + 1))) * (T - t₁ + 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [ht.1, ht.2])
    have hhalf : (δ / (2 * (T - t₁ + 1))) * (T - t₁ + 1) = δ / 2 := by
      have hne : T - t₁ + 1 ≠ 0 := by linarith [ht.1, ht.2]
      field_simp
    calc g j τ ≤ g k₀ τ := hj
      _ = ε * (τ - t₁ + 1) := hk₀_eq
      _ ≤ ε * (T - t₁ + 1) := mul_le_mul_of_nonneg_left hτ_le_T hε.le
      _ ≤ δ / 2 := hε_le.trans_eq hhalf
      _ < δ := half_lt_self hδ
  obtain ⟨d, hd_nonpos, hderiv_g⟩ := hderiv τ hτ_Ioc k₀ hg_pos hg_max hg_lt_δ
  have hderiv_lin : HasDerivWithinAt (fun s ↦ ε * (s - t₁ + 1)) ε (Icc t₁ τ) τ := by
    simpa using (((hasDerivWithinAt_id τ (Icc t₁ τ)).sub_const t₁).add_const 1).const_mul ε
  have hderiv_h : HasDerivWithinAt (h k₀) (d - ε) (Icc t₁ τ) τ :=
    hderiv_g.sub hderiv_lin
  have hderiv_lt : HasDerivWithinAt (h k₀) (d - ε) (Ioo t₁ τ) τ :=
    hderiv_h.mono Ioo_subset_Icc_self
  have hnot_mem : τ ∉ Ioo t₁ τ := fun hmem ↦ lt_irrefl τ hmem.2
  have hslope_lim : Tendsto (slope (h k₀) τ) (𝓝[<] τ) (𝓝 (d - ε)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hτ_gt]
    exact (hasDerivWithinAt_iff_tendsto_slope' hnot_mem).mp hderiv_lt
  have hslope_nonneg : ∀ᶠ s in 𝓝[<] τ, 0 ≤ slope (h k₀) τ s := by
    filter_upwards [Ioo_mem_nhdsLT hτ_gt] with s hs
    rw [slope_def_field, hk₀_zero]
    have hnum : h k₀ s - 0 ≤ 0 := by linarith [hbefore s ⟨hs.1.le, hs.2⟩ k₀]
    have hden_neg : s - τ < 0 := sub_neg.mpr hs.2
    exact div_nonneg_of_nonpos hnum hden_neg.le
  have hge_zero : 0 ≤ d - ε := ge_of_tendsto hslope_lim hslope_nonneg
  linarith

/-- At an individual `i` achieving the maximum opinion across `Fin N`, the opinion drift is
nonpositive. -/
theorem opinionDrift_nonpos_of_max {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    {x : Fin N → ℝ} (hx : IsBoundedOpinion x) {i : Fin N} (hmax : ∀ j : Fin N, x j ≤ x i) :
    opinionDrift φ w x i ≤ 0 := by
  rw [opinionDrift_apply]
  refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hw.inDegree_pos i).le) ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hxj := isBoundedOpinion_iff.mp hx j
  have hxi := isBoundedOpinion_iff.mp hx i
  have hdist : |x j - x i| ∈ Icc (0 : ℝ) 2 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hxj.1, hxi.2], by linarith [hxj.2, hxi.1]⟩⟩
  have hprod : 0 ≤ w i j * φ |x j - x i| := mul_nonneg (hw.nonneg i j) (hφ.nonneg hdist)
  exact mul_nonpos_of_nonneg_of_nonpos hprod (sub_nonpos.mpr (hmax j))

/-- At an individual `i` achieving the minimum opinion across `Fin N`, the opinion drift is
nonnegative. -/
theorem opinionDrift_nonneg_of_min {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    {x : Fin N → ℝ} (hx : IsBoundedOpinion x) {i : Fin N} (hmin : ∀ j : Fin N, x i ≤ x j) :
    0 ≤ opinionDrift φ w x i := by
  rw [opinionDrift_apply]
  refine mul_nonneg (one_div_nonneg.mpr (hw.inDegree_pos i).le) ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hxj := isBoundedOpinion_iff.mp hx j
  have hxi := isBoundedOpinion_iff.mp hx i
  have hdist : |x j - x i| ∈ Icc (0 : ℝ) 2 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hxj.1, hxi.2], by linarith [hxj.2, hxi.1]⟩⟩
  have hprod : 0 ≤ w i j * φ |x j - x i| := mul_nonneg (hw.nonneg i j) (hφ.nonneg hdist)
  exact mul_nonneg hprod (sub_nonneg.mpr (hmin j))

/-- The maximum opinion `maxOpinion x` is antitone on `[0, ∞)` along any controlled ODE
solution. -/
theorem antitoneOn_maxOpinion {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w) :
    AntitoneOn (maxOpinion x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i₀, _⟩ := h
    have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i₀)⟩
    rw [maxOpinion_le_iff]
    intro i
    have hbar := finite_barrier_le_zero (ι := Fin N) (δ := 1) zero_lt_one
      (g := fun k s ↦ x s k - maxOpinion x t₁) (t₁ := t₁) (T := t₂)
      (fun k ↦ ((hsol.cont_x k).mono (fun s (hs : s ∈ Icc t₁ t₂) ↦
        le_trans ht₁ hs.1)).sub continuousOn_const)
      (fun k ↦ sub_nonpos.mpr (le_maxOpinion x t₁ k))
      (fun τ hτ k _ hmax _ ↦ by
        have hτ₀ : 0 ≤ τ := le_trans ht₁ hτ.1.le
        have hmax' : ∀ j : Fin N, x τ j ≤ x τ k := fun j ↦ by linarith [hmax j]
        refine ⟨opinionDrift φ (w τ) (x τ) k,
          opinionDrift_nonpos_of_max hφ (hsol.valid_w τ hτ₀) (hsol.valid_x τ hτ₀) hmax', ?_⟩
        simpa using ((hsol.deriv_x τ hτ₀ k).mono
          (fun s (hs : s ∈ Icc t₁ τ) ↦ le_trans ht₁ hs.1)).sub_const (maxOpinion x t₁))
      t₂ ⟨ht₁₂, le_rfl⟩ i
    linarith
  · have hzero : ∀ s, maxOpinion x s = 0 := fun s ↦ by
      rw [maxOpinion_apply, vecMax_of_not_nonempty h]
    rw [hzero, hzero]

/-- The minimum opinion `minOpinion x` is monotone on `[0, ∞)` along any controlled ODE
solution. -/
theorem monotoneOn_minOpinion {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w) :
    MonotoneOn (minOpinion x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i₀, _⟩ := h
    have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i₀)⟩
    rw [le_minOpinion_iff]
    intro i
    have hbar := finite_barrier_le_zero (ι := Fin N) (δ := 1) zero_lt_one
      (g := fun k s ↦ minOpinion x t₁ - x s k) (t₁ := t₁) (T := t₂)
      (fun k ↦ continuousOn_const.sub ((hsol.cont_x k).mono
        (fun s (hs : s ∈ Icc t₁ t₂) ↦ le_trans ht₁ hs.1)))
      (fun k ↦ sub_nonpos.mpr (minOpinion_le x t₁ k))
      (fun τ hτ k _ hmax _ ↦ by
        have hτ₀ : 0 ≤ τ := le_trans ht₁ hτ.1.le
        have hmin' : ∀ j : Fin N, x τ k ≤ x τ j := fun j ↦ by linarith [hmax j]
        refine ⟨-opinionDrift φ (w τ) (x τ) k,
          neg_nonpos.mpr (opinionDrift_nonneg_of_min hφ (hsol.valid_w τ hτ₀)
            (hsol.valid_x τ hτ₀) hmin'), ?_⟩
        simpa using ((hsol.deriv_x τ hτ₀ k).mono
          (fun s (hs : s ∈ Icc t₁ τ) ↦ le_trans ht₁ hs.1)).const_sub (minOpinion x t₁))
      t₂ ⟨ht₁₂, le_rfl⟩ i
    linarith
  · have hzero : ∀ s, minOpinion x s = 0 := fun s ↦ by
      rw [minOpinion_apply, vecMin_of_not_nonempty h]
    rw [hzero, hzero]

/-- The opinion diameter `opinionDiameter x` is antitone on `[0, ∞)` along any controlled ODE
solution. -/
theorem antitoneOn_opinionDiameter {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w) :
    AntitoneOn (opinionDiameter x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [opinionDiameter_eq_sub, opinionDiameter_eq_sub]
  exact sub_le_sub (antitoneOn_maxOpinion hφ hsol ht₁ ht₂ ht₁₂)
    (monotoneOn_minOpinion hφ hsol ht₁ ht₂ ht₁₂)

/-! ### 2. Global Opinion Flow, Uniqueness, and Grönwall Perturbation -/

/-- Coordinatewise clamping of an opinion vector `x : Fin N → ℝ` onto `[-1, 1]^N`. -/
def clampOpinion {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  max (-1) (min 1 (x i))

@[simp]
theorem clampOpinion_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    clampOpinion x i = max (-1) (min 1 (x i)) := by rfl

theorem clampOpinion_mem_Icc {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    clampOpinion x i ∈ Icc (-1 : ℝ) 1 := by
  rw [clampOpinion_apply]
  exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩

theorem isBoundedOpinion_clampOpinion {N : ℕ} (x : Fin N → ℝ) :
    IsBoundedOpinion (clampOpinion x) :=
  isBoundedOpinion_iff.mpr (clampOpinion_mem_Icc x)

theorem clampOpinion_eq_of_isBoundedOpinion {N : ℕ} {x : Fin N → ℝ} (hx : IsBoundedOpinion x) :
    clampOpinion x = x := by
  ext i
  have hxi := isBoundedOpinion_iff.mp hx i
  rw [clampOpinion_apply, min_eq_right hxi.2, max_eq_right hxi.1]

theorem abs_clampOpinion_sub_le {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) :
    |clampOpinion x i - clampOpinion y i| ≤ |x i - y i| := by
  rw [clampOpinion_apply, clampOpinion_apply]
  exact abs_max_min_sub_le (-1) 1 (x i) (y i)

/-- Globally Lipschitz clamped opinion vector field on `ℝ × (Fin N → ℝ)`. -/
noncomputable def clampedOpinionField {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (t : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  opinionDrift φ (w (max 0 t)) (clampOpinion x)

@[simp]
theorem clampedOpinionField_apply {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (t : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    clampedOpinionField φ w t x i =
      opinionDrift φ (w (max 0 t)) (clampOpinion x) i := by rfl

theorem clampedOpinionField_of_isBoundedOpinion {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin N → ℝ} (hx : IsBoundedOpinion x) :
    clampedOpinionField φ w t x = opinionDrift φ (w t) x := by
  ext i
  rw [clampedOpinionField_apply, max_eq_right ht, clampOpinion_eq_of_isBoundedOpinion hx]

/-- Global Lipschitz bound for `clampedOpinionField φ w t` with respect to the sup norm. -/
theorem norm_clampedOpinionField_sub_le {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : ℝ → Fin N → Fin N → ℝ}
    (hw : ∀ t ≥ 0, IsNetworkWeight (w t)) (t : ℝ) (x y : Fin N → ℝ) :
    ‖clampedOpinionField φ w t x - clampedOpinionField φ w t y‖ ≤
      (2 * (2 * (L_φ : ℝ) + 1) * N) * ‖x - y‖ := by
  have hwt : IsNetworkWeight (w (max 0 t)) := hw (max 0 t) (le_max_left 0 t)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, clampedOpinionField_apply, opinionDrift_apply]
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr (hwt.inDegree_pos i)),
    ← Finset.sum_sub_distrib]
  have hkinv : 1 / inDegree (w (max 0 t)) i ≤ 1 := by
    rw [div_le_iff₀ (hwt.inDegree_pos i), one_mul]
    exact hwt.one_le_inDegree i
  refine (mul_le_of_le_one_left (abs_nonneg _) hkinv).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin N,
      |w (max 0 t) i j * φ |clampOpinion x j - clampOpinion x i| *
          (clampOpinion x j - clampOpinion x i) -
        w (max 0 t) i j * φ |clampOpinion y j - clampOpinion y i| *
          (clampOpinion y j - clampOpinion y i)| ≤
      (2 * (2 * (L_φ : ℝ) + 1)) * ‖x - y‖ := by
    intro j
    set dx := clampOpinion x j - clampOpinion x i
    set dy := clampOpinion y j - clampOpinion y i
    have hdx : |dx| ∈ Icc (0 : ℝ) 2 := by
      have hx_j := clampOpinion_mem_Icc x j
      have hx_i := clampOpinion_mem_Icc x i
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx_j.1, hx_i.2], by linarith [hx_j.2, hx_i.1]⟩⟩
    have hdy : |dy| ∈ Icc (0 : ℝ) 2 := by
      have hy_j := clampOpinion_mem_Icc y j
      have hy_i := clampOpinion_mem_Icc y i
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hy_j.1, hy_i.2], by linarith [hy_j.2, hy_i.1]⟩⟩
    have hfac :
        w (max 0 t) i j * φ |dx| * dx - w (max 0 t) i j * φ |dy| * dy =
          w (max 0 t) i j * ((φ |dx| - φ |dy|) * dx + φ |dy| * (dx - dy)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hwt.nonneg i j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hwt.le_one i j)).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hL : 0 ≤ (L_φ : ℝ) := NNReal.coe_nonneg L_φ
    have h1 : abs (φ |dx| - φ |dy|) * |dx| ≤ (L_φ : ℝ) * |dx - dy| * 2 := by
      calc abs (φ |dx| - φ |dy|) * |dx|
        _ ≤ ((L_φ : ℝ) * abs (|dx| - |dy|)) * 2 :=
            mul_le_mul (hφ.dist_le hdx hdy) hdx.2 (abs_nonneg _) (by positivity)
        _ ≤ ((L_φ : ℝ) * |dx - dy|) * 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub dx dy) hL) zero_le_two
    have h2 : abs (φ |dy|) * |dx - dy| ≤ 1 * |dx - dy| := by
      rw [abs_of_nonneg (hφ.nonneg hdy)]
      exact mul_le_mul_of_nonneg_right (hφ.le_one hdy) (abs_nonneg _)
    have h3 : |dx - dy| ≤ 2 * ‖x - y‖ := by
      have hsplit : dx - dy = (clampOpinion x j - clampOpinion y j) -
          (clampOpinion x i - clampOpinion y i) := by dsimp [dx, dy]; ring
      rw [hsplit]
      calc |(clampOpinion x j - clampOpinion y j) - (clampOpinion x i - clampOpinion y i)|
        _ ≤ |clampOpinion x j - clampOpinion y j| + |clampOpinion x i - clampOpinion y i| :=
            abs_sub _ _
        _ ≤ |x j - y j| + |x i - y i| :=
            add_le_add (abs_clampOpinion_sub_le x y j) (abs_clampOpinion_sub_le x y i)
        _ ≤ ‖x - y‖ + ‖x - y‖ :=
            add_le_add (norm_le_pi_norm (x - y) j) (norm_le_pi_norm (x - y) i)
        _ = 2 * ‖x - y‖ := by ring
    nlinarith
  calc ∑ j : Fin N,
        |w (max 0 t) i j * φ |clampOpinion x j - clampOpinion x i| *
            (clampOpinion x j - clampOpinion x i) -
          w (max 0 t) i j * φ |clampOpinion y j - clampOpinion y i| *
            (clampOpinion y j - clampOpinion y i)|
    _ ≤ ∑ _j : Fin N, (2 * (2 * (L_φ : ℝ) + 1)) * ‖x - y‖ :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (2 * (2 * (L_φ : ℝ) + 1) * N) * ‖x - y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of `uncurry (clampedOpinionField φ w)` when `w` is continuous on `[0, ∞)`. -/
theorem continuous_uncurry_clampedOpinionField {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : ℝ → Fin N → Fin N → ℝ}
    (hw_valid : ∀ t ≥ 0, IsNetworkWeight (w t))
    (hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0)) :
    Continuous (uncurry (clampedOpinionField φ w)) := by
  rw [continuous_pi_iff]
  intro i
  have hwc : ∀ j : Fin N, Continuous (fun p : ℝ × (Fin N → ℝ) ↦ w (max 0 p.1) i j) := fun j ↦
    (hw_cont i j).comp_continuous (continuous_const.max continuous_fst) fun p ↦ le_max_left 0 p.1
  have hkinv : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ 1 / inDegree (w (max 0 p.1)) i) := by
    refine continuous_const.div ?_
      (fun p ↦ (hw_valid (max 0 p.1) (le_max_left 0 p.1)).inDegree_ne_zero i)
    simp only [inDegree_apply]
    exact continuous_sum _ fun j _ ↦ hwc j
  have hclamp : ∀ k : Fin N, Continuous (fun p : ℝ × (Fin N → ℝ) ↦ clampOpinion p.2 k) := fun k ↦ by
    have : (fun p : ℝ × (Fin N → ℝ) ↦ clampOpinion p.2 k) =
        fun p ↦ max (-1) (min 1 (p.2 k)) := funext fun p ↦ clampOpinion_apply p.2 k
    rw [this]
    exact continuous_const.max (continuous_const.min ((continuous_apply k).comp continuous_snd))
  have hfn : (fun p : ℝ × (Fin N → ℝ) ↦ uncurry (clampedOpinionField φ w) p i) =
      fun p ↦ (1 / inDegree (w (max 0 p.1)) i) *
        ∑ j : Fin N, w (max 0 p.1) i j * φ |clampOpinion p.2 j - clampOpinion p.2 i| *
          (clampOpinion p.2 j - clampOpinion p.2 i) :=
    funext fun p ↦ by simp [uncurry, clampedOpinionField_apply, opinionDrift_apply]
  rw [hfn]
  refine hkinv.mul (continuous_sum _ fun j _ ↦ ?_)
  have hdiff : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ clampOpinion p.2 j - clampOpinion p.2 i) :=
    (hclamp j).sub (hclamp i)
  have hφ_comp : Continuous (fun p : ℝ × (Fin N → ℝ) ↦
      φ |clampOpinion p.2 j - clampOpinion p.2 i|) :=
    hφ.continuousOn.comp_continuous (continuous_abs.comp hdiff) fun p ↦ by
      have h1 := clampOpinion_mem_Icc p.2 j
      have h2 := clampOpinion_mem_Icc p.2 i
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩
  exact ((hwc j).mul hφ_comp).mul hdiff

/-- Canonical global opinion trajectory starting from `x₀` at `t₀ = 0` under network weight
trajectory `w`, constructed via `ODE.nonautFlowGlobal`. -/
noncomputable def opinionTrajectory {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (x₀ : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  ODE.nonautFlowGlobal (clampedOpinionField φ w) 0 x₀ t

theorem opinionTrajectory_def {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (x₀ : Fin N → ℝ) :
    opinionTrajectory φ w x₀ = ODE.nonautFlowGlobal (clampedOpinionField φ w) 0 x₀ := by rfl

@[simp]
theorem opinionTrajectory_zero {N : ℕ} (φ : ℝ → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (x₀ : Fin N → ℝ) :
    opinionTrajectory φ w x₀ 0 = x₀ := by
  rw [opinionTrajectory_def]
  exact ODE.nonautFlowGlobal_init _ 0 x₀

theorem hasDerivAt_opinionTrajectory_clamped {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : ℝ → Fin N → Fin N → ℝ}
    (hw_valid : ∀ t ≥ 0, IsNetworkWeight (w t))
    (hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0))
    (x₀ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (opinionTrajectory φ w x₀)
      (clampedOpinionField φ w t (opinionTrajectory φ w x₀ t)) t := by
  rw [opinionTrajectory_def]
  exact ODE.hasDerivAt_nonautFlowGlobal
    (continuous_uncurry_clampedOpinionField hφ hw_valid hw_cont)
    (norm_clampedOpinionField_sub_le hφ hw_valid) 0 x₀ t

/-- Forward invariance of `[-1, 1]^N` along `opinionTrajectory`. -/
theorem isBoundedOpinion_opinionTrajectory {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : ℝ → Fin N → Fin N → ℝ}
    (hw_valid : ∀ t ≥ 0, IsNetworkWeight (w t))
    (hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0))
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀) {t : ℝ} (ht : 0 ≤ t) :
    IsBoundedOpinion (opinionTrajectory φ w x₀ t) := by
  rw [isBoundedOpinion_iff]
  intro i
  have hderiv_coord : ∀ s : ℝ, ∀ k : Fin N,
      HasDerivAt (fun r ↦ opinionTrajectory φ w x₀ r k)
        (clampedOpinionField φ w s (opinionTrajectory φ w x₀ s) k) s := fun s k ↦
    hasDerivAt_pi.mp (hasDerivAt_opinionTrajectory_clamped hφ hw_valid hw_cont x₀ s) k
  have hcont_coord : ∀ k : Fin N, ContinuousOn (fun r ↦ opinionTrajectory φ w x₀ r k) (Icc 0 t) :=
    fun k s _ ↦ (hderiv_coord s k).continuousAt.continuousWithinAt
  have hupper := finite_barrier_le_zero (ι := Fin N) (δ := 1) zero_lt_one
    (g := fun k s ↦ opinionTrajectory φ w x₀ s k - 1) (t₁ := 0) (T := t)
    (fun k ↦ (hcont_coord k).sub continuousOn_const)
    (fun k ↦ by simp [(isBoundedOpinion_iff.mp hx₀ k).2])
    (fun τ hτ k _ hmax _ ↦ by
      have hmax_clamp : ∀ j : Fin N,
          clampOpinion (opinionTrajectory φ w x₀ τ) j ≤
            clampOpinion (opinionTrajectory φ w x₀ τ) k := fun j ↦ by
        simp only [clampOpinion_apply]
        exact max_le_max_left (-1) (min_le_min_left 1 (by linarith [hmax j]))
      refine ⟨clampedOpinionField φ w τ (opinionTrajectory φ w x₀ τ) k,
        opinionDrift_nonpos_of_max hφ (hw_valid (max 0 τ) (le_max_left 0 τ))
          (isBoundedOpinion_clampOpinion _) hmax_clamp, ?_⟩
      simpa using (hderiv_coord τ k).hasDerivWithinAt.sub_const 1)
    t ⟨ht, le_rfl⟩ i
  have hlower := finite_barrier_le_zero (ι := Fin N) (δ := 1) zero_lt_one
    (g := fun k s ↦ -1 - opinionTrajectory φ w x₀ s k) (t₁ := 0) (T := t)
    (fun k ↦ continuousOn_const.sub (hcont_coord k))
    (fun k ↦ by simp [(isBoundedOpinion_iff.mp hx₀ k).1])
    (fun τ hτ k _ hmax _ ↦ by
      have hmin_clamp : ∀ j : Fin N,
          clampOpinion (opinionTrajectory φ w x₀ τ) k ≤
            clampOpinion (opinionTrajectory φ w x₀ τ) j := fun j ↦ by
        simp only [clampOpinion_apply]
        exact max_le_max_left (-1) (min_le_min_left 1 (by linarith [hmax j]))
      refine ⟨-clampedOpinionField φ w τ (opinionTrajectory φ w x₀ τ) k,
        neg_nonpos.mpr (opinionDrift_nonneg_of_min hφ (hw_valid (max 0 τ) (le_max_left 0 τ))
          (isBoundedOpinion_clampOpinion _) hmin_clamp), ?_⟩
      simpa using (hderiv_coord τ k).hasDerivWithinAt.const_sub (-1))
    t ⟨ht, le_rfl⟩ i
  exact ⟨by linarith, by linarith⟩

/-- For `t ≥ 0` and `x₀ ∈ [-1, 1]^N`, `opinionTrajectory φ w x₀` satisfies the unclamped opinion
ODE `dx_i/dt = opinionDrift φ (w t) (x t) i`. -/
theorem hasDerivAt_opinionTrajectory {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : ℝ → Fin N → Fin N → ℝ}
    (hw_valid : ∀ t ≥ 0, IsNetworkWeight (w t))
    (hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0))
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s ↦ opinionTrajectory φ w x₀ s i)
      (opinionDrift φ (w t) (opinionTrajectory φ w x₀ t) i) t := by
  have h1 := hasDerivAt_opinionTrajectory_clamped hφ hw_valid hw_cont x₀ t
  rw [clampedOpinionField_of_isBoundedOpinion φ w ht
    (isBoundedOpinion_opinionTrajectory hφ hw_valid hw_cont hx₀ ht)] at h1
  exact hasDerivAt_pi.mp h1 i

/-- Canonical packaging of `(opinionTrajectory φ w x₀, w)` into `IsControlledODESolution`. -/
theorem isControlledODESolution_opinionTrajectory {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) (f : ℝ → ℝ → ℝ)
    {u w : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ}
    (hx₀ : IsBoundedOpinion x₀)
    (hw_valid : ∀ t ≥ 0, IsNetworkWeight (w t))
    (hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Ici 0))
    (hw_int : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
      IntervalIntegrable (fun s ↦ f (u s i j) (w s i j)) volume 0 t ∧
        w t i j = w 0 i j + ∫ s in (0 : ℝ)..t, f (u s i j) (w s i j)) :
    IsControlledODESolution φ f u (opinionTrajectory φ w x₀) w where
  valid_x _ ht := isBoundedOpinion_opinionTrajectory hφ hw_valid hw_cont hx₀ ht
  valid_w := hw_valid
  cont_x i _ ht :=
    (hasDerivAt_opinionTrajectory hφ hw_valid hw_cont hx₀ ht i).continuousAt.continuousWithinAt
  cont_w := hw_cont
  deriv_x _ ht i :=
    (hasDerivAt_opinionTrajectory hφ hw_valid hw_cont hx₀ ht i).hasDerivWithinAt
  weight_int := hw_int

/-- Uniqueness of the opinion trajectory on `[0, ∞)`: any solution `(x, w)` of
`IsControlledODESolution` coincides with `opinionTrajectory φ w (x 0)` for all `t ≥ 0`. -/
theorem eq_opinionTrajectory_of_isControlledODESolution {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hφ : IsInteractionFunction φ L_φ) (hsol : IsControlledODESolution φ f u x w)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = opinionTrajectory φ w (x 0) t := by
  have hcont_F : ContinuousOn (uncurry (clampedOpinionField φ w)) (Icc 0 t ×ˢ univ) :=
    (continuous_uncurry_clampedOpinionField hφ hsol.valid_w hsol.cont_w).continuousOn
  have hlip_F : ∀ s ∈ Icc (0 : ℝ) t, ∀ y₁ y₂ : Fin N → ℝ,
      ‖clampedOpinionField φ w s y₁ - clampedOpinionField φ w s y₂‖ ≤
        (2 * (2 * (L_φ : ℝ) + 1) * N) * ‖y₁ - y₂‖ :=
    fun s _ ↦ norm_clampedOpinionField_sub_le hφ hsol.valid_w s
  have hEq := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := 0) (b := t)
    ⟨le_rfl, ht⟩ hcont_F hlip_F
    (continuousOn_pi.mpr fun i ↦ (hsol.cont_x i).mono Icc_subset_Ici_self) rfl
    (fun s hs ↦ by
      rw [clampedOpinionField_of_isBoundedOpinion φ w hs.1 (hsol.valid_x s hs.1),
        hasDerivWithinAt_pi]
      intro i
      exact (hsol.deriv_x s hs.1 i).mono Icc_subset_Ici_self)
    ⟨ht, le_rfl⟩
  rw [hEq, opinionTrajectory_def, ODE.nonautFlowGlobal_eq_nonautFlow (a := 0) (b := t)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hcont_F hlip_F]

/-- Finite-horizon Grönwall perturbation bound comparing `opinionTrajectory φ w₁ x₀` and
`opinionTrajectory φ w₂ y₀` when network weights differ pointwise by at most `δ` on `[0, T]`. -/
theorem norm_opinionTrajectory_sub_le {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w₁ w₂ : ℝ → Fin N → Fin N → ℝ}
    (hw₁_valid : ∀ t ≥ 0, IsNetworkWeight (w₁ t))
    (hw₁_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w₁ t i j) (Ici 0))
    (hw₂_valid : ∀ t ≥ 0, IsNetworkWeight (w₂ t))
    (hw₂_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w₂ t i j) (Ici 0))
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hw_diff : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, |w₁ s i j - w₂ s i j| ≤ δ)
    (x₀ y₀ : Fin N → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖opinionTrajectory φ w₁ x₀ t - opinionTrajectory φ w₂ y₀ t‖ ≤
      gronwallBound ‖x₀ - y₀‖ (2 * (2 * (L_φ : ℝ) + 1) * N) (4 * N * δ) t := by
  have hcont₁ : ContinuousOn (uncurry (clampedOpinionField φ w₁)) (Icc 0 T ×ˢ univ) :=
    (continuous_uncurry_clampedOpinionField hφ hw₁_valid hw₁_cont).continuousOn
  have hcont₂ : ContinuousOn (uncurry (clampedOpinionField φ w₂)) (Icc 0 T ×ˢ univ) :=
    (continuous_uncurry_clampedOpinionField hφ hw₂_valid hw₂_cont).continuousOn
  have hlip₁ : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x y,
      ‖clampedOpinionField φ w₁ τ x - clampedOpinionField φ w₁ τ y‖ ≤
        (2 * (2 * (L_φ : ℝ) + 1) * N) * ‖x - y‖ :=
    fun τ _ ↦ norm_clampedOpinionField_sub_le hφ hw₁_valid τ
  have hlip₂ : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x y,
      ‖clampedOpinionField φ w₂ τ x - clampedOpinionField φ w₂ τ y‖ ≤
        (2 * (2 * (L_φ : ℝ) + 1) * N) * ‖x - y‖ :=
    fun τ _ ↦ norm_clampedOpinionField_sub_le hφ hw₂_valid τ
  have hpert : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x : Fin N → ℝ,
      ‖clampedOpinionField φ w₁ τ x - clampedOpinionField φ w₂ τ x‖ ≤ 4 * N * δ := by
    intro τ hτ x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs, clampedOpinionField_apply, max_eq_right hτ.1,
      opinionDrift_apply, mul_assoc]
    set k₁ := inDegree (w₁ τ) i
    set k₂ := inDegree (w₂ τ) i
    have hk₁_ge : 1 ≤ k₁ := (hw₁_valid τ hτ.1).one_le_inDegree i
    have hk₂_ge : 1 ≤ k₂ := (hw₂_valid τ hτ.1).one_le_inDegree i
    have hk₁_pos : 0 < k₁ := (hw₁_valid τ hτ.1).inDegree_pos i
    have hk₂_pos : 0 < k₂ := (hw₂_valid τ hτ.1).inDegree_pos i
    set α : Fin N → ℝ := fun j ↦
      φ |clampOpinion x j - clampOpinion x i| * (clampOpinion x j - clampOpinion x i)
    have hα_le : ∀ j : Fin N, |α j| ≤ 2 := fun j ↦ by
      have hj := clampOpinion_mem_Icc x j
      have hi := clampOpinion_mem_Icc x i
      have hdist : |clampOpinion x j - clampOpinion x i| ∈ Icc (0 : ℝ) 2 :=
        ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hj.1, hi.2], by linarith [hj.2, hi.1]⟩⟩
      dsimp [α]
      rw [abs_mul, abs_of_nonneg (hφ.nonneg hdist)]
      nlinarith [hφ.le_one hdist, hdist.1, hdist.2]
    set S₁ := ∑ j : Fin N, w₁ τ i j * α j
    set S₂ := ∑ j : Fin N, w₂ τ i j * α j
    have hsplit : (1 / k₁) * S₁ - (1 / k₂) * S₂ =
        (1 / k₁) * (S₁ - S₂) + ((k₂ - k₁) / (k₁ * k₂)) * S₂ := by
      field_simp [hk₁_pos.ne', hk₂_pos.ne']
      ring
    change |(1 / k₁) * S₁ - (1 / k₂) * S₂| ≤ 4 * (N * δ)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hS_diff : |S₁ - S₂| ≤ 2 * N * δ := by
      dsimp [S₁, S₂]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin N, |w₁ τ i j * α j - w₂ τ i j * α j|
        _ ≤ ∑ _j : Fin N, 2 * δ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sub_mul, abs_mul]
            nlinarith [hw_diff τ hτ i j, hα_le j, abs_nonneg (w₁ τ i j - w₂ τ i j)]
        _ = 2 * N * δ := by simp [mul_comm, mul_left_comm]
    have hk_diff : |k₂ - k₁| ≤ N * δ := by
      dsimp [k₁, k₂]
      rw [inDegree_apply, inDegree_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin N, |w₂ τ i j - w₁ τ i j|
        _ ≤ ∑ _j : Fin N, δ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_sub_comm]; exact hw_diff τ hτ i j
        _ = N * δ := by simp
    have hS₂_le : |S₂| ≤ 2 * k₂ := by
      dsimp [S₂]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin N, |w₂ τ i j * α j|
        _ ≤ ∑ j : Fin N, w₂ τ i j * 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ((hw₂_valid τ hτ.1).nonneg i j)]
            exact mul_le_mul_of_nonneg_left (hα_le j) ((hw₂_valid τ hτ.1).nonneg i j)
        _ = 2 * k₂ := by rw [← Finset.sum_mul, mul_comm, ← inDegree_apply]
    have hterm1 : |(1 / k₁) * (S₁ - S₂)| ≤ 2 * N * δ := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hk₁_pos)]
      have : 1 / k₁ ≤ 1 := by rw [div_le_iff₀ hk₁_pos, one_mul]; exact hk₁_ge
      nlinarith [abs_nonneg (S₁ - S₂)]
    have hterm2 : |((k₂ - k₁) / (k₁ * k₂)) * S₂| ≤ 2 * N * δ := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hk₁_pos hk₂_pos)]
      have h1 : |k₂ - k₁| / (k₁ * k₂) * |S₂| ≤ (N * δ) / (k₁ * k₂) * (2 * k₂) :=
        mul_le_mul (div_le_div_of_nonneg_right hk_diff (by positivity)) hS₂_le
          (abs_nonneg _) (by positivity)
      have h2 : (N * δ) / (k₁ * k₂) * (2 * k₂) = (2 * N * δ) / k₁ := by
        field_simp [hk₁_pos.ne', hk₂_pos.ne']
      have h3 : (2 * N * δ) / k₁ ≤ 2 * N * δ :=
        div_le_self (by positivity) hk₁_ge
      linarith
    linarith
  have hd := ODE.dist_nonautFlow_le (a := 0) (b := T) (t₀ := 0) (t := t)
    ⟨le_rfl, hT⟩ ht hcont₁ hlip₁ hcont₂ hlip₂ hpert x₀ y₀
  rw [opinionTrajectory_def, opinionTrajectory_def,
    ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ ht hcont₁ hlip₁,
    ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ ht hcont₂ hlip₂]
  simpa [dist_eq_norm, sub_zero, abs_of_nonneg ht.1] using hd

end Papers.arxiv_2404_09849
