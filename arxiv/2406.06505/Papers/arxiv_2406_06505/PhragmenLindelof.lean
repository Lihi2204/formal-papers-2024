/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Biagi, Fabio Punzo,
   "Phragm\`en-Lindel\"of type theorems for elliptic equations on infinite graphs",
   arXiv:2406.06505, https://arxiv.org/abs/2406.06505, DOI:
   https://doi.org/10.1007/s11118-025-10259-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06505.Framework
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.LiminfLimsup

/-!
# Phragmèn–Lindelöf Principles and Uniqueness on Infinite Weighted Graphs

This module formalizes the general and bounded-outer-degree Phragmèn–Lindelöf principles and
their uniqueness corollaries for elliptic equations $\Delta u - V u = f$ on infinite connected
locally finite weighted graphs from arXiv:2406.06505 (*Phragmèn-Lindelöf type theorems for
elliptic equations on infinite graphs* by Stefano Biagi and Fabio Punzo), using standard Lean
axioms.

## Main declarations

- **Barrier normalization**: `shiftedBarrier`, `shiftedBarrier_def`, `shiftedBarrier_apply`,
  `shiftedBarrier_le_neg_one`, `shiftedBarrier_isSubsol`.
- **General Phragmèn–Lindelöf principle**: `phragmen_lindelof_general`,
  `phragmen_lindelof_general_combDist`.
- **Bounded-outer-degree Phragmèn–Lindelöf theorem**: `tildeZRadial`, `tildeZRadial_def`,
  `tildeZRadial_apply`, `phragmen_lindelof_outerDegree`.
- **Uniqueness corollaries**: `uniqueness_general`, `uniqueness_outerDegree`.
- **Witnesses**: `exists_phragmen_lindelof_outerDegree_witness_natRayGraph`,
  `exists_not_phragmen_lindelof_general_without_finite_balls`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 Proposition 3.2: `phragmen_lindelof_general`,
  `phragmen_lindelof_general_combDist`,
  `exists_not_phragmen_lindelof_general_without_finite_balls`.
- Section 3.1 Theorem 3.3 (`\label{cor1}`, `\eqref{e15p}`–`\eqref{e40f}`): `tildeZRadial`,
  `phragmen_lindelof_outerDegree`.
- Section 3.1 Corollary 3.4 & Corollary 3.5:
  `uniqueness_general`, `uniqueness_outerDegree`.
- Section 5 Lemma 5.1 (`\label{lemma1}`, `\eqref{e5p}`–`\eqref{e8p}`) and proofs:
  `shiftedBarrier`, `shiftedBarrier_le_neg_one`,
  `shiftedBarrier_isSubsol`.

## References

- Stefano Biagi and Fabio Punzo, *Phragmèn-Lindelöf type theorems for elliptic equations on
  infinite graphs*, arXiv:2406.06505 (2024).
-/

public section

namespace Papers.arxiv_2406_06505

open WeightedGraph

section BarrierNormalization

variable {G : Type*}

/-- Normalized barrier $\bar{Z}(x) := Z(x) - H - 1$. -/
@[expose] def shiftedBarrier (Z : G → ℝ) (H : ℝ) (x : G) : ℝ :=
  Z x - H - 1

/-- Definitional unfolding of `shiftedBarrier`. -/
lemma shiftedBarrier_def (Z : G → ℝ) (H : ℝ) (x : G) :
    shiftedBarrier Z H x = Z x - H - 1 := rfl

/-- Pointwise evaluation of `shiftedBarrier`. -/
@[simp]
lemma shiftedBarrier_apply (Z : G → ℝ) (H : ℝ) (x : G) :
    shiftedBarrier Z H x = Z x - H - 1 := rfl

/-- If `Z x ≤ H` everywhere, then `shiftedBarrier Z H x ≤ -1`. -/
theorem shiftedBarrier_le_neg_one {Z : G → ℝ} {H : ℝ} (hZ : ∀ x, Z x ≤ H) (x : G) :
    shiftedBarrier Z H x ≤ -1 := by
  rw [shiftedBarrier_def]
  linarith [hZ x]

/-- If `0 ≤ V`, `Δ Z ≥ -V`, and `Z ≤ H`, then `shiftedBarrier Z H` is a global subsolution of
$\Delta w - V w = 0$. -/
theorem shiftedBarrier_isSubsol {ω : G → G → ℝ} {μ V Z : G → ℝ} {H : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hZ_lap : ∀ x, -V x ≤ weightedGraphLaplacian ω μ Z x)
    (hZ : ∀ x, Z x ≤ H) :
    IsSubsol ω μ V Set.univ 0 (shiftedBarrier Z H) := by
  rw [isSubsol_iff]
  intro x _
  have hbar_eq : shiftedBarrier Z H = fun y ↦ Z y + (-H - 1) := by
    ext y
    rw [shiftedBarrier_def]
    ring
  rw [hbar_eq, weightedGraphLaplacian_add_const, Pi.zero_apply]
  have hmul : 0 ≤ V x * (H - Z x) := mul_nonneg (hV x) (sub_nonneg.mpr (hZ x))
  linarith [hZ_lap x]

end BarrierNormalization

section GeneralPhragmenLindelof

variable {G : Type*}

private lemma eventually_outside_ball_of_comap {G : Type*} [PseudoMetricSpace G] (x₀ : G)
    {P : G → Prop} (hP : ∀ᶠ x in Filter.atTop.comap (fun x ↦ dist x x₀), P x) :
    ∃ R : ℝ, ∀ x ∈ (Metric.ball x₀ R)ᶜ, P x := by
  rw [Filter.eventually_comap] at hP
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hP
  refine ⟨R, fun x hx ↦ hR (dist x x₀) ?_ x rfl⟩
  rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hx
  exact hx

/-- **General Phragmèn–Lindelöf Principle**: on an infinite connected locally finite weighted graph
equipped with a pseudo-metric whose balls around `x₀` are finite, if `Z` is bounded above with
$\Delta Z \ge -V$ and $Z(x) \to -\infty$ as $d(x, x_0) \to \infty$, then any subsolution $u$ of
$\Delta u - V u = 0$ whose ratio $u(x) / |Z(x)|$ is bounded above at infinity and satisfies
$\limsup_{d(x, x_0) \to \infty} u(x) / |Z(x)| \le 0$ satisfies $u \le 0$ everywhere. -/
theorem phragmen_lindelof_general [Infinite G] [PseudoMetricSpace G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 ≤ V x) (x₀ : G) (hballs : ∀ R : ℝ, (Metric.ball x₀ R).Finite)
    {Z : G → ℝ} (hZ_bdd : BddAbove (Set.range Z))
    (hZ_lap : ∀ x, -V x ≤ weightedGraphLaplacian ω μ Z x)
    (hZ_lim : Filter.Tendsto Z (Filter.atTop.comap (fun x ↦ dist x x₀)) Filter.atBot)
    {u : G → ℝ} (hu_sub : IsSubsol ω μ V Set.univ 0 u)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) (fun x ↦ u x / |Z x|))
    (hu_growth : Filter.limsup (fun x ↦ u x / |Z x|)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) ≤ 0) :
    ∀ x : G, u x ≤ 0 := by
  obtain ⟨H, hH⟩ := hZ_bdd
  have hZH : ∀ x, Z x ≤ H := fun x ↦ hH ⟨x, rfl⟩
  let Zbar := shiftedBarrier Z H
  have hZbar_le : ∀ x, Zbar x ≤ -1 := shiftedBarrier_le_neg_one hZH
  have hZbar_sub : IsSubsol ω μ V Set.univ 0 Zbar := shiftedBarrier_isSubsol hV hZ_lap hZH
  have h_alpha : ∀ α : ℝ, 0 < α → ∀ x : G, u x ≤ -α * Zbar x := by
    intro α hα
    let Zα : G → ℝ := (-α) • Zbar
    have hZα_sup : IsSupersol ω μ V Set.univ 0 Zα := by
      have h1 := isSupersol_neg_of_isSubsol (isSubsol_smul_nonneg hα.le hZbar_sub)
      have h2 : -(α • (0 : G → ℝ)) = 0 := by ext; simp
      have h3 : -(α • Zbar) = Zα := by ext; simp [Zα]
      rwa [h2, h3] at h1
    have hZ_large : ∀ᶠ x in Filter.atTop.comap (fun x ↦ dist x x₀),
        Z x ≤ -(2 * |H + 1| + 1) :=
      Filter.tendsto_atBot.mp hZ_lim (-(2 * |H + 1| + 1))
    have hu_small : ∀ᶠ x in Filter.atTop.comap (fun x ↦ dist x x₀),
        u x / |Z x| < α / 2 :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hu_growth (half_pos hα)) hu_bdd
    have hev : ∀ᶠ x in Filter.atTop.comap (fun x ↦ dist x x₀), u x ≤ Zα x := by
      filter_upwards [hZ_large, hu_small] with x hxZ hxu
      have hH1 : -(H + 1) ≤ |H + 1| := neg_le_abs (H + 1)
      have hZ_neg : Z x < 0 := by linarith [abs_nonneg (H + 1)]
      have habsZ : |Z x| = -Z x := abs_of_neg hZ_neg
      have habsZ_pos : 0 < |Z x| := by
        rw [habsZ]
        linarith
      have hZbar_neg : -Zbar x = |Z x| + (H + 1) := by
        dsimp only [Zbar]
        rw [shiftedBarrier_def, habsZ]
        ring
      have hcomp : |Z x| ≤ 2 * (-Zbar x) := by linarith
      have hu_lt : u x < (α / 2) * |Z x| := (div_lt_iff₀ habsZ_pos).mp hxu
      have hle : (α / 2) * |Z x| ≤ Zα x := by
        simp only [Zα, Pi.smul_apply, smul_eq_mul]
        nlinarith
      exact (hu_lt.trans_le hle).le
    obtain ⟨R, hR⟩ := eventually_outside_ball_of_comap x₀ hev
    have hwmp := weak_maximum_principle_le hω hfin hconn hμ hV (hballs R)
      ⟨isSubsol_mono_set (Set.subset_univ _) hu_sub, hR⟩
      ⟨isSupersol_mono_set (Set.subset_univ _) hZα_sup, fun _ _ ↦ le_rfl⟩
    intro x
    by_cases hx : x ∈ Metric.ball x₀ R
    · exact hwmp x hx
    · exact hR x hx
  intro x
  by_contra hnot
  push Not at hnot
  have hpos_bar : 0 < -Zbar x := by linarith [hZbar_le x]
  have hne_bar : Zbar x ≠ 0 := by linarith
  have hα_pos : 0 < u x / (2 * (-Zbar x)) := div_pos hnot (by positivity)
  have hle := h_alpha (u x / (2 * (-Zbar x))) hα_pos x
  have heq : -(u x / (2 * (-Zbar x))) * Zbar x = u x / 2 := by
    field_simp [hne_bar]
  linarith

/-- Specialization of `phragmen_lindelof_general` to the combinatorial graph metric
`combDist ω hω` on a connected locally finite weighted graph. -/
theorem phragmen_lindelof_general_combDist [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 ≤ V x) (x₀ : G) {Z : G → ℝ} (hZ_bdd : BddAbove (Set.range Z))
    (hZ_lap : ∀ x, -V x ≤ weightedGraphLaplacian ω μ Z x)
    (hZ_lim : Filter.Tendsto Z
      (Filter.atTop.comap (fun x ↦ (combDist ω hω x x₀ : ℝ))) Filter.atBot)
    {u : G → ℝ} (hu_sub : IsSubsol ω μ V Set.univ 0 u)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.atTop.comap (fun x ↦ (combDist ω hω x x₀ : ℝ))) (fun x ↦ u x / |Z x|))
    (hu_growth : Filter.limsup (fun x ↦ u x / |Z x|)
      (Filter.atTop.comap (fun x ↦ (combDist ω hω x x₀ : ℝ))) ≤ 0) :
    ∀ x : G, u x ≤ 0 := by
  let _ : MetricSpace G := combMetricSpace ω hω hconn
  refine phragmen_lindelof_general hω hfin hconn hμ hV x₀ (fun R ↦ ?_) hZ_bdd hZ_lap hZ_lim
    hu_sub hu_bdd hu_growth
  refine (finite_combDist_le hfin hconn x₀ (Nat.floor (max R 0))).subset fun y hy ↦ ?_
  rw [Metric.mem_ball, combMetricSpace_dist, combDist_comm] at hy
  rw [Set.mem_ofPred_eq]
  have hle : (combDist ω hω x₀ y : ℝ) ≤ max R 0 := le_max_of_le_left hy.le
  exact Nat.le_floor hle

end GeneralPhragmenLindelof

section OuterDegreePhragmenLindelof

variable {G : Type*}

/-- Radial growth-scale function $\tilde{Z}(x)$: $-\rho(x, \Omega)^{1 - \alpha}$ for $\alpha < 1$,
and $-\log \rho(x, \Omega)$ for $\alpha = 1$. -/
@[expose] noncomputable def tildeZRadial (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G)
    (α : ℝ) (x : G) : ℝ :=
  if α < 1 then -((distToSet ω hω x Ω : ℝ) ^ (1 - α))
  else -Real.log (distToSet ω hω x Ω : ℝ)

/-- Definitional unfolding of `tildeZRadial`. -/
lemma tildeZRadial_def (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G)
    (α : ℝ) (x : G) :
    tildeZRadial ω hω Ω α x =
      if α < 1 then -((distToSet ω hω x Ω : ℝ) ^ (1 - α))
      else -Real.log (distToSet ω hω x Ω : ℝ) := rfl

/-- Pointwise evaluation of `tildeZRadial`. -/
@[simp]
lemma tildeZRadial_apply (ω : G → G → ℝ) (hω : IsGraphWeight ω) (Ω : Set G)
    (α : ℝ) (x : G) :
    tildeZRadial ω hω Ω α x =
      if α < 1 then -((distToSet ω hω x Ω : ℝ) ^ (1 - α))
      else -Real.log (distToSet ω hω x Ω : ℝ) := rfl

private lemma comap_combDist_eq_comap_distToSet {ω : G → G → ℝ} {hω : IsGraphWeight ω}
    (hconn : (supportGraph ω hω).Connected) {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty)
    {x₀ : G} (hx₀ : x₀ ∈ Ω) :
    (Filter.atTop : Filter ℝ).comap (fun x ↦ (combDist ω hω x x₀ : ℝ)) =
      (Filter.atTop : Filter ℕ).comap (fun x ↦ distToSet ω hω x Ω) := by
  let d₀ : ℕ := ∑ y ∈ hΩ.toFinset, combDist ω hω y x₀
  have hbound : ∀ x : G, distToSet ω hω x Ω ≤ combDist ω hω x x₀ ∧
      combDist ω hω x x₀ ≤ distToSet ω hω x Ω + d₀ := by
    intro x
    refine ⟨distToSet_le_combDist hconn hx₀, ?_⟩
    obtain ⟨y, hyΩ, hy⟩ := exists_mem_combDist_eq_distToSet hconn hΩne x
    have hyd₀ : combDist ω hω y x₀ ≤ d₀ :=
      Finset.single_le_sum (f := fun z ↦ combDist ω hω z x₀) (fun _ _ ↦ Nat.zero_le _)
        (hΩ.mem_toFinset.mpr hyΩ)
    have htri := combDist_triangle hconn x y x₀
    omega
  refine Filter.ext fun S ↦ ?_
  simp only [Filter.mem_comap]
  constructor
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hT
    refine ⟨Set.Ici ⌈max R 0⌉₊, Filter.eventually_ge_atTop _, fun x hx ↦ hTS (hR _ ?_)⟩
    have h1 : (⌈max R 0⌉₊ : ℝ) ≤ (distToSet ω hω x Ω : ℝ) := Nat.cast_le.mpr hx
    have h2 : (distToSet ω hω x Ω : ℝ) ≤ (combDist ω hω x x₀ : ℝ) :=
      Nat.cast_le.mpr (hbound x).1
    exact (le_max_left R 0).trans ((Nat.le_ceil _).trans (h1.trans h2))
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hT
    refine ⟨Set.Ici ((N + d₀ : ℕ) : ℝ), Filter.eventually_ge_atTop _, fun x hx ↦ hTS (hN _ ?_)⟩
    have h2 : N + d₀ ≤ combDist ω hω x x₀ := Nat.cast_le.mp hx
    have h3 : combDist ω hω x x₀ ≤ distToSet ω hω x Ω + d₀ := (hbound x).2
    dsimp only
    dsimp only [d₀] at h2 h3
    omega

private lemma limsup_le_zero_of_eventually_lt {α : Type*} {F : Filter α} {g : α → ℝ}
    (h : ∀ y : ℝ, 0 < y → ∀ᶠ x in F, g x < y) :
    Filter.limsup g F ≤ 0 := by
  by_cases hbdd : BddBelow {a : ℝ | ∀ᶠ x in F, g x ≤ a}
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact csInf_le hbdd ((h ε hε).mono fun _ hx ↦ hx.le)
  · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hbdd]

private lemma limsup_le_zero_of_scale_dom {α : Type*} {F : Filter α} {u Z Ztilde : α → ℝ}
    {M : ℝ} (hM : 0 < M)
    (hdom : ∀ᶠ x in F, M * |Ztilde x| ≤ |Z x| ∧ 0 < |Ztilde x|)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ u x / |Ztilde x|))
    (hlim : Filter.limsup (fun x ↦ u x / |Ztilde x|) F ≤ 0) :
    Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ u x / |Z x|) ∧
      Filter.limsup (fun x ↦ u x / |Z x|) F ≤ 0 := by
  have hpt : ∀ᶠ x in F, u x / |Z x| ≤ max (M⁻¹ * (u x / |Ztilde x|)) 0 := by
    refine hdom.mono fun x ⟨hMZ, hZt_pos⟩ ↦ ?_
    have hZ_pos : 0 < |Z x| := lt_of_lt_of_le (mul_pos hM hZt_pos) hMZ
    by_cases hu : u x ≤ 0
    · exact le_max_of_le_right (div_nonpos_of_nonpos_of_nonneg hu hZ_pos.le)
    · push Not at hu
      refine le_max_of_le_left ?_
      have h1 : u x / |Z x| ≤ u x / (M * |Ztilde x|) :=
        div_le_div_of_nonneg_left hu.le (mul_pos hM hZt_pos) hMZ
      have h2 : u x / (M * |Ztilde x|) = M⁻¹ * (u x / |Ztilde x|) := by
        field_simp [hM.ne', hZt_pos.ne']
      linarith
  have hbdd_scaled : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ M⁻¹ * (u x / |Ztilde x|)) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨M⁻¹ * B, ?_⟩
    rw [Filter.eventually_map] at hB ⊢
    exact hB.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hM.le)
  have hbdd_max : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ max (M⁻¹ * (u x / |Ztilde x|)) 0) := by
    obtain ⟨B, hB⟩ := hbdd_scaled
    refine ⟨max B 0, ?_⟩
    rw [Filter.eventually_map] at hB ⊢
    exact hB.mono fun x hx ↦ max_le_max hx le_rfl
  have hbdd_Z : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ u x / |Z x|) := by
    obtain ⟨B, hB⟩ := hbdd_max
    refine ⟨B, ?_⟩
    rw [Filter.eventually_map] at hB ⊢
    filter_upwards [hpt, hB] with x hx1 hx2
    exact hx1.trans hx2
  refine ⟨hbdd_Z, limsup_le_zero_of_eventually_lt fun b hb ↦ ?_⟩
  have hMb : 0 < M * b := mul_pos hM hb
  have hev : ∀ᶠ x in F, u x / |Ztilde x| < M * b :=
    Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hMb) hbdd
  filter_upwards [hpt, hev] with x hx_pt hx_lt
  have hmul : M⁻¹ * (u x / |Ztilde x|) < M⁻¹ * (M * b) :=
    mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr hM)
  have hsimp : M⁻¹ * (M * b) = b := inv_mul_cancel_left₀ hM.ne' b
  have hmax : max (M⁻¹ * (u x / |Ztilde x|)) 0 < b := max_lt (by linarith) hb
  exact lt_of_le_of_lt hx_pt hmax

private lemma rpow_sub_rpow_le_of_le_one {r β : ℝ} (hr : 1 ≤ r) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (r + 1) ^ β - r ^ β ≤ β * r ^ (β - 1) := by
  have hr_pos : 0 < r := by linarith
  have hw1 : 0 ≤ β := hβ0.le
  have hw2 : 0 ≤ 1 - β := by linarith
  have hw_sum : β + (1 - β) = 1 := by ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (by positivity : 0 ≤ 1 + r⁻¹) zero_le_one hw_sum
  rw [Real.one_rpow, mul_one] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hr_pos.le β)
  have hleft : r ^ β * (1 + r⁻¹) ^ β = (r + 1) ^ β := by
    rw [← Real.mul_rpow hr_pos.le (by positivity)]
    congr 1
    field_simp [hr_pos.ne']
  have hright : r ^ β * (β * (1 + r⁻¹) + (1 - β) * 1) = r ^ β + β * (r ^ β * r⁻¹) := by ring
  have hrpow_sub : r ^ β * r⁻¹ = r ^ (β - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one]
  rw [hleft, hright, hrpow_sub] at hmul
  linarith

private lemma log_add_three_sub_le {r : ℝ} (hr : 1 ≤ r) :
    Real.log (2 + (r + 1)) - Real.log (2 + r) ≤ (1 + r)⁻¹ := by
  have hr2 : 0 < 2 + r := by linarith
  have hr3 : 0 < 2 + (r + 1) := by linarith
  rw [← Real.log_div hr3.ne' hr2.ne']
  have hlog : Real.log ((2 + (r + 1)) / (2 + r)) ≤ (2 + (r + 1)) / (2 + r) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr3 hr2)
  have hfrac : (2 + (r + 1)) / (2 + r) - 1 = (2 + r)⁻¹ := by
    field_simp [hr2.ne']
    ring
  have hinv : (2 + r)⁻¹ ≤ (1 + r)⁻¹ := by
    exact inv_anti₀ (by linarith) (by linarith)
  linarith

/-- **Bounded-Outer-Degree Phragmèn–Lindelöf Theorem**: on an infinite connected locally finite
weighted graph, if the outer degree with respect to a finite nonempty set $\Omega$ satisfies
$\mathfrak{D}_+(x) \le k_0$ outside $\Omega$, $V(x) \ge c_0 [1 + \rho(x, \Omega)]^{-\alpha}$
with $\alpha \in [0, 1]$ and $c_0 > 0$, and $u$ is a global subsolution of $\Delta u - V u = 0$
with $u(x) / |\tilde{Z}(x)|$ bounded above at infinity and
$\limsup_{\rho(x, \Omega) \to \infty} u(x) / |\tilde{Z}(x)| \le 0$, then $u(x) \le 0$ for all
$x \in G$. -/
theorem phragmen_lindelof_outerDegree [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V : G → ℝ} (hμ : ∀ x, 0 < μ x)
    {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hDplus : ∀ x : G, 1 ≤ distToSet ω hω x Ω → outerDegree ω hω μ Ω x ≤ k₀)
    {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 < c₀)
    (hV_lower : ∀ x : G, c₀ * (1 + (distToSet ω hω x Ω : ℝ)) ^ (-α) ≤ V x)
    {u : G → ℝ} (hu_sub : IsSubsol ω μ V Set.univ 0 u)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω))
      (fun x ↦ u x / |tildeZRadial ω hω Ω α x|))
    (hu_growth : Filter.limsup (fun x ↦ u x / |tildeZRadial ω hω Ω α x|)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) ≤ 0) :
    ∀ x : G, u x ≤ 0 := by
  classical
  have hV : ∀ x : G, 0 ≤ V x := fun x ↦ by
    have hbase : 0 < 1 + (distToSet ω hω x Ω : ℝ) := by positivity
    exact (mul_nonneg hc₀.le (Real.rpow_nonneg hbase.le _)).trans (hV_lower x)
  obtain ⟨x₀, hx₀⟩ := hΩne
  have hΩne' : Ω.Nonempty := ⟨x₀, hx₀⟩
  have hcomap := comap_combDist_eq_comap_distToSet hconn hΩ hΩne' hx₀
  by_cases hα_lt : α < 1
  · let β : ℝ := 1 - α
    have hβ0 : 0 < β := by linarith
    have hβ1 : β ≤ 1 := by linarith
    let Z₀ : G → ℝ := fun x ↦ -((distToSet ω hω x Ω : ℝ) ^ β)
    have hZ₀_symm : IsSphericallySymmetric ω hω Ω Z₀ := fun x y hxy ↦ by
      simp only [Z₀, hxy]
    have hZ₀_rad : ∀ r : ℕ, radialVal ω hω Ω Z₀ r = -(r : ℝ) ^ β := fun r ↦ by
      obtain ⟨y, hy⟩ := combSphere_nonempty hfin hconn hΩ hΩne' r
      rw [radialVal_eq_of_mem hZ₀_symm hy]
      simp only [Z₀, mem_combSphere_iff.mp hy]
    let BΩ : ℝ := ∑ y ∈ hΩ.toFinset, |weightedGraphLaplacian ω μ Z₀ y|
    have hBΩ_nn : 0 ≤ BΩ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let C₁ : ℝ := k₀ * β * (2 : ℝ) ^ α + BΩ + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let M : ℝ := c₀ / C₁
    have hM_pos : 0 < M := div_pos hc₀ hC₁_pos
    let Z : G → ℝ := fun x ↦ M * Z₀ x - 1
    have hZ_bdd : BddAbove (Set.range Z) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hnonneg : 0 ≤ (distToSet ω hω x Ω : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
      dsimp only [Z, Z₀]
      nlinarith
    have hZ_lap : ∀ x : G, -V x ≤ weightedGraphLaplacian ω μ Z x := by
      intro x
      have hlap_eq : weightedGraphLaplacian ω μ Z x = M * weightedGraphLaplacian ω μ Z₀ x := by
        have hfn : Z = fun y ↦ (M • Z₀) y + (-1) := by
          ext y
          simp only [Z, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hfn, weightedGraphLaplacian_add_const, weightedGraphLaplacian_smul]
      rw [hlap_eq]
      set r := distToSet ω hω x Ω
      by_cases hr0 : r = 0
      · have hxΩ : x ∈ hΩ.toFinset :=
          hΩ.mem_toFinset.mpr ((distToSet_eq_zero_iff hconn hΩne').mp hr0)
        have hle_BΩ : |weightedGraphLaplacian ω μ Z₀ x| ≤ BΩ :=
          Finset.single_le_sum (f := fun y ↦ |weightedGraphLaplacian ω μ Z₀ y|)
            (fun _ _ ↦ abs_nonneg _) hxΩ
        have hlap0 : -C₁ * (1 + (r : ℝ)) ^ (-α) ≤ weightedGraphLaplacian ω μ Z₀ x := by
          rw [hr0, Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
          have habs := neg_abs_le (weightedGraphLaplacian ω μ Z₀ x)
          have hk_term : 0 ≤ k₀ * β * (2 : ℝ) ^ α :=
            mul_nonneg (mul_nonneg hk₀.le hβ0.le) (Real.rpow_nonneg (by norm_num) α)
          dsimp only [C₁]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlap0 hM_pos.le
        have hMC : M * (-C₁ * (1 + (r : ℝ)) ^ (-α)) = -(c₀ * (1 + (r : ℝ)) ^ (-α)) := by
          dsimp only [M]
          field_simp [hC₁_pos.ne']
        linarith [hV_lower x]
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hr_real : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
        have hrad := weightedGraphLaplacian_of_isSphericallySymmetric hω hfin hconn hΩne' μ
          hZ₀_symm x hr1
        rw [hZ₀_rad, hZ₀_rad, hZ₀_rad] at hrad
        have hinner_nn : 0 ≤ innerDegree ω hω μ Ω x *
            (-((r - 1 : ℕ) : ℝ) ^ β - -(r : ℝ) ^ β) := by
          refine mul_nonneg (innerDegree_nonneg hω (hμ x).le Ω) ?_
          have hle_nat : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
          have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle_nat hβ0.le
          linarith
        have houter_bound : -(k₀ * β * (r : ℝ) ^ (β - 1)) ≤
            outerDegree ω hω μ Ω x * (-((r + 1 : ℕ) : ℝ) ^ β - -(r : ℝ) ^ β) := by
          have hmvt := rpow_sub_rpow_le_of_le_one hr_real hβ0 hβ1
          push_cast
          have hdiff : -(β * (r : ℝ) ^ (β - 1)) ≤ -(((r : ℝ) + 1) ^ β - (r : ℝ) ^ β) := by linarith
          have h1 : outerDegree ω hω μ Ω x * (-(β * (r : ℝ) ^ (β - 1))) ≤
              outerDegree ω hω μ Ω x * (-(((r : ℝ) + 1) ^ β - (r : ℝ) ^ β)) :=
            mul_le_mul_of_nonneg_left hdiff (outerDegree_nonneg hω (hμ x).le Ω)
          have h2 : k₀ * (-(β * (r : ℝ) ^ (β - 1))) ≤
              outerDegree ω hω μ Ω x * (-(β * (r : ℝ) ^ (β - 1))) :=
            mul_le_mul_of_nonpos_right (hDplus x hr1)
              (neg_nonpos.mpr (mul_nonneg hβ0.le (Real.rpow_nonneg (by linarith) _)))
          linarith
        have hratio : (r : ℝ) ^ (β - 1) ≤ (2 : ℝ) ^ α * (1 + (r : ℝ)) ^ (-α) := by
          have hexp : β - 1 = -α := by dsimp only [β]; ring
          rw [hexp]
          have hr_pos : 0 < (r : ℝ) := by linarith
          have h1r_pos : 0 < 1 + (r : ℝ) := by linarith
          have hbase : (1 + (r : ℝ)) / (r : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hr_pos]
            linarith
          have hrpow_div := Real.rpow_le_rpow (div_nonneg h1r_pos.le hr_pos.le) hbase hα0
          rw [Real.div_rpow h1r_pos.le hr_pos.le] at hrpow_div
          have hcancel : (r : ℝ) ^ (-α) * (r : ℝ) ^ α = 1 := by
            rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
          have hcancel1 : (1 + (r : ℝ)) ^ (-α) * (1 + (r : ℝ)) ^ α = 1 := by
            rw [← Real.rpow_add h1r_pos, neg_add_cancel, Real.rpow_zero]
          have hmul_pos : 0 < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr_pos α
          have h1 : (1 + (r : ℝ)) ^ α ≤ (2 : ℝ) ^ α * (r : ℝ) ^ α :=
            (div_le_iff₀ hmul_pos).mp hrpow_div
          have h2 : (1 + (r : ℝ)) ^ (-α) * (1 + (r : ℝ)) ^ α ≤
              (1 + (r : ℝ)) ^ (-α) * ((2 : ℝ) ^ α * (r : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h1r_pos.le _)
          rw [hcancel1] at h2
          have h3 : 1 * (r : ℝ) ^ (-α) ≤
              ((1 + (r : ℝ)) ^ (-α) * ((2 : ℝ) ^ α * (r : ℝ) ^ α)) * (r : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr_pos.le _)
          have hassoc : ((1 + (r : ℝ)) ^ (-α) * ((2 : ℝ) ^ α * (r : ℝ) ^ α)) * (r : ℝ) ^ (-α) =
              ((2 : ℝ) ^ α * (1 + (r : ℝ)) ^ (-α)) * ((r : ℝ) ^ (-α) * (r : ℝ) ^ α) := by ring
          rw [hassoc, hcancel, one_mul, mul_one] at h3
          exact h3
        have hlap_ge : -C₁ * (1 + (r : ℝ)) ^ (-α) ≤ weightedGraphLaplacian ω μ Z₀ x := by
          have hk_mul : -(k₀ * β * ((2 : ℝ) ^ α * (1 + (r : ℝ)) ^ (-α))) ≤
              -(k₀ * β * (r : ℝ) ^ (β - 1)) := by
            have := mul_le_mul_of_nonneg_left hratio (mul_nonneg hk₀.le hβ0.le)
            linarith
          have hBΩ_term : 0 ≤ (BΩ + 1) * (1 + (r : ℝ)) ^ (-α) :=
            mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
          dsimp only [C₁]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlap_ge hM_pos.le
        have hMC : M * (-C₁ * (1 + (r : ℝ)) ^ (-α)) = -(c₀ * (1 + (r : ℝ)) ^ (-α)) := by
          dsimp only [M]
          field_simp [hC₁_pos.ne']
        linarith [hV_lower x]
    have hZ_lim_distToSet : Filter.Tendsto Z
        (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_comap]
      obtain ⟨N, hN⟩ := exists_nat_gt ((max (-b) 0 / M) ^ (1 / β))
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop (max N 1)) fun m hm x hmx ↦ ?_
      set n := distToSet ω hω x Ω
      have hn_eq : n = m := hmx
      have hnN : N ≤ m := (le_max_left N 1).trans hm
      have hn_real : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnN
      have hbase_nn : 0 ≤ max (-b) 0 / M := div_nonneg (le_max_right _ _) hM_pos.le
      have hpow1 : max (-b) 0 / M ≤ (m : ℝ) ^ β := by
        have hlt : (max (-b) 0 / M) ^ (1 / β) ≤ (m : ℝ) := hN.le.trans hn_real
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hlt hβ0.le
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hβ0.ne', Real.rpow_one] at hpow
        exact hpow
      have hmul : max (-b) 0 ≤ M * (m : ℝ) ^ β := (div_le_iff₀' hM_pos).mp hpow1
      have hb_le : -b ≤ max (-b) 0 := le_max_left _ _
      dsimp only [Z, Z₀]
      change M * -((n : ℝ) ^ β) - 1 ≤ b
      rw [hn_eq]
      linarith
    have hdom : ∀ᶠ x in Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω),
        M * |tildeZRadial ω hω Ω α x| ≤ |Z x| ∧ 0 < |tildeZRadial ω hω Ω α x| := by
      rw [Filter.eventually_comap]
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop 2) fun m hm x hmx ↦ ?_
      set n := distToSet ω hω x Ω
      have hn_eq : n = m := hmx
      have hn_pos : (0 : ℝ) < (m : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hrpow_pos : 0 < (m : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
      have hzt : |tildeZRadial ω hω Ω α x| = (m : ℝ) ^ β := by
        simp only [tildeZRadial_apply, hα_lt, ↓reduceIte, abs_neg]
        change |((n : ℝ) ^ β)| = (m : ℝ) ^ β
        rw [hn_eq, abs_of_pos hrpow_pos]
      have hz : |Z x| = M * (m : ℝ) ^ β + 1 := by
        dsimp only [Z, Z₀]
        change |M * -((n : ℝ) ^ β) - 1| = M * (m : ℝ) ^ β + 1
        rw [hn_eq]
        have hneg : M * -((m : ℝ) ^ β) - 1 < 0 := by nlinarith
        rw [abs_of_neg hneg]
        ring
      rw [hzt, hz]
      exact ⟨by linarith, hrpow_pos⟩
    obtain ⟨hbdd_Z, hlim_Z⟩ := limsup_le_zero_of_scale_dom hM_pos hdom hu_bdd hu_growth
    rw [← hcomap] at hZ_lim_distToSet hbdd_Z hlim_Z
    exact phragmen_lindelof_general_combDist hω hfin hconn hμ hV x₀ hZ_bdd hZ_lap
      hZ_lim_distToSet hu_sub hbdd_Z hlim_Z
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp hα_lt)
    subst hα_eq
    let Z₀ : G → ℝ := fun x ↦ -Real.log (2 + (distToSet ω hω x Ω : ℝ))
    have hZ₀_symm : IsSphericallySymmetric ω hω Ω Z₀ := fun x y hxy ↦ by
      simp only [Z₀, hxy]
    have hZ₀_rad : ∀ r : ℕ, radialVal ω hω Ω Z₀ r = -Real.log (2 + (r : ℝ)) := fun r ↦ by
      obtain ⟨y, hy⟩ := combSphere_nonempty hfin hconn hΩ hΩne' r
      rw [radialVal_eq_of_mem hZ₀_symm hy]
      simp only [Z₀, mem_combSphere_iff.mp hy]
    let BΩ : ℝ := ∑ y ∈ hΩ.toFinset, |weightedGraphLaplacian ω μ Z₀ y|
    have hBΩ_nn : 0 ≤ BΩ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let C₁ : ℝ := k₀ + BΩ + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let M : ℝ := c₀ / C₁
    have hM_pos : 0 < M := div_pos hc₀ hC₁_pos
    let Z : G → ℝ := fun x ↦ M * Z₀ x
    have hZ_bdd : BddAbove (Set.range Z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hlog_nn : 0 ≤ Real.log (2 + (distToSet ω hω x Ω : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ distToSet ω hω x Ω from Nat.cast_nonneg _])
      dsimp only [Z, Z₀]
      nlinarith
    have hZ_lap : ∀ x : G, -V x ≤ weightedGraphLaplacian ω μ Z x := by
      intro x
      have hlap_eq : weightedGraphLaplacian ω μ Z x = M * weightedGraphLaplacian ω μ Z₀ x := by
        have hfn : Z = M • Z₀ := rfl
        rw [hfn, weightedGraphLaplacian_smul]
      rw [hlap_eq]
      set r := distToSet ω hω x Ω
      by_cases hr0 : r = 0
      · have hxΩ : x ∈ hΩ.toFinset :=
          hΩ.mem_toFinset.mpr ((distToSet_eq_zero_iff hconn hΩne').mp hr0)
        have hle_BΩ : |weightedGraphLaplacian ω μ Z₀ x| ≤ BΩ :=
          Finset.single_le_sum (f := fun y ↦ |weightedGraphLaplacian ω μ Z₀ y|)
            (fun _ _ ↦ abs_nonneg _) hxΩ
        have hlap0 : -C₁ * (1 + (r : ℝ)) ^ (-1 : ℝ) ≤ weightedGraphLaplacian ω μ Z₀ x := by
          rw [hr0, Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
          have habs := neg_abs_le (weightedGraphLaplacian ω μ Z₀ x)
          dsimp only [C₁]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlap0 hM_pos.le
        have hMC : M * (-C₁ * (1 + (r : ℝ)) ^ (-1 : ℝ)) = -(c₀ * (1 + (r : ℝ)) ^ (-1 : ℝ)) := by
          dsimp only [M]
          field_simp [hC₁_pos.ne']
        linarith [hV_lower x]
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hr_real : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
        have hrad := weightedGraphLaplacian_of_isSphericallySymmetric hω hfin hconn hΩne' μ
          hZ₀_symm x hr1
        rw [hZ₀_rad, hZ₀_rad, hZ₀_rad] at hrad
        have hinner_nn : 0 ≤ innerDegree ω hω μ Ω x *
            (-Real.log (2 + ((r - 1 : ℕ) : ℝ)) - -Real.log (2 + (r : ℝ))) := by
          refine mul_nonneg (innerDegree_nonneg hω (hμ x).le Ω) ?_
          have hle_nat : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
          have hpos_arg : (0 : ℝ) < 2 + ((r - 1 : ℕ) : ℝ) := by positivity
          have hle_arg : 2 + ((r - 1 : ℕ) : ℝ) ≤ 2 + (r : ℝ) := by linarith
          have hlog : Real.log (2 + ((r - 1 : ℕ) : ℝ)) ≤ Real.log (2 + (r : ℝ)) :=
            Real.log_le_log hpos_arg hle_arg
          linarith
        have houter_bound : -(k₀ * (1 + (r : ℝ))⁻¹) ≤
            outerDegree ω hω μ Ω x *
              (-Real.log (2 + ((r + 1 : ℕ) : ℝ)) - -Real.log (2 + (r : ℝ))) := by
          have hlog := log_add_three_sub_le hr_real
          push_cast
          have hdiff : -(1 + (r : ℝ))⁻¹ ≤
              -(Real.log (2 + ((r : ℝ) + 1)) - Real.log (2 + (r : ℝ))) := by
            linarith
          have h1 : outerDegree ω hω μ Ω x * (-(1 + (r : ℝ))⁻¹) ≤
              outerDegree ω hω μ Ω x * (-(Real.log (2 + ((r : ℝ) + 1)) - Real.log (2 + (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdiff (outerDegree_nonneg hω (hμ x).le Ω)
          have h2 : k₀ * (-(1 + (r : ℝ))⁻¹) ≤ outerDegree ω hω μ Ω x * (-(1 + (r : ℝ))⁻¹) :=
            mul_le_mul_of_nonpos_right (hDplus x hr1)
              (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
          linarith
        have hlap_ge : -C₁ * (1 + (r : ℝ)) ^ (-1 : ℝ) ≤ weightedGraphLaplacian ω μ Z₀ x := by
          rw [Real.rpow_neg_one]
          have hBΩ_term : 0 ≤ (BΩ + 1) * (1 + (r : ℝ))⁻¹ :=
            mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))
          dsimp only [C₁]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlap_ge hM_pos.le
        have hMC : M * (-C₁ * (1 + (r : ℝ)) ^ (-1 : ℝ)) = -(c₀ * (1 + (r : ℝ)) ^ (-1 : ℝ)) := by
          dsimp only [M]
          field_simp [hC₁_pos.ne']
        linarith [hV_lower x]
    have hZ_lim_distToSet : Filter.Tendsto Z
        (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_comap]
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (max (-b) 0 / M))
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop N) fun m hm x hmx ↦ ?_
      set n := distToSet ω hω x Ω
      have hn_eq : n = m := hmx
      have hnN : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hexp_lt : Real.exp (max (-b) 0 / M) < 2 + (m : ℝ) := by linarith
      have hlog_ge : max (-b) 0 / M ≤ Real.log (2 + (m : ℝ)) :=
        (Real.log_le_log (Real.exp_pos _) hexp_lt.le).trans' (by rw [Real.log_exp])
      have hmul : max (-b) 0 ≤ M * Real.log (2 + (m : ℝ)) := (div_le_iff₀' hM_pos).mp hlog_ge
      have hb_le : -b ≤ max (-b) 0 := le_max_left _ _
      dsimp only [Z, Z₀]
      change M * -Real.log (2 + (n : ℝ)) ≤ b
      rw [hn_eq]
      linarith
    have hdom : ∀ᶠ x in Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω),
        M * |tildeZRadial ω hω Ω 1 x| ≤ |Z x| ∧ 0 < |tildeZRadial ω hω Ω 1 x| := by
      rw [Filter.eventually_comap]
      refine Filter.Eventually.mono (Filter.eventually_ge_atTop 2) fun m hm x hmx ↦ ?_
      set n := distToSet ω hω x Ω
      have hn_eq : n = m := hmx
      have hn_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (2 + (m : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hzt : |tildeZRadial ω hω Ω 1 x| = Real.log (m : ℝ) := by
        simp only [tildeZRadial_apply, lt_irrefl, ↓reduceIte, abs_neg]
        change |Real.log (n : ℝ)| = Real.log (m : ℝ)
        rw [hn_eq, abs_of_pos hlog_pos]
      have hz : |Z x| = M * Real.log (2 + (m : ℝ)) := by
        dsimp only [Z, Z₀]
        change |M * -Real.log (2 + (n : ℝ))| = M * Real.log (2 + (m : ℝ))
        rw [hn_eq]
        have hneg : M * (-Real.log (2 + (m : ℝ))) < 0 := by nlinarith
        rw [abs_of_neg hneg]
        ring
      rw [hzt, hz]
      exact ⟨mul_le_mul_of_nonneg_left hlog_le hM_pos.le, hlog_pos⟩
    obtain ⟨hbdd_Z, hlim_Z⟩ := limsup_le_zero_of_scale_dom hM_pos hdom hu_bdd hu_growth
    rw [← hcomap] at hZ_lim_distToSet hbdd_Z hlim_Z
    exact phragmen_lindelof_general_combDist hω hfin hconn hμ hV x₀ hZ_bdd hZ_lap
      hZ_lim_distToSet hu_sub hbdd_Z hlim_Z

end OuterDegreePhragmenLindelof

section UniquenessCorollaries

variable {G : Type*}

private lemma isBoundedUnder_and_limsup_le_zero_of_tendsto_abs {α : Type*} {F : Filter α}
    {w Z : α → ℝ} (hlim : Filter.Tendsto (fun x ↦ w x / Z x) F (nhds 0)) :
    Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ w x / |Z x|) ∧
      Filter.limsup (fun x ↦ w x / |Z x|) F ≤ 0 := by
  have habs_tendsto : Filter.Tendsto (fun x ↦ |w x / Z x|) F (nhds 0) := by
    simpa only [abs_zero] using hlim.abs
  have habs_eq : (fun x ↦ |w x / Z x|) = fun x ↦ |w x| / |Z x| := funext fun x ↦ abs_div (w x) (Z x)
  rw [habs_eq] at habs_tendsto
  have hpt : ∀ x : α, w x / |Z x| ≤ |w x| / |Z x| := fun x ↦
    div_le_div_of_nonneg_right (le_abs_self (w x)) (abs_nonneg (Z x))
  have hbdd_abs : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ |w x| / |Z x|) :=
    habs_tendsto.isBoundedUnder_le
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) F (fun x ↦ w x / |Z x|) := by
    obtain ⟨B, hB⟩ := hbdd_abs
    refine ⟨B, ?_⟩
    rw [Filter.eventually_map] at hB ⊢
    exact hB.mono fun x hx ↦ (hpt x).trans hx
  refine ⟨hbdd, limsup_le_zero_of_eventually_lt fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ x in F, |w x| / |Z x| < ε := habs_tendsto.eventually (gt_mem_nhds hε)
  exact hev.mono fun x hx ↦ lt_of_le_of_lt (hpt x) hx

/-- **General Uniqueness Corollary**: under the hypotheses of `phragmen_lindelof_general`, there
exists at most one global solution $u$ of $\Delta u - V u = f$ in $G$ satisfying
$\lim_{d(x, x_0) \to \infty} u(x) / Z(x) = 0$. -/
theorem uniqueness_general [Infinite G] [PseudoMetricSpace G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V f : G → ℝ} (hμ : ∀ x, 0 < μ x)
    (hV : ∀ x, 0 ≤ V x) (x₀ : G) (hballs : ∀ R : ℝ, (Metric.ball x₀ R).Finite)
    {Z : G → ℝ} (hZ_bdd : BddAbove (Set.range Z))
    (hZ_lap : ∀ x, -V x ≤ weightedGraphLaplacian ω μ Z x)
    (hZ_lim : Filter.Tendsto Z (Filter.atTop.comap (fun x ↦ dist x x₀)) Filter.atBot)
    {u₁ u₂ : G → ℝ} (hu₁ : IsSol ω μ V Set.univ f u₁) (hu₂ : IsSol ω μ V Set.univ f u₂)
    (hu₁_lim : Filter.Tendsto (fun x ↦ u₁ x / Z x)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0))
    (hu₂_lim : Filter.Tendsto (fun x ↦ u₂ x / Z x)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0)) :
    u₁ = u₂ := by
  have hdiff12 : IsSubsol ω μ V Set.univ 0 (u₁ - u₂) := by
    simpa only [sub_self] using isSubsol_sub hω hfin hu₁.1 hu₂.2
  have hdiff21 : IsSubsol ω μ V Set.univ 0 (u₂ - u₁) := by
    simpa only [sub_self] using isSubsol_sub hω hfin hu₂.1 hu₁.2
  have hlim12 : Filter.Tendsto (fun x ↦ (u₁ - u₂) x / Z x)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) := by
    have hfun : (fun x ↦ (u₁ - u₂) x / Z x) = fun x ↦ u₁ x / Z x - u₂ x / Z x :=
      funext fun x ↦ sub_div (u₁ x) (u₂ x) (Z x)
    rw [hfun]
    simpa only [sub_zero] using hu₁_lim.sub hu₂_lim
  have hlim21 : Filter.Tendsto (fun x ↦ (u₂ - u₁) x / Z x)
      (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) := by
    have hfun : (fun x ↦ (u₂ - u₁) x / Z x) = fun x ↦ u₂ x / Z x - u₁ x / Z x :=
      funext fun x ↦ sub_div (u₂ x) (u₁ x) (Z x)
    rw [hfun]
    simpa only [sub_zero] using hu₂_lim.sub hu₁_lim
  obtain ⟨hbdd12, hsup12⟩ := isBoundedUnder_and_limsup_le_zero_of_tendsto_abs hlim12
  obtain ⟨hbdd21, hsup21⟩ := isBoundedUnder_and_limsup_le_zero_of_tendsto_abs hlim21
  have hle12 := phragmen_lindelof_general hω hfin hconn hμ hV x₀ hballs hZ_bdd hZ_lap hZ_lim
    hdiff12 hbdd12 hsup12
  have hle21 := phragmen_lindelof_general hω hfin hconn hμ hV x₀ hballs hZ_bdd hZ_lap hZ_lim
    hdiff21 hbdd21 hsup21
  ext x
  have h1 : u₁ x - u₂ x ≤ 0 := hle12 x
  have h2 : u₂ x - u₁ x ≤ 0 := hle21 x
  linarith

/-- **Bounded-Outer-Degree Uniqueness Corollary**: under the hypotheses of
`phragmen_lindelof_outerDegree`, there exists at most one global solution $u$ of
$\Delta u - V u = f$ in $G$ satisfying
$\lim_{\rho(x, \Omega) \to \infty} u(x) / \tilde{Z}(x) = 0$. -/
theorem uniqueness_outerDegree [Infinite G]
    {ω : G → G → ℝ} (hω : IsGraphWeight ω) (hfin : ∀ x, {y | 0 < ω x y}.Finite)
    (hconn : (supportGraph ω hω).Connected) {μ V f : G → ℝ} (hμ : ∀ x, 0 < μ x)
    {Ω : Set G} (hΩ : Ω.Finite) (hΩne : Ω.Nonempty)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hDplus : ∀ x : G, 1 ≤ distToSet ω hω x Ω → outerDegree ω hω μ Ω x ≤ k₀)
    {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 < c₀)
    (hV_lower : ∀ x : G, c₀ * (1 + (distToSet ω hω x Ω : ℝ)) ^ (-α) ≤ V x)
    {u₁ u₂ : G → ℝ} (hu₁ : IsSol ω μ V Set.univ f u₁) (hu₂ : IsSol ω μ V Set.univ f u₂)
    (hu₁_lim : Filter.Tendsto (fun x ↦ u₁ x / tildeZRadial ω hω Ω α x)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) (nhds 0))
    (hu₂_lim : Filter.Tendsto (fun x ↦ u₂ x / tildeZRadial ω hω Ω α x)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) (nhds 0)) :
    u₁ = u₂ := by
  have hdiff12 : IsSubsol ω μ V Set.univ 0 (u₁ - u₂) := by
    simpa only [sub_self] using isSubsol_sub hω hfin hu₁.1 hu₂.2
  have hdiff21 : IsSubsol ω μ V Set.univ 0 (u₂ - u₁) := by
    simpa only [sub_self] using isSubsol_sub hω hfin hu₂.1 hu₁.2
  have hlim12 : Filter.Tendsto (fun x ↦ (u₁ - u₂) x / tildeZRadial ω hω Ω α x)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) (nhds 0) := by
    have hfun : (fun x ↦ (u₁ - u₂) x / tildeZRadial ω hω Ω α x) =
        fun x ↦ u₁ x / tildeZRadial ω hω Ω α x - u₂ x / tildeZRadial ω hω Ω α x :=
      funext fun x ↦ sub_div (u₁ x) (u₂ x) _
    rw [hfun]
    simpa only [sub_zero] using hu₁_lim.sub hu₂_lim
  have hlim21 : Filter.Tendsto (fun x ↦ (u₂ - u₁) x / tildeZRadial ω hω Ω α x)
      (Filter.atTop.comap (fun x ↦ distToSet ω hω x Ω)) (nhds 0) := by
    have hfun : (fun x ↦ (u₂ - u₁) x / tildeZRadial ω hω Ω α x) =
        fun x ↦ u₂ x / tildeZRadial ω hω Ω α x - u₁ x / tildeZRadial ω hω Ω α x :=
      funext fun x ↦ sub_div (u₂ x) (u₁ x) _
    rw [hfun]
    simpa only [sub_zero] using hu₂_lim.sub hu₁_lim
  obtain ⟨hbdd12, hsup12⟩ := isBoundedUnder_and_limsup_le_zero_of_tendsto_abs hlim12
  obtain ⟨hbdd21, hsup21⟩ := isBoundedUnder_and_limsup_le_zero_of_tendsto_abs hlim21
  have hle12 := phragmen_lindelof_outerDegree hω hfin hconn hμ hΩ hΩne hk₀ hDplus hα0 hα1 hc₀
    hV_lower hdiff12 hbdd12 hsup12
  have hle21 := phragmen_lindelof_outerDegree hω hfin hconn hμ hΩ hΩne hk₀ hDplus hα0 hα1 hc₀
    hV_lower hdiff21 hbdd21 hsup21
  ext x
  have h1 : u₁ x - u₂ x ≤ 0 := hle12 x
  have h2 : u₂ x - u₁ x ≤ 0 := hle21 x
  linarith

end UniquenessCorollaries

section Witness

/-- Joint intended-domain non-vacuity witness for `phragmen_lindelof_outerDegree` on
`SimpleGraph.natRayGraph` with $\Omega = \{0\}$, outer-degree bound $k_0 = 1$, exponent
$\alpha = 1/2$, and decaying potential $V(n) = (1 + n)^{-1/2}$. -/
theorem exists_phragmen_lindelof_outerDegree_witness_natRayGraph :
    ∃ (ω : ℕ → ℕ → ℝ) (hω : IsGraphWeight ω) (_ : ∀ x, {y | 0 < ω x y}.Finite)
      (_ : (supportGraph ω hω).Connected) (μ V : ℕ → ℝ) (Ω : Set ℕ) (k₀ α c₀ : ℝ),
      (∀ x, 0 < μ x) ∧ Ω.Finite ∧ Ω.Nonempty ∧ 0 < k₀ ∧
        (∀ x : ℕ, 1 ≤ distToSet ω hω x Ω → outerDegree ω hω μ Ω x ≤ k₀) ∧
        0 ≤ α ∧ α ≤ 1 ∧ 0 < c₀ ∧
        ∀ x : ℕ, c₀ * (1 + (distToSet ω hω x Ω : ℝ)) ^ (-α) ≤ V x := by
  let ω := simpleGraphWeight SimpleGraph.natRayGraph
  have hω := isGraphWeight_simpleGraphWeight_natRayGraph
  have hfin := locallyFinite_simpleGraphWeight_natRayGraph
  have hconn := connected_supportGraph_natRayGraph
  let μ : ℕ → ℝ := fun _ ↦ 1
  let V : ℕ → ℝ := fun n ↦ (1 + (n : ℝ)) ^ (-(1 / 2 : ℝ))
  refine ⟨ω, hω, hfin, hconn, μ, V, {0}, 1, 1 / 2, 1,
    fun _ ↦ one_pos, Set.finite_singleton 0, Set.singleton_nonempty 0, one_pos,
    fun n _ ↦ ?_, by norm_num, by norm_num, one_pos, fun n ↦ ?_⟩
  · rw [outerDegree_natRayGraph_singleton_zero]
  · dsimp only [V]
    rw [show distToSet ω hω n {0} = n from distToSet_natRayGraph_singleton_zero n]
    norm_num

/-- **Necessity of finite metric balls**: when the finite-ball hypothesis
`∀ R, (Metric.ball x₀ R).Finite` is omitted, there exist an infinite connected locally finite
weighted graph, an unbounded `MetricSpace` on `G` (`Filter.NeBot` for `dist x x₀ → ∞`), positive
`μ`, nonnegative `V`, an upper-bounded barrier `Z` with $\Delta Z \ge -V$ and $Z(x) \to -\infty$ as
`dist x x₀ → ∞`, and a non-zero global solution `u` of $\Delta u - V u = 0$ with
$u(x) / Z(x) \to 0$ (and $u(x) / |Z(x)| \to 0$) as `dist x x₀ → ∞`, yet `u x₀ = 1 > 0` and
`u ≠ 0`. -/
theorem exists_not_phragmen_lindelof_general_without_finite_balls :
    ∃ (G : Type) (_ : Infinite G) (ω : G → G → ℝ) (hω : IsGraphWeight ω)
      (_ : ∀ x, {y | 0 < ω x y}.Finite) (_ : (supportGraph ω hω).Connected)
      (μ V : G → ℝ) (x₀ : G) (Z u : G → ℝ) (ms : MetricSpace G),
      let _ : PseudoMetricSpace G := ms.toPseudoMetricSpace
      Filter.NeBot (Filter.atTop.comap (fun x ↦ dist x x₀)) ∧
        (∀ x, 0 < μ x) ∧ (∀ x, 0 ≤ V x) ∧ BddAbove (Set.range Z) ∧
        (∀ x, -V x ≤ weightedGraphLaplacian ω μ Z x) ∧
        Filter.Tendsto Z (Filter.atTop.comap (fun x ↦ dist x x₀)) Filter.atBot ∧
        IsSol ω μ V Set.univ 0 u ∧
        Filter.Tendsto (fun x ↦ u x / Z x)
          (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) ∧
        Filter.Tendsto (fun x ↦ u x / |Z x|)
          (Filter.atTop.comap (fun x ↦ dist x x₀)) (nhds 0) ∧
        (¬ ∀ x : G, u x ≤ 0) ∧ u ≠ 0 := by
  let ω : ℤ → ℤ → ℝ := fun m n ↦ if |m - n| = 1 then 1 else 0
  have hω : IsGraphWeight ω :=
    ⟨fun m n ↦ by simp only [ω]; split_ifs <;> linarith,
     fun m n ↦ by simp only [ω, abs_sub_comm],
     fun m ↦ by simp [ω],
     fun m ↦ by
       refine summable_of_ne_finset_zero (s := {m - 1, m + 1}) fun n hn ↦ ?_
       simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
       simp only [ω]
       split_ifs with h1
       · rw [abs_eq (by omega)] at h1; omega
       · rfl⟩
  have hfin : ∀ m : ℤ, {n : ℤ | 0 < ω m n}.Finite := by
    intro m
    refine ({m - 1, m + 1} : Finset ℤ).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, ω] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs at hn with h1
    · rw [abs_eq (by omega)] at h1; omega
    · linarith
  have hconn : (supportGraph ω hω).Connected := by
    have hwalk : ∀ (k : ℕ) (m n : ℤ), Int.natAbs (n - m) = k →
        Nonempty ((supportGraph ω hω).Walk m n) := by
      intro k
      induction k with
      | zero =>
        intro m n hk
        have hmn : m = n := by omega
        subst hmn
        exact ⟨SimpleGraph.Walk.nil⟩
      | succ k ih =>
        intro m n hk
        by_cases hlt : m < n
        · obtain ⟨w⟩ := ih (m + 1) n (by omega)
          have hadj : (supportGraph ω hω).Adj m (m + 1) := by
            rw [supportGraph_adj]; simp [ω]
          exact ⟨SimpleGraph.Walk.cons hadj w⟩
        · obtain ⟨w⟩ := ih (m - 1) n (by omega)
          have hadj : (supportGraph ω hω).Adj m (m - 1) := by
            rw [supportGraph_adj]; simp [ω]
          exact ⟨SimpleGraph.Walk.cons hadj w⟩
    exact ⟨fun m n ↦ hwalk (Int.natAbs (n - m)) m n rfl⟩
  let μ : ℤ → ℝ := fun _ ↦ 1
  let V : ℤ → ℝ := fun _ ↦ 1 / 2
  let Z : ℤ → ℝ := fun m ↦ min (-(m : ℝ) / 2) 0
  let u : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-m)
  let proj : ℤ → ℝ := fun m ↦ if m ≤ 0 then 0 else (m : ℝ)
  let d : ℤ → ℤ → ℝ := fun m n ↦ if m = n then 0 else max (1 / 2) |proj m - proj n|
  have hd_nonneg : ∀ m n, 0 ≤ d m n := fun m n ↦ by
    simp only [d]; split_ifs
    · exact le_rfl
    · exact le_trans (by linarith) (le_max_left _ _)
  let ms : MetricSpace ℤ :=
    { dist := d
      dist_self := fun m ↦ by simp [d]
      dist_comm := fun m n ↦ by
        simp only [d]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn, Ne.symm hmn, abs_sub_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z
        · subst hxz; simp only [d, ↓reduceIte]; exact add_nonneg (hd_nonneg _ _) (hd_nonneg _ _)
        by_cases hxy : x = y
        · subst hxy; simp only [d, ↓reduceIte, zero_add]; exact le_rfl
        by_cases hyz : y = z
        · subst hyz; simp only [d, ↓reduceIte, add_zero]; exact le_rfl
        simp only [d, hxz, hxy, hyz, ↓reduceIte, max_le_iff]
        refine ⟨?_, ?_⟩
        · exact le_add_of_le_of_nonneg (le_max_left _ _)
            (le_trans (by linarith) (le_max_left _ _))
        · calc
            |proj x - proj z| ≤ |proj x - proj y| + |proj y - proj z| := abs_sub_le _ _ _
            _ ≤ max (1 / 2) |proj x - proj y| + max (1 / 2) |proj y - proj z| :=
              add_le_add (le_max_right _ _) (le_max_right _ _)
      eq_of_dist_eq_zero := fun {m n} hmn ↦ by
        by_contra hne
        simp only [d, hne, ↓reduceIte] at hmn
        have : (1 / 2 : ℝ) ≤ 0 := hmn ▸ le_max_left _ _
        linarith
      edist_dist := fun _ _ ↦ rfl }
  let pm : PseudoMetricSpace ℤ := ms.toPseudoMetricSpace
  have hdist0 : ∀ m : ℤ, @dist ℤ pm.toDist m 0 =
      if m ≤ 0 then (if m = 0 then 0 else 1 / 2) else (m : ℝ) := fun m ↦ by
    change d m 0 = _
    by_cases hm0 : m = 0
    · subst hm0; simp [d]
    · simp only [d, hm0, ↓reduceIte, proj, le_rfl, sub_zero]
      by_cases hle : m ≤ 0
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr (by omega)
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
        rw [abs_of_pos hm_pos, max_eq_right (by linarith)]
  have hnebot : Filter.NeBot (Filter.atTop.comap (fun m : ℤ ↦ @dist ℤ pm.toDist m 0)) := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hs
    let m : ℤ := max 1 (⌈B⌉ + 1)
    have hm_pos : ¬ m ≤ 0 := by omega
    have hm_ge_B : B ≤ (m : ℝ) := by
      have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
      have hm_cast : ((⌈B⌉ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr (le_max_right _ _)
      push_cast at hm_cast
      linarith
    refine ⟨m, hB (@dist ℤ pm.toDist m 0) ?_⟩
    rw [hdist0]
    simp only [hm_pos, ↓reduceIte]
    exact hm_ge_B
  have hlap_int : ∀ (f : ℤ → ℝ) (m : ℤ),
      weightedGraphLaplacian ω μ f m = (f (m - 1) - f m) + (f (m + 1) - f m) := by
    intro f m
    rw [weightedGraphLaplacian_eq_sum_of_subset hω (s := {m - 1, m + 1}) (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hpos : 0 < ω m y := (supportGraph_adj ω hω m y).mp hy
      simp only [ω] at hpos
      split_ifs at hpos with h1
      · rw [abs_eq (by omega)] at h1; omega
      · linarith)]
    rw [Finset.sum_pair (by omega)]
    simp [μ, ω]
  have hZ_bdd : BddAbove (Set.range Z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact min_le_right _ _
  have hZ_lap : ∀ m : ℤ, -V m ≤ weightedGraphLaplacian ω μ Z m := by
    intro m
    rw [hlap_int]
    dsimp only [V, Z]
    by_cases hm_neg : m ≤ -1
    · have h1 : (0 : ℝ) ≤ -((m - 1 : ℤ) : ℝ) / 2 := by
        have : ((m - 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
        linarith
      have h2 : (0 : ℝ) ≤ -(m : ℝ) / 2 := by
        have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
        linarith
      have h3 : (0 : ℝ) ≤ -((m + 1 : ℤ) : ℝ) / 2 := by
        have : ((m + 1 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
        linarith
      rw [min_eq_right h1, min_eq_right h2, min_eq_right h3]
      linarith
    · by_cases hm0 : m = 0
      · subst hm0
        push_cast
        rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_left (by linarith)]
        linarith
      · have hm1 : 1 ≤ m := by omega
        have h1 : -((m - 1 : ℤ) : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ ((m - 1 : ℤ) : ℝ) := Int.cast_nonneg (by omega)
          linarith
        have h2 : -(m : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ (m : ℝ) := Int.cast_nonneg (by omega)
          linarith
        have h3 : -((m + 1 : ℤ) : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := Int.cast_nonneg (by omega)
          linarith
        rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
        push_cast
        linarith
  have hgt1_imp : ∀ m : ℤ, 1 < @dist ℤ pm.toDist m 0 →
      1 ≤ m ∧ @dist ℤ pm.toDist m 0 = (m : ℝ) := by
    intro m hm
    have hnot_le : ¬ m ≤ 0 := by
      intro hle
      rw [hdist0] at hm
      simp only [hle, ↓reduceIte] at hm
      split_ifs at hm <;> linarith
    refine ⟨by omega, ?_⟩
    rw [hdist0]
    simp [hnot_le]
  have hZ_lim : Filter.Tendsto Z
      (Filter.atTop.comap (fun m : ℤ ↦ @dist ℤ pm.toDist m 0)) Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro B
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨max 2 (-2 * B), fun b hb m hm ↦ ?_⟩
    subst hm
    have hgt1 : 1 < @dist ℤ pm.toDist m 0 :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hb)
    obtain ⟨hm1, hdist_m⟩ := hgt1_imp m hgt1
    have hge_B : -2 * B ≤ (m : ℝ) := hdist_m ▸ le_trans (le_max_right _ _) hb
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Int.cast_nonneg (by omega)
    dsimp only [Z]
    rw [min_eq_left (by linarith)]
    linarith
  have hu_sol : IsSol ω μ V Set.univ 0 u := by
    rw [isSol_iff_eq]
    intro m _
    simp only [Pi.zero_apply]
    rw [hlap_int]
    dsimp only [u, V]
    have h2 : (2 : ℝ) ≠ 0 := by linarith
    have he1 : -(m - 1) = -m + 1 := by ring
    have he2 : -(m + 1) = -m + (-1) := by ring
    rw [he1, he2, zpow_add₀ h2, zpow_add₀ h2, zpow_one, zpow_neg_one]
    ring
  have hu_abs_lim : Filter.Tendsto (fun m : ℤ ↦ u m / |Z m|)
      (Filter.atTop.comap (fun m : ℤ ↦ @dist ℤ pm.toDist m 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨max 2 (2 / ε + 1), fun b hb m hm ↦ ?_⟩
    subst hm
    have hgt1 : 1 < @dist ℤ pm.toDist m 0 :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hb)
    obtain ⟨hm1, hdist_m⟩ := hgt1_imp m hgt1
    have hm_ge : 2 / ε + 1 ≤ (m : ℝ) := hdist_m ▸ le_trans (le_max_right _ _) hb
    have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr (by omega)
    have hZ_abs : |Z m| = (m : ℝ) / 2 := by
      dsimp only [Z]
      rw [min_eq_left (by linarith), abs_of_neg (by linarith)]
      ring
    have hm_eq_nat : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hu_eq : u m = ((2 : ℝ) ^ m.toNat)⁻¹ := by
      dsimp only [u]
      conv_lhs => rw [hm_eq_nat, zpow_neg, zpow_natCast]
    have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ m.toNat := by
      have hlt : m.toNat ≤ 2 ^ m.toNat := Nat.lt_two_pow_self.le
      have hcast : ((m.toNat : ℕ) : ℝ) ≤ ((2 ^ m.toNat : ℕ) : ℝ) := Nat.cast_le.mpr hlt
      have hm_cast : (m : ℝ) = (m.toNat : ℝ) := by
        conv_lhs => rw [hm_eq_nat, Int.cast_natCast]
      push_cast at hcast
      linarith
    have hu_pos : 0 < u m := by
      rw [hu_eq]
      exact inv_pos.mpr (pow_pos (by linarith) _)
    have hZ_pos : 0 < |Z m| := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hu_pos hZ_pos)]
    have hle1 : u m / |Z m| ≤ 2 / (m : ℝ) := by
      rw [hu_eq, hZ_abs, div_le_div_iff₀ (by positivity) hm_pos]
      have hmul : ((2 : ℝ) ^ m.toNat)⁻¹ * (m : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
        exact hpow_ge
      linarith
    have hlt2 : 2 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have hmul : 2 < ε * (2 / ε + 1) := by
        have hε_ne : ε ≠ 0 := hε.ne'
        calc
          (2 : ℝ) = ε * (2 / ε) := by field_simp [hε_ne]
          _ < ε * (2 / ε + 1) := by nlinarith
      nlinarith
    exact hle1.trans_lt hlt2
  have hu_lim : Filter.Tendsto (fun m : ℤ ↦ u m / Z m)
      (Filter.atTop.comap (fun m : ℤ ↦ @dist ℤ pm.toDist m 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hu_abs_lim ⊢
    have heq : (fun m : ℤ ↦ ‖u m / Z m‖) = fun m : ℤ ↦ ‖u m / |Z m|‖ := by
      ext m
      simp only [Real.norm_eq_abs, abs_div, abs_abs]
    rwa [heq]
  refine ⟨ℤ, inferInstance, ω, hω, hfin, hconn, μ, V, 0, Z, u, ms, ?_⟩
  dsimp only
  refine ⟨hnebot, fun _ ↦ zero_lt_one, fun _ ↦ by dsimp only [V]; linarith, hZ_bdd, hZ_lap,
    hZ_lim, hu_sol, hu_lim, hu_abs_lim, ?_, ?_⟩
  · intro hall
    have : u 0 ≤ 0 := hall 0
    simp only [u, neg_zero, zpow_zero] at this
    linarith
  · intro hu0
    have : u 0 = 0 := congrFun hu0 0
    simp only [u, neg_zero, zpow_zero] at this
    exact one_ne_zero this

end Witness

end Papers.arxiv_2406_06505
