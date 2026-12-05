/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.MetricDoubling
public import Papers.arxiv_2408_02893.Defs
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Doubling Lemma, Parabolic Boundary Distance, and Blow-Up Rescaling for `arxiv-2408.02893`

This module formalizes Lemma `lem:doub` (`main.tex:1092-1105`) and the shared parabolic
space-time completeness, boundary-distance comparison (`\eqref{uni-3} \implies \eqref{uni-2}`
and `\eqref{uni-4} \implies \eqref{uni}`), blow-up rescaling, and locally uniform limit
regularity helpers for Section 4 of Liang--Zhang (`arXiv:2408.02893v1`).

## Main declarations

* `Papers.arxiv_2408_02893.lem_doub`: Poláčik--Quittner--Souplet doubling lemma
  (`main.tex:1092-1105`).
* `Papers.arxiv_2408_02893.parabolic_infDist_rpow_le`: parabolic boundary-distance comparison.
* `Papers.arxiv_2408_02893.blowup_rescale_of_doubling`: doubling blow-up rescaling.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient

namespace Papers.arxiv_2408_02893

section DoublingAndParabolicMetric

/-- Lemma `lem:doub` (`main.tex:1092-1105`, Poláčik--Quittner--Souplet doubling lemma):
in a complete metric space `X`, given a closed subset `S`, `D ⊆ S`, `M : X → ℝ` positive on `D`
and bounded above on compact subsets of `D`, and `y ∈ D` with `2 * k < M y * infDist y (S \ D)`,
there exists `x ∈ D` with `2 * k < M x * infDist x (S \ D)`, `M y ≤ M x`, and `M z ≤ 2 * M x`
for all `z ∈ D ∩ closedBall x (k / M x)`. -/
theorem lem_doub {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S D : Set X} (hS : IsClosed S) (hDS : D ⊆ S)
    {M : X → ℝ} (hM_pos : ∀ x ∈ D, 0 < M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M y * Metric.infDist y (S \ D)) :
    ∃ x ∈ D, 2 * k < M x * Metric.infDist x (S \ D) ∧ M y ≤ M x ∧
      ∀ z ∈ D ∩ Metric.closedBall x (k / M x), M z ≤ 2 * M x :=
  Metric.exists_doubling_point_of_completeSpace hS hDS (fun x hx ↦ (hM_pos x hx).le)
    hM_bdd hk hyD hy

theorem completeSpace_parabolicSpaceTime {E : Type*} [MetricSpace E] [CompleteSpace E] :
    CompleteSpace (TauCeti.ParabolicSpaceTime E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsp : CauchySeq (fun n ↦ (u n).space) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N₀, fun m hm n hn ↦
      (TauCeti.ParabolicSpaceTime.dist_space_le (u m) (u n)).trans_lt (hN₀ m hm n hn)⟩
  have htm : CauchySeq (fun n ↦ (u n).time) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (√ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have hlt :=
      (TauCeti.ParabolicSpaceTime.sqrt_abs_time_sub_le_dist (u m) (u n)).trans_lt (hN₀ m hm n hn)
    have hsq : √|(u m).time - (u n).time| ^ 2 < (√ε) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hε.le] at hsq
    simpa [Real.dist_eq] using hsq
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hsp
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete htm
  refine ⟨TauCeti.ParabolicSpaceTime.ofCoords x t, ?_⟩
  have hlim := (TauCeti.ParabolicSpaceTime.continuous_ofCoords.tendsto (x, t)).comp
    (hx.prodMk_nhds ht)
  exact hlim.congr fun n ↦ TauCeti.ParabolicSpaceTime.ofCoords_space_time (u n)

theorem parabolic_infDist_compl_eq_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (TauCeti.ParabolicSpaceTime E)} {p : TauCeti.ParabolicSpaceTime E} (hp : p ∈ D) :
    Metric.infDist p Dᶜ = Metric.infDist p (frontier D) := by
  by_cases hDc : Dᶜ.Nonempty
  · have hseg : ∀ q ∈ Dᶜ, ∃ w ∈ frontier D, dist p w ≤ dist p q := by
      intro q hq
      let γ : Set.Icc (0 : ℝ) 1 → TauCeti.ParabolicSpaceTime E := fun θ ↦
        TauCeti.ParabolicSpaceTime.ofCoords
          ((1 - (θ : ℝ)) • p.space + (θ : ℝ) • q.space)
          ((1 - (θ : ℝ)) * p.time + (θ : ℝ) * q.time)
      have hγ : Continuous γ :=
        TauCeti.ParabolicSpaceTime.continuous_ofCoords.comp
          ((((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)).prodMk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)))
      have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      let S : Set (Set.Icc (0 : ℝ) 1) := γ ⁻¹' D
      have h0 : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
        change γ ⟨0, _⟩ ∈ D
        simpa [γ, TauCeti.ParabolicSpaceTime.ofCoords_space_time] using hp
      have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∉ S := by
        change γ ⟨1, _⟩ ∉ D
        simpa [γ, TauCeti.ParabolicSpaceTime.ofCoords_space_time] using hq
      have hS_ne : S ≠ Set.univ := fun h ↦ h1 (h ▸ Set.mem_univ _)
      obtain ⟨θ, hθ⟩ := nonempty_frontier_iff.mpr ⟨⟨_, h0⟩, hS_ne⟩
      refine ⟨γ θ, hγ.frontier_preimage_subset D hθ, ?_⟩
      have hpx : p = TauCeti.ParabolicSpaceTime.ofCoords p.space p.time :=
        (TauCeti.ParabolicSpaceTime.ofCoords_space_time p).symm
      nth_rw 1 [hpx]
      rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, TauCeti.ParabolicSpaceTime.dist_eq,
        dist_eq_norm, dist_eq_norm]
      have hsub_x : p.space - ((1 - (θ : ℝ)) • p.space + (θ : ℝ) • q.space) =
          (θ : ℝ) • (p.space - q.space) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      have hsub_t : p.time - ((1 - (θ : ℝ)) * p.time + (θ : ℝ) * q.time) =
          (θ : ℝ) * (p.time - q.time) := by ring
      have hdx : ‖p.space - ((1 - (θ : ℝ)) • p.space + (θ : ℝ) • q.space)‖ ≤
          ‖p.space - q.space‖ := by
        rw [hsub_x, norm_smul, Real.norm_of_nonneg θ.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) θ.2.2
      have hdt : √|p.time - ((1 - (θ : ℝ)) * p.time + (θ : ℝ) * q.time)| ≤
          √|p.time - q.time| := by
        rw [hsub_t, abs_mul, abs_of_nonneg θ.2.1]
        exact Real.sqrt_le_sqrt (mul_le_of_le_one_left (abs_nonneg _) θ.2.2)
      exact add_le_add hdx hdt
    obtain ⟨q₀, hq₀⟩ := hDc
    obtain ⟨w₀, hw₀, -⟩ := hseg q₀ hq₀
    have hfr_sub : frontier D ⊆ closure Dᶜ := by
      rw [frontier_eq_closure_inter_closure]; exact Set.inter_subset_right
    refine le_antisymm ?_ ?_
    · rw [← Metric.infDist_closure (x := p) (s := Dᶜ)]
      exact Metric.infDist_le_infDist_of_subset hfr_sub ⟨w₀, hw₀⟩
    · refine (Metric.le_infDist ⟨q₀, hq₀⟩).mpr fun q hq ↦ ?_
      obtain ⟨w, hw, hdw⟩ := hseg q hq
      exact (Metric.infDist_le_dist_of_mem hw).trans hdw
  · have hD_univ : D = Set.univ :=
      Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hDc)
    subst hD_univ
    simp

theorem parabolic_infDist_rpow_le {N : ℕ} {p T : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
      (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Ω ×ˢ Set.Ioo 0 T))) ^
        (-(2 / (p - 1))) ≤
      t ^ (-(1 / (p - 1))) + (T - t) ^ (-(1 / (p - 1))) +
        Metric.infDist x (frontier Ω) ^ (-(2 / (p - 1))) := by
  let E := EuclideanSpace ℝ (Fin N)
  let D_P : Set (TauCeti.ParabolicSpaceTime E) :=
    TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Ω ×ˢ Set.Ioo 0 T)
  let pt : TauCeti.ParabolicSpaceTime E := TauCeti.ParabolicSpaceTime.ofCoords x t
  have hpt : pt ∈ D_P := by
    change (TauCeti.ParabolicSpaceTime.coordsHomeomorph pt) ∈ Ω ×ˢ Set.Ioo 0 T
    simpa [pt, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply] using ⟨hx, ht⟩
  have hDc_ne : D_Pᶜ.Nonempty := ⟨TauCeti.ParabolicSpaceTime.ofCoords x 0, by
    change ¬ (TauCeti.ParabolicSpaceTime.coordsHomeomorph
      (TauCeti.ParabolicSpaceTime.ofCoords x 0) ∈ Ω ×ˢ Set.Ioo 0 T)
    simp [TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply]⟩
  rw [← parabolic_infDist_compl_eq_frontier hpt]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_nonpos : -(2 / (p - 1)) ≤ 0 := by linarith [div_pos two_pos hp1]
  have hsqrt_t : √t ^ (-(2 / (p - 1))) = t ^ (-(1 / (p - 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le]
    congr 1; ring
  have hsqrt_Tt : √(T - t) ^ (-(2 / (p - 1))) = (T - t) ^ (-(1 / (p - 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_pos.mpr ht.2).le]
    congr 1; ring
  have hq_time : ∀ q : TauCeti.ParabolicSpaceTime E, q.time ∉ Set.Ioo 0 T →
      min (√t) (√(T - t)) ≤ dist pt q := fun q hqt ↦ by
    have hle := TauCeti.ParabolicSpaceTime.sqrt_abs_time_sub_le_dist pt q
    have hpt_t : pt.time = t := TauCeti.ParabolicSpaceTime.time_ofCoords x t
    rw [hpt_t] at hle
    rcases not_and_or.mp hqt with h0 | hT'
    · have hq0 : q.time ≤ 0 := le_of_not_gt h0
      have h1 : t ≤ |t - q.time| := by
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith
      exact (min_le_left _ _).trans ((Real.sqrt_le_sqrt h1).trans hle)
    · have hqT : T ≤ q.time := le_of_not_gt hT'
      have h1 : T - t ≤ |t - q.time| := by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith
      exact (min_le_right _ _).trans ((Real.sqrt_le_sqrt h1).trans hle)
  have h_time_pos : 0 < min (√t) (√(T - t)) :=
    lt_min (Real.sqrt_pos.mpr ht.1) (Real.sqrt_pos.mpr (sub_pos.mpr ht.2))
  by_cases hΩc : Ωᶜ.Nonempty
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hinf_x_pos : 0 < Metric.infDist x (frontier Ω) := by
      rw [← Metric.infDist_compl_eq_infDist_frontier_of_mem hx]
      refine lt_of_lt_of_le hr ((Metric.le_infDist hΩc).mpr fun y hy ↦ ?_)
      by_contra hlt
      exact hy (hball (Metric.mem_ball'.mpr (lt_of_not_ge hlt)))
    let m : ℝ := min (min (√t) (√(T - t))) (Metric.infDist x (frontier Ω))
    have hm_pos : 0 < m := lt_min h_time_pos hinf_x_pos
    have hm_le : m ≤ Metric.infDist pt D_Pᶜ := by
      refine (Metric.le_infDist hDc_ne).mpr fun q hq ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_preimage, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply,
        Set.mem_prod] at hq
      rcases not_and_or.mp hq with hqx | hqt
      · have hdx := TauCeti.ParabolicSpaceTime.dist_space_le pt q
        rw [TauCeti.ParabolicSpaceTime.space_ofCoords] at hdx
        have hinf_le : Metric.infDist x (frontier Ω) ≤ dist x q.space := by
          rw [← Metric.infDist_compl_eq_infDist_frontier_of_mem hx]
          exact Metric.infDist_le_dist_of_mem hqx
        exact (min_le_right _ _).trans (hinf_le.trans hdx)
      · exact (min_le_left _ _).trans (hq_time q hqt)
    have hpow := Real.rpow_le_rpow_of_nonpos hm_pos hm_le hexp_nonpos
    refine hpow.trans ?_
    dsimp only [m]
    rcases min_cases (min (√t) (√(T - t))) (Metric.infDist x (frontier Ω)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      rcases min_cases (√t) (√(T - t)) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2, hsqrt_t]
        have := Real.rpow_nonneg (sub_pos.mpr ht.2).le (-(1 / (p - 1)))
        have := Real.rpow_nonneg (Metric.infDist_nonneg (x := x) (s := frontier Ω))
          (-(2 / (p - 1)))
        linarith
      · rw [h2, hsqrt_Tt]
        have := Real.rpow_nonneg ht.1.le (-(1 / (p - 1)))
        have := Real.rpow_nonneg (Metric.infDist_nonneg (x := x) (s := frontier Ω))
          (-(2 / (p - 1)))
        linarith
    · rw [h1]
      have := Real.rpow_nonneg ht.1.le (-(1 / (p - 1)))
      have := Real.rpow_nonneg (sub_pos.mpr ht.2).le (-(1 / (p - 1)))
      linarith
  · have hΩ_univ : Ω = Set.univ :=
      Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hΩc)
    have hm_le : min (√t) (√(T - t)) ≤ Metric.infDist pt D_Pᶜ := by
      refine (Metric.le_infDist hDc_ne).mpr fun q hq ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_preimage, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply,
        Set.mem_prod] at hq
      have hqt : q.time ∉ Set.Ioo 0 T := fun htq ↦ hq ⟨hΩ_univ ▸ Set.mem_univ _, htq⟩
      exact hq_time q hqt
    have hpow := Real.rpow_le_rpow_of_nonpos h_time_pos hm_le hexp_nonpos
    refine hpow.trans ?_
    rw [hΩ_univ, frontier_univ, Metric.infDist_empty,
      Real.zero_rpow (by linarith [div_pos two_pos hp1] : -(2 / (p - 1)) ≠ 0), add_zero]
    rcases min_cases (√t) (√(T - t)) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2, hsqrt_t]
      linarith [Real.rpow_nonneg (sub_pos.mpr ht.2).le (-(1 / (p - 1)))]
    · rw [h2, hsqrt_Tt]
      linarith [Real.rpow_nonneg ht.1.le (-(1 / (p - 1)))]

end DoublingAndParabolicMetric

section RescaleAndLimitHelpers

/-- Parabolic doubling weight `M(x, t) = u^{(p-1)/2} + ‖∇ u‖^{(p-1)/(p+1)}` used in Section 4. -/
def doublingM {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin N))) : ℝ :=
  u q.space q.time ^ ((p - 1) / 2) +
    ‖gradient (fun y ↦ u y q.time) q.space‖ ^ ((p - 1) / (p + 1))

@[simp] theorem doublingM_apply {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin N))) :
    doublingM p u q = u q.space q.time ^ ((p - 1) / 2) +
      ‖gradient (fun y ↦ u y q.time) q.space‖ ^ ((p - 1) / (p + 1)) := by
  rw [doublingM]

theorem doublingM_ofCoords {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    doublingM p u (TauCeti.ParabolicSpaceTime.ofCoords x t) =
      u x t ^ ((p - 1) / 2) + ‖gradient (fun y ↦ u y t) x‖ ^ ((p - 1) / (p + 1)) := by
  rw [doublingM_apply, TauCeti.ParabolicSpaceTime.space_ofCoords,
    TauCeti.ParabolicSpaceTime.time_ofCoords]

theorem rescale_deriv_sub_laplacian {N : ℕ} {p : ℝ} (hp : 1 < p)
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {I I' : Set ℝ} (hI : IsOpen I) (hI' : IsOpen I')
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : IsClassicalC21On Ω I u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hmapΩ : ∀ y ∈ Ω', x₀ + r • y ∈ Ω) (hmapI : ∀ s ∈ I', t₀ + r ^ 2 * s ∈ I) :
    let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
      fun y s ↦ r ^ (2 / (p - 1)) * u (x₀ + r • y) (t₀ + r ^ 2 * s)
    IsClassicalC21On Ω' I' v ∧
      (∀ y ∈ Ω', ∀ s ∈ I',
        gradient (fun z ↦ v z s) y =
          r ^ ((p + 1) / (p - 1)) •
            gradient (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y)) ∧
      (∀ y ∈ Ω', ∀ s ∈ I',
        deriv (v y) s - Δ (fun z ↦ v z s) y =
          r ^ (2 * p / (p - 1)) *
            (deriv (u (x₀ + r • y)) (t₀ + r ^ 2 * s) -
              Δ (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y))) := by
  let E := EuclideanSpace ℝ (Fin N)
  let c : ℝ := r ^ (2 / (p - 1))
  let v : E → ℝ → ℝ := fun y s ↦ c * u (x₀ + r • y) (t₀ + r ^ 2 * s)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hc21 := hu.comp_affine hΩ' hI' x₀ hr.ne' t₀ hr2.ne' c hmapΩ hmapI
  obtain ⟨_, _, hu_sp, hu_tm, _, _, _, _⟩ := isClassicalC21On_def.mp hu
  have hgrad : ∀ y ∈ Ω', ∀ s ∈ I',
      gradient (fun z ↦ v z s) y =
        r ^ ((p + 1) / (p - 1)) •
          gradient (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y) := fun y hy s hs ↦ by
    have hud : DifferentiableAt ℝ (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y) :=
      ((hu_sp (t₀ + r ^ 2 * s) (hmapI s hs)).contDiffAt
        (hΩ.mem_nhds (hmapΩ y hy))).differentiableAt (by decide)
    have haff : HasFDerivAt (fun w : E ↦ x₀ + r • w) (r • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x₀
    have hd : HasFDerivAt (fun z ↦ v z s)
        ((c * r) • fderiv ℝ (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y)) y := by
      refine ((hud.hasFDerivAt.comp y haff).const_mul c).congr_fderiv ?_
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
    have hcr : c * r = r ^ ((p + 1) / (p - 1)) := by
      dsimp only [c]
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1; field_simp [hp1]; ring
    rw [gradient, hd.fderiv, map_smul, hcr, ← gradient]
  have hpde : ∀ y ∈ Ω', ∀ s ∈ I',
      deriv (v y) s - Δ (fun z ↦ v z s) y =
        r ^ (2 * p / (p - 1)) *
          (deriv (u (x₀ + r • y)) (t₀ + r ^ 2 * s) -
            Δ (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y)) := fun y hy s hs ↦ by
    have hdt_u : DifferentiableAt ℝ (u (x₀ + r • y)) (t₀ + r ^ 2 * s) :=
      ((hu_tm (x₀ + r • y) (hmapΩ y hy)).differentiableOn one_ne_zero
        (t₀ + r ^ 2 * s) (hmapI s hs)).differentiableAt (hI.mem_nhds (hmapI s hs))
    have hdt_v : HasDerivAt (v y) (c * r ^ 2 * deriv (u (x₀ + r • y)) (t₀ + r ^ 2 * s)) s := by
      have htaff : HasDerivAt (fun τ : ℝ ↦ t₀ + r ^ 2 * τ) (r ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (r ^ 2)).const_add t₀
      refine ((hdt_u.hasDerivAt.comp s htaff).const_mul c).congr_deriv ?_
      ring
    have hlap : Δ (fun z ↦ v z s) y =
        c * r ^ 2 * Δ (fun z ↦ u z (t₀ + r ^ 2 * s)) (x₀ + r • y) := by
      have haff : ∀ z, HasFDerivAt (fun w : E ↦ x₀ + r • w)
          (r • ContinuousLinearMap.id ℝ E) z :=
        fun z ↦ ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r).const_add x₀
      have hev_f1 : fderiv ℝ (fun z ↦ v z s) =ᶠ[𝓝 y]
          fun z ↦ (c * r) • fderiv ℝ (fun w ↦ u w (t₀ + r ^ 2 * s)) (x₀ + r • z) :=
        eventually_of_mem (hΩ'.mem_nhds hy) fun z hz ↦ by
          have hud := ((hu_sp (t₀ + r ^ 2 * s) (hmapI s hs)).contDiffAt
            (hΩ.mem_nhds (hmapΩ z hz))).differentiableAt (by decide)
          refine ((hud.hasFDerivAt.comp z (haff z)).const_mul c).fderiv.trans ?_
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
      have hu_cd2 : ContDiffAt ℝ 2 (fun w ↦ u w (t₀ + r ^ 2 * s)) (x₀ + r • y) :=
        (hu_sp (t₀ + r ^ 2 * s) (hmapI s hs)).contDiffAt (hΩ.mem_nhds (hmapΩ y hy))
      have hf2_cd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun w ↦ u w (t₀ + r ^ 2 * s))) (x₀ + r • y) :=
        hu_cd2.fderiv_right (m := 1) le_rfl
      have hf2_diff : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ u w (t₀ + r ^ 2 * s))) (x₀ + r • y) :=
        hf2_cd1.differentiableAt one_ne_zero
      have hf2 : HasFDerivAt
          (fun z ↦ (c * r) • fderiv ℝ (fun w ↦ u w (t₀ + r ^ 2 * s)) (x₀ + r • z))
          ((c * r ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ u w (t₀ + r ^ 2 * s))) (x₀ + r • y)) y := by
        refine ((hf2_diff.hasFDerivAt.comp y (haff y)).const_smul (c * r)).congr_fderiv ?_
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
        congr 1; ring
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hev_f1.fderiv_eq,
        hf2.fderiv, map_smul, smul_eq_mul]
    have hcr2 : c * r ^ 2 = r ^ (2 * p / (p - 1)) := by
      dsimp only [c]
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      congr 1; field_simp [hp1]; ring
    rw [hdt_v.deriv, hlap, ← mul_sub, hcr2]
  exact ⟨hc21, hgrad, hpde⟩

theorem blowup_rescale_of_doubling {N : ℕ} {p σ R T : ℝ}
    (hp : 1 < p) (hσ : 0 ≤ σ) (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_c21 : IsClassicalC21On Ω (Set.Ioo 0 T) u)
    (hu_nn : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, 0 ≤ u x t)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ Ω) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 T)
    (hbig : 2 * R * (σ + Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀)
      (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Ω ×ˢ Set.Ioo 0 T))) ^
        (-1 : ℝ)) <
      doublingM p u (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀)) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ lam : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      (v = fun y s ↦ lam ^ (2 / (p - 1)) * u (x₀ + lam • y) (t₀ + lam ^ 2 * s)) ∧
      x₀ ∈ Ω ∧ t₀ ∈ Set.Ioo 0 T ∧ 0 < lam ∧ 2 * R * σ * lam < 1 ∧
      (∀ y ∈ Metric.ball 0 (R / 2), ∀ s ∈ Set.Ioo (-((R / 2) ^ 2)) ((R / 2) ^ 2),
        x₀ + lam • y ∈ Ω ∧ t₀ + lam ^ 2 * s ∈ Set.Ioo 0 T) ∧
      IsClassicalC21On (Metric.ball 0 (R / 2)) (Set.Ioo (-((R / 2) ^ 2)) ((R / 2) ^ 2)) v ∧
      (∀ y ∈ Metric.ball 0 (R / 2), ∀ s ∈ Set.Ioo (-((R / 2) ^ 2)) ((R / 2) ^ 2),
        0 ≤ v y s ∧ v y s ≤ (2 : ℝ) ^ (2 / (p - 1)) ∧
          ‖gradient (fun z ↦ v z s) y‖ ≤ (2 : ℝ) ^ ((p + 1) / (p - 1)) ∧
          deriv (v y) s - Δ (fun z ↦ v z s) y =
            lam ^ (2 * p / (p - 1)) *
              (deriv (u (x₀ + lam • y)) (t₀ + lam ^ 2 * s) -
                Δ (fun z ↦ u z (t₀ + lam ^ 2 * s)) (x₀ + lam • y))) ∧
      v 0 0 ^ ((p - 1) / 2) +
        ‖gradient (fun z ↦ v z 0) 0‖ ^ ((p - 1) / (p + 1)) = 1 := by
  let E := EuclideanSpace ℝ (Fin N)
  let D_P : Set (TauCeti.ParabolicSpaceTime E) :=
    TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Ω ×ˢ Set.Ioo 0 T)
  have hD_P : IsOpen D_P :=
    (hΩ.prod isOpen_Ioo).preimage TauCeti.ParabolicSpaceTime.coordsHomeomorph.continuous
  have hmem_DP : ∀ q : TauCeti.ParabolicSpaceTime E,
      q ∈ D_P ↔ q.space ∈ Ω ∧ q.time ∈ Set.Ioo 0 T := fun q ↦ by
    simp [D_P, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply]
  let M_p : TauCeti.ParabolicSpaceTime E → ℝ := doublingM p u
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith
  have hM_nn : ∀ q ∈ D_P, 0 ≤ M_p q := fun q hq ↦ by
    obtain ⟨hq1, hq2⟩ := (hmem_DP q).mp hq
    dsimp [M_p, doublingM]
    exact add_nonneg (Real.rpow_nonneg (hu_nn q.space hq1 q.time hq2) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hM_cont : ContinuousOn M_p D_P := by
    obtain ⟨_, _, _, _, hu_c, hu_g, _, _⟩ := isClassicalC21On_def.mp hu_c21
    have hmap : MapsTo (fun q : TauCeti.ParabolicSpaceTime E ↦ (q.space, q.time)) D_P
        (Ω ×ˢ Set.Ioo 0 T) := fun q hq ↦ (hmem_DP q).mp hq
    have hsp_tm : Continuous (fun q : TauCeti.ParabolicSpaceTime E ↦ (q.space, q.time)) :=
      TauCeti.ParabolicSpaceTime.continuous_space.prodMk
        TauCeti.ParabolicSpaceTime.continuous_time
    have h1 : ContinuousOn (fun q : TauCeti.ParabolicSpaceTime E ↦
        u q.space q.time ^ ((p - 1) / 2)) D_P :=
      (hu_c.comp hsp_tm.continuousOn hmap).rpow_const fun _ _ ↦ Or.inr (div_pos hp1 two_pos).le
    have h2 : ContinuousOn (fun q : TauCeti.ParabolicSpaceTime E ↦
        ‖gradient (fun y ↦ u y q.time) q.space‖ ^ ((p - 1) / (p + 1))) D_P :=
      (hu_g.comp hsp_tm.continuousOn hmap).norm.rpow_const
        fun _ _ ↦ Or.inr (div_pos hp1 hp1p).le
    exact h1.add h2
  have hM_bdd : ∀ K ⊆ D_P, IsCompact K → BddAbove (M_p '' K) :=
    fun _ hKD hK ↦ hK.bddAbove_image (hM_cont.mono hKD)
  let py : TauCeti.ParabolicSpaceTime E := TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀
  have hpy : py ∈ D_P := by
    change (TauCeti.ParabolicSpaceTime.coordsHomeomorph py) ∈ Ω ×ˢ Set.Ioo 0 T
    simpa [py, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply] using ⟨hy₀, hs₀⟩
  have hpy_compl : Metric.infDist py D_Pᶜ = Metric.infDist py (frontier D_P) :=
    parabolic_infDist_compl_eq_frontier hpy
  have hDc_ne : D_Pᶜ.Nonempty := ⟨TauCeti.ParabolicSpaceTime.ofCoords y₀ 0, by
    change ¬ (TauCeti.ParabolicSpaceTime.coordsHomeomorph
      (TauCeti.ParabolicSpaceTime.ofCoords y₀ 0) ∈ Ω ×ˢ Set.Ioo 0 T)
    simp [TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply]⟩
  have hinf_y_pos : 0 < Metric.infDist py (frontier D_P) := by
    rw [← hpy_compl]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_P py hpy
    refine lt_of_lt_of_le hr ((Metric.le_infDist hDc_ne).mpr fun q hq ↦ ?_)
    by_contra hlt
    exact hq (hball (Metric.mem_ball'.mpr (lt_of_not_ge hlt)))
  have hpy_cond : 2 * R < M_p py * Metric.infDist py (frontier D_P) := by
    have h1 : 2 * R * (Metric.infDist py (frontier D_P))⁻¹ < M_p py := by
      have : 0 ≤ 2 * R * σ := mul_nonneg (mul_nonneg zero_le_two hR.le) hσ
      calc 2 * R * (Metric.infDist py (frontier D_P))⁻¹
          = 2 * R * Metric.infDist py (frontier D_P) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
        _ ≤ 2 * R * (σ + Metric.infDist py (frontier D_P) ^ (-1 : ℝ)) := by
            linarith
        _ < M_p py := hbig
    exact (div_lt_iff₀ hinf_y_pos).mp (by simpa [div_eq_mul_inv] using h1)
  have hcs : CompleteSpace (TauCeti.ParabolicSpaceTime E) := completeSpace_parabolicSpaceTime
  obtain ⟨px, hpx, hx_cond, hy_le_x, h_doub⟩ :=
    @Metric.exists_doubling_point_of_isOpen_frontier_metric _ _ hcs D_P hD_P
      M_p hM_nn hM_bdd R hR py hpy hpy_cond
  have hx_compl : 2 * R < M_p px * Metric.infDist px D_Pᶜ := by
    rwa [parabolic_infDist_compl_eq_frontier hpx]
  obtain ⟨hMx_pos, -, -, hdisj⟩ :=
    Metric.pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist hR (hM_nn px hpx) hx_compl
  have hball_sub : Metric.closedBall px (R / M_p px) ⊆ D_P := by
    simpa [Set.disjoint_compl_right_iff_subset] using hdisj
  let x₀ : E := px.space
  let t₀ : ℝ := px.time
  let lam : ℝ := (M_p px)⁻¹
  have hlam : 0 < lam := inv_pos.mpr hMx_pos
  have hx₀Ω : x₀ ∈ Ω := ((hmem_DP px).mp hpx).1
  have ht₀I : t₀ ∈ Set.Ioo 0 T := ((hmem_DP px).mp hpx).2
  have hlam_bd : 2 * R * σ * lam < 1 := by
    have h_inv_nonneg : 0 ≤ Metric.infDist py (frontier D_P) ^ (-1 : ℝ) :=
      Real.rpow_nonneg Metric.infDist_nonneg _
    have h_sig_lt : 2 * R * σ < M_p px :=
      lt_of_le_of_lt (by nlinarith) (hbig.trans_le hy_le_x)
    calc 2 * R * σ * lam = (2 * R * σ) / M_p px := by dsimp [lam]; ring
      _ < M_p px / M_p px := div_lt_div_of_pos_right h_sig_lt hMx_pos
      _ = 1 := div_self hMx_pos.ne'
  let B' : Set E := Metric.ball 0 (R / 2)
  let I' : Set ℝ := Set.Ioo (-((R / 2) ^ 2)) ((R / 2) ^ 2)
  have hmap : ∀ y ∈ B', ∀ s ∈ I',
      x₀ + lam • y ∈ Ω ∧ t₀ + lam ^ 2 * s ∈ Set.Ioo 0 T := fun y hy s hs ↦ by
    let q : TauCeti.ParabolicSpaceTime E :=
      TauCeti.ParabolicSpaceTime.ofCoords (x₀ + lam • y) (t₀ + lam ^ 2 * s)
    have hdist : dist px q < R / M_p px := by
      have hpx_eq : px = TauCeti.ParabolicSpaceTime.ofCoords x₀ t₀ :=
        (TauCeti.ParabolicSpaceTime.ofCoords_space_time px).symm
      nth_rw 1 [hpx_eq]
      rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, dist_eq_norm]
      have hyn : ‖y‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hy
      have hsn : |s| < (R / 2) ^ 2 := abs_lt.mpr hs
      have hsq : √|s| < R / 2 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2)]
        exact Real.sqrt_lt_sqrt (abs_nonneg _) hsn
      have hd1 : ‖x₀ - (x₀ + lam • y)‖ = lam * ‖y‖ := by
        rw [show x₀ - (x₀ + lam • y) = (-lam) • y by simp, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos hlam]
      have hd2 : √|t₀ - (t₀ + lam ^ 2 * s)| = lam * √|s| := by
        rw [show t₀ - (t₀ + lam ^ 2 * s) = -(lam ^ 2 * s) by ring, abs_neg, abs_mul,
          abs_of_pos (pow_pos hlam 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      rw [hd1, hd2, show R / M_p px = lam * R by dsimp [lam]; ring]
      linarith [mul_lt_mul_of_pos_left hyn hlam, mul_lt_mul_of_pos_left hsq hlam]
    have hq_mem := hball_sub (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hdist.le))
    simpa [D_P, q, TauCeti.ParabolicSpaceTime.coordsHomeomorph_apply] using hq_mem
  obtain ⟨hc21, hgrad_eq, hpde_eq⟩ := rescale_deriv_sub_laplacian hp hΩ Metric.isOpen_ball
    isOpen_Ioo isOpen_Ioo hu_c21 x₀ t₀ hlam
    (fun y hy ↦ (hmap y hy 0 ⟨neg_lt_zero.mpr (by positivity), by positivity⟩).1)
    (fun s hs ↦ (hmap 0 (Metric.mem_ball_self (by positivity)) s hs).2)
  let v : E → ℝ → ℝ := fun y s ↦ lam ^ (2 / (p - 1)) * u (x₀ + lam • y) (t₀ + lam ^ 2 * s)
  have hM_val_v : ∀ y ∈ B', ∀ s ∈ I',
      v y s ^ ((p - 1) / 2) + ‖gradient (fun z ↦ v z s) y‖ ^ ((p - 1) / (p + 1)) =
        lam * M_p (TauCeti.ParabolicSpaceTime.ofCoords (x₀ + lam • y) (t₀ + lam ^ 2 * s)) := by
    intro y hy s hs
    have hxy := hmap y hy s hs
    have hu_pos_nn : 0 ≤ u (x₀ + lam • y) (t₀ + lam ^ 2 * s) := hu_nn _ hxy.1 _ hxy.2
    have hv_pow : v y s ^ ((p - 1) / 2) =
        lam * u (x₀ + lam • y) (t₀ + lam ^ 2 * s) ^ ((p - 1) / 2) := by
      dsimp only [v]
      rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hu_pos_nn, ← Real.rpow_mul hlam.le,
        show 2 / (p - 1) * ((p - 1) / 2) = 1 by field_simp [hp1.ne'], Real.rpow_one]
    have hg_pow : ‖gradient (fun z ↦ v z s) y‖ ^ ((p - 1) / (p + 1)) =
        lam * ‖gradient (fun z ↦ u z (t₀ + lam ^ 2 * s)) (x₀ + lam • y)‖ ^
          ((p - 1) / (p + 1)) := by
      rw [hgrad_eq y hy s hs, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _),
        Real.mul_rpow (Real.rpow_nonneg hlam.le _) (norm_nonneg _), ← Real.rpow_mul hlam.le,
        show (p + 1) / (p - 1) * ((p - 1) / (p + 1)) = 1 by field_simp [hp1.ne', hp1p.ne'],
        Real.rpow_one]
    rw [hv_pow, hg_pow, ← mul_add]
    simp only [M_p, doublingM, TauCeti.ParabolicSpaceTime.space_ofCoords,
      TauCeti.ParabolicSpaceTime.time_ofCoords]
  have h_doub_v : ∀ y ∈ B', ∀ s ∈ I',
      v y s ^ ((p - 1) / 2) + ‖gradient (fun z ↦ v z s) y‖ ^ ((p - 1) / (p + 1)) ≤ 2 := by
    intro y hy s hs
    rw [hM_val_v y hy s hs]
    let q : TauCeti.ParabolicSpaceTime E :=
      TauCeti.ParabolicSpaceTime.ofCoords (x₀ + lam • y) (t₀ + lam ^ 2 * s)
    have hq_dist : dist q px ≤ R / M_p px := by
      rw [dist_comm]
      have hpx_eq : px = TauCeti.ParabolicSpaceTime.ofCoords x₀ t₀ :=
        (TauCeti.ParabolicSpaceTime.ofCoords_space_time px).symm
      nth_rw 1 [hpx_eq]
      rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, dist_eq_norm]
      have hyn : ‖y‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hy
      have hsn : |s| < (R / 2) ^ 2 := abs_lt.mpr hs
      have hsq : √|s| < R / 2 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2)]
        exact Real.sqrt_lt_sqrt (abs_nonneg _) hsn
      have hd1 : ‖x₀ - (x₀ + lam • y)‖ = lam * ‖y‖ := by
        rw [show x₀ - (x₀ + lam • y) = (-lam) • y by simp, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos hlam]
      have hd2 : √|t₀ - (t₀ + lam ^ 2 * s)| = lam * √|s| := by
        rw [show t₀ - (t₀ + lam ^ 2 * s) = -(lam ^ 2 * s) by ring, abs_neg, abs_mul,
          abs_of_pos (pow_pos hlam 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      rw [hd1, hd2, show R / M_p px = lam * R by dsimp [lam]; ring]
      linarith [mul_lt_mul_of_pos_left hyn hlam, mul_lt_mul_of_pos_left hsq hlam]
    have hq_mem : q ∈ D_P ∩ Metric.closedBall px (R / M_p px) :=
      ⟨hball_sub (Metric.mem_closedBall.mpr hq_dist), Metric.mem_closedBall.mpr hq_dist⟩
    have hq_le := h_doub q hq_mem
    calc lam * M_p q ≤ lam * (2 * M_p px) := mul_le_mul_of_nonneg_left hq_le hlam.le
      _ = 2 := by dsimp [lam]; field_simp [hMx_pos.ne']
  refine ⟨x₀, t₀, lam, v, rfl, hx₀Ω, ht₀I, hlam, hlam_bd, hmap, hc21, fun y hy s hs ↦ ?_, ?_⟩
  · have hxy := hmap y hy s hs
    have hv_nn : 0 ≤ v y s :=
      mul_nonneg (Real.rpow_nonneg hlam.le _) (hu_nn _ hxy.1 _ hxy.2)
    have hM_le2 := h_doub_v y hy s hs
    have hv_pow_le2 : v y s ^ ((p - 1) / 2) ≤ 2 :=
      le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) hM_le2
    have hv_le : v y s ≤ (2 : ℝ) ^ (2 / (p - 1)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hv_nn _) hv_pow_le2
        (div_pos two_pos hp1).le
      rwa [← Real.rpow_mul hv_nn,
        show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [hp1.ne'], Real.rpow_one] at h1
    have hg_pow_le2 : ‖gradient (fun z ↦ v z s) y‖ ^ ((p - 1) / (p + 1)) ≤ 2 :=
      le_trans (le_add_of_nonneg_left (Real.rpow_nonneg hv_nn _)) hM_le2
    have hg_le : ‖gradient (fun z ↦ v z s) y‖ ≤ (2 : ℝ) ^ ((p + 1) / (p - 1)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hg_pow_le2
        (div_pos hp1p hp1).le
      rwa [← Real.rpow_mul (norm_nonneg _),
        show ((p - 1) / (p + 1)) * ((p + 1) / (p - 1)) = 1 by field_simp [hp1.ne', hp1p.ne'],
        Real.rpow_one] at h1
    exact ⟨hv_nn, hv_le, hg_le, hpde_eq y hy s hs⟩
  · have h0 : (0 : E) ∈ B' := Metric.mem_ball_self (by positivity)
    have h0' : (0 : ℝ) ∈ I' := ⟨by nlinarith, by nlinarith⟩
    rw [hM_val_v 0 h0 0 h0']
    simp only [smul_zero, add_zero, mul_zero]
    rw [TauCeti.ParabolicSpaceTime.ofCoords_space_time px]
    dsimp [lam]; exact inv_mul_cancel₀ hMx_pos.ne'

theorem abs_rpow_sub_rpow_le {r M a b : ℝ} (hr : 1 ≤ r) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) :
    |a ^ r - b ^ r| ≤ r * M ^ (r - 1) * |a - b| := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hle := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).differentiableAt)
    (fun s hs ↦ by
      rw [(Real.hasDerivAt_rpow_const (Or.inr hr)).deriv, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hr0, abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 hr1) hr0)
    ⟨hb0, hbM⟩ ⟨ha0, haM⟩
  simpa only [Real.norm_eq_abs] using hle

theorem spatial_holder_of_limit {N : ℕ} {p B₀ B₁ : ℝ} (hp : 1 < p)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (M_lim l_coeff : ℝ)
    (hM_lim : 0 ≤ M_lim) (hl_coeff : 0 ≤ l_coeff)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hv_nn : ∀ x t, 0 ≤ v x t)
    (hv_bd : ∀ x t, v x t ≤ B₀)
    (hg_bd : ∀ x t, ‖gradient (fun y ↦ v y t) x‖ ≤ B₁)
    (hv_cd1 : ∀ t, ContDiff ℝ 1 (fun x ↦ v x t))
    (hg_hol : ∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc (-R ^ 2) (R ^ 2),
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ ≤
            H * ‖x - y‖ ^ ((1 : ℝ) / 2)) :
    ∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc (-R ^ 2) (R ^ 2),
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          |v x t - v y t| ≤ H * ‖x - y‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ ≤
            H * ‖x - y‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          |(l_coeff * v x t ^ p + M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ (2 * p / (p + 1))) -
              (l_coeff * v y t ^ p + M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ (2 * p / (p + 1)))| ≤
            H * ‖x - y‖ ^ ((1 : ℝ) / 2)) := by
  intro R hR
  let E := EuclideanSpace ℝ (Fin N)
  let q : ℝ := 2 * p / (p + 1)
  obtain ⟨H_g, hHg_nn, hHg⟩ := hg_hol R hR
  let H_v : ℝ := B₁ * √(2 * R)
  have hHv_nn : 0 ≤ H_v := by dsimp [H_v]; positivity
  have hq1 : 1 ≤ q := by
    simpa only [q, ← criticalGradExponent_def] using (criticalGradExponent_gt_one hp).le
  let C_v : ℝ := l_coeff * (p * B₀ ^ (p - 1))
  let C_g : ℝ := M_lim * (q * B₁ ^ (q - 1))
  let H : ℝ := max (max H_v H_g) (C_v * H_v + C_g * H_g)
  have hCv_nn : 0 ≤ C_v := by dsimp [C_v]; positivity
  have hCg_nn : 0 ≤ C_g := by dsimp [C_g]; positivity
  refine ⟨H, by dsimp [H]; positivity, fun t ht ↦ ?_⟩
  have hv_lip : ∀ x y : E, |v x t - v y t| ≤ B₁ * ‖x - y‖ := fun x y ↦ by
    have hdiff : ∀ z : E, DifferentiableAt ℝ (fun w ↦ v w t) z := fun z ↦
      (hv_cd1 t).differentiable one_ne_zero z
    have hbd : ∀ z : E, ‖fderiv ℝ (fun w ↦ v w t) z‖ ≤ B₁ := fun z ↦ by
      rw [← _root_.toDual_gradient (f := fun w ↦ v w t) (x := z),
        (InnerProductSpace.toDual ℝ E).norm_map]
      exact hg_bd z t
    simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
        (fun z _ ↦ hbd z) (Set.mem_univ y) (Set.mem_univ x)
  have hv_hol : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |v x t - v y t| ≤ H_v * ‖x - y‖ ^ ((1 : ℝ) / 2) := fun x hx y hy ↦ by
    have hx_n : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy_n : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hxy_n : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
    have hhalf : ‖x - y‖ ^ ((1 : ℝ) / 2) ≤ √(2 * R) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hxy_n
    have hsq : ‖x - y‖ ^ ((1 : ℝ) / 2) * ‖x - y‖ ^ ((1 : ℝ) / 2) = ‖x - y‖ := by
      rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 : ℝ) / 2 + 1 / 2 ≠ 0)]
      norm_num
    calc |v x t - v y t| ≤ B₁ * ‖x - y‖ := hv_lip x y
      _ = B₁ * (‖x - y‖ ^ ((1 : ℝ) / 2) * ‖x - y‖ ^ ((1 : ℝ) / 2)) := by rw [hsq]
      _ ≤ B₁ * (√(2 * R) * ‖x - y‖ ^ ((1 : ℝ) / 2)) := by gcongr
      _ = H_v * ‖x - y‖ ^ ((1 : ℝ) / 2) := by dsimp [H_v]; ring
  have hF_hol : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |(l_coeff * v x t ^ p + M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q) -
          (l_coeff * v y t ^ p + M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q)| ≤
        H * ‖x - y‖ ^ ((1 : ℝ) / 2) := fun x hx y hy ↦ by
    have ht1 : |l_coeff * v x t ^ p - l_coeff * v y t ^ p| ≤
        C_v * H_v * ‖x - y‖ ^ ((1 : ℝ) / 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hl_coeff]
      have hvp := abs_rpow_sub_rpow_le hp.le (hv_nn x t) (hv_nn y t) (hv_bd x t) (hv_bd y t)
      calc l_coeff * |v x t ^ p - v y t ^ p|
          ≤ l_coeff * (p * B₀ ^ (p - 1) * |v x t - v y t|) := by gcongr
        _ ≤ l_coeff * (p * B₀ ^ (p - 1) * (H_v * ‖x - y‖ ^ ((1 : ℝ) / 2))) := by
            gcongr; exact hv_hol x hx y hy
        _ = C_v * H_v * ‖x - y‖ ^ ((1 : ℝ) / 2) := by dsimp [C_v]; ring
    have ht2 : |M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q -
          M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q| ≤
        C_g * H_g * ‖x - y‖ ^ ((1 : ℝ) / 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hM_lim]
      have hgp := abs_rpow_sub_rpow_le hq1 (norm_nonneg _) (norm_nonneg _)
        (hg_bd x t) (hg_bd y t)
      have hgn : |‖gradient (fun z ↦ v z t) x‖ - ‖gradient (fun z ↦ v z t) y‖| ≤
          ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ :=
        abs_norm_sub_norm_le _ _
      calc M_lim * |‖gradient (fun z ↦ v z t) x‖ ^ q - ‖gradient (fun z ↦ v z t) y‖ ^ q|
          ≤ M_lim * (q * B₁ ^ (q - 1) *
              |‖gradient (fun z ↦ v z t) x‖ - ‖gradient (fun z ↦ v z t) y‖|) := by gcongr
        _ ≤ M_lim * (q * B₁ ^ (q - 1) *
              (H_g * ‖x - y‖ ^ ((1 : ℝ) / 2))) := by
            gcongr; exact hgn.trans (hHg t ht x hx y hy)
        _ = C_g * H_g * ‖x - y‖ ^ ((1 : ℝ) / 2) := by dsimp [C_g]; ring
    have hsplit : (l_coeff * v x t ^ p + M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q) -
          (l_coeff * v y t ^ p + M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q) =
        (l_coeff * v x t ^ p - l_coeff * v y t ^ p) +
          (M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q -
            M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q) := by ring
    rw [hsplit]
    calc |(l_coeff * v x t ^ p - l_coeff * v y t ^ p) +
            (M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q -
              M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q)|
        ≤ |l_coeff * v x t ^ p - l_coeff * v y t ^ p| +
            |M_lim * ‖gradient (fun z ↦ v z t) x‖ ^ q -
              M_lim * ‖gradient (fun z ↦ v z t) y‖ ^ q| := abs_add_le _ _
      _ ≤ C_v * H_v * ‖x - y‖ ^ ((1 : ℝ) / 2) + C_g * H_g * ‖x - y‖ ^ ((1 : ℝ) / 2) :=
          add_le_add ht1 ht2
      _ = (C_v * H_v + C_g * H_g) * ‖x - y‖ ^ ((1 : ℝ) / 2) := by ring
      _ ≤ H * ‖x - y‖ ^ ((1 : ℝ) / 2) := by
          gcongr; exact le_max_right _ _
  refine ⟨fun x hx y hy ↦ (hv_hol x hx y hy).trans ?_,
      fun x hx y hy ↦ (hHg t ht x hx y hy).trans ?_, hF_hol⟩ <;>
    exact mul_le_mul_of_nonneg_right
      (((by first | exact le_max_left _ _ | exact le_max_right _ _ :
        _ ≤ max H_v H_g)).trans (le_max_left _ _))
      (Real.rpow_nonneg (norm_nonneg _) _)

theorem M_bound_implies_u_plus_grad {N : ℕ} {p C₀ σ d : ℝ}
    (hp : 1 < p) (hC₀ : 0 ≤ C₀) (hσ : 0 ≤ σ) (hd : 0 ≤ d)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hu : 0 ≤ u x t)
    (hM : u x t ^ ((p - 1) / 2) + ‖gradient (fun y ↦ u y t) x‖ ^ ((p - 1) / (p + 1)) ≤
      C₀ * (σ + d ^ (-1 : ℝ))) :
    u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
      2 * C₀ ^ (2 / (p - 1)) * (σ + d ^ (-1 : ℝ)) ^ (2 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith
  have hS_nn : 0 ≤ σ + d ^ (-1 : ℝ) := add_nonneg hσ (Real.rpow_nonneg hd _)
  have hu_le : u x t ^ ((p - 1) / 2) ≤ C₀ * (σ + d ^ (-1 : ℝ)) :=
    le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) hM
  have hg_le : ‖gradient (fun y ↦ u y t) x‖ ^ ((p - 1) / (p + 1)) ≤ C₀ * (σ + d ^ (-1 : ℝ)) :=
    le_trans (le_add_of_nonneg_left (Real.rpow_nonneg hu _)) hM
  have hu_rpow : u x t ≤ C₀ ^ (2 / (p - 1)) * (σ + d ^ (-1 : ℝ)) ^ (2 / (p - 1)) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hu_le (div_pos two_pos hp1).le
    rw [← Real.rpow_mul hu, show (p - 1) / 2 * (2 / (p - 1)) = 1 by field_simp [hp1.ne'],
      Real.rpow_one, Real.mul_rpow hC₀ hS_nn] at h1
    exact h1
  have hg_rpow : ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
      C₀ ^ (2 / (p - 1)) * (σ + d ^ (-1 : ℝ)) ^ (2 / (p - 1)) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hg_le
      (div_pos two_pos hp1).le
    rw [← Real.rpow_mul (norm_nonneg _),
      show (p - 1) / (p + 1) * (2 / (p - 1)) = (2 : ℝ) / (p + 1) by
        field_simp [hp1.ne', hp1p.ne'],
      Real.mul_rpow hC₀ hS_nn] at h1
    exact h1
  linarith

theorem limit_nonneg_and_grad_cont {N : ℕ} {R_k : ℕ → ℝ}
    {v_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {φ : ℕ → ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_tend : Tendsto φ atTop atTop)
    (hdom : ∀ R : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, R < R_k k ∧
      IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) (v_k k))
    (hv_nn_k : ∀ k, ∀ x ∈ Metric.ball 0 (R_k k),
      ∀ t ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2), 0 ≤ v_k k x t)
    (htend_v : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ v_k (φ n) z.1 z.2) (Function.uncurry v) atTop K)
    (htend_g : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ gradient (fun y ↦ v_k (φ n) y z.2) z.1)
        (fun z ↦ gradient (fun y ↦ v y z.2) z.1) atTop K) :
    (∀ x t, 0 ≤ v x t) ∧
      Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ v y z.2) z.1) := by
  let E := EuclideanSpace ℝ (Fin N)
  refine ⟨fun x t ↦ ?_, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_⟩
  · obtain ⟨K₀, hK₀⟩ := hdom (max ‖x‖ (Real.sqrt |t|) + 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφ_tend (eventually_ge_atTop K₀))
    have hlim : Tendsto (fun n ↦ v_k (φ n) x t) atTop (𝓝 (v x t)) :=
      (htend_v {(x, t)} isCompact_singleton).tendsto_at (Set.mem_singleton (x, t))
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have hR := (hK₀ (φ n) (hN₀ n hn)).1
    have hx_mem : x ∈ Metric.ball (0 : E) (R_k (φ n)) := Metric.mem_ball.mpr (by
      rw [dist_zero_right]; linarith [le_max_left ‖x‖ (Real.sqrt |t|)])
    have ht_mem : t ∈ Set.Ioo (-(R_k (φ n)) ^ 2) ((R_k (φ n)) ^ 2) := abs_lt.mp (by
      have hsq : Real.sqrt |t| < R_k (φ n) := by
        linarith [le_max_right ‖x‖ (Real.sqrt |t|)]
      nlinarith [Real.sqrt_nonneg |t|, Real.sq_sqrt (abs_nonneg t)])
    exact hv_nn_k (φ n) x hx_mem t ht_mem
  · let R := max ‖p₀.1‖ (Real.sqrt |p₀.2|) + 1
    let K := Metric.closedBall (0 : E) R ×ˢ Set.Icc (-R ^ 2) (R ^ 2)
    have hK : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
    obtain ⟨K₀, hK₀⟩ := hdom (R + 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφ_tend (eventually_ge_atTop K₀))
    have hcon : ContinuousOn (fun z : E × ℝ ↦ gradient (fun y ↦ v y z.2) z.1) K :=
      (htend_g K hK).continuousOn (eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
        obtain ⟨hRn, hvn⟩ := hK₀ (φ n) (hN₀ n hn)
        have hsub1 : Metric.closedBall (0 : E) R ⊆ Metric.ball (0 : E) (R_k (φ n)) :=
          Metric.closedBall_subset_ball (by linarith)
        have hsub2 : Set.Icc (-R ^ 2) (R ^ 2) ⊆
            Set.Ioo (-(R_k (φ n)) ^ 2) ((R_k (φ n)) ^ 2) := fun s hs ↦ by
          have hR0 : 0 ≤ R := by dsimp [R]; positivity
          exact ⟨by nlinarith [hs.1, hRn], by nlinarith [hs.2, hRn]⟩
        exact (isClassicalC21On_def.mp hvn).2.2.2.2.2.1.mono (Set.prod_mono hsub1 hsub2)⟩
        ).frequently
    have hnhds : K ∈ 𝓝 p₀ := by
      refine Filter.mem_of_superset ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ?_)
        (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
      have hx0 : p₀.1 ∈ Metric.ball (0 : E) R := Metric.mem_ball.mpr (by
        rw [dist_zero_right]; dsimp [R]; linarith [le_max_left ‖p₀.1‖ (Real.sqrt |p₀.2|)])
      have ht0 : p₀.2 ∈ Set.Ioo (-R ^ 2) (R ^ 2) := abs_lt.mp (by
        have hsq : Real.sqrt |p₀.2| < R := by
          dsimp [R]; linarith [le_max_right ‖p₀.1‖ (Real.sqrt |p₀.2|)]
        nlinarith [Real.sqrt_nonneg |p₀.2|, Real.sq_sqrt (abs_nonneg p₀.2)])
      exact ⟨hx0, ht0⟩
    exact hcon.continuousAt hnhds

theorem limit_compact_mem_cyl {N : ℕ} {R_k : ℕ → ℝ}
    {v_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {φ : ℕ → ℕ} (hφ_tend : Tendsto φ atTop atTop)
    (hdom : ∀ R : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, R < R_k k ∧
      IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) (v_k k))
    (K : Set (EuclideanSpace ℝ (Fin N) × ℝ)) (hK : IsCompact K) :
    ∃ N_dom : ℕ, ∀ n ≥ N_dom, ∀ z ∈ K,
      z.1 ∈ Metric.ball 0 (R_k (φ n)) ∧
        z.2 ∈ Set.Ioo (-(R_k (φ n)) ^ 2) ((R_k (φ n)) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨B_K, hB_K⟩ := hK.isBounded.subset_closedBall (0 : E × ℝ)
  let R := max B_K (B_K ^ 2) + 1
  obtain ⟨K₀, hK₀⟩ := hdom (R + 1)
  obtain ⟨N_dom, hN_dom⟩ := eventually_atTop.mp (hφ_tend (eventually_ge_atTop K₀))
  refine ⟨N_dom, fun n hn z hz ↦ ?_⟩
  have hRn := (hK₀ (φ n) (hN_dom n hn)).1
  have hzB := Metric.mem_closedBall.mp (hB_K hz)
  rw [dist_zero_right, Prod.norm_def] at hzB
  have hxB : ‖z.1‖ ≤ B_K := (le_max_left _ _).trans hzB
  have htB : |z.2| ≤ B_K := (le_max_right _ _).trans hzB
  have hR1 : 1 ≤ R := by
    have hBK0 : 0 ≤ B_K := (norm_nonneg z.1).trans hxB
    dsimp [R]; linarith [le_max_left B_K (B_K ^ 2)]
  have hBR : B_K < R_k (φ n) := by
    have : B_K ≤ max B_K (B_K ^ 2) := le_max_left _ _
    linarith
  have htR : |z.2| < (R_k (φ n)) ^ 2 := by
    have h1 : |z.2| ≤ max B_K (B_K ^ 2) := htB.trans (le_max_left _ _)
    have h2 : max B_K (B_K ^ 2) < R := by dsimp [R]; linarith
    have h3 : R < (R_k (φ n)) ^ 2 := by nlinarith [hRn]
    linarith
  exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith), abs_lt.mp htR⟩

theorem limit_zero_contradicts_norm_one {N : ℕ} {p : ℝ} (hp : 1 < p)
    {v_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {φ : ℕ → ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hv_zero : ∀ x t, v x t = 0)
    (hv_00 : ∀ k, v_k k 0 0 ^ ((p - 1) / 2) +
      ‖gradient (fun y ↦ v_k k y 0) 0‖ ^ ((p - 1) / (p + 1)) = 1)
    (htend_v : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ v_k (φ n) z.1 z.2) (Function.uncurry v) atTop K)
    (htend_g : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ gradient (fun y ↦ v_k (φ n) y z.2) z.1)
        (fun z ↦ gradient (fun y ↦ v y z.2) z.1) atTop K) :
    False := by
  have hv00 : v 0 0 = 0 := hv_zero 0 0
  have hg00 : gradient (fun y ↦ v y 0) 0 = 0 := by
    have hfun : (fun y ↦ v y 0) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hv_zero y 0
    simp [gradient, hfun]
  have ht_v0 : Tendsto (fun n ↦ v_k (φ n) 0 0) atTop (𝓝 0) := by
    have hlim := (htend_v {(0, 0)} isCompact_singleton).tendsto_at (Set.mem_singleton (0, 0))
    simpa [hv00] using hlim
  have ht_g0 : Tendsto (fun n ↦ gradient (fun y ↦ v_k (φ n) y 0) 0) atTop (𝓝 0) := by
    have hlim := (htend_g {(0, 0)} isCompact_singleton).tendsto_at (Set.mem_singleton (0, 0))
    simpa [hg00] using hlim
  have ht_sum : Tendsto (fun n ↦ v_k (φ n) 0 0 ^ ((p - 1) / 2) +
      ‖gradient (fun y ↦ v_k (φ n) y 0) 0‖ ^ ((p - 1) / (p + 1))) atTop (𝓝 0) := by
    have hp1 : 0 < (p - 1) / 2 := div_pos (sub_pos.mpr hp) two_pos
    have hp2 : 0 < (p - 1) / (p + 1) := div_pos (sub_pos.mpr hp) (by linarith)
    have h1 : Tendsto (fun n ↦ v_k (φ n) 0 0 ^ ((p - 1) / 2)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow hp1.ne'] using ht_v0.rpow_const (Or.inr hp1.le)
    have h2 : Tendsto (fun n ↦ ‖gradient (fun y ↦ v_k (φ n) y 0) 0‖ ^ ((p - 1) / (p + 1)))
        atTop (𝓝 0) := by
      simpa only [norm_zero, Real.zero_rpow hp2.ne'] using ht_g0.norm.rpow_const (Or.inr hp2.le)
    simpa using h1.add h2
  have ht_one : Tendsto (fun n ↦ v_k (φ n) 0 0 ^ ((p - 1) / 2) +
      ‖gradient (fun y ↦ v_k (φ n) y 0) 0‖ ^ ((p - 1) / (p + 1))) atTop (𝓝 1) := by
    simpa only [hv_00] using tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique ht_sum ht_one)

end RescaleAndLimitHelpers

end Papers.arxiv_2408_02893
