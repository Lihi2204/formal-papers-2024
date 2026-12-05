module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Hamamdjiev, Milen Ivanov, Nadia
   Zlateva, "A primal approach to the Clarke-Ledyaev inequality", arXiv:2412.15640,
   https://arxiv.org/abs/2412.15640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15640.Defs

import PaperLib.Analysis.CalculusOfVariations.SzulkinSlope
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Data.EReal.Operations

/-!
# Duality Bridge Between Multidirectional Derivatives and Feasible Subdifferentials

This module formalizes Section 3 (`sec:dual`) of Hamamdjiev, Ivanov, and Zlateva
(`arXiv:2412.15640`), establishing the fuzzy variational principle (`lem:p4`), the local linear
growth bound under positive multidirectional derivative (`lem:dir-der-ineq`), and the primal-to-dual
bridge proposition (`prop:bridge`).

## Main declarations

* `Papers.arxiv_2412_15640.ekeland_ereal_two_param`: two-parameter Ekeland variational principle
  for proper lower semicontinuous `EReal`-valued functions via epigraph minimization.
* `Papers.arxiv_2412_15640.fuzzy_variational_principle`: fuzzy variational principle (`lem:p4`,
  Proposition 2.1 of Hamamdjiev–Ivanov 2018) for a pre-feasible subdifferential operator.
* `Papers.arxiv_2412_15640.growth_of_pos_dirDeriv`: local lower linear growth on `{x} + C(0; A)`
  when `f⁻(x; A) > 0` (`lem:dir-der-ineq`, `eq:dir-der-ineq`).
* `Papers.arxiv_2412_15640.duality_bridge`: primal-to-dual bridge producing subgradients with
  `inf p(A) > -ε` near `xBar` when `f⁻(xBar; A_δ) > 0` (`prop:bridge`, `eq:bridge-concl`).

## Source correspondence

* Section 3 (`sec:dual`, `lem:p4`, `lem:dir-der-ineq`, `eq:dir-der-ineq`, `prop:bridge`,
  `eq:bridge-cond`, `eq:bridge-concl`) of `main.tex`
  (`arXiv:2412.15640`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15640

open Set Filter Topology

/-! ### Private analytical helpers -/

private lemma opNorm_le_of_mem_subdifferential_mul_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : ℝ} (hs : 0 ≤ s) {xBar y : X} {w : StrongDual ℝ X}
    (hw : w ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
      (fun z : X ↦ ((s * ‖z - xBar‖ : ℝ) : EReal)) y) :
    ‖w‖ ≤ s := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hw
  refine ContinuousLinearMap.opNorm_le_bound w hs fun v ↦ ?_
  have h1 := hw (y + v)
  have h2 := hw (y - v)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, LinearMap.flip_apply,
    topDualPairing_apply, map_neg, LinearMap.neg_apply] at h1 h2
  have htri1 : ‖y + v - xBar‖ ≤ ‖y - xBar‖ + ‖v‖ := by
    calc ‖y + v - xBar‖ = ‖(y - xBar) + v‖ := by congr 1; abel
      _ ≤ ‖y - xBar‖ + ‖v‖ := norm_add_le _ _
  have htri2 : ‖y - v - xBar‖ ≤ ‖y - xBar‖ + ‖v‖ := by
    calc ‖y - v - xBar‖ = ‖(y - xBar) - v‖ := by congr 1; abel
      _ ≤ ‖y - xBar‖ + ‖v‖ := norm_sub_le _ _
  have h1' : w v ≤ s * ‖v‖ := by nlinarith
  have h2' : -w v ≤ s * ‖v‖ := by nlinarith
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1'⟩

private lemma convex_translate_apexCone_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A : Set X} (hA : Convex ℝ A) (xBar : X) :
    Convex ℝ ((xBar + ·) '' apexCone 0 A) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ α β hα hβ hαβ
  have hsmul1 : α • u₁ ∈ apexCone 0 A := by
    rw [mem_apexCone_zero_iff] at hu₁ ⊢
    rcases hu₁ with ⟨t, ht, a, ha, rfl⟩
    exact ⟨α * t, mul_nonneg hα ht, a, ha, (mul_smul α t a).symm⟩
  have hsmul2 : β • u₂ ∈ apexCone 0 A := by
    rw [mem_apexCone_zero_iff] at hu₂ ⊢
    rcases hu₂ with ⟨t, ht, a, ha, rfl⟩
    exact ⟨β * t, mul_nonneg hβ ht, a, ha, (mul_smul β t a).symm⟩
  refine ⟨α • u₁ + β • u₂, add_mem_apexCone_zero hA hsmul1 hsmul2, ?_⟩
  have h_eq : α • (xBar + u₁) + β • (xBar + u₂) = (α + β) • xBar + (α • u₁ + β • u₂) := by
    simp only [smul_add, add_smul]; abel
  rw [h_eq, hαβ, one_smul]

private lemma convexOn_infDist_of_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    ConvexOn ℝ univ (fun z : X ↦ Metric.infDist z K) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y₁, hy₁, hdy₁⟩ := (Metric.infDist_lt_iff hK_ne).mp (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨y₂, hy₂, hdy₂⟩ := (Metric.infDist_lt_iff hK_ne).mp (lt_add_of_pos_right _ (half_pos hε))
  have hdiff : (α • z₁ + β • z₂) - (α • y₁ + β • y₂) = α • (z₁ - y₁) + β • (z₂ - y₂) := by
    simp only [smul_sub]; abel
  have hbound : dist (α • z₁ + β • z₂) (α • y₁ + β • y₂) ≤ α * dist z₁ y₁ + β * dist z₂ y₂ := by
    rw [dist_eq_norm, hdiff]
    calc ‖α • (z₁ - y₁) + β • (z₂ - y₂)‖ ≤ ‖α • (z₁ - y₁)‖ + ‖β • (z₂ - y₂)‖ :=
          norm_add_le _ _
      _ = α * dist z₁ y₁ + β * dist z₂ y₂ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
            dist_eq_norm, dist_eq_norm]
  calc Metric.infDist (α • z₁ + β • z₂) K
      ≤ dist (α • z₁ + β • z₂) (α • y₁ + β • y₂) :=
        Metric.infDist_le_dist_of_mem (hK_conv hy₁ hy₂ hα hβ hαβ)
    _ ≤ α * dist z₁ y₁ + β * dist z₂ y₂ := hbound
    _ ≤ α * (Metric.infDist z₁ K + ε / 2) + β * (Metric.infDist z₂ K + ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hdy₁.le hα) (mul_le_mul_of_nonneg_left hdy₂.le hβ)
    _ = α * Metric.infDist z₁ K + β * Metric.infDist z₂ K + (α + β) * (ε / 2) := by ring
    _ ≤ α * Metric.infDist z₁ K + β * Metric.infDist z₂ K + ε := by rw [hαβ, one_mul]; linarith

private lemma infDist_translate_apexCone_zero_add_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (xBar : X) {a : X} (ha : a ∈ A) (z : X) :
    Metric.infDist (z + a) ((xBar + ·) '' apexCone 0 A) ≤
      Metric.infDist z ((xBar + ·) '' apexCone 0 A) := by
  set K := (xBar + ·) '' apexCone 0 A
  have hK_ne : K.Nonempty := by
    rcases hA_ne with ⟨a₀, ha₀⟩
    exact ⟨xBar, 0, mem_apexCone_zero_iff.mpr ⟨0, le_rfl, a₀, ha₀, (zero_smul ℝ a₀).symm⟩,
      add_zero xBar⟩
  have ha_cone : a ∈ apexCone 0 A :=
    mem_apexCone_zero_iff.mpr ⟨1, zero_le_one, a, ha, (one_smul ℝ a).symm⟩
  refine (Metric.le_infDist hK_ne).mpr fun y hy ↦ ?_
  rcases hy with ⟨u, hu, rfl⟩
  calc Metric.infDist (z + a) K
      ≤ dist (z + a) (xBar + (u + a)) :=
        Metric.infDist_le_dist_of_mem ⟨u + a, add_mem_apexCone_zero hA_conv hu ha_cone, rfl⟩
    _ = dist z (xBar + u) := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

private lemma lowerSemicontinuous_restrict_closedBall {X : Type*} [NormedAddCommGroup X]
    {f : X → EReal} (hf : LowerSemicontinuous f) (xBar : X) (γ : ℝ)
    [DecidablePred (· ∈ Metric.closedBall xBar γ)] :
    LowerSemicontinuous (fun z : X ↦ if z ∈ Metric.closedBall xBar γ then f z else ⊤) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  cases c with
  | top =>
    have hempty :
        (fun z : X ↦ if z ∈ Metric.closedBall xBar γ then f z else ⊤) ⁻¹' Ioi ⊤ = ∅ := by
      ext z; simp
    rw [hempty]; exact isOpen_empty
  | bot =>
    have heq :
        (fun z : X ↦ if z ∈ Metric.closedBall xBar γ then f z else ⊤) ⁻¹' Ioi ⊥ =
          (f ⁻¹' Ioi ⊥) ∪ (Metric.closedBall xBar γ)ᶜ := by
      ext z; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff]
      split_ifs with hz <;> simp [hz]
    rw [heq]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf ⊥).union
      Metric.isClosed_closedBall.isOpen_compl
  | coe r =>
    have heq :
        (fun z : X ↦ if z ∈ Metric.closedBall xBar γ then f z else ⊤) ⁻¹' Ioi (r : EReal) =
          (f ⁻¹' Ioi (r : EReal)) ∪ (Metric.closedBall xBar γ)ᶜ := by
      ext z; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff]
      split_ifs with hz <;> simp [hz]
    rw [heq]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hf (r : EReal)).union
      Metric.isClosed_closedBall.isOpen_compl

private lemma lowerSemicontinuous_add_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {g : X → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun z : X ↦ f z + (g z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  simp only [mem_preimage, mem_Ioi] at hz₀
  obtain ⟨q, hcq, hq_lt⟩ := EReal.exists_rat_btwn_of_lt hz₀
  have hsub_lt : (((q : ℝ) - g z₀ : ℝ) : EReal) < f z₀ := by
    cases hfz : f z₀ with
    | bot => rw [hfz, EReal.bot_add] at hq_lt; exact (not_lt_bot hq_lt).elim
    | top => exact EReal.coe_lt_top _
    | coe v =>
      rw [hfz, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hq_lt
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_rat_btwn_of_lt hsub_lt
  rw [EReal.coe_lt_coe_iff] at hr_gt
  have hf_nhds : {z : X | ((r : ℝ) : EReal) < f z} ∈ 𝓝 z₀ :=
    (lowerSemicontinuous_iff_isOpen_preimage.mp hf ((r : ℝ) : EReal)).mem_nhds hr_lt
  have hg_nhds : {z : X | (q : ℝ) - (r : ℝ) < g z} ∈ 𝓝 z₀ := by
    refine (isOpen_lt continuous_const hg).mem_nhds ?_
    dsimp only [mem_ofPred_eq]; linarith
  filter_upwards [hf_nhds, hg_nhds] with z hfz hgz
  simp only [mem_preimage, mem_Ioi]
  have hqr : ((q : ℝ) : EReal) = ((r : ℝ) : EReal) + (((q : ℝ) - (r : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  have h_le : ((q : ℝ) : EReal) ≤ f z + (g z : EReal) := by
    rw [hqr]; exact add_le_add hfz.le (EReal.coe_le_coe_iff.mpr hgz.le)
  exact lt_of_lt_of_le hcq h_le

/-! ### Two-parameter Ekeland variational principle for `EReal`-valued functions -/

/-- Two-parameter Ekeland variational principle for proper, lower semicontinuous, bounded-below
functions `h : X → EReal` on a complete normed additive commutative group `X`, derived by applying
`TauCeti.ekeland_on_isClosed` to the epigraph of `h` in `X × ℝ`. -/
theorem ekeland_ereal_two_param {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {h : X → EReal} (hh_lsc : LowerSemicontinuous h)
    (hh_prop : ∃ x0 : X, h x0 ≠ ⊥ ∧ h x0 ≠ ⊤) (hh_bot : ∀ z : X, h z ≠ ⊥)
    (hh_bdd : ∃ m : ℝ, ∀ z : X, (m : EReal) ≤ h z) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    ∃ xBar : X, h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ((h xBar).toReal : EReal) ≤ (⨅ z : X, h z) + ((δ ^ 2 : ℝ) : EReal) ∧
      ∀ u : X, h xBar ≤ h u + ((δ * ‖u - xBar‖ : ℝ) : EReal) := by
  let C : Set (X × ℝ) := {p : X × ℝ | h p.1 ≤ (p.2 : EReal)}
  have hC_cl : IsClosed C :=
    (lowerSemicontinuous_iff_isClosed_epigraph.mp hh_lsc).preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  rcases hh_prop with ⟨x0, hx0_bot, hx0_top⟩
  have hC_ne : C.Nonempty := ⟨(x0, (h x0).toReal), by simp [C, EReal.coe_toReal hx0_top hx0_bot]⟩
  let φ : X × ℝ → ℝ := fun p ↦ p.2
  have hφ_lsc : LowerSemicontinuousOn φ C :=
    continuous_snd.lowerSemicontinuous.lowerSemicontinuousOn C
  rcases hh_bdd with ⟨m, hm⟩
  have hφ_bdd : BddBelow (φ '' C) :=
    ⟨m, by rintro _ ⟨p, hpC, rfl⟩; exact EReal.coe_le_coe_iff.mp ((hm p.1).trans hpC)⟩
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  obtain ⟨_, ⟨p0, hp0C, rfl⟩, hp0_lt⟩ :=
    exists_lt_of_csInf_lt (hC_ne.image φ) (lt_add_of_pos_right (sInf (φ '' C)) hδ2_pos)
  obtain ⟨pBar, hpBarC, hpBar_le, _, hpBar_strict⟩ :=
    TauCeti.ekeland_on_isClosed hC_cl hφ_lsc hφ_bdd hδ2_pos hδ_pos hp0C hp0_lt.le
  have hdiv : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ_pos.ne']
  rw [hdiv] at hpBar_le hpBar_strict
  have hpBar_top : h pBar.1 ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top pBar.2 (top_le_iff.mp (htop ▸ hpBarC))
  refine ⟨pBar.1, hh_bot pBar.1, hpBar_top, ?_, ?_⟩
  · have hp2_le : pBar.2 ≤ sInf (φ '' C) + δ ^ 2 := by
      nlinarith [mul_nonneg hδ_pos.le (dist_nonneg (x := pBar) (y := p0))]
    have hinf_le : ((sInf (φ '' C) : ℝ) : EReal) ≤ ⨅ z : X, h z := by
      refine le_iInf fun z ↦ ?_
      by_cases hz : h z = ⊤
      · simp [hz]
      · have hzC : (z, (h z).toReal) ∈ C := by simp [C, EReal.coe_toReal hz (hh_bot z)]
        calc ((sInf (φ '' C) : ℝ) : EReal) ≤ ((h z).toReal : EReal) :=
              EReal.coe_le_coe_iff.mpr (csInf_le hφ_bdd ⟨(z, (h z).toReal), hzC, rfl⟩)
          _ = h z := EReal.coe_toReal hz (hh_bot z)
    calc ((h pBar.1).toReal : EReal) ≤ (pBar.2 : EReal) := by
          rwa [EReal.coe_toReal hpBar_top (hh_bot pBar.1)]
      _ ≤ ((sInf (φ '' C) + δ ^ 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hp2_le
      _ = ((sInf (φ '' C) : ℝ) : EReal) + ((δ ^ 2 : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ (⨅ z : X, h z) + ((δ ^ 2 : ℝ) : EReal) := add_le_add hinf_le le_rfl
  · intro u
    by_cases hu : h u = ⊤
    · rw [hu, EReal.top_add_coe]; exact le_top
    · set r := (h u).toReal
      have hu_eq : h u = (r : EReal) := (EReal.coe_toReal hu (hh_bot u)).symm
      rw [hu_eq]
      by_cases hr : pBar.2 ≤ r
      · calc h pBar.1 ≤ (pBar.2 : EReal) := hpBarC
          _ ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hr
          _ ≤ (r : EReal) + ((δ * ‖u - pBar.1‖ : ℝ) : EReal) := by
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            exact le_add_of_nonneg_right (mul_nonneg hδ_pos.le (norm_nonneg _))
      · push Not at hr
        have hne : (u, r) ≠ pBar := fun h_eq ↦ hr.ne (congrArg Prod.snd h_eq)
        have hlt := hpBar_strict (u, r) (by simp [C, hu_eq]) hne
        simp only [φ] at hlt
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, abs_of_neg (sub_neg.mpr hr), neg_sub] at hlt
        have hmax : max ‖u - pBar.1‖ (pBar.2 - r) = ‖u - pBar.1‖ := by
          refine max_eq_left ?_
          by_contra h_gt; push Not at h_gt
          rw [max_eq_right h_gt.le] at hlt
          nlinarith [sub_pos.mpr hr, sub_pos.mpr hδ_lt]
        rw [hmax] at hlt
        calc h pBar.1 ≤ (pBar.2 : EReal) := hpBarC
          _ ≤ ((r + δ * ‖u - pBar.1‖ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hlt.le
          _ = (r : EReal) + ((δ * ‖u - pBar.1‖ : ℝ) : EReal) := EReal.coe_add _ _

/-! ### Fuzzy variational principle (`lem:p4`) -/

/-- Fuzzy variational principle for pre-feasible subdifferentials (Lemma `lem:p4` of
`arXiv:2412.15640`, citing Proposition 2.1 of Hamamdjiev–Ivanov 2018). -/
theorem fuzzy_variational_principle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    (hf_prop : ∃ x0 : X, f x0 ≠ ⊥ ∧ f x0 ≠ ⊤) (hf_bot : ∀ z : X, f z ≠ ⊥)
    {subdiff : (X → EReal) → X → Set (StrongDual ℝ X)}
    (hsubdiff : IsPreFeasibleSubdiff X subdiff) {g : X → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_cont : Continuous g) (hm : ∃ m : ℝ, ∀ z : X, (m : EReal) ≤ f z + (g z : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : X, ∃ p ∈ subdiff f x, ∃ q ∈ subdiff (fun z ↦ (g z : EReal)) y,
      ‖x - y‖ < ε ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ((f x).toReal + g y : EReal) < (⨅ z : X, f z + (g z : EReal)) + (ε : EReal) ∧
      ‖p + q‖ < ε := by
  let h : X → EReal := fun z ↦ f z + (g z : EReal)
  have hh_lsc : LowerSemicontinuous h := lowerSemicontinuous_add_coe hf_lsc hg_cont
  have hh_bot : ∀ z : X, h z ≠ ⊥ :=
    fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hf_bot z, EReal.coe_ne_bot (g z)⟩
  have hh_prop : ∃ x0 : X, h x0 ≠ ⊥ ∧ h x0 ≠ ⊤ := by
    rcases hf_prop with ⟨x0, _, hx0_top⟩
    exact ⟨x0, hh_bot x0, by simp [h, hx0_top]⟩
  set δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_third : δ ≤ ε / 3 := min_le_right _ _
  have hδ_sq_lt : δ ^ 2 < ε / 3 := by nlinarith
  obtain ⟨xBar, _, hxBar_htop, hxBar_inf, hxBar_min⟩ :=
    ekeland_ereal_two_param hh_lsc hh_prop hh_bot hm hδ_pos hδ_lt
  have hxBar_ftop : f xBar ≠ ⊤ := fun htop ↦ hxBar_htop (by simp [h, htop])
  have hh_xBar_toReal : (h xBar).toReal = (f xBar).toReal + g xBar := by
    have hf_eq : f xBar = ((f xBar).toReal : EReal) :=
      (EReal.coe_toReal hxBar_ftop (hf_bot xBar)).symm
    dsimp only [h]
    rw [hf_eq, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have h_inf_ne_bot : (⨅ z : X, h z) ≠ ⊥ := by
    rcases hm with ⟨m, hm⟩
    have hm_le : (m : EReal) ≤ ⨅ z : X, h z := le_iInf hm
    intro hbot; rw [hbot] at hm_le
    exact EReal.coe_ne_bot m (le_bot_iff.mp hm_le)
  have h_inf_ne_top : (⨅ z : X, h z) ≠ ⊤ := by
    rcases hh_prop with ⟨x0, _, hx0_top⟩
    have hle : (⨅ z : X, h z) ≤ h x0 := iInf_le h x0
    intro htop; rw [htop] at hle
    exact hx0_top (top_le_iff.mp hle)
  have hxBar_inf_real : (h xBar).toReal ≤ (⨅ z : X, h z).toReal + δ ^ 2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal h_inf_ne_top h_inf_ne_bot]
    exact hxBar_inf
  let gTilde : X → ℝ := fun u ↦ g u + δ * ‖u - xBar‖
  have hnorm_conv : ConvexOn ℝ univ (fun u : X ↦ δ * ‖u - xBar‖) := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : (α • u + β • v) - xBar = α • (u - xBar) + β • (v - xBar) := by
      have : (α + β) • xBar = xBar := by rw [hαβ, one_smul]
      calc (α • u + β • v) - xBar = (α • u + β • v) - (α + β) • xBar := by rw [this]
        _ = α • (u - xBar) + β • (v - xBar) := by simp only [add_smul, smul_sub]; abel
    calc δ * ‖(α • u + β • v) - xBar‖ = δ * ‖α • (u - xBar) + β • (v - xBar)‖ := by rw [hdiff]
      _ ≤ δ * (‖α • (u - xBar)‖ + ‖β • (v - xBar)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ_pos.le
      _ = α * (δ * ‖u - xBar‖) + β * (δ * ‖v - xBar‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]; ring
  have hgTilde_conv : ConvexOn ℝ univ gTilde := hg_conv.add hnorm_conv
  have hgTilde_cont : Continuous gTilde :=
    hg_cont.add (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hxBar_isMin : IsMinOn (fun z ↦ f z + (gTilde z : EReal)) univ xBar := by
    intro u _; dsimp only [mem_ofPred_eq]
    have h_lhs : f xBar + (gTilde xBar : EReal) = h xBar := by simp [gTilde, h]
    have h_rhs : f u + (gTilde u : EReal) = h u + ((δ * ‖u - xBar‖ : ℝ) : EReal) := by
      simp only [gTilde, h, EReal.coe_add, add_assoc]
    rw [h_lhs, h_rhs]; exact hxBar_min u
  obtain ⟨η, hη_pos, hη_cont⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := xBar)) (ε / 3) (by linarith)
  set ε₁ : ℝ := min (ε / 3) (η / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (half_pos hη_pos)
  have hε₁_le_third : ε₁ ≤ ε / 3 := min_le_left _ _
  have hε₁_lt_η : ε₁ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  obtain ⟨x, y, p, hp, qTilde, hqTilde, hx_ball, hy_ball, hfx_close, hpq_norm⟩ :=
    hsubdiff.fuzzy_min_rule hf_lsc hf_bot hxBar_ftop hgTilde_conv hgTilde_cont hxBar_isMin hε₁_pos
  have hfx_top : f x ≠ ⊤ := fun htop ↦ by
    rw [hsubdiff.eq_empty_of_eq_top hf_lsc hf_bot htop] at hp; exact hp
  rw [hsubdiff.eq_subdifferential_of_convexOn_continuous hgTilde_conv hgTilde_cont y] at hqTilde
  have hqTilde_mem :
      qTilde ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
        (fun z ↦ (g z : EReal) + ((δ * ‖z - xBar‖ : ℝ) : EReal)) y := by
    simpa only [gTilde, EReal.coe_add] using hqTilde
  have hg_prop : TauCeti.IsProper (fun z : X ↦ (g z : EReal)) :=
    TauCeti.isProper_iff.mpr ⟨fun z ↦ EReal.coe_ne_bot (g z), xBar, EReal.coe_ne_top (g xBar)⟩
  have hg_epi : Convex ℝ {p : X × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    calc g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂ :=
          hg_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
  have hnorm_cont : Continuous (fun z : X ↦ δ * ‖z - xBar‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  rw [TauCeti.subdifferential_add_coe_of_continuous hg_prop hg_epi hnorm_conv hnorm_cont y]
    at hqTilde_mem
  rcases Set.mem_add.mp hqTilde_mem with ⟨q, hq_mem, w, hw_mem, rfl⟩
  have hq : q ∈ subdiff (fun z ↦ (g z : EReal)) y := by
    rw [hsubdiff.eq_subdifferential_of_convexOn_continuous hg_conv hg_cont y]; exact hq_mem
  have hw_norm : ‖w‖ ≤ δ := opNorm_le_of_mem_subdifferential_mul_norm hδ_pos.le hw_mem
  refine ⟨x, y, p, hp, q, hq, ?_, hf_bot x, hfx_top, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hx_ball hy_ball
    calc ‖x - y‖ = ‖(x - xBar) - (y - xBar)‖ := by congr 1; abel
      _ ≤ ‖x - xBar‖ + ‖y - xBar‖ := norm_sub_le _ _
      _ < ε₁ + ε₁ := add_lt_add hx_ball hy_ball
      _ ≤ ε / 3 + ε / 3 := add_le_add hε₁_le_third hε₁_le_third
      _ < ε := by linarith
  · rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hgy_close : |g y - g xBar| < ε / 3 := by
      rw [← Real.dist_eq]
      exact hη_cont (by rw [dist_eq_norm]; exact hy_ball.trans hε₁_lt_η)
    have hfx_lt : (f x).toReal < (f xBar).toReal + ε₁ := by linarith [(abs_lt.mp hfx_close).2]
    have hgy_lt : g y < g xBar + ε / 3 := by linarith [(abs_lt.mp hgy_close).2]
    have hsum_lt : (f x).toReal + g y < (⨅ z : X, h z).toReal + ε := by linarith
    rw [← EReal.coe_toReal h_inf_ne_top h_inf_ne_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    exact hsum_lt
  · calc ‖p + q‖ = ‖(p + (q + w)) - w‖ := by congr 1; abel
      _ ≤ ‖p + (q + w)‖ + ‖w‖ := norm_sub_le _ _
      _ < ε₁ + δ := add_lt_add_of_lt_of_le hpq_norm hw_norm
      _ ≤ ε / 3 + ε / 3 := add_le_add hε₁_le_third hδ_le_third
      _ < ε := by linarith

/-! ### Growth inequality from positive multidirectional derivative (`lem:dir-der-ineq`) -/

/-- Local linear lower bound on `{x} + C(0; A)` when `f⁻(x; A) > 0` (Lemma `lem:dir-der-ineq`,
equation `eq:dir-der-ineq` of `arXiv:2412.15640`). -/
theorem growth_of_pos_dirDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) {x : X} (hfx_bot : f x ≠ ⊥)
    (hfx_top : f x ≠ ⊤) {A : Set X} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    (hA_cl : IsClosed A) (hdir : (0 : EReal) < dirDeriv f x A) :
    ∃ k > (0 : ℝ), ∃ epsBar > (0 : ℝ),
      ∀ y ∈ ((x + ·) '' apexCone 0 A) ∩ Metric.closedBall x epsBar,
        ((f x).toReal + k * ‖y - x‖ : EReal) ≤ f y := by
  have _ := hf_lsc
  obtain ⟨lam, hlam_pos, hlam_lt⟩ : ∃ lam : ℝ, 0 < lam ∧ (lam : EReal) < dirDeriv f x A := by
    cases h : dirDeriv f x A with
    | bot => rw [h] at hdir; simp at hdir
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    | coe r =>
      rw [h, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hdir
      exact ⟨r / 2, half_pos hdir, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  rw [dirDeriv_def] at hlam_lt
  have hev := Filter.eventually_lt_of_lt_liminf hlam_lt
  rw [eventually_nhdsWithin_iff, Metric.nhds_basis_ball.eventually_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ_prop⟩
  have h_cone_bound : ∀ t ∈ Ioo (0 : ℝ) δ, ∀ a ∈ A,
      ((f x).toReal + lam * t : EReal) ≤ f (x + t • a) := by
    intro t ht a ha
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hlt_a : (lam : EReal) < (f (x + t • a) - ((f x).toReal : EReal)) * ((t⁻¹ : ℝ) : EReal) :=
      lt_of_lt_of_le (hδ_prop ht_ball ht.1)
        (mul_le_mul_of_nonneg_right (EReal.sub_le_sub (iInf₂_le a ha) le_rfl)
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht.1.le)))
    cases hfa : f (x + t • a) with
    | bot => rw [hfa] at hlt_a; simp [EReal.bot_mul_coe_of_pos (inv_pos.mpr ht.1)] at hlt_a
    | top => exact le_top
    | coe v =>
      rw [hfa, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt_a
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hmul := mul_lt_mul_of_pos_right hlt_a ht.1
      rw [mul_assoc, inv_mul_cancel₀ ht.1.ne', mul_one] at hmul
      linarith
  have hzero_not_mem : (0 : X) ∉ A := by
    intro hzero
    have h1 := h_cone_bound (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩ 0 hzero
    simp only [smul_zero, add_zero] at h1
    rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    nlinarith [half_pos hδ_pos]
  obtain ⟨μ, hμ_pos, hμ_ball⟩ := Metric.isOpen_iff.mp hA_cl.isOpen_compl 0 hzero_not_mem
  have hμ_le : ∀ a ∈ A, μ ≤ ‖a‖ := by
    intro a ha; by_contra hlt; push Not at hlt
    exact hμ_ball (by rwa [Metric.mem_ball, dist_zero_right]) ha
  rcases hA_bdd.subset_closedBall (0 : X) with ⟨R, hR⟩
  rcases hA_ne with ⟨a₀, ha₀⟩
  set s : ℝ := max R ‖a₀‖
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hμ_pos (hμ_le a₀ ha₀)) (le_max_right R ‖a₀‖)
  have hs_ge : ∀ a ∈ A, ‖a‖ ≤ s := fun a ha ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR ha : ‖a‖ ≤ R).trans
      (le_max_left R ‖a₀‖)
  refine ⟨lam / s, div_pos hlam_pos hs_pos, (μ * δ) / 2, half_pos (mul_pos hμ_pos hδ_pos), ?_⟩
  rintro y ⟨⟨u, hu, rfl⟩, hy_ball⟩
  rw [mem_apexCone_zero_iff] at hu
  rcases hu with ⟨t, ht_nonneg, a, ha, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hy_ball
  simp only [add_sub_cancel_left]
  by_cases ht0 : t = 0
  · subst ht0; simp [EReal.coe_toReal hfx_top hfx_bot]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
    have ht_lt_δ : t < δ := by
      have h1 : t * μ ≤ (μ * δ) / 2 := by
        calc t * μ ≤ t * ‖a‖ := mul_le_mul_of_nonneg_left (hμ_le a ha) ht_pos.le
          _ = ‖t • a‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ (μ * δ) / 2 := hy_ball
      have h2 : t ≤ δ / 2 := by nlinarith
      linarith
    have hnorm_le : ‖t • a‖ ≤ t * s := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left (hs_ge a ha) ht_pos.le
    have hk_le : (lam / s) * ‖t • a‖ ≤ lam * t := by
      calc (lam / s) * ‖t • a‖ ≤ (lam / s) * (t * s) :=
            mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hlam_pos.le hs_pos.le)
        _ = lam * t := by field_simp [hs_pos.ne']
    calc ((f x).toReal + (lam / s) * ‖t • a‖ : EReal)
        ≤ ((f x).toReal + lam * t : EReal) :=
          EReal.coe_le_coe_iff.mpr (add_le_add le_rfl hk_le)
      _ ≤ f (x + t • a) := h_cone_bound t ⟨ht_pos, ht_lt_δ⟩ a ha

/-! ### Primal-to-dual bridge (`prop:bridge`) -/

/-- Primal-to-dual bridge proposition (Proposition `prop:bridge`, `eq:bridge-cond`,
`eq:bridge-concl` of `arXiv:2412.15640`): if `f⁻(xBar; A_δ) > 0`, then arbitrarily close to
`xBar` (both in domain and in function value) there exist subgradients `p ∈ ∂f(x)` satisfying
`inf p(A) > -ε`. -/
theorem duality_bridge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    (hf_bot : ∀ z : X, f z ≠ ⊥) {subdiff : (X → EReal) → X → Set (StrongDual ℝ X)}
    (hsubdiff : IsPreFeasibleSubdiff X subdiff) {A : Set X} (hA_ne : A.Nonempty)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_cl : IsClosed A)
    {xBar : X} (hxBar_top : f xBar ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hdir : (0 : EReal) < dirDeriv f xBar (enlargement A δ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Metric.ball xBar ε, f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      |(f x).toReal - (f xBar).toReal| < ε ∧
      ∃ p ∈ subdiff f x, ((-ε : ℝ) : EReal) < ⨅ a ∈ A, ((p a : ℝ) : EReal) := by
  classical
  have _ := hA_cl
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_lt_one : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlsc_nhds : {z : X | (((f xBar).toReal - ε₀ : ℝ) : EReal) < f z} ∈ 𝓝 xBar := by
    refine (lowerSemicontinuous_iff_isOpen_preimage.mp hf_lsc
      (((f xBar).toReal - ε₀ : ℝ) : EReal)).mem_nhds ?_
    simp only [mem_preimage, mem_Ioi]
    rw [← EReal.coe_toReal hxBar_top (hf_bot xBar), EReal.coe_lt_coe_iff, EReal.toReal_coe]
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlsc_nhds
  set δ₂ : ℝ := δ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hδ
  set A' : Set X := closure (enlargement A δ₂)
  have hA'_ne : A'.Nonempty := (hA_ne.mono (subset_enlargement A δ₂)).closure
  have hA'_bdd : Bornology.IsBounded A' := (isBounded_enlargement hA_bdd δ₂).closure
  have hdir' : (0 : EReal) < dirDeriv f xBar A' :=
    lt_of_lt_of_le hdir (dirDeriv_antitone_set f xBar
      (closure_enlargement_subset_enlargement hδ₂_pos.le (half_lt_self hδ)))
  obtain ⟨k, hk_pos, epsBar, hepsBar_pos, hgrowth⟩ :=
    growth_of_pos_dirDeriv hf_lsc (hf_bot xBar) hxBar_top hA'_ne hA'_bdd isClosed_closure hdir'
  set γ : ℝ := min (ε₀ / 2) (min r₁ epsBar)
  have hγ_pos : 0 < γ := lt_min (half_pos hε₀_pos) (lt_min hr₁_pos hepsBar_pos)
  have hγ_lt_ε₀ : γ < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hγ_le_r₁ : γ ≤ r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ_le_epsBar : γ ≤ epsBar := le_trans (min_le_right _ _) (min_le_right _ _)
  have hf_lower : ∀ y ∈ Metric.closedBall xBar γ, (((f xBar).toReal - ε₀ : ℝ) : EReal) < f y :=
    fun y hy ↦ hr₁_sub (Metric.closedBall_subset_closedBall hγ_le_r₁ hy)
  have hf_growth : ∀ y ∈ ((xBar + ·) '' apexCone 0 A') ∩ Metric.closedBall xBar γ,
      (((f xBar).toReal + k * ‖y - xBar‖ : ℝ) : EReal) ≤ f y :=
    fun y hy ↦ hgrowth y ⟨hy.1, Metric.closedBall_subset_closedBall hγ_le_epsBar hy.2⟩
  let K : Set X := (xBar + ·) '' apexCone 0 A
  have hK_ne : K.Nonempty := by
    rcases hA_ne with ⟨a₀, ha₀⟩
    exact ⟨xBar, 0, mem_apexCone_zero_iff.mpr ⟨0, le_rfl, a₀, ha₀, (zero_smul ℝ a₀).symm⟩,
      add_zero xBar⟩
  have h_infDist_conv : ConvexOn ℝ univ (fun z : X ↦ Metric.infDist z K) :=
    convexOn_infDist_of_convex hK_ne (convex_translate_apexCone_zero hA_conv xBar)
  let ψ : ℕ → X → ℝ := fun n z ↦ ((n + 1 : ℕ) : ℝ) * Metric.infDist z K
  have hψ_conv : ∀ n : ℕ, ConvexOn ℝ univ (ψ n) := fun n ↦
    h_infDist_conv.smul (Nat.cast_nonneg (n + 1))
  have hψ_cont : ∀ n : ℕ, Continuous (ψ n) := fun n ↦
    continuous_const.mul (Metric.continuous_infDist_pt K)
  have hψ_nonneg : ∀ (n : ℕ) (z : X), 0 ≤ ψ n z := fun n z ↦
    mul_nonneg (Nat.cast_nonneg (n + 1)) Metric.infDist_nonneg
  have hψ_xBar : ∀ n : ℕ, ψ n xBar = 0 := by
    intro n
    have hxBar_K : xBar ∈ K := by
      rcases hA_ne with ⟨a₀, ha₀⟩
      exact ⟨0, mem_apexCone_zero_iff.mpr ⟨0, le_rfl, a₀, ha₀, (zero_smul ℝ a₀).symm⟩,
        add_zero xBar⟩
    simp [ψ, Metric.infDist_zero_of_mem hxBar_K]
  have hq_nonpos : ∀ (n : ℕ) (y : X) (q : StrongDual ℝ X),
      q ∈ subdiff (fun z ↦ (ψ n z : EReal)) y → ∀ a ∈ A, q a ≤ 0 := by
    intro n y q hq a ha
    rw [hsubdiff.eq_subdifferential_of_convexOn_continuous (hψ_conv n) (hψ_cont n) y,
      TauCeti.mem_subdifferential_coe_iff] at hq
    have h1 := hq (y + a)
    simp only [add_sub_cancel_left, LinearMap.flip_apply, topDualPairing_apply] at h1
    have hψ_le : ψ n (y + a) ≤ ψ n y :=
      mul_le_mul_of_nonneg_left (infDist_translate_apexCone_zero_add_le hA_ne hA_conv xBar ha y)
        (Nat.cast_nonneg (n + 1))
    linarith
  let fHat : X → EReal := fun z ↦ if z ∈ Metric.closedBall xBar γ then f z else ⊤
  have hfHat_lsc : LowerSemicontinuous fHat := lowerSemicontinuous_restrict_closedBall hf_lsc xBar γ
  have hfHat_bot : ∀ z : X, fHat z ≠ ⊥ := by
    intro z; dsimp only [fHat]; split_ifs with hz
    · exact hf_bot z
    · simp
  have hfHat_xBar : fHat xBar = f xBar := by
    dsimp only [fHat]; split_ifs with h
    · rfl
    · exact (h (Metric.mem_closedBall_self hγ_pos.le)).elim
  have hfHat_prop : ∃ x0 : X, fHat x0 ≠ ⊥ ∧ fHat x0 ≠ ⊤ :=
    ⟨xBar, hfHat_bot xBar, by rw [hfHat_xBar]; exact hxBar_top⟩
  have hfHat_lower : ∀ z : X, (((f xBar).toReal - ε₀ : ℝ) : EReal) ≤ fHat z := by
    intro z; dsimp only [fHat]; split_ifs with hz
    · exact (hf_lower z hz).le
    · exact le_top
  have h_seq : ∀ n : ℕ, ∃ x y : X, ∃ p ∈ subdiff fHat x, ∃ q ∈ subdiff (fun z ↦ (ψ n z : EReal)) y,
      ‖x - y‖ < ((n + 1 : ℝ))⁻¹ ∧ x ∈ Metric.closedBall xBar γ ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      (f x).toReal + ψ n y < (f xBar).toReal + ((n + 1 : ℝ))⁻¹ ∧ ‖p + q‖ < ((n + 1 : ℝ))⁻¹ := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := Nat.cast_add_one_pos n
    have hm_n : ∃ m : ℝ, ∀ z : X, (m : EReal) ≤ fHat z + (ψ n z : EReal) := by
      refine ⟨(f xBar).toReal - ε₀, fun z ↦ ?_⟩
      calc (((f xBar).toReal - ε₀ : ℝ) : EReal) ≤ fHat z := hfHat_lower z
        _ = fHat z + (0 : EReal) := (add_zero _).symm
        _ ≤ fHat z + (ψ n z : EReal) := add_le_add le_rfl (EReal.coe_nonneg.mpr (hψ_nonneg n z))
    obtain ⟨x, y, p, hp, q, hq, hxy, _, hfx_top_hat, hval, hpq⟩ :=
      fuzzy_variational_principle hfHat_lsc hfHat_prop hfHat_bot hsubdiff
        (hψ_conv n) (hψ_cont n) hm_n (inv_pos.mpr hn_pos)
    have hx_mem : x ∈ Metric.closedBall xBar γ := by
      by_contra hnot
      dsimp only [fHat] at hfx_top_hat; split_ifs at hfx_top_hat; exact hfx_top_hat rfl
    have hfHat_x : fHat x = f x := by dsimp only [fHat]; split_ifs; rfl
    have hinf_le_xBar : (⨅ z : X, fHat z + (ψ n z : EReal)) ≤ ((f xBar).toReal : EReal) := by
      calc (⨅ z : X, fHat z + (ψ n z : EReal)) ≤ fHat xBar + (ψ n xBar : EReal) := iInf_le _ xBar
        _ = f xBar := by simp [hfHat_xBar, hψ_xBar n]
        _ = ((f xBar).toReal : EReal) := (EReal.coe_toReal hxBar_top (hf_bot xBar)).symm
    have hval_real : (f x).toReal + ψ n y < (f xBar).toReal + ((n + 1 : ℝ))⁻¹ := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_add, EReal.coe_add, ← hfHat_x]
      exact lt_of_lt_of_le hval (add_le_add hinf_le_xBar le_rfl)
    exact ⟨x, y, p, hp, q, hq, hxy, hx_mem, hf_bot x, hfHat_x ▸ hfx_top_hat, hval_real, hpq⟩
  choose x_seq y_seq p_seq hp_seq q_seq hq_seq hxy_seq hx_mem_seq hfx_bot_seq hfx_top_seq
    hval_seq hpq_seq using h_seq
  rcases hA_bdd.subset_closedBall (0 : X) with ⟨R, hR⟩
  set s : ℝ := max R 1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hs_ge : ∀ a ∈ A, ‖a‖ ≤ s := fun a ha ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR ha : ‖a‖ ≤ R).trans
      (le_max_left R 1)
  have h_large : ∃ N : ℕ, ∀ n ≥ N,
      ((n + 1 : ℝ))⁻¹ < ε₀ / (2 * s) ∧ ((n + 1 : ℝ))⁻¹ < ε₀ ∧
      4 / (n + 1 : ℝ) < γ / 2 ∧ 4 / (n + 1 : ℝ) ≤ (γ / (2 * s)) * δ₂ ∧
      ((n + 1 : ℝ))⁻¹ < k * γ := by
    set B : ℝ := max (max (2 * s / ε₀) (ε₀⁻¹))
      (max (8 / γ) (max (4 / ((γ / (2 * s)) * δ₂)) ((k * γ)⁻¹)))
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := Nat.cast_add_one_pos n
    have hn_gt : B < (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hc_pos : 0 < (γ / (2 * s)) * δ₂ := mul_pos (div_pos hγ_pos (by linarith)) hδ₂_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [inv_lt_comm₀ hn_pos (div_pos hε₀_pos (by linarith)), inv_div]
      exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn_gt
    · rw [inv_lt_comm₀ hn_pos hε₀_pos]
      exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn_gt
    · rw [div_lt_iff₀ hn_pos]
      have h3 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt
      rw [div_lt_iff₀ hγ_pos] at h3; linarith
    · rw [div_le_iff₀ hn_pos]
      have h4 := lt_of_le_of_lt
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn_gt
      rw [div_lt_iff₀ hc_pos] at h4; linarith
    · rw [inv_lt_comm₀ hn_pos (mul_pos hk_pos hγ_pos)]
      exact lt_of_le_of_lt
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hn_gt
  rcases h_large with ⟨N, hN⟩
  have h_claim : ∃ n ≥ N, x_seq n ∈ Metric.ball xBar γ := by
    by_contra h_contra; push Not at h_contra
    have hnorm_eq : ‖x_seq N - xBar‖ = γ :=
      le_antisymm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem_seq N)
        (by simpa [Metric.mem_ball, dist_eq_norm] using h_contra N le_rfl)
    have hn_pos : (0 : ℝ) < (N + 1 : ℝ) := Nat.cast_add_one_pos N
    obtain ⟨_, _, hN3, hN4, hN5⟩ := hN N le_rfl
    have hfx_gt : (f xBar).toReal - ε₀ < (f (x_seq N)).toReal := by
      have hlt := hf_lower (x_seq N) (hx_mem_seq N)
      rw [← EReal.coe_toReal (hfx_top_seq N) (hfx_bot_seq N), EReal.coe_lt_coe_iff] at hlt
      exact hlt
    have hψ_le_two : ψ N (y_seq N) ≤ 2 := by
      have hval := hval_seq N
      have hinv_le_one : ((N + 1 : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
      linarith
    have hinfDist_lt : Metric.infDist (y_seq N) K < 3 / (N + 1 : ℝ) := by
      have hmul : ((N + 1 : ℝ)) * Metric.infDist (y_seq N) K ≤ 2 := by simpa [ψ] using hψ_le_two
      exact lt_of_le_of_lt ((le_div_iff₀' hn_pos).mpr hmul)
        (div_lt_div_of_pos_right (by norm_num) hn_pos)
    obtain ⟨kN, hkN_mem, hkN_dist⟩ := (Metric.infDist_lt_iff hK_ne).mp hinfDist_lt
    rcases hkN_mem with ⟨uN, huN, rfl⟩
    rw [mem_apexCone_zero_iff] at huN
    rcases huN with ⟨tN, htN_nonneg, aN, haN, rfl⟩
    have happrox : ‖x_seq N - xBar - tN • aN‖ < 4 / (N + 1 : ℝ) := by
      rw [dist_eq_norm] at hkN_dist
      have h_eq :
          x_seq N - xBar - tN • aN = (x_seq N - y_seq N) + (y_seq N - (xBar + tN • aN)) := by
        abel
      calc ‖x_seq N - xBar - tN • aN‖
          ≤ ‖x_seq N - y_seq N‖ + ‖y_seq N - (xBar + tN • aN)‖ := by
            rw [h_eq]; exact norm_add_le _ _
        _ < ((N + 1 : ℝ))⁻¹ + 3 / (N + 1 : ℝ) := add_lt_add (hxy_seq N) hkN_dist
        _ = 4 / (N + 1 : ℝ) := by ring
    have hnorm_taN : γ / 2 < ‖tN • aN‖ := by
      have htri : ‖x_seq N - xBar‖ ≤ ‖x_seq N - xBar - tN • aN‖ + ‖tN • aN‖ := by
        calc ‖x_seq N - xBar‖ = ‖(x_seq N - xBar - tN • aN) + tN • aN‖ := by congr 1; abel
          _ ≤ ‖x_seq N - xBar - tN • aN‖ + ‖tN • aN‖ := norm_add_le _ _
      rw [hnorm_eq] at htri; linarith
    have htN_gt : γ / (2 * s) < tN := by
      rw [norm_smul, Real.norm_of_nonneg htN_nonneg] at hnorm_taN
      have hle : tN * ‖aN‖ ≤ tN * s := mul_le_mul_of_nonneg_left (hs_ge aN haN) htN_nonneg
      rw [div_lt_iff₀ (by linarith)]; linarith
    have htN_pos : 0 < tN := lt_trans (div_pos hγ_pos (by linarith)) htN_gt
    set bN : X := (tN * δ₂)⁻¹ • (x_seq N - xBar - tN • aN)
    have hbN_ball : bN ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg htN_pos.le hδ₂_pos.le))]
      have htd_pos : 0 < tN * δ₂ := mul_pos htN_pos hδ₂_pos
      calc (tN * δ₂)⁻¹ * ‖x_seq N - xBar - tN • aN‖
          ≤ (tN * δ₂)⁻¹ * (4 / (N + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left happrox.le (inv_nonneg.mpr htd_pos.le)
        _ ≤ (tN * δ₂)⁻¹ * ((γ / (2 * s)) * δ₂) :=
            mul_le_mul_of_nonneg_left hN4 (inv_nonneg.mpr htd_pos.le)
        _ ≤ (tN * δ₂)⁻¹ * (tN * δ₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htN_gt.le hδ₂_pos.le)
              (inv_nonneg.mpr htd_pos.le)
        _ = 1 := inv_mul_cancel₀ htd_pos.ne'
    have hxN_cone : x_seq N ∈ (xBar + ·) '' apexCone 0 A' := by
      refine ⟨tN • (aN + δ₂ • bN), mem_apexCone_zero_iff.mpr ⟨tN, htN_pos.le, aN + δ₂ • bN,
        subset_closure (mem_enlargement_iff.mpr ⟨aN, haN, bN, hbN_ball, rfl⟩), rfl⟩, ?_⟩
      have htd_ne : tN * δ₂ ≠ 0 := (mul_pos htN_pos hδ₂_pos).ne'
      simp only [bN, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ htd_ne, one_smul]
      abel
    have hfx_ge : (f xBar).toReal + k * γ ≤ (f (x_seq N)).toReal := by
      have hle := hf_growth (x_seq N) ⟨hxN_cone, hx_mem_seq N⟩
      rw [hnorm_eq, ← EReal.coe_toReal (hfx_top_seq N) (hfx_bot_seq N), EReal.coe_le_coe_iff] at hle
      exact hle
    have hvalN := hval_seq N
    have hψ_nonneg_N := hψ_nonneg N (y_seq N)
    linarith
  rcases h_claim with ⟨n, hn, hx_ball⟩
  obtain ⟨hn1, hn2, _, _, _⟩ := hN n hn
  have hfHat_eq : fHat =ᶠ[𝓝 (x_seq n)] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with z hz
    dsimp only [fHat]; split_ifs with h
    · rfl
    · exact (h (Metric.ball_subset_closedBall hz)).elim
  have hp_mem : p_seq n ∈ subdiff f (x_seq n) := by
    rw [← hsubdiff.congr_of_eventuallyEq hfHat_lsc hfHat_bot hf_lsc hf_bot hfHat_eq]
    exact hp_seq n
  have hfx_lower : (f xBar).toReal - ε₀ < (f (x_seq n)).toReal := by
    have hlt := hf_lower (x_seq n) (hx_mem_seq n)
    rw [← EReal.coe_toReal (hfx_top_seq n) (hfx_bot_seq n), EReal.coe_lt_coe_iff] at hlt
    exact hlt
  have hfx_upper : (f (x_seq n)).toReal < (f xBar).toReal + ε₀ := by
    have hval := hval_seq n
    have hψ_nn := hψ_nonneg n (y_seq n)
    linarith
  have hp_lower : ∀ a ∈ A, -(ε₀ / 2) ≤ p_seq n a := by
    intro a ha
    have hqa : q_seq n a ≤ 0 := hq_nonpos n (y_seq n) (q_seq n) (hq_seq n) a ha
    have hpq_a : -(((n + 1 : ℝ))⁻¹ * s) ≤ (p_seq n + q_seq n) a := by
      have h1 : |(p_seq n + q_seq n) a| ≤ ‖p_seq n + q_seq n‖ * ‖a‖ :=
        (p_seq n + q_seq n).le_opNorm a
      have h2 : ‖p_seq n + q_seq n‖ * ‖a‖ ≤ ((n + 1 : ℝ))⁻¹ * s :=
        mul_le_mul (hpq_seq n).le (hs_ge a ha) (norm_nonneg a)
          (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
      linarith [(abs_le.mp (h1.trans h2)).1]
    have h_eps : -(ε₀ / 2) ≤ -(((n + 1 : ℝ))⁻¹ * s) := by
      rw [neg_le_neg_iff, lt_div_iff₀ (by linarith)] at *
      linarith
    have hsum_a : (p_seq n + q_seq n) a = p_seq n a + q_seq n a := rfl
    linarith
  refine ⟨x_seq n, Metric.ball_subset_ball (hγ_lt_ε₀.le.trans hε₀_le) hx_ball,
    hfx_bot_seq n, hfx_top_seq n, ?_, p_seq n, hp_mem, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · have h_le_iInf : ((-(ε₀ / 2) : ℝ) : EReal) ≤ ⨅ a ∈ A, ((p_seq n a : ℝ) : EReal) :=
      le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr (hp_lower a ha)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h_le_iInf

end Papers.arxiv_2412_15640
