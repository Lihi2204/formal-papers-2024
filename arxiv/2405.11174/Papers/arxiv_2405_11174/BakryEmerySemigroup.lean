module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_11174.CompletenessIBP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bakry–Émery Semigroup Characterization on Complete Graphs (`arXiv:2405.11174`)

This module proves Lemma 2.1 of Yi C. Huang and Ze Yang, *Refined Diameter
Bounds under Curvature Dimension Conditions* (`arXiv:2405.11174v1`), together with its sharp
$K = 0$, integral, and $CD(K, \infty)$ variants, on every locally summable complete weighted
graph `(V, w, m)` with non-degenerate vertex measure `m`.

## Main declarations

- **$\ell^2_m$ smoothness of $\Gamma(S(r) u_0)$**:
  `Papers.arxiv_2405_11174.hasDerivAt_beGammaL2_heatL2Semigroup`,
  `Papers.arxiv_2405_11174.tendsto_beGammaL2_heatL2Semigroup_zero`.
- **Bakry–Émery semigroup inequalities (Lemma 2.1)**:
  - `Papers.arxiv_2405_11174.semigroup_cd_integral_of_bdd` (all `K : ℝ`, `0 < n`)
  - `Papers.arxiv_2405_11174.semigroup_cd_of_bdd` (literal Lemma 2.1 for `K : ℝ`, `0 < n`)
  - `Papers.arxiv_2405_11174.semigroup_cd_of_bdd_zero` (sharp $K = 0$, `0 < n`, `2 * t / n`)
  - `Papers.arxiv_2405_11174.semigroup_cdInfty_of_bdd` ($CD(K, \infty)$ form)

## Source correspondence

- `main.tex` (Section 2, lines 184–191):
  `Papers.arxiv_2405_11174.semigroup_cd_of_bdd`,
  `Papers.arxiv_2405_11174.semigroup_cd_of_bdd_zero`,
  `Papers.arxiv_2405_11174.semigroup_cdInfty_of_bdd`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2405_11174

open WeightedGraph

/-! ### Smoothness of $\Gamma(S(r) u_0)$ and Lemma 2.1 -/

section SemigroupCD

variable {V : Type*}

private lemma hasDerivAt_friedrichsNegLaplacian_heatL2Semigroup {w : V → V → ℝ}
    (hw : IsGraphWeight w) {m : V → ℝ} (hm : IsNonDegenerateMeasure m) {r : ℝ} (hr : 0 < r)
    (u₀ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) :
    HasDerivAt
      (fun s ↦ friedrichsNegLaplacian hw hm
        ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator (max (r / 2) s) u₀,
          heatL2Semigroup_realOperator_mem_domain hw hm (lt_max_of_lt_left (half_pos hr)) u₀⟩)
      (-(friedrichsNegLaplacian hw hm
        ⟨friedrichsNegLaplacian hw hm
          ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator r u₀,
            heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩,
          friedrichsNegLaplacian_heatL2Semigroup_mem_domain hw hm hr u₀⟩))
      r := by
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  have hr2 : 0 < r / 2 := half_pos hr
  let v₁ := L ⟨S.realOperator (r / 2) u₀,
    heatL2Semigroup_realOperator_mem_domain hw hm hr2 u₀⟩
  have hda := hasDerivAt_heatL2Semigroup_realOperator hw hm hr2 v₁
  have hshift : HasDerivAt (fun s : ℝ ↦ s - r / 2) 1 r := (hasDerivAt_id r).sub_const (r / 2)
  have hda' : HasDerivAt (fun s ↦ S.realOperator s v₁)
      (-(L ⟨S.realOperator (r / 2) v₁,
        heatL2Semigroup_realOperator_mem_domain hw hm hr2 v₁⟩)) (r - r / 2) := by
    convert hda using 2
    ring
  have hcomp := hda'.scomp r hshift
  have hev : (fun s ↦ S.realOperator (s - r / 2) v₁) =ᶠ[𝓝 r]
      fun s ↦ L ⟨S.realOperator (max (r / 2) s) u₀,
        heatL2Semigroup_realOperator_mem_domain hw hm (lt_max_of_lt_left hr2) u₀⟩ := by
    filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with s hs
    have hs_lt : r / 2 < s := hs
    have hmax : max (r / 2) s = s := max_eq_right hs_lt.le
    have heq1 := (heatL2Semigroup_friedrichsNegLaplacian_shift hw hm hr2 hs_lt.le u₀).symm
    change S.realOperator (s - r / 2) v₁ =
      L ⟨S.realOperator (max (r / 2) s) u₀,
        heatL2Semigroup_realOperator_mem_domain hw hm (lt_max_of_lt_left hr2) u₀⟩
    refine heq1.trans ?_
    congr 1
    exact Subtype.ext (congrArg (fun τ ↦ S.realOperator τ u₀) hmax.symm)
  have hsplit_v₁ : S.realOperator (r / 2) v₁ = L ⟨S.realOperator r u₀,
      heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩ := by
    have hr_le : r / 2 ≤ r := by linarith
    have heq : S.realOperator (r - r / 2) v₁ =
        L ⟨S.realOperator r u₀, heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩ :=
      (heatL2Semigroup_friedrichsNegLaplacian_shift hw hm hr2 hr_le u₀).symm
    have hr2' : r - r / 2 = r / 2 := by ring
    calc S.realOperator (r / 2) v₁
        = S.realOperator (r - r / 2) v₁ := congrArg (fun τ ↦ S.realOperator τ v₁) hr2'.symm
      _ = L ⟨S.realOperator r u₀, heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩ := heq
  have hder_eq : (1 : ℝ) • (-(L ⟨S.realOperator (r / 2) v₁,
        heatL2Semigroup_realOperator_mem_domain hw hm hr2 v₁⟩)) =
      -(L ⟨L ⟨S.realOperator r u₀, heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩,
        friedrichsNegLaplacian_heatL2Semigroup_mem_domain hw hm hr u₀⟩) := by
    rw [one_smul]
    congr 2
    exact Subtype.ext hsplit_v₁
  exact (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv hder_eq

private lemma tendsto_friedrichsNegLaplacian_heatL2Semigroup_zero {w : V → V → ℝ}
    (hw : IsGraphWeight w) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (u₀ : (friedrichsNegLaplacian hw hm).domain) :
    Tendsto
      (fun r : ℝ ↦ if hr : 0 < r then
        friedrichsNegLaplacian hw hm
          ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator r (u₀ : _),
            heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩
        else friedrichsNegLaplacian hw hm u₀)
      (nhdsWithin 0 (Set.Ici 0))
      (nhds (friedrichsNegLaplacian hw hm u₀)) := by
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  have hu₀_dom : (u₀ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) ∈ S.domain :=
    (mem_heatL2Semigroup_domain_iff hw hm _).mpr u₀.2
  have hu₀_gen : (u₀ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) ∈
      S.generator.domain := S.generator_domain ▸ hu₀_dom
  have heq : ∀ r : ℝ, 0 ≤ r →
      (if hr : 0 < r then L ⟨S.realOperator r (u₀ : _),
        heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩ else L u₀) =
      S.realOperator r (L u₀) := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hrpos
    · simp [S.realOperator_zero]
    · simp only [hrpos, ↓reduceDIte]
      have hcomm := S.realOperator_generator_map (s := r) ⟨(u₀ : _), hu₀_dom⟩
      have hgen_r := heatL2Semigroup_generator_apply hw hm
        ⟨S.realOperator r (u₀ : _), heatL2Semigroup_realOperator_mem_domain hw hm hrpos (u₀ : _)⟩
      have hgen_0 := heatL2Semigroup_generator_apply hw hm u₀
      have hsub : (⟨S.realOperator r (u₀ : _), by
          rw [S.generator_domain]
          exact S.realOperator_mem_domain hu₀_dom⟩ : S.generator.domain) =
          ⟨S.realOperator r (u₀ : _), by
            rw [S.generator_domain]
            exact (mem_heatL2Semigroup_domain_iff hw hm _).mpr
              (heatL2Semigroup_realOperator_mem_domain hw hm hrpos (u₀ : _))⟩ := rfl
      have hneg : -(L ⟨S.realOperator r (u₀ : _),
          heatL2Semigroup_realOperator_mem_domain hw hm hrpos (u₀ : _)⟩) =
          -(S.realOperator r (L u₀)) := by
        calc -(L ⟨S.realOperator r (u₀ : _),
              heatL2Semigroup_realOperator_mem_domain hw hm hrpos (u₀ : _)⟩)
            = S.generator ⟨S.realOperator r (u₀ : _), _⟩ := hgen_r.symm
          _ = S.generator ⟨S.realOperator r (u₀ : _), by
                rw [S.generator_domain]; exact S.realOperator_mem_domain hu₀_dom⟩ := by rw [hsub]
          _ = S.realOperator r (S.generator ⟨(u₀ : _), hu₀_gen⟩) := hcomm
          _ = S.realOperator r (-(L u₀)) := by rw [hgen_0]
          _ = -(S.realOperator r (L u₀)) := map_neg _ _
      exact neg_inj.mp hneg
  have hcont := (S.realOperator_continuousAt_zero (L u₀)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
  have hev : (fun r : ℝ ↦ S.realOperator r (L u₀)) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
      fun r : ℝ ↦ if hr : 0 < r then
        L ⟨S.realOperator r (u₀ : _),
          heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩ else L u₀ :=
    Eventually.mono self_mem_nhdsWithin fun r hr ↦ (heq r hr).symm
  simpa [S.realOperator_zero] using hcont.congr' hev

/-- Strong $\ell^2_m$-differentiability of `r ↦ beGammaL2 hw hm (S(r) u₀)` at `r > 0`, with
derivative `-2 • beGammaBilinL2 hw hm (S(r) u₀) (L (S(r) u₀))`. -/
theorem hasDerivAt_beGammaL2_heatL2Semigroup {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {r : ℝ} (hr : 0 < r)
    (u₀ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) :
    HasDerivAt
      (fun s ↦ beGammaL2 hw hm
        ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator (max (r / 2) s) u₀,
          heatL2Semigroup_realOperator_mem_domain hw hm (lt_max_of_lt_left (half_pos hr)) u₀⟩)
      ((-2 : ℝ) • beGammaBilinL2 hw hm
        ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator r u₀,
          heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩
        ⟨friedrichsNegLaplacian hw hm
          ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator r u₀,
            heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩,
          friedrichsNegLaplacian_heatL2Semigroup_mem_domain hw hm hr u₀⟩)
      r := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let u : ℝ → L.domain := fun s ↦
    ⟨S.realOperator (max (r / 2) s) u₀,
      heatL2Semigroup_realOperator_mem_domain hw hm (lt_max_of_lt_left (half_pos hr)) u₀⟩
  let ur : L.domain := ⟨S.realOperator r u₀, heatL2Semigroup_realOperator_mem_domain hw hm hr u₀⟩
  let Lur : L.domain := ⟨L ur, friedrichsNegLaplacian_heatL2Semigroup_mem_domain hw hm hr u₀⟩
  have hu_eq : u r = ur := Subtype.ext (congrArg (fun τ ↦ S.realOperator τ u₀)
    (max_eq_right (by linarith : r / 2 ≤ r)))
  have hdu : HasDerivAt (fun s ↦ (u s : H)) (-(L ur)) r := by
    have h0 := hasDerivAt_heatL2Semigroup_realOperator hw hm hr u₀
    have hev : (fun s ↦ S.realOperator s u₀) =ᶠ[𝓝 r] fun s ↦ (u s : H) := by
      filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with s hs
      have hs_lt : r / 2 < s := hs
      exact congrArg (fun τ ↦ S.realOperator τ u₀) (max_eq_right hs_lt.le).symm
    exact h0.congr_of_eventuallyEq hev.symm
  have hdLu : HasDerivAt (fun s ↦ L (u s)) (-(L Lur)) r :=
    hasDerivAt_friedrichsNegLaplacian_heatL2Semigroup hw hm hr u₀
  have hdLu_cont : ContinuousAt (fun s ↦ L (u s)) r := hdLu.continuousAt
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hdecomp : ∀ h : ℝ,
      beGammaL2 hw hm (u (r + h)) - beGammaL2 hw hm (u r) -
          h • ((-2 : ℝ) • beGammaBilinL2 hw hm ur Lur) =
        beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur) +
          (2 : ℝ) • beGammaBilinL2 hw hm (u (r + h) - ur + h • Lur) ur := fun h ↦ by
    refine SimpleGraph.weightedL2_ext fun x ↦ ?_
    simp only [SimpleGraph.weightedL2_apply_sub, SimpleGraph.weightedL2_apply_add,
      SimpleGraph.weightedL2_apply_smul, beGammaL2_apply, beGammaBilinL2_apply, hu_eq]
    have hf1 := hasFiniteGamma_weightedL2 hw hm (u (r + h) : H)
    have hf2 := hasFiniteGamma_weightedL2 hw hm (ur : H)
    have hf3 := hasFiniteGamma_weightedL2 hw hm (Lur : H)
    have h1 := beGamma_sub_sub_smul_eq (m := m) hw hf1 hf2 hf3 h x
    have hsub1 : (⇑((u (r + h) - ur : L.domain) : H)) = ⇑(u (r + h) : H) - ⇑(ur : H) :=
      funext fun y ↦ by
        rw [show ((u (r + h) - ur : L.domain) : H) = (u (r + h) : H) - (ur : H) from rfl,
          SimpleGraph.weightedL2_apply_sub]
        rfl
    have hsub2 : (⇑((u (r + h) - ur + h • Lur : L.domain) : H)) =
        ⇑(u (r + h) : H) - ⇑(ur : H) + h • ⇑(Lur : H) := funext fun y ↦ by
      rw [show ((u (r + h) - ur + h • Lur : L.domain) : H) =
          (u (r + h) : H) - (ur : H) + h • (Lur : H) from rfl,
        SimpleGraph.weightedL2_apply_add, SimpleGraph.weightedL2_apply_sub,
        SimpleGraph.weightedL2_apply_smul]
      rfl
    rw [hsub1, hsub2]
    exact h1
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ₁ : ℝ := ε / (2 * (Real.sqrt c⁻¹ + 1) * (‖L ur‖ + 1))
  let δ₂ : ℝ := ε / (4 * (Real.sqrt c⁻¹ + 1) * (Real.sqrt (‖(ur : H)‖ * ‖L ur‖) + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hu_little : (fun h ↦ (u (r + h) : H) - (ur : H) + h • (Lur : H)) =o[𝓝 0] id := by
    have h1 := hasDerivAt_iff_isLittleO_nhds_zero.mp hdu
    refine h1.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hLur_eq : (Lur : H) = L ur := rfl
    change (u (r + h) : H) - (u r : H) - h • (-L ur) = (u (r + h) : H) - (ur : H) + h • (Lur : H)
    rw [hu_eq, hLur_eq, smul_neg, sub_neg_eq_add]
  have hLu_little : (fun h ↦ L (u (r + h)) - L ur + h • L Lur) =o[𝓝 0] id := by
    have h1 := hasDerivAt_iff_isLittleO_nhds_zero.mp hdLu
    refine h1.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    change L (u (r + h)) - L (u r) - h • (-L Lur) = L (u (r + h)) - L ur + h • L Lur
    rw [hu_eq, smul_neg, sub_neg_eq_add]
  have hu_bigO : ∀ᶠ h in 𝓝 (0 : ℝ), ‖(u (r + h) : H) - (ur : H)‖ ≤ (‖L ur‖ + 1) * |h| := by
    have hev := (Asymptotics.isLittleO_iff.mp hu_little) (by norm_num : (0 : ℝ) < 1)
    refine hev.mono fun h hh ↦ ?_
    rw [Real.norm_eq_abs, one_mul, id_eq] at hh
    calc ‖(u (r + h) : H) - (ur : H)‖
        = ‖((u (r + h) : H) - (ur : H) + h • (Lur : H)) - h • (Lur : H)‖ := by abel_nf
      _ ≤ ‖(u (r + h) : H) - (ur : H) + h • (Lur : H)‖ + ‖h • (Lur : H)‖ := norm_sub_le _ _
      _ ≤ |h| + |h| * ‖(Lur : H)‖ := add_le_add hh (by rw [norm_smul, Real.norm_eq_abs])
      _ = (‖L ur‖ + 1) * |h| := by change _ = (‖(Lur : H)‖ + 1) * |h|; ring
  have hLu_small : ∀ᶠ h in 𝓝 (0 : ℝ), ‖L (u (r + h)) - L ur‖ ≤ δ₁ := by
    have htend : Tendsto (fun h : ℝ ↦ L (u (r + h))) (𝓝 0) (nhds (L ur)) := by
      have hadd : Tendsto (fun h : ℝ ↦ r + h) (𝓝 (0 : ℝ)) (nhds r) := by
        simpa using (tendsto_const_nhds (x := r)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hcomp := hdLu_cont.tendsto.comp hadd
      rw [hu_eq] at hcomp
      exact hcomp
    exact (Metric.tendsto_nhds.mp htend δ₁ hδ₁).mono fun h hh ↦ by
      rw [dist_eq_norm] at hh; exact hh.le
  have hu_err : ∀ᶠ h in 𝓝 (0 : ℝ),
      ‖(u (r + h) : H) - (ur : H) + h • (Lur : H)‖ ≤ δ₂ * |h| := by
    simpa only [Real.norm_eq_abs, id_eq] using Asymptotics.isLittleO_iff.mp hu_little hδ₂
  have hLu_err : ∀ᶠ h in 𝓝 (0 : ℝ), ‖L (u (r + h)) - L ur + h • L Lur‖ ≤ δ₂ * |h| := by
    simpa only [Real.norm_eq_abs, id_eq] using Asymptotics.isLittleO_iff.mp hLu_little hδ₂
  filter_upwards [hu_bigO, hLu_small, hu_err, hLu_err] with h h1 h2 h3 h4
  rw [hdecomp h]
  have hterm1 : ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖ ≤ (ε / 2) * |h| := by
    have hnb := norm_beGammaBilinL2_sq_le hw hm hc hcm (u (r + h) - ur) (u (r + h) - ur)
    have hLu_sub : (friedrichsNegLaplacian hw hm (u (r + h) - ur) : H) = L (u (r + h)) - L ur :=
      L.map_sub (u (r + h)) ur
    have hu_sub : ((u (r + h) - ur : L.domain) : H) = (u (r + h) : H) - (ur : H) := rfl
    have hsq_le : ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖ ^ 2 ≤
        (Real.sqrt c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖) ^ 2 := by
      calc ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖ ^ 2
          ≤ c⁻¹ * ‖((u (r + h) - ur : L.domain) : H)‖ *
              ‖friedrichsNegLaplacian hw hm (u (r + h) - ur)‖ *
              ‖((u (r + h) - ur : L.domain) : H)‖ *
              ‖friedrichsNegLaplacian hw hm (u (r + h) - ur)‖ := hnb
        _ = c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖ *
              ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖ := by
            rw [hu_sub, hLu_sub]
        _ = (Real.sqrt c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
            ring
    have hrt : ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖ ≤
        Real.sqrt c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖ := by
      have hrhs_nn : 0 ≤ Real.sqrt c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖ :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      exact le_of_sq_le_sq hsq_le hrhs_nn
    calc ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖
        ≤ Real.sqrt c⁻¹ * ‖(u (r + h) : H) - (ur : H)‖ * ‖L (u (r + h)) - L ur‖ := hrt
      _ ≤ Real.sqrt c⁻¹ * ((‖L ur‖ + 1) * |h|) * δ₁ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg (by positivity) (abs_nonneg _)))
      _ = (Real.sqrt c⁻¹ / (Real.sqrt c⁻¹ + 1)) * (ε / 2) * |h| := by
          dsimp only [δ₁]; field_simp
      _ ≤ 1 * (ε / 2) * |h| := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = (ε / 2) * |h| := by ring
  have hterm2 : ‖(2 : ℝ) • beGammaBilinL2 hw hm (u (r + h) - ur + h • Lur) ur‖ ≤
      (ε / 2) * |h| := by
    let δv : L.domain := u (r + h) - ur + h • Lur
    have hnb := norm_beGammaBilinL2_sq_le hw hm hc hcm δv ur
    have hLδ : (friedrichsNegLaplacian hw hm δv : H) = L (u (r + h)) - L ur + h • L Lur := by
      change (L (u (r + h) - ur + h • Lur) : H) = _
      rw [L.map_add, L.map_sub, L.map_smul]
    have hLur_val : (friedrichsNegLaplacian hw hm ur : H) = L ur := rfl
    have hsq_le : ‖(2 : ℝ) • beGammaBilinL2 hw hm δv ur‖ ^ 2 ≤
        (2 * Real.sqrt c⁻¹ * Real.sqrt (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|)) ^ 2 := by
      have h4sq : ‖(2 : ℝ) • beGammaBilinL2 hw hm δv ur‖ ^ 2 =
          4 * ‖beGammaBilinL2 hw hm δv ur‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
      rw [h4sq]
      have hprod : ‖(δv : H)‖ * ‖friedrichsNegLaplacian hw hm δv‖ ≤ (δ₂ * |h|) ^ 2 := by
        have h3' : ‖(δv : H)‖ ≤ δ₂ * |h| := h3
        have h4' : ‖friedrichsNegLaplacian hw hm δv‖ ≤ δ₂ * |h| := hLδ ▸ h4
        calc ‖(δv : H)‖ * ‖friedrichsNegLaplacian hw hm δv‖
            ≤ (δ₂ * |h|) * (δ₂ * |h|) := by gcongr
          _ = (δ₂ * |h|) ^ 2 := by ring
      calc 4 * ‖beGammaBilinL2 hw hm δv ur‖ ^ 2
          ≤ 4 * (c⁻¹ * ‖(δv : H)‖ * ‖friedrichsNegLaplacian hw hm δv‖ * ‖(ur : H)‖ *
              ‖friedrichsNegLaplacian hw hm ur‖) := by gcongr
        _ = 4 * c⁻¹ * (‖(ur : H)‖ * ‖L ur‖) * (‖(δv : H)‖ * ‖friedrichsNegLaplacian hw hm δv‖) := by
            rw [hLur_val]; ring
        _ ≤ 4 * c⁻¹ * (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|) ^ 2 := by gcongr
        _ = (2 * Real.sqrt c⁻¹ * Real.sqrt (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le),
              Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            ring
    have hrt : ‖(2 : ℝ) • beGammaBilinL2 hw hm δv ur‖ ≤
        2 * Real.sqrt c⁻¹ * Real.sqrt (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|) := by
      have hrhs_nn :
          0 ≤ 2 * Real.sqrt c⁻¹ * Real.sqrt (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (mul_nonneg hδ₂.le (abs_nonneg _))
      exact le_of_sq_le_sq hsq_le hrhs_nn
    calc ‖(2 : ℝ) • beGammaBilinL2 hw hm δv ur‖
        ≤ 2 * Real.sqrt c⁻¹ * Real.sqrt (‖(ur : H)‖ * ‖L ur‖) * (δ₂ * |h|) := hrt
      _ = (Real.sqrt c⁻¹ / (Real.sqrt c⁻¹ + 1)) *
            (Real.sqrt (‖(ur : H)‖ * ‖L ur‖) / (Real.sqrt (‖(ur : H)‖ * ‖L ur‖) + 1)) *
            (ε / 2) * |h| := by
          dsimp only [δ₂]; field_simp; ring
      _ ≤ 1 * 1 * (ε / 2) * |h| := by
          gcongr
          · rw [div_le_one (by positivity)]; linarith
          · rw [div_le_one (by positivity)]; linarith
      _ = (ε / 2) * |h| := by ring
  calc ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur) +
        (2 : ℝ) • beGammaBilinL2 hw hm (u (r + h) - ur + h • Lur) ur‖
      ≤ ‖beGammaBilinL2 hw hm (u (r + h) - ur) (u (r + h) - ur)‖ +
          ‖(2 : ℝ) • beGammaBilinL2 hw hm (u (r + h) - ur + h • Lur) ur‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add hterm1 hterm2
    _ = ε * ‖h‖ := by rw [Real.norm_eq_abs]; ring

/-- Continuity at `r = 0⁺` of `r ↦ beGammaL2 hw hm (S(r) u₀)` when `u₀ ∈ D(L)`. -/
theorem tendsto_beGammaL2_heatL2Semigroup_zero {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (u₀ : (friedrichsNegLaplacian hw hm).domain) :
    Tendsto
      (fun r : ℝ ↦ beGammaL2 hw hm
        (if hr : 0 < r then
          ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator r (u₀ : _),
            heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩
        else u₀))
      (nhdsWithin 0 (Set.Ici 0))
      (nhds (beGammaL2 hw hm u₀)) := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let uDom : ℝ → L.domain := fun r ↦
    if hr : 0 < r then ⟨S.realOperator r (u₀ : _),
      heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩ else u₀
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  have hu_tend : Tendsto (fun r ↦ (uDom r : H)) (nhdsWithin 0 (Set.Ici 0)) (nhds (u₀ : H)) := by
    have hcont := (S.realOperator_continuousAt_zero (u₀ : H)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
    have hev : (fun r : ℝ ↦ S.realOperator r (u₀ : H)) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
        fun r ↦ (uDom r : H) :=
      Eventually.mono self_mem_nhdsWithin fun r hr ↦ by
        rcases hr.eq_or_lt with rfl | hrpos
        · simp [uDom, S.realOperator_zero]
        · have hud : uDom r = ⟨S.realOperator r (u₀ : _),
              heatL2Semigroup_realOperator_mem_domain hw hm hrpos (u₀ : _)⟩ := by
            simp only [uDom, hrpos, ↓reduceDIte]
          exact congrArg Subtype.val hud.symm
    simpa [S.realOperator_zero] using hcont.congr' hev
  have hLu_tend : Tendsto (fun r ↦ L (uDom r)) (nhdsWithin 0 (Set.Ici 0)) (nhds (L u₀)) := by
    refine (tendsto_friedrichsNegLaplacian_heatL2Semigroup_zero hw hm u₀).congr' ?_
    refine Eventually.of_forall fun r ↦ ?_
    dsimp only [uDom]
    split_ifs <;> rfl
  have hsq_tend : Tendsto (fun r ↦ ‖beGammaL2 hw hm (uDom r) - beGammaL2 hw hm u₀‖ ^ 2)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
    have hbound : ∀ r, ‖beGammaL2 hw hm (uDom r) - beGammaL2 hw hm u₀‖ ^ 2 ≤
        c⁻¹ * ‖(uDom r : H) - (u₀ : H)‖ * ‖L (uDom r) - L u₀‖ *
          ‖(uDom r : H) + (u₀ : H)‖ * ‖L (uDom r) + L u₀‖ := fun r ↦ by
      rw [beGammaL2_sub_eq]
      have hnb := norm_beGammaBilinL2_sq_le hw hm hc hcm (uDom r - u₀) (uDom r + u₀)
      have hLsub : (friedrichsNegLaplacian hw hm (uDom r - u₀) : H) = L (uDom r) - L u₀ :=
        L.map_sub (uDom r) u₀
      have hLadd : (friedrichsNegLaplacian hw hm (uDom r + u₀) : H) = L (uDom r) + L u₀ :=
        L.map_add (uDom r) u₀
      have husub : ((uDom r - u₀ : L.domain) : H) = (uDom r : H) - (u₀ : H) := rfl
      have huadd : ((uDom r + u₀ : L.domain) : H) = (uDom r : H) + (u₀ : H) := rfl
      rwa [husub, huadd, hLsub, hLadd] at hnb
    have hzero : Tendsto (fun r ↦
        c⁻¹ * ‖(uDom r : H) - (u₀ : H)‖ * ‖L (uDom r) - L u₀‖ *
          ‖(uDom r : H) + (u₀ : H)‖ * ‖L (uDom r) + L u₀‖)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      have h1 := ((hu_tend.sub_const (u₀ : H)).norm).const_mul c⁻¹
      have h2 := (hLu_tend.sub_const (L u₀)).norm
      have h3 := (hu_tend.add_const (u₀ : H)).norm
      have h4 := (hLu_tend.add_const (L u₀)).norm
      simpa [sub_self, norm_zero, mul_zero, zero_mul] using ((h1.mul h2).mul h3).mul h4
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hbound hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrt : Tendsto (fun r ↦ Real.sqrt (‖beGammaL2 hw hm (uDom r) - beGammaL2 hw hm u₀‖ ^ 2))
      (nhdsWithin 0 (Set.Ici 0)) (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _)] using hrt

private lemma semigroup_cd_integral_finsupp_gen {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m)
    {K α : ℝ} (hα : 0 ≤ α)
    (hCD : ∀ f : V → ℝ, InCurvatureDomain w m f →
      ∀ x, α * (measureLaplacian w m f x) ^ 2 + K * beGamma w m f x ≤ beGamma2 w m f x)
    {t : ℝ} (ht : 0 ≤ t) (φ : V →₀ ℝ) (x : V) :
    beGamma w m (heatSemigroup hw hm t φ) x ≤
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m φ) x -
        2 * α * (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) *
          (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 := by
  classical
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let u₀_vec : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) φ
  have hu₀_mem : u₀_vec ∈ L.domain := finsupp_mem_friedrichsNegLaplacian_domain hw hm φ
  let u₀ : L.domain := ⟨u₀_vec, hu₀_mem⟩
  have hu₀_apply : ∀ y, (u₀ : H) y = φ y := fun y ↦ SimpleGraph.finsuppToWeightedL2_apply _ _ φ y
  rcases ht.eq_or_lt with rfl | htpos
  · have hP0 : heatSemigroup hw hm 0 φ = φ := funext (heatSemigroup_zero_time hw hm φ)
    simp [hP0]
  · let ex : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
      (Finsupp.single x 1)
    let ψ₀ : H := (m x)⁻¹ • ex
    have hψ₀_nn : ∀ y, 0 ≤ ψ₀ y := fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_smul, SimpleGraph.finsuppToWeightedL2_apply,
        Finsupp.single_apply]
      split_ifs <;> exact mul_nonneg (inv_nonneg.mpr (hm.pos x).le) (by norm_num)
    have hψ₀_inner : ∀ g : H, ⟪ψ₀, g⟫_ℝ = g x := fun g ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        SimpleGraph.inner_weightedL2_finsupp_eq_sum, Finsupp.support_single x one_ne_zero,
        Finset.sum_singleton, Finsupp.single_eq_same, sqrtMeasure_sq hm x]
      have hmx : m x ≠ 0 := (hm.pos x).ne'
      field_simp [hmx]
    let uDom : ℝ → L.domain := fun r ↦
      if hr : 0 < r then ⟨S.realOperator r u₀_vec,
        heatL2Semigroup_realOperator_mem_domain hw hm hr u₀_vec⟩ else u₀
    let Φ : ℝ → ℝ := fun s ↦ ⟪S.realOperator (max 0 s) ψ₀, beGammaL2 hw hm (uDom (t - s))⟫_ℝ
    have hΦ_0 : Φ 0 = beGamma w m (heatSemigroup hw hm t φ) x := by
      have h0 : max (0 : ℝ) 0 = 0 := max_self 0
      dsimp only [Φ]
      rw [sub_zero, h0, S.realOperator_zero_apply, hψ₀_inner, beGammaL2_apply]
      refine congrArg (fun g ↦ beGamma w m g x) (funext fun y ↦ ?_)
      have hud : uDom t = ⟨S.realOperator t u₀_vec,
          heatL2Semigroup_realOperator_mem_domain hw hm htpos u₀_vec⟩ := by
        simp only [uDom, htpos, ↓reduceDIte]
      rw [hud, ← heatSemigroup_eq_heatL2Semigroup hw hm htpos.le u₀_vec y]
      exact congrArg (fun g ↦ heatSemigroup hw hm t g y) (funext hu₀_apply)
    have hΦ_t : Φ t = heatSemigroup hw hm t (beGamma w m φ) x := by
      have hmax : max 0 t = t := max_eq_right htpos.le
      have hsub : uDom (t - t) = u₀ := by
        simp only [uDom, sub_self, lt_irrefl, ↓reduceDIte]
      dsimp only [Φ]
      rw [hmax, hsub]
      calc ⟪S.realOperator t ψ₀, beGammaL2 hw hm u₀⟫_ℝ
          = ⟪ψ₀, S.realOperator t (beGammaL2 hw hm u₀)⟫_ℝ :=
            heatL2Semigroup_selfAdjoint hw hm htpos.le ψ₀ (beGammaL2 hw hm u₀)
        _ = (S.realOperator t (beGammaL2 hw hm u₀)) x := hψ₀_inner _
        _ = heatSemigroup hw hm t (beGammaL2 hw hm u₀) x :=
            (heatSemigroup_eq_heatL2Semigroup hw hm htpos.le _ x).symm
        _ = heatSemigroup hw hm t (beGamma w m φ) x := by
            refine congrArg (fun g ↦ heatSemigroup hw hm t g x) (funext fun y ↦ ?_)
            rw [beGammaL2_apply]
            exact congrArg (fun g ↦ beGamma w m g y) (funext hu₀_apply)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) := by
      have hψ_cont : ContinuousOn (fun s ↦ S.realOperator (max 0 s) ψ₀) (Set.Icc 0 t) :=
        ((S.continuous_realOperator_apply ψ₀).comp
          (continuous_const.max continuous_id)).continuousOn
      have hgam_cont : ContinuousOn (fun s ↦ beGammaL2 hw hm (uDom (t - s))) (Set.Icc 0 t) := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with hst_eq | hst
        · have htend0 := tendsto_beGammaL2_heatL2Semigroup_zero hw hm u₀
          have hmap : Tendsto (fun s' : ℝ ↦ t - s') (nhdsWithin s (Set.Icc 0 t))
              (nhdsWithin 0 (Set.Ici 0)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have hsub0 : t - s = 0 := sub_eq_zero.mpr hst_eq.symm
              rw [← hsub0]
              exact (tendsto_const_nhds (x := t)).sub
                (continuousAt_id.continuousWithinAt)
            · exact Eventually.mono self_mem_nhdsWithin fun s' hs' ↦ sub_nonneg.mpr hs'.2
          have hcomp_t := htend0.comp hmap
          have hcongr : (fun s' ↦ beGammaL2 hw hm
              (if hr : 0 < t - s' then ⟨S.realOperator (t - s') (u₀ : _),
                heatL2Semigroup_realOperator_mem_domain hw hm hr (u₀ : _)⟩ else u₀)) =
              fun s' ↦ beGammaL2 hw hm (uDom (t - s')) := rfl
          have hval : beGammaL2 hw hm u₀ = beGammaL2 hw hm (uDom (t - s)) := by
            rw [hst_eq, sub_self]
            have hu0 : uDom 0 = u₀ := by simp only [uDom, lt_irrefl, ↓reduceDIte]
            rw [hu0]
          change Tendsto (fun s' ↦ beGammaL2 hw hm (uDom (t - s')))
            (nhdsWithin s (Set.Icc 0 t)) (nhds (beGammaL2 hw hm (uDom (t - s))))
          rw [← hval]
          exact hcongr ▸ hcomp_t
        · have hr : 0 < t - s := sub_pos.mpr hst
          have hda_r := hasDerivAt_beGammaL2_heatL2Semigroup hw hm hr u₀_vec
          have hshift : HasDerivAt (fun s' : ℝ ↦ t - s') (-1) s :=
            (hasDerivAt_id s).const_sub t
          have hcomp_da := hda_r.scomp s hshift
          have hev : (fun s' ↦ beGammaL2 hw hm
              ⟨S.realOperator (max ((t - s) / 2) (t - s')) u₀_vec,
                heatL2Semigroup_realOperator_mem_domain hw hm
                  (lt_max_of_lt_left (half_pos hr)) u₀_vec⟩) =ᶠ[𝓝 s]
              fun s' ↦ beGammaL2 hw hm (uDom (t - s')) := by
            filter_upwards [Iio_mem_nhds (by linarith : s < (t + s) / 2)] with s' hs'
            have hs'_lt : s' < (t + s) / 2 := hs'
            have hr' : (t - s) / 2 < t - s' := by linarith
            have hr'_pos : 0 < t - s' := lt_trans (half_pos hr) hr'
            have hud : uDom (t - s') = ⟨S.realOperator (t - s') u₀_vec,
                heatL2Semigroup_realOperator_mem_domain hw hm hr'_pos u₀_vec⟩ := by
              simp only [uDom, hr'_pos, ↓reduceDIte]
            rw [hud]
            exact congrArg (beGammaL2 hw hm)
              (Subtype.ext (congrArg (fun τ ↦ S.realOperator τ u₀_vec) (max_eq_right hr'.le)))
          exact (hcomp_da.congr_of_eventuallyEq hev.symm).continuousAt.continuousWithinAt
      exact hψ_cont.inner hgam_cont
    have hΦ_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ Φ' : ℝ, HasDerivAt Φ Φ' s ∧
        2 * K * Φ s + 2 * α * (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 ≤ Φ' := by
      intro s hs
      have hspos : 0 < s := hs.1
      have hrpos : 0 < t - s := sub_pos.mpr hs.2
      let ψs : L.domain := ⟨S.realOperator s ψ₀,
        heatL2Semigroup_realOperator_mem_domain hw hm hspos ψ₀⟩
      let ur : L.domain := ⟨S.realOperator (t - s) u₀_vec,
        heatL2Semigroup_realOperator_mem_domain hw hm hrpos u₀_vec⟩
      let Lur : L.domain := ⟨L ur,
        friedrichsNegLaplacian_heatL2Semigroup_mem_domain hw hm hrpos u₀_vec⟩
      have hψ_da : HasDerivAt (fun s' ↦ S.realOperator (max 0 s') ψ₀) (-(L ψs)) s := by
        have hda := hasDerivAt_heatL2Semigroup_realOperator hw hm hspos ψ₀
        have hev : (fun s' ↦ S.realOperator s' ψ₀) =ᶠ[𝓝 s]
            fun s' ↦ S.realOperator (max 0 s') ψ₀ := by
          filter_upwards [Ioi_mem_nhds hspos] with s' hs'
          have hs'_pos : 0 < s' := hs'
          exact congrArg (fun τ ↦ S.realOperator τ ψ₀) (max_eq_right hs'_pos.le).symm
        exact hda.congr_of_eventuallyEq hev.symm
      have hgam_da : HasDerivAt (fun s' ↦ beGammaL2 hw hm (uDom (t - s')))
          ((2 : ℝ) • beGammaBilinL2 hw hm ur Lur) s := by
        have hda := hasDerivAt_beGammaL2_heatL2Semigroup hw hm hrpos u₀_vec
        have hshift : HasDerivAt (fun s' : ℝ ↦ t - s') (-1) s :=
          (hasDerivAt_id s).const_sub t
        have hcomp_da := hda.scomp s hshift
        have hev : (fun s' ↦ beGammaL2 hw hm
            ⟨S.realOperator (max ((t - s) / 2) (t - s')) u₀_vec,
              heatL2Semigroup_realOperator_mem_domain hw hm
                (lt_max_of_lt_left (half_pos hrpos)) u₀_vec⟩) =ᶠ[𝓝 s]
            fun s' ↦ beGammaL2 hw hm (uDom (t - s')) := by
          filter_upwards [Iio_mem_nhds (by linarith : s < (t + s) / 2)] with s' hs'
          have hs'_lt : s' < (t + s) / 2 := hs'
          have hr' : (t - s) / 2 < t - s' := by linarith
          have hr'_pos : 0 < t - s' := lt_trans (half_pos hrpos) hr'
          have hud : uDom (t - s') = ⟨S.realOperator (t - s') u₀_vec,
              heatL2Semigroup_realOperator_mem_domain hw hm hr'_pos u₀_vec⟩ := by
            simp only [uDom, hr'_pos, ↓reduceDIte]
          rw [hud]
          exact congrArg (beGammaL2 hw hm) (Subtype.ext (congrArg (fun τ ↦ S.realOperator τ u₀_vec)
            (max_eq_right hr'.le)))
        have hder_eq : (-1 : ℝ) • ((-2 : ℝ) • beGammaBilinL2 hw hm ur Lur) =
            (2 : ℝ) • beGammaBilinL2 hw hm ur Lur := by
          rw [smul_smul]; norm_num
        exact (hcomp_da.congr_of_eventuallyEq hev.symm).congr_deriv hder_eq
      have hda_Φ := hψ_da.inner ℝ hgam_da
      have hur_eq : uDom (t - s) = ur := by simp only [uDom, ur, hrpos, ↓reduceDIte]
      have hmax_s : max 0 s = s := max_eq_right hspos.le
      rw [hur_eq, hmax_s] at hda_Φ
      refine ⟨⟪-(L ψs), beGammaL2 hw hm ur⟫_ℝ +
          ⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ, ?_, ?_⟩
      · have heq_da : ⟪S.realOperator s ψ₀, (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ +
            ⟪-(L ψs), beGammaL2 hw hm ur⟫_ℝ =
            ⟪-(L ψs), beGammaL2 hw hm ur⟫_ℝ +
              ⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ :=
          add_comm _ _
        exact hda_Φ.congr_deriv heq_da
      · let g₀ : V → ℝ := fun y ↦
          2 * beGammaBilin w m ur (L ur) y -
            2 * α * (measureLaplacian w m ur y) ^ 2 - 2 * K * beGamma w m ur y
        have hCD_ur : ∀ y, α * (measureLaplacian w m (ur : H) y) ^ 2 + K * beGamma w m (ur : H) y ≤
            beGamma2 w m (ur : H) y :=
          hCD (ur : H) (inCurvatureDomain_of_mem_domain hw hm ur)
        have hg₀_le : ∀ y, -measureLaplacian w m (beGammaL2 hw hm ur) y ≤ g₀ y := fun y ↦ by
          have hbe : beGamma2 w m (ur : H) y =
              (1 / 2 : ℝ) * measureLaplacian w m (beGammaL2 hw hm ur) y -
                beGammaBilin w m (ur : H) (measureLaplacian w m (ur : H)) y := by
            rw [beGamma2_def]
            have hgam_eq : beGamma w m (ur : H) = beGammaL2 hw hm ur :=
              funext fun z ↦ (beGammaL2_apply hw hm ur z).symm
            rw [hgam_eq]
          have hΔ : measureLaplacian w m (ur : H) = (-1 : ℝ) • (L ur : H) :=
            funext fun z ↦ by
              have h1 := friedrichsNegLaplacian_apply hw hm ur z
              rw [Pi.smul_apply, smul_eq_mul]
              linarith
          have hbil : beGammaBilin w m (ur : H) (measureLaplacian w m (ur : H)) y =
              -beGammaBilin w m (ur : H) (L ur) y := by
            rw [hΔ, beGammaBilin_smul_right]; ring
          have hcd := hCD_ur y
          rw [hbe, hbil] at hcd
          dsimp only [g₀]
          linarith
        obtain ⟨hs_u, _⟩ := summable_measure_mul_beGamma_of_mem_domain hw hm ur
        obtain ⟨hs_Lu, _⟩ := summable_measure_mul_beGamma_of_mem_domain hw hm Lur
        have hs_L2 : Summable (fun y ↦ m y * (measureLaplacian w m (ur : H) y) ^ 2) :=
          (SimpleGraph.weightedL2_summable_sq_mul_sq (L ur)).congr fun y ↦ by
            have h1 := friedrichsNegLaplacian_apply hw hm ur y
            rw [sqrtMeasure_sq hm y]
            have h2 : measureLaplacian w m (ur : H) y ^ 2 = (L ur y) ^ 2 := by
              have h3 : measureLaplacian w m (ur : H) y = -(L ur y) := by linarith
              rw [h3, neg_sq]
            rw [h2]
        have hs_bil0 : Summable (fun y ↦ m y * |beGammaBilin w m (ur : H) (L ur) y|) := by
          refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hm.pos y).le (abs_nonneg _))
            (fun y ↦ ?_) ((hs_u.add hs_Lu).mul_left (1 / 2))
          have hcs := beGammaBilin_sq_le hw (hm.pos y).le
            (hasFiniteGamma_weightedL2 hw hm (ur : H))
            (hasFiniteGamma_weightedL2 hw hm (Lur : H)) (x := y)
          have hgm : |beGammaBilin w m (ur : H) (L ur) y| ≤
              (1 / 2 : ℝ) * (beGamma w m (ur : H) y + beGamma w m (Lur : H) y) := by
            have hsq : |beGammaBilin w m (ur : H) (L ur) y| ^ 2 ≤
                ((1 / 2 : ℝ) * (beGamma w m (ur : H) y + beGamma w m (Lur : H) y)) ^ 2 := by
              rw [sq_abs]
              refine hcs.trans ?_
              nlinarith [sq_nonneg (beGamma w m (ur : H) y - beGamma w m (Lur : H) y)]
            nlinarith [abs_nonneg (beGammaBilin w m (ur : H) (L ur) y),
              beGamma_nonneg hw (hm.pos y).le (ur : H),
              beGamma_nonneg hw (hm.pos y).le (Lur : H)]
          calc m y * |beGammaBilin w m (ur : H) (L ur) y|
              ≤ m y * ((1 / 2 : ℝ) * (beGamma w m (ur : H) y + beGamma w m (Lur : H) y)) :=
                mul_le_mul_of_nonneg_left hgm (hm.pos y).le
            _ = (1 / 2 : ℝ) * (m y * beGamma w m (ur : H) y + m y * beGamma w m (Lur : H) y) := by
                ring
        have hg₀_sum : Summable (fun y ↦ m y * |g₀ y|) := by
          refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hm.pos y).le (abs_nonneg _))
            (fun y ↦ ?_)
            (((hs_bil0.mul_left 2).add (hs_L2.mul_left (2 * α))).add (hs_u.mul_left (2 * |K|)))
          have habs : |g₀ y| ≤ 2 * |beGammaBilin w m (ur : H) (L ur) y| +
              2 * α * (measureLaplacian w m (ur : H) y) ^ 2 + 2 * |K| * beGamma w m (ur : H) y := by
            have h1 : |2 * beGammaBilin w m (ur : H) (L ur) y -
                2 * α * (measureLaplacian w m (ur : H) y) ^ 2 - 2 * K * beGamma w m (ur : H) y| ≤
                |2 * beGammaBilin w m (ur : H) (L ur) y| +
                  |2 * α * (measureLaplacian w m (ur : H) y) ^ 2| +
                  |2 * K * beGamma w m (ur : H) y| := by
              have ha := abs_sub (2 * beGammaBilin w m (ur : H) (L ur) y -
                2 * α * (measureLaplacian w m (ur : H) y) ^ 2) (2 * K * beGamma w m (ur : H) y)
              have hb := abs_sub (2 * beGammaBilin w m (ur : H) (L ur) y)
                (2 * α * (measureLaplacian w m (ur : H) y) ^ 2)
              linarith
            have h_t1 : |2 * beGammaBilin w m (ur : H) (L ur) y| =
                2 * |beGammaBilin w m (ur : H) (L ur) y| := by
              rw [abs_mul, abs_of_nonneg zero_le_two]
            have h_t2 : |2 * α * (measureLaplacian w m (ur : H) y) ^ 2| =
                2 * α * (measureLaplacian w m (ur : H) y) ^ 2 :=
              abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) (sq_nonneg _))
            have h_t3 : |2 * K * beGamma w m (ur : H) y| =
                2 * |K| * beGamma w m (ur : H) y := by
              rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two,
                abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le (ur : H))]
            dsimp only [g₀]
            linarith
          calc m y * |g₀ y|
              ≤ m y * (2 * |beGammaBilin w m (ur : H) (L ur) y| +
                  2 * α * (measureLaplacian w m (ur : H) y) ^ 2 +
                  2 * |K| * beGamma w m (ur : H) y) :=
                mul_le_mul_of_nonneg_left habs (hm.pos y).le
            _ = 2 * (m y * |beGammaBilin w m (ur : H) (L ur) y|) +
                  2 * α * (m y * (measureLaplacian w m (ur : H) y) ^ 2) +
                  2 * |K| * (m y * beGamma w m (ur : H) y) := by ring
        have hψs_nn : ∀ y, 0 ≤ (ψs : H) y := fun y ↦
          heatL2Semigroup_nonneg hw hm hspos.le hψ₀_nn y
        have hibp :=
          inner_friedrichsNegLaplacian_beGammaL2_le hw hm hcomp ur hg₀_le hg₀_sum ψs hψs_nn
        have hrhs_eq : ∑' y, m y * (ψs : H) y * g₀ y =
            ⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ -
              2 * α * (∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2) -
              2 * K * ⟪(ψs : H), beGammaL2 hw hm ur⟫_ℝ := by
          obtain ⟨Cψ, _, hCψ⟩ := exists_abs_weightedL2_bound hm (ψs : H)
          have hs_1 : Summable (fun y ↦ m y * (ψs : H) y * (2 * beGammaBilin w m ur (L ur) y)) := by
            refine Summable.of_abs ?_
            refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
              (hs_bil0.mul_left (2 * Cψ))
            rw [abs_mul, abs_mul, abs_of_nonneg (hm.pos y).le, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc m y * |(ψs : H) y| * (2 * |beGammaBilin w m (ur : H) (L ur) y|)
                ≤ m y * Cψ * (2 * |beGammaBilin w m (ur : H) (L ur) y|) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hCψ y) (hm.pos y).le) (by positivity)
              _ = 2 * Cψ * (m y * |beGammaBilin w m (ur : H) (L ur) y|) := by ring
          have hs_2 : Summable (fun y ↦ m y * (ψs : H) y *
              (2 * α * (measureLaplacian w m (ur : H) y) ^ 2)) := by
            refine Summable.of_abs ?_
            refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
              (hs_L2.mul_left (2 * α * Cψ))
            rw [abs_mul, abs_mul, abs_of_nonneg (hm.pos y).le,
              abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) (sq_nonneg _))]
            calc m y * |(ψs : H) y| * (2 * α * (measureLaplacian w m (ur : H) y) ^ 2)
                ≤ m y * Cψ * (2 * α * (measureLaplacian w m (ur : H) y) ^ 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hCψ y) (hm.pos y).le)
                    (mul_nonneg (mul_nonneg zero_le_two hα) (sq_nonneg _))
              _ = 2 * α * Cψ * (m y * (measureLaplacian w m (ur : H) y) ^ 2) := by ring
          have hs_3 : Summable (fun y ↦ m y * (ψs : H) y * (2 * K * beGamma w m (ur : H) y)) := by
            refine Summable.of_abs ?_
            refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
              (hs_u.mul_left (2 * |K| * Cψ))
            rw [abs_mul, abs_mul, abs_of_nonneg (hm.pos y).le, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le (ur : H))]
            calc m y * |(ψs : H) y| * (2 * |K| * beGamma w m (ur : H) y)
                ≤ m y * Cψ * (2 * |K| * beGamma w m (ur : H) y) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hCψ y) (hm.pos y).le)
                    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg K))
                      (beGamma_nonneg hw (hm.pos y).le (ur : H)))
              _ = 2 * |K| * Cψ * (m y * beGamma w m (ur : H) y) := by ring
          have h_expand : (∑' y, m y * (ψs : H) y * g₀ y) =
              (∑' y, m y * (ψs : H) y * (2 * beGammaBilin w m (ur : H) (L ur) y)) -
                (∑' y, m y * (ψs : H) y * (2 * α * (measureLaplacian w m (ur : H) y) ^ 2)) -
                ∑' y, m y * (ψs : H) y * (2 * K * beGamma w m (ur : H) y) := by
            rw [← hs_1.tsum_sub hs_2, ← (hs_1.sub hs_2).tsum_sub hs_3]
            exact tsum_congr fun y ↦ by dsimp only [g₀]; ring
          have heq1 : (∑' y, m y * (ψs : H) y * (2 * beGammaBilin w m (ur : H) (L ur) y)) =
              ⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ := by
            rw [SimpleGraph.weightedL2_inner_eq_tsum]
            exact tsum_congr fun y ↦ by
              rw [sqrtMeasure_sq hm y, SimpleGraph.weightedL2_apply_smul, beGammaBilinL2_apply]
          have heq2 : (∑' y, m y * (ψs : H) y * (2 * α * (measureLaplacian w m (ur : H) y) ^ 2)) =
              2 * α * (∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2) := by
            rw [← tsum_mul_left]
            exact tsum_congr fun y ↦ by ring
          have heq3 : (∑' y, m y * (ψs : H) y * (2 * K * beGamma w m (ur : H) y)) =
              2 * K * ⟪(ψs : H), beGammaL2 hw hm ur⟫_ℝ := by
            rw [SimpleGraph.weightedL2_inner_eq_tsum, ← tsum_mul_left]
            exact tsum_congr fun y ↦ by
              rw [sqrtMeasure_sq hm y, beGammaL2_apply]; ring
          rw [h_expand, heq1, heq2, heq3]
        have hjensen : (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 ≤
            ∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2 := by
          obtain ⟨CL, _, hCL⟩ := exists_abs_weightedL2_bound hm (L ur)
          have hΔ_bdd : ∀ y, |measureLaplacian w m (ur : H) y| ≤ CL := fun y ↦ by
            have h1 := friedrichsNegLaplacian_apply hw hm ur y
            have h2 : measureLaplacian w m (ur : H) y = -(L ur y) := by linarith
            rw [h2, abs_neg]; exact hCL y
          have hΔsq_summ : Summable (fun y ↦
              (sqrtMeasure m y) ^ 2 * ((measureLaplacian w m (ur : H) y) ^ 2) ^ 2) := by
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_)
              (hs_L2.mul_left (CL ^ 2))
            rw [sqrtMeasure_sq hm y]
            have hsq : (measureLaplacian w m (ur : H) y) ^ 2 ≤ CL ^ 2 := by
              rw [← sq_abs (measureLaplacian w m (ur : H) y)]
              exact sq_le_sq' (by linarith [abs_nonneg (measureLaplacian w m (ur : H) y), hΔ_bdd y])
                (hΔ_bdd y)
            calc m y * ((measureLaplacian w m (ur : H) y) ^ 2) ^ 2
                = (measureLaplacian w m (ur : H) y) ^ 2 *
                    (m y * (measureLaplacian w m (ur : H) y) ^ 2) := by ring
              _ ≤ CL ^ 2 * (m y * (measureLaplacian w m (ur : H) y) ^ 2) :=
                  mul_le_mul_of_nonneg_right hsq (mul_nonneg (hm.pos y).le (sq_nonneg _))
          let LurSq : H := SimpleGraph.weightedL2OfFun (sqrtMeasure m) (sqrtMeasure_pos hm)
            (fun y ↦ (measureLaplacian w m (ur : H) y) ^ 2) hΔsq_summ
          have hts_eq : ∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2 =
              heatSemigroup hw hm s (fun y ↦ (measureLaplacian w m (ur : H) y) ^ 2) x := by
            have h1 : ∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2 =
                ⟪(ψs : H), LurSq⟫_ℝ := by
              rw [SimpleGraph.weightedL2_inner_eq_tsum]
              exact tsum_congr fun y ↦ by
                rw [sqrtMeasure_sq hm y, SimpleGraph.weightedL2OfFun_apply]
            have h2 : ⟪(ψs : H), LurSq⟫_ℝ = (S.realOperator s LurSq) x := by
              have hsa := heatL2Semigroup_selfAdjoint hw hm hspos.le ψ₀ LurSq
              calc ⟪(ψs : H), LurSq⟫_ℝ
                  = ⟪(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator s ψ₀,
                      LurSq⟫_ℝ := rfl
                _ = ⟪ψ₀, (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator s
                      LurSq⟫_ℝ := hsa
                _ = (S.realOperator s LurSq) x := hψ₀_inner _
            rw [h1, h2, ← heatSemigroup_eq_heatL2Semigroup hw hm hspos.le LurSq x]
            exact congrArg (fun g ↦ heatSemigroup hw hm s g x)
              (funext fun y ↦ SimpleGraph.weightedL2OfFun_apply _ _ _ _ y)
          have hΔ_semi : heatSemigroup hw hm s (measureLaplacian w m (ur : H)) x =
              measureLaplacian w m (heatSemigroup hw hm t φ) x := by
            have hLur_fun : (measureLaplacian w m (ur : H)) = (-L ur : H) := funext fun y ↦ by
              have h1 := friedrichsNegLaplacian_apply hw hm ur y
              rw [SimpleGraph.weightedL2_apply_neg]
              linarith
            have hshift := heatL2Semigroup_friedrichsNegLaplacian_shift hw hm hrpos
              (by linarith : t - s ≤ t) u₀_vec
            have hsub_eq : t - (t - s) = s := by ring
            have hshift' : (L ⟨S.realOperator t u₀_vec,
                heatL2Semigroup_realOperator_mem_domain hw hm htpos u₀_vec⟩ : H) =
                S.realOperator s (L ur) := by
              change (friedrichsNegLaplacian hw hm
                ⟨(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u₀_vec,
                  heatL2Semigroup_realOperator_mem_domain hw hm htpos u₀_vec⟩ : H) =
                (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator s (L ur)
              refine hshift.trans ?_
              exact congrArg (fun τ ↦
                (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator τ (L ur)) hsub_eq
            have hΔ_t : measureLaplacian w m (heatSemigroup hw hm t φ) x =
                -(L ⟨S.realOperator t u₀_vec,
                  heatL2Semigroup_realOperator_mem_domain hw hm htpos u₀_vec⟩ x) := by
              have h1 := friedrichsNegLaplacian_apply hw hm
                ⟨S.realOperator t u₀_vec,
                  heatL2Semigroup_realOperator_mem_domain hw hm htpos u₀_vec⟩ x
              have hPt : (S.realOperator t u₀_vec : V → ℝ) = heatSemigroup hw hm t φ :=
                funext fun y ↦ by
                  rw [← heatSemigroup_eq_heatL2Semigroup hw hm htpos.le u₀_vec y]
                  exact congrArg (fun g ↦ heatSemigroup hw hm t g y) (funext hu₀_apply)
              rw [hPt] at h1
              linarith
            rw [hΔ_t, hLur_fun, heatSemigroup_eq_heatL2Semigroup hw hm hspos.le, map_neg,
              SimpleGraph.weightedL2_apply_neg, ← hshift']
          rw [hts_eq, ← hΔ_semi]
          exact sq_heatSemigroup_le hw hm hspos.le hΔ_bdd x
        have h_ineq : -⟪L ψs, beGammaL2 hw hm ur⟫_ℝ ≥
            -⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ +
              2 * α * (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 +
              2 * K * ⟪(ψs : H), beGammaL2 hw hm ur⟫_ℝ := by
          have h1 := hibp.trans_eq hrhs_eq
          have h2 : 2 * α * (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 ≤
              2 * α * ∑' y, m y * (ψs : H) y * (measureLaplacian w m (ur : H) y) ^ 2 :=
            mul_le_mul_of_nonneg_left hjensen (by positivity)
          linarith
        have h_inner_neg : ⟪-(L ψs), beGammaL2 hw hm ur⟫_ℝ = -⟪L ψs, beGammaL2 hw hm ur⟫_ℝ :=
          inner_neg_left _ _
        have hΦs_eq : Φ s = ⟪(ψs : H), beGammaL2 hw hm ur⟫_ℝ := by
          simp only [Φ, hmax_s, hur_eq]
          rfl
        have h_goal : 2 * K * ⟪(ψs : H), beGammaL2 hw hm ur⟫_ℝ +
            2 * α * (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2 ≤
            -⟪L ψs, beGammaL2 hw hm ur⟫_ℝ +
              ⟪(ψs : H), (2 : ℝ) • beGammaBilinL2 hw hm ur Lur⟫_ℝ := by
          linarith [h_ineq]
        rw [h_inner_neg, hΦs_eq]
        exact h_goal
    let CΔ : ℝ := (measureLaplacian w m (heatSemigroup hw hm t φ) x) ^ 2
    let Ψ : ℝ → ℝ := fun s ↦
      Real.exp (-2 * K * s) * Φ s - 2 * α * (∫ τ in (0 : ℝ)..s, Real.exp (-2 * K * τ)) * CΔ
    have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 t) := by
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * K * s)) (Set.Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hint_cont : ContinuousOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, Real.exp (-2 * K * τ))
          (Set.Icc 0 t) := by
        have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-2 * K * τ)) volume 0 t :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
        have hcont := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
        rw [Set.uIcc_of_le htpos.le] at hcont
        exact hcont
      exact (hexp_cont.mul hΦ_cont).sub ((hint_cont.const_mul (2 * α)).mul_const CΔ)
    have hΨ_deriv : ∀ s ∈ interior (Set.Icc 0 t),
        ∃ Ψ' : ℝ, HasDerivWithinAt Ψ Ψ' (interior (Set.Icc 0 t)) s ∧ 0 ≤ Ψ' := by
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨Φ', hΦ_da, hΦ'_ge⟩ := hΦ_deriv s hs
      have hexp_da : HasDerivAt (fun s' : ℝ ↦ Real.exp (-2 * K * s'))
          (Real.exp (-2 * K * s) * (-2 * K)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-2 * K)).exp
      have hint_da : HasDerivAt (fun s' : ℝ ↦ ∫ τ in (0 : ℝ)..s', Real.exp (-2 * K * τ))
          (Real.exp (-2 * K * s)) s := by
        have hmeas : StronglyMeasurableAtFilter
            (fun τ : ℝ ↦ Real.exp (-2 * K * τ)) (𝓝 s) volume :=
          (Real.continuous_exp.comp (continuous_const.mul
            continuous_id)).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
        have hint_loc : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-2 * K * τ)) volume 0 s :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s
        exact intervalIntegral.integral_hasDerivAt_right hint_loc hmeas
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      have hprod_da := (hexp_da.mul hΦ_da).sub ((hint_da.const_mul (2 * α)).mul_const CΔ)
      refine ⟨(Real.exp (-2 * K * s) * (-2 * K)) * Φ s + Real.exp (-2 * K * s) * Φ' -
          2 * α * Real.exp (-2 * K * s) * CΔ, ?_, ?_⟩
      · exact hprod_da.hasDerivWithinAt
      · have heq : (Real.exp (-2 * K * s) * (-2 * K)) * Φ s + Real.exp (-2 * K * s) * Φ' -
            2 * α * Real.exp (-2 * K * s) * CΔ =
            Real.exp (-2 * K * s) * (Φ' - (2 * K * Φ s + 2 * α * CΔ)) := by ring
        rw [heq]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hΦ'_ge)
    have hΨ_mono : MonotoneOn Ψ (Set.Icc 0 t) := by
      let f' : ℝ → ℝ := fun s ↦
        if hs : s ∈ interior (Set.Icc 0 t) then Classical.choose (hΨ_deriv s hs) else 0
      have hf'_deriv : ∀ s ∈ interior (Set.Icc 0 t),
          HasDerivWithinAt Ψ (f' s) (interior (Set.Icc 0 t)) s := fun s hs ↦ by
        have h1 := (Classical.choose_spec (hΨ_deriv s hs)).1
        have hf'eq : f' s = Classical.choose (hΨ_deriv s hs) := by
          simp only [f', hs, ↓reduceDIte]
        rwa [hf'eq]
      have hf'_nn : ∀ s ∈ interior (Set.Icc 0 t), 0 ≤ f' s := fun s hs ↦ by
        have h1 := (Classical.choose_spec (hΨ_deriv s hs)).2
        have hf'eq : f' s = Classical.choose (hΨ_deriv s hs) := by
          simp only [f', hs, ↓reduceDIte]
        rwa [hf'eq]
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hΨ_cont hf'_deriv hf'_nn
    have h0t := hΨ_mono ⟨le_rfl, htpos.le⟩ ⟨htpos.le, le_rfl⟩ htpos.le
    dsimp only [Ψ] at h0t
    simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      zero_mul, sub_zero] at h0t
    rw [hΦ_0, hΦ_t] at h0t
    linarith

private lemma semigroup_cd_integral_of_bdd_gen {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m)
    {K α : ℝ} (hα : 0 ≤ α)
    (hCD : ∀ f : V → ℝ, InCurvatureDomain w m f →
      ∀ x, α * (measureLaplacian w m f x) ^ 2 + K * beGamma w m f x ≤ beGamma2 w m f x)
    {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {Cf CΓ : ℝ}
    (hf : ∀ y, |f y| ≤ Cf) (hfΓ : HasGammaLe w m f CΓ) (x : V) :
    beGamma w m (heatSemigroup hw hm t f) x ≤
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m f) x -
        2 * α * (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) *
          (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2 := by
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hf x)
  have ⟨η, hη01, _, hη_lim, hη_gam⟩ := hcomp
  let φ : ℕ → V →₀ ℝ := fun k ↦ finsuppMulFun (η k) f
  have hφ_bdd : ∀ k y, |φ k y| ≤ Cf := fun k y ↦ by
    simp only [φ, finsuppMulFun_apply, abs_mul, abs_of_nonneg (hη01 k y).1]
    calc η k y * |f y| ≤ 1 * Cf := mul_le_mul (hη01 k y).2 (hf y) (abs_nonneg _) zero_le_one
      _ = Cf := one_mul _
  have hφ_pt : ∀ y, Tendsto (fun k ↦ (φ k : V → ℝ) y) atTop (nhds (f y)) := fun y ↦ by
    simpa [φ] using (hη_lim y).mul_const (f y)
  have hPt_bdd : ∀ k y, |heatSemigroup hw hm t (φ k) y| ≤ Cf := fun k y ↦
    abs_heatSemigroup_le hw hm ht hCf (hφ_bdd k) y
  have hPt_tend : ∀ y, Tendsto (fun k ↦ heatSemigroup hw hm t (φ k) y) atTop
      (nhds (heatSemigroup hw hm t f y)) := fun y ↦ by
    simp_rw [heatSemigroup_def]
    refine tendsto_tsum_of_dominated ((summable_heatKernel hw hm ht y).mul_right Cf)
      (fun k z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
    · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht y z)]
      exact mul_le_mul_of_nonneg_left (hφ_bdd k z) (heatKernel_nonneg hw hm ht y z)
    · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht y z)]
      exact mul_le_mul_of_nonneg_left (hf z) (heatKernel_nonneg hw hm ht y z)
    · exact (hφ_pt z).const_mul _
  have hΓPt_tend : Tendsto (fun k ↦ beGamma w m (heatSemigroup hw hm t (φ k)) x) atTop
      (nhds (beGamma w m (heatSemigroup hw hm t f) x)) := by
    simp_rw [beGamma_eq_tsum]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated ((hw.summable x).mul_right ((2 * Cf) ^ 2))
      (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_of_nonneg (mul_nonneg (hw.nonneg x y) (sq_nonneg _))]
      have hbd : (heatSemigroup hw hm t (φ k) y - heatSemigroup hw hm t (φ k) x) ^ 2 ≤
          (2 * Cf) ^ 2 := by
        rw [← sq_abs (heatSemigroup hw hm t (φ k) y - heatSemigroup hw hm t (φ k) x)]
        have habs : |heatSemigroup hw hm t (φ k) y - heatSemigroup hw hm t (φ k) x| ≤ 2 * Cf :=
          (abs_sub _ _).trans (by linarith [hPt_bdd k y, hPt_bdd k x])
        exact sq_le_sq' (by linarith [abs_nonneg (heatSemigroup hw hm t (φ k) y -
          heatSemigroup hw hm t (φ k) x)]) habs
      exact mul_le_mul_of_nonneg_left hbd (hw.nonneg x y)
    · rw [abs_of_nonneg (mul_nonneg (hw.nonneg x y) (sq_nonneg _))]
      have hbd : (heatSemigroup hw hm t f y - heatSemigroup hw hm t f x) ^ 2 ≤ (2 * Cf) ^ 2 := by
        rw [← sq_abs (heatSemigroup hw hm t f y - heatSemigroup hw hm t f x)]
        have habs : |heatSemigroup hw hm t f y - heatSemigroup hw hm t f x| ≤ 2 * Cf :=
          (abs_sub _ _).trans (by
            linarith [abs_heatSemigroup_le hw hm ht hCf hf y,
              abs_heatSemigroup_le hw hm ht hCf hf x])
        exact sq_le_sq' (by linarith [abs_nonneg (heatSemigroup hw hm t f y -
          heatSemigroup hw hm t f x)]) habs
      exact mul_le_mul_of_nonneg_left hbd (hw.nonneg x y)
    · exact ((hPt_tend y).sub (hPt_tend x)).pow 2 |>.const_mul (w x y)
  have hΔPt_tend : Tendsto (fun k ↦ measureLaplacian w m (heatSemigroup hw hm t (φ k)) x) atTop
      (nhds (measureLaplacian w m (heatSemigroup hw hm t f) x)) := by
    simp_rw [measureLaplacian_def]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated ((hw.summable x).mul_right (2 * Cf))
      (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul, abs_of_nonneg (hw.nonneg x y)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hPt_bdd k y, hPt_bdd k x]))
        (hw.nonneg x y)
    · rw [abs_mul, abs_of_nonneg (hw.nonneg x y)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
        linarith [abs_heatSemigroup_le hw hm ht hCf hf y,
          abs_heatSemigroup_le hw hm ht hCf hf x])) (hw.nonneg x y)
    · exact ((hPt_tend y).sub (hPt_tend x)).const_mul (w x y)
  have hΓφ_bdd : ∀ k y, |beGamma w m (φ k) y| ≤ 2 * CΓ + 2 * Cf ^ 2 := fun k y ↦ by
    rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le _)]
    have hpt_le : ∀ z, w y z * ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2 ≤
        2 * (w y z * (f z - f y) ^ 2) + 2 * Cf ^ 2 * (w y z * (η k z - η k y) ^ 2) := fun z ↦ by
      have hid : (φ k : V → ℝ) z - (φ k : V → ℝ) y =
          η k z * (f z - f y) + (η k z - η k y) * f y := by
        simp only [φ, finsuppMulFun_apply]; ring
      have hsq : ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2 ≤
          2 * (f z - f y) ^ 2 + 2 * Cf ^ 2 * (η k z - η k y) ^ 2 := by
        have h1 : (η k z * (f z - f y)) ^ 2 ≤ (f z - f y) ^ 2 := by
          have hsq1 : (η k z) ^ 2 ≤ 1 := by
            have h0 := (hη01 k z).1; have hle := (hη01 k z).2; nlinarith
          calc (η k z * (f z - f y)) ^ 2 = (η k z) ^ 2 * (f z - f y) ^ 2 := by ring
            _ ≤ 1 * (f z - f y) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
            _ = (f z - f y) ^ 2 := one_mul _
        have h2 : ((η k z - η k y) * f y) ^ 2 ≤ Cf ^ 2 * (η k z - η k y) ^ 2 := by
          have hfy : (f y) ^ 2 ≤ Cf ^ 2 := by
            rw [← sq_abs (f y)]
            exact sq_le_sq' (by linarith [abs_nonneg (f y), hf y]) (hf y)
          calc ((η k z - η k y) * f y) ^ 2 = (f y) ^ 2 * (η k z - η k y) ^ 2 := by ring
            _ ≤ Cf ^ 2 * (η k z - η k y) ^ 2 := mul_le_mul_of_nonneg_right hfy (sq_nonneg _)
        rw [hid]
        nlinarith [sq_nonneg (η k z * (f z - f y) - (η k z - η k y) * f y)]
      calc w y z * ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2
          ≤ w y z * (2 * (f z - f y) ^ 2 + 2 * Cf ^ 2 * (η k z - η k y) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hw.nonneg y z)
        _ = 2 * (w y z * (f z - f y) ^ 2) + 2 * Cf ^ 2 * (w y z * (η k z - η k y) ^ 2) := by ring
    have hs1 := hfΓ.1 y
    have hs2 := HasFiniteGamma.of_bdd hw (C := 1) (fun z ↦ by
      rw [abs_of_nonneg (hη01 k z).1]; exact (hη01 k z).2) y
    have hs_φ := HasFiniteGamma.of_bdd hw (hφ_bdd k) y
    have hsum_le : ∑' z, w y z * ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2 ≤
        2 * ∑' z, w y z * (f z - f y) ^ 2 + 2 * Cf ^ 2 * ∑' z, w y z * (η k z - η k y) ^ 2 := by
      have h1 := hs_φ.tsum_le_tsum hpt_le ((hs1.mul_left 2).add (hs2.mul_left (2 * Cf ^ 2)))
      rwa [(hs1.mul_left 2).tsum_add (hs2.mul_left (2 * Cf ^ 2)), tsum_mul_left,
        tsum_mul_left] at h1
    have hgam_le :
        beGamma w m (φ k) y ≤ 2 * beGamma w m f y + 2 * Cf ^ 2 * beGamma w m (η k) y := by
      rw [beGamma_eq_tsum, beGamma_eq_tsum, beGamma_eq_tsum]
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (inv_nonneg.mpr (hm.pos y).le))
      linarith
    have hη_le1 : beGamma w m (η k) y ≤ 1 := by
      have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (hη_gam k y).trans (div_le_one_of_le₀ hden (by positivity))
    calc beGamma w m (φ k) y ≤ 2 * beGamma w m f y + 2 * Cf ^ 2 * beGamma w m (η k) y := hgam_le
      _ ≤ 2 * CΓ + 2 * Cf ^ 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hfΓ.2 y) zero_le_two)
            (mul_le_mul_of_nonneg_left hη_le1 (by positivity))
      _ = 2 * CΓ + 2 * Cf ^ 2 := by ring
  have hΓφ_pt : ∀ y, Tendsto (fun k ↦ beGamma w m (φ k) y) atTop (nhds (beGamma w m f y)) :=
      fun y ↦ by
    simp_rw [beGamma_eq_tsum]
    refine tendsto_const_nhds.mul ?_
    have hdom_sum : Summable (fun z ↦ 2 * (w y z * (f z - f y) ^ 2) + 2 * Cf ^ 2 * w y z) :=
      ((hfΓ.1 y).mul_left 2).add ((hw.summable y).mul_left (2 * Cf ^ 2))
    refine tendsto_tsum_of_dominated hdom_sum (fun k z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
    · rw [abs_of_nonneg (mul_nonneg (hw.nonneg y z) (sq_nonneg _))]
      have hid : (φ k : V → ℝ) z - (φ k : V → ℝ) y =
          η k z * (f z - f y) + (η k z - η k y) * f y := by
        simp only [φ, finsuppMulFun_apply]; ring
      have hsq : ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2 ≤
          2 * (f z - f y) ^ 2 + 2 * Cf ^ 2 := by
        have h1 : (η k z * (f z - f y)) ^ 2 ≤ (f z - f y) ^ 2 := by
          have hsq1 : (η k z) ^ 2 ≤ 1 := by
            have h0 := (hη01 k z).1; have hle := (hη01 k z).2; nlinarith
          calc (η k z * (f z - f y)) ^ 2 = (η k z) ^ 2 * (f z - f y) ^ 2 := by ring
            _ ≤ 1 * (f z - f y) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
            _ = (f z - f y) ^ 2 := one_mul _
        have h2 : ((η k z - η k y) * f y) ^ 2 ≤ Cf ^ 2 := by
          have hsq_η : (η k z - η k y) ^ 2 ≤ 1 := by
            have hz0 := (hη01 k z).1; have hz1 := (hη01 k z).2
            have hy0 := (hη01 k y).1; have hy1 := (hη01 k y).2
            nlinarith
          have hfy : (f y) ^ 2 ≤ Cf ^ 2 := by
            rw [← sq_abs (f y)]
            exact sq_le_sq' (by linarith [abs_nonneg (f y), hf y]) (hf y)
          calc ((η k z - η k y) * f y) ^ 2 = (η k z - η k y) ^ 2 * (f y) ^ 2 := by ring
            _ ≤ 1 * Cf ^ 2 := mul_le_mul hsq_η hfy (sq_nonneg _) zero_le_one
            _ = Cf ^ 2 := one_mul _
        rw [hid]
        nlinarith [sq_nonneg (η k z * (f z - f y) - (η k z - η k y) * f y)]
      calc w y z * ((φ k : V → ℝ) z - (φ k : V → ℝ) y) ^ 2
          ≤ w y z * (2 * (f z - f y) ^ 2 + 2 * Cf ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hw.nonneg y z)
        _ = 2 * (w y z * (f z - f y) ^ 2) + 2 * Cf ^ 2 * w y z := by ring
    · rw [abs_of_nonneg (mul_nonneg (hw.nonneg y z) (sq_nonneg _))]
      have h0 : 0 ≤ 2 * Cf ^ 2 * w y z := mul_nonneg (by positivity) (hw.nonneg y z)
      linarith [mul_nonneg (hw.nonneg y z) (sq_nonneg (f z - f y))]
    · exact ((hφ_pt z).sub (hφ_pt y)).pow 2 |>.const_mul (w y z)
  have hCΓ_nn : 0 ≤ CΓ := (beGamma_nonneg hw (hm.pos x).le f).trans (hfΓ.2 x)
  have hPtΓ_tend : Tendsto (fun k ↦ heatSemigroup hw hm t (beGamma w m (φ k)) x) atTop
      (nhds (heatSemigroup hw hm t (beGamma w m f) x)) := by
    simp_rw [heatSemigroup_def]
    refine tendsto_tsum_of_dominated
      ((summable_heatKernel hw hm ht x).mul_right (2 * CΓ + 2 * Cf ^ 2))
      (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
      exact mul_le_mul_of_nonneg_left (hΓφ_bdd k y) (heatKernel_nonneg hw hm ht x y)
    · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
      refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg hw hm ht x y)
      rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le f)]
      exact (hfΓ.2 y).trans (by nlinarith [sq_nonneg Cf])
    · exact (hΓφ_pt y).const_mul _
  have hrhs_tend : Tendsto (fun k ↦
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m (φ k)) x -
        2 * α * (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) *
          (measureLaplacian w m (heatSemigroup hw hm t (φ k)) x) ^ 2) atTop
      (nhds (Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m f) x -
        2 * α * (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) *
          (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2)) :=
    (hPtΓ_tend.const_mul _).sub (((hΔPt_tend.pow 2).const_mul _))
  exact le_of_tendsto_of_tendsto hΓPt_tend hrhs_tend (Eventually.of_forall fun k ↦
    semigroup_cd_integral_finsupp_gen hw hm hcomp hα hCD ht (φ k) x)

/-- Integral Bakry–Émery heat-semigroup inequality under $CD(K, n)$ for $K \in \mathbb{R}$ and
$0 < n$ on a complete graph with non-degenerate vertex measure:
$\Gamma P_t f(x) \le e^{-2 K t} P_t (\Gamma f)(x)
  - \frac{2}{n} (\int_0^t e^{-2 K s}\,ds) (\Delta P_t f(x))^2$. -/
theorem semigroup_cd_integral_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m) {K n : ℝ} (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {Cf CΓ : ℝ}
    (hf : ∀ y, |f y| ≤ Cf) (hfΓ : HasGammaLe w m f CΓ) (x : V) :
    beGamma w m (heatSemigroup hw hm t f) x ≤
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m f) x -
        2 * (1 / n) * (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) *
          (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2 :=
  semigroup_cd_integral_of_bdd_gen hw hm hcomp (div_nonneg zero_le_one hn.le) hCD ht hf hfΓ x

private lemma integral_exp_neg_two_mul_eq {K t : ℝ} (hK : K ≠ 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (-2 * K * s)) = (1 - Real.exp (-2 * K * t)) / (2 * K) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun τ ↦ -(2 * K)⁻¹ * Real.exp (-2 * K * τ)) (Real.exp (-2 * K * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * K * τ) (-2 * K) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * K)
    convert (h1.exp.const_mul (-(2 * K)⁻¹)) using 1
    field_simp [hK]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  rw [hint]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hK]
  ring

/-- Bakry–Émery semigroup characterization under $CD(K, n)$ on a complete graph with
non-degenerate vertex measure. For all `K : ℝ`, `0 < n`, `0 ≤ t`, and bounded `f` with bounded
$\Gamma f$,
$\Gamma P_t f \le e^{-2 K t} P_t \Gamma f - \frac{1 - e^{-2 K t}}{K n} (\Delta P_t f)^2$. -/
theorem semigroup_cd_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m) {K n : ℝ} (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {Cf CΓ : ℝ}
    (hf : ∀ y, |f y| ≤ Cf) (hfΓ : HasGammaLe w m f CΓ) (x : V) :
    beGamma w m (heatSemigroup hw hm t f) x ≤
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m f) x -
        (1 - Real.exp (-2 * K * t)) / (K * n) *
          (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2 := by
  have hint := semigroup_cd_integral_of_bdd hw hm hcomp hn hCD ht hf hfΓ x
  by_cases hK : K = 0
  · subst hK
    have h_int_eq : (∫ s in (0 : ℝ)..t, Real.exp (-2 * 0 * s)) = t := by
      have hfn : (fun s : ℝ ↦ Real.exp (-2 * 0 * s)) = fun _ ↦ 1 := funext fun s ↦ by
        rw [show (-2 * (0 : ℝ) * s) = 0 by ring, Real.exp_zero]
      rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [h_int_eq] at hint
    have h_int_nn : 0 ≤ 2 * (1 / n) * t *
        (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2 := by
      positivity
    rw [show (-2 * (0 : ℝ) * t) = 0 by ring, Real.exp_zero, one_mul, sub_self, zero_div,
      zero_mul, sub_zero]
    rw [show (-2 * (0 : ℝ) * t) = 0 by ring, Real.exp_zero, one_mul] at hint
    linarith
  · rw [integral_exp_neg_two_mul_eq hK] at hint
    have heq : 2 * (1 / n) * ((1 - Real.exp (-2 * K * t)) / (2 * K)) =
        (1 - Real.exp (-2 * K * t)) / (K * n) := by
      field_simp [hK, hn.ne']
    rwa [heq] at hint

/-- Sharp $K = 0$ Bakry–Émery heat-semigroup inequality under $CD(0, n)$ ($0 < n$) on a
complete graph with non-degenerate vertex measure:
$\Gamma P_t f \le P_t \Gamma f - \frac{2 t}{n} (\Delta P_t f)^2$. -/
theorem semigroup_cd_of_bdd_zero {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m) {n : ℝ} (hn : 0 < n)
    (hCD : SatisfiesCD w m 0 n) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {Cf CΓ : ℝ}
    (hf : ∀ y, |f y| ≤ Cf) (hfΓ : HasGammaLe w m f CΓ) (x : V) :
    beGamma w m (heatSemigroup hw hm t f) x ≤
      heatSemigroup hw hm t (beGamma w m f) x -
        (2 * t / n) * (measureLaplacian w m (heatSemigroup hw hm t f) x) ^ 2 := by
  have hint := semigroup_cd_integral_of_bdd hw hm hcomp hn hCD ht hf hfΓ x
  have h_int_eq : (∫ s in (0 : ℝ)..t, Real.exp (-2 * 0 * s)) = t := by
    have hfn : (fun s : ℝ ↦ Real.exp (-2 * 0 * s)) = fun _ ↦ 1 := funext fun s ↦ by
      rw [show (-2 * (0 : ℝ) * s) = 0 by ring, Real.exp_zero]
    rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [h_int_eq, show (-2 * (0 : ℝ) * t) = 0 by ring, Real.exp_zero, one_mul] at hint
  rwa [show 2 * (1 / n) * t = 2 * t / n by ring] at hint

/-- Infinite-dimensional Bakry–Émery semigroup characterization under $CD(K, \infty)$:
$\Gamma P_t f \le e^{-2 K t} P_t \Gamma f$. -/
theorem semigroup_cdInfty_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m) {K : ℝ}
    (hCD : SatisfiesCDInfty w m K) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {Cf CΓ : ℝ}
    (hf : ∀ y, |f y| ≤ Cf) (hfΓ : HasGammaLe w m f CΓ) (x : V) :
    beGamma w m (heatSemigroup hw hm t f) x ≤
      Real.exp (-2 * K * t) * heatSemigroup hw hm t (beGamma w m f) x := by
  have hint := semigroup_cd_integral_of_bdd_gen hw hm hcomp le_rfl
    (fun g hg y ↦ by simpa using hCD g hg y) ht hf hfΓ x
  simpa using hint

end SemigroupCD

end Papers.arxiv_2405_11174
