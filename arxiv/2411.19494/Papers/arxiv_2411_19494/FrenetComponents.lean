module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19494.FrenetFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real/Dual Frenet Decomposition and Normalized Dual Curves

Formalizes the real/dual decompositions of the dual Frenet apparatus (`\eqref{k}`) and their
specialization to normalized dual curves in Section 2 of Rafael López,
*Differential geometry of curves in dual space* (`arXiv:2411.19494v1`, `curves-dual-space.tex`,
lines 256–289), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_19494.dualTangent_eq_frenet`,
  `Papers.arxiv_2411_19494.dualCurvature_eq_frenet`,
  `Papers.arxiv_2411_19494.dualNormal_eq_frenet`,
  `Papers.arxiv_2411_19494.dualBinormal_eq_frenet`,
  `Papers.arxiv_2411_19494.dualTorsion_eq_frenet`,
  `Papers.arxiv_2411_19494.prop23_frenet_formulas`.
- `Papers.arxiv_2411_19494.normalized_dualTangent_eq`,
  `Papers.arxiv_2411_19494.normalized_dualNormal_eq`,
  `Papers.arxiv_2411_19494.normalized_dualBinormal_eq`,
  `Papers.arxiv_2411_19494.normalized_dualCurvature_eq`,
  `Papers.arxiv_2411_19494.normalized_dualTorsion_eq`,
  `Papers.arxiv_2411_19494.cor_normalized_frenet_formulas`.

## Source correspondence

- Section 2 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 261–288):
  `prop23_frenet_formulas` (`\eqref{k}`) and `cor_normalized_frenet_formulas`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

private lemma dualNumber_inv_eq {a b : ℝ} (ha : a ≠ 0) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber ℝ)⁻¹ =
      TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(b / a ^ 2)) := by
  ext <;> simp [smul_eq_mul]; field_simp [ha]

private lemma unitSpeed_realPart_on_open {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : IsOpen I) (harc : IsArcLengthDualCurveOn γ I) {s : ℝ} (hs : s ∈ I) :
    ∀ᶠ u in 𝓝 s, ‖deriv (realPartCurve γ) u‖ = 1 :=
  Filter.eventually_of_mem (hI.mem_nhds hs) fun u huI ↦
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 u huI).1

private lemma eventually_frenetCurvature_pos {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    ∀ᶠ u in 𝓝 s, u ∈ I ∧ 0 < frenetCurvature (realPartCurve γ) u := by
  have hα : ContDiffOn ℝ 2 (realPartCurve γ) I := contDiffOn_realPartCurve hγ
  have hd1 : ContDiffOn ℝ 1 (deriv (realPartCurve γ)) I :=
    hα.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_cont : ContinuousAt (deriv (deriv (realPartCurve γ))) s :=
    (hd1.deriv_of_isOpen hI (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.continuousAt
      (hI.mem_nhds hs)
  have hne : deriv (deriv (realPartCurve γ)) s ≠ 0 := by
    rw [frenetCurvature_of_unitSpeed (hα.contDiffAt (hI.mem_nhds hs))
      (unitSpeed_realPart_on_open hI harc hs)] at hκ
    exact norm_pos_iff.mp hκ
  filter_upwards [hI.mem_nhds hs, hd2_cont.eventually_ne hne] with u huI hu_ne
  refine ⟨huI, ?_⟩
  rw [frenetCurvature_of_unitSpeed (hα.contDiffAt (hI.mem_nhds huI))
    (unitSpeed_realPart_on_open hI harc huI)]
  exact norm_pos_iff.mpr hu_ne

/-! ### 3. Real/Dual Frenet Decomposition -/

private lemma curveTangent_unitSpeed_eq {n : ℕ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hspd : ‖deriv α s‖ = 1) : curveTangent α s = deriv α s := by
  rw [curveTangent_def, hspd, inv_one, one_smul]

private lemma deriv2_eq_frenetCurvature_smul_principalNormal {n : ℕ}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hα : ContDiffAt ℝ 2 α s)
    (hunit : ∀ᶠ u in 𝓝 s, ‖deriv α u‖ = 1) :
    deriv (deriv α) s = frenetCurvature α s • principalNormal α s := by
  rw [frenetCurvature_of_unitSpeed hα hunit, principalNormal_def,
    curveNormalAccel_of_unitSpeed hα hunit]
  by_cases h0 : deriv (deriv α) s = 0
  · simp [h0]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]

private lemma differentiableAt_frenetCurvature_of_unitSpeed {n : ℕ}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    DifferentiableAt ℝ (frenetCurvature α) s := by
  have hα2 : ContDiffOn ℝ 2 α I := hα.of_le (by norm_num)
  have hd1 : ContDiffOn ℝ 2 (deriv α) I :=
    hα.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv α)) I :=
    hd1.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2_diff : DifferentiableAt ℝ (deriv (deriv α)) s :=
    (hd2.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  have hκ_ev : frenetCurvature α =ᶠ[𝓝 s] fun u ↦ ‖deriv (deriv α) u‖ := by
    filter_upwards [hI.mem_nhds hs] with u hu
    exact frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)
  have hne : deriv (deriv α) s ≠ 0 := by
    rw [hκ_ev.self_of_nhds] at hκ; exact norm_pos_iff.mp hκ
  have hnorm_diff : DifferentiableAt ℝ (fun u ↦ ‖deriv (deriv α) u‖) s := by
    have hsq := hd2_diff.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    rw [show (fun u ↦ √(‖deriv (deriv α) u‖ ^ 2)) = fun u ↦ ‖deriv (deriv α) u‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hsq
    exact hsq.differentiableAt
  exact hnorm_diff.congr_of_eventuallyEq hκ_ev

private lemma hasDerivAt_deriv2_unitSpeed {α : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I) (hspd : ∀ u ∈ I, ‖deriv α u‖ = 1) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature α s) :
    HasDerivAt (deriv (deriv α))
      (frenetCurvature α s • deriv (principalNormal α) s +
        deriv (frenetCurvature α) s • principalNormal α s) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα hspd hs hκ
  have hN_has : HasDerivAt (principalNormal α)
      (-(frenetCurvature α s) • curveTangent α s + frenetTorsion α s • curveBinormal α s) s := by
    simpa [hspd s hs] using hasDerivAt_principalNormal (hα.contDiffAt (hI.mem_nhds hs)) hreg hacc
  have hd2_ev : deriv (deriv α) =ᶠ[𝓝 s] fun u ↦ frenetCurvature α u • principalNormal α u := by
    filter_upwards [hI.mem_nhds hs] with u hu
    exact deriv2_eq_frenetCurvature_smul_principalNormal
      ((hα.of_le (by norm_num)).contDiffAt (hI.mem_nhds hu))
      (Filter.eventually_of_mem (hI.mem_nhds hu) hspd)
  rw [hN_has.deriv]
  exact (hκ_diff.hasDerivAt.smul hN_has).congr_of_eventuallyEq hd2_ev

/-- Real/dual decomposition of the dual tangent vector $T = T_\alpha + \varepsilon \beta'$. -/
theorem dualTangent_eq_frenet {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    dualTangent γ s = dualVec (curveTangent (realPartCurve γ) s) (deriv (dualPartCurve γ) s) := by
  have hγ_diff : DifferentiableAt ℝ γ s :=
    ((isArcLengthDualCurveOn_def_iff.mp harc).1.differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)
  have hspd : ‖deriv (realPartCurve γ) s‖ = 1 :=
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 s hs).1
  rw [dualTangent_eq_dualVec hγ_diff, curveTangent_unitSpeed_eq hspd]

/-- Real/dual decomposition of the dual curvature
$\kappa = \kappa_\alpha + \varepsilon \langle \beta'', N_\alpha \rangle$. -/
theorem dualCurvature_eq_frenet {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualCurvature γ s =
      TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ := by
  let α := realPartCurve γ
  have hα : ContDiffAt ℝ 2 α s := (contDiffOn_realPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  have hunit := unitSpeed_realPart_on_open hI harc hs
  have hκ_eq := frenetCurvature_of_unitSpeed hα hunit
  have hα'' := deriv2_eq_frenetCurvature_smul_principalNormal hα hunit
  rw [dualCurvature_def, deriv2_eq_dualVec hI hγ hs, dualNorm_dualVec]
  congr 1
  · exact congrArg TrivSqZeroExt.inl hκ_eq.symm
  · congr 1
    rw [← hκ_eq, hα'', real_inner_smul_left, real_inner_comm (principalNormal α s),
      mul_div_cancel_left₀ _ hκ.ne']

/-- Real/dual decomposition of the principal dual normal $N$. -/
theorem dualNormal_eq_frenet {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualNormal γ s =
      dualVec (principalNormal (realPartCurve γ) s)
        ((frenetCurvature (realPartCurve γ) s)⁻¹ •
          (deriv (deriv (dualPartCurve γ)) s -
            ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ •
              principalNormal (realPartCurve γ) s)) := by
  let α := realPartCurve γ
  let β := dualPartCurve γ
  have hα : ContDiffAt ℝ 2 α s := (contDiffOn_realPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  have hα'' := deriv2_eq_frenetCurvature_smul_principalNormal hα
    (unitSpeed_realPart_on_open hI harc hs)
  rw [dualNormal_def, dualCurvature_eq_frenet hI hγ harc hs hκ,
    dualNumber_inv_eq hκ.ne', deriv2_eq_dualVec hI hγ hs, hα'', dualVec_dual_smul]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  dsimp [α, β]
  congr 1
  · rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  · rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    rw [show -(⟪deriv (deriv β) s, principalNormal α s⟫ / frenetCurvature α s ^ 2) *
          frenetCurvature α s =
        -((frenetCurvature α s)⁻¹ * ⟪deriv (deriv β) s, principalNormal α s⟫) from by
      field_simp [hκ.ne']]

/-- Real/dual decomposition of the dual binormal vector $B$. -/
theorem dualBinormal_eq_frenet {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualBinormal γ s =
      dualVec (curveBinormal (realPartCurve γ) s)
        ((frenetCurvature (realPartCurve γ) s)⁻¹ •
          (cross3 (curveTangent (realPartCurve γ) s) (deriv (deriv (dualPartCurve γ)) s) +
            frenetCurvature (realPartCurve γ) s •
              cross3 (deriv (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s) -
            ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ •
              curveBinormal (realPartCurve γ) s)) := by
  rw [dualBinormal_def, dualTangent_eq_frenet hI harc hs, dualNormal_eq_frenet hI hγ harc hs hκ,
    crossProduct_dualVec, ← curveBinormal_eq_cross3]
  congr 1
  rw [cross3_smul_right, cross3_sub_right, cross3_smul_right, ← curveBinormal_eq_cross3]
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  abel

/-- Real/dual decomposition of the dual torsion $\tau$. -/
theorem dualTorsion_eq_frenet {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualTorsion γ s =
      TrivSqZeroExt.inl (frenetTorsion (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          ((frenetCurvature (realPartCurve γ) s)⁻¹ *
            (⟪deriv (deriv (deriv (dualPartCurve γ))) s -
                (deriv (frenetCurvature (realPartCurve γ)) s /
                  frenetCurvature (realPartCurve γ) s) • deriv (deriv (dualPartCurve γ)) s +
                (frenetCurvature (realPartCurve γ) s ^ 2) • deriv (dualPartCurve γ) s,
              curveBinormal (realPartCurve γ) s⟫ -
            frenetTorsion (realPartCurve γ) s *
              ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫)) := by
  have hγ2 : ContDiffOn ℝ 2 γ I := hγ.of_le (by norm_num)
  have hα3 : ContDiffOn ℝ 3 (realPartCurve γ) I := contDiffOn_realPartCurve hγ
  have hβ3 : ContDiffOn ℝ 3 (dualPartCurve γ) I := contDiffOn_dualPartCurve hγ
  have hspd_all : ∀ u ∈ I, ‖deriv (realPartCurve γ) u‖ = 1 := fun u hu ↦
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 u hu).1
  have horth_s : ⟪deriv (realPartCurve γ) s, deriv (dualPartCurve γ) s⟫ = 0 :=
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 s hs).2
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN_α_has : HasDerivAt (principalNormal (realPartCurve γ))
      (-(frenetCurvature (realPartCurve γ) s) • curveTangent (realPartCurve γ) s +
        frenetTorsion (realPartCurve γ) s • curveBinormal (realPartCurve γ) s) s := by
    simpa [hspd_all s hs] using
      hasDerivAt_principalNormal (hα3.contDiffAt (hI.mem_nhds hs)) hreg hacc
  have hκ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα3 hspd_all hs hκ
  have hβ1 : ContDiffOn ℝ 2 (deriv (dualPartCurve γ)) I :=
    hβ3.deriv_of_isOpen hI (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hβ2 : ContDiffOn ℝ 1 (deriv (deriv (dualPartCurve γ))) I :=
    hβ1.deriv_of_isOpen hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hβ2_diff : DifferentiableAt ℝ (deriv (deriv (dualPartCurve γ))) s :=
    (hβ2.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)
  let c : ℝ → ℝ := fun u ↦ ⟪deriv (deriv (dualPartCurve γ)) u, principalNormal (realPartCurve γ) u⟫
  have hc_diff : DifferentiableAt ℝ c s := hβ2_diff.inner ℝ hN_α_has.differentiableAt
  let w : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ deriv (deriv (dualPartCurve γ)) u - c u • principalNormal (realPartCurve γ) u
  have hw_has : HasDerivAt w
      (deriv (deriv (deriv (dualPartCurve γ))) s -
        (c s • deriv (principalNormal (realPartCurve γ)) s +
          deriv c s • principalNormal (realPartCurve γ) s)) s := by
    rw [hN_α_has.deriv]
    exact hβ2_diff.hasDerivAt.sub (hc_diff.hasDerivAt.smul hN_α_has)
  let N₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (frenetCurvature (realPartCurve γ) u)⁻¹ • w u
  have hN₁_has : HasDerivAt N₁
      ((frenetCurvature (realPartCurve γ) s)⁻¹ •
          (deriv (deriv (deriv (dualPartCurve γ))) s -
            (c s • deriv (principalNormal (realPartCurve γ)) s +
              deriv c s • principalNormal (realPartCurve γ) s)) +
        (-(deriv (frenetCurvature (realPartCurve γ)) s) /
          frenetCurvature (realPartCurve γ) s ^ 2) • w s) s :=
    (hκ_diff.hasDerivAt.inv hκ.ne').smul hw_has
  have hN_has : HasDerivAt (dualNormal γ)
      (dualVec (deriv (principalNormal (realPartCurve γ)) s) (deriv N₁ s)) s := by
    have hd := hasDerivAt_dualVec_iff.mpr ⟨hN_α_has.differentiableAt.hasDerivAt, hN₁_has⟩
    rw [← hN₁_has.deriv] at hd
    exact hd.congr_of_eventuallyEq <| by
      filter_upwards [eventually_frenetCurvature_pos hI hγ2 harc hs hκ] with u ⟨huI, huκ⟩
      exact dualNormal_eq_frenet hI hγ2 harc huI huκ
  rw [dualTorsion_def, hN_has.deriv, dualBinormal_eq_frenet hI hγ2 harc hs hκ, dualInner_dualVec]
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hfst : ⟪deriv (principalNormal (realPartCurve γ)) s, curveBinormal (realPartCurve γ) s⟫ =
      frenetTorsion (realPartCurve γ) s := by
    rw [hN_α_has.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_t_b, hf.inner_b_b]; ring
  let B₁ : EuclideanSpace ℝ (Fin 3) := (frenetCurvature (realPartCurve γ) s)⁻¹ •
      (cross3 (curveTangent (realPartCurve γ) s) (deriv (deriv (dualPartCurve γ)) s) +
        frenetCurvature (realPartCurve γ) s •
          cross3 (deriv (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s) -
        ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ •
          curveBinormal (realPartCurve γ) s)
  have hTB₁ : ⟪curveTangent (realPartCurve γ) s, B₁⟫ =
      -⟪deriv (dualPartCurve γ) s, curveBinormal (realPartCurve γ) s⟫ := by
    have hcr : ⟪curveTangent (realPartCurve γ) s,
          cross3 (deriv (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s)⟫ =
        -⟪curveBinormal (realPartCurve γ) s, deriv (dualPartCurve γ) s⟫ := by
      rw [← tripleProduct3_def, tripleProduct3_swap_right, tripleProduct3_eq_inner_cross3_left,
        hf.cross3_t_n]
    dsimp [B₁]
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, inner_self_cross3,
      real_inner_smul_right, hcr, real_inner_smul_right, hf.inner_t_b,
      real_inner_comm (curveBinormal (realPartCurve γ) s)]
    field_simp [hκ.ne']; ring
  have hBB₁ : ⟪curveBinormal (realPartCurve γ) s, B₁⟫ = 0 := by
    have hcr1 : ⟪curveBinormal (realPartCurve γ) s,
          cross3 (curveTangent (realPartCurve γ) s) (deriv (deriv (dualPartCurve γ)) s)⟫ =
        ⟪principalNormal (realPartCurve γ) s, deriv (deriv (dualPartCurve γ)) s⟫ := by
      rw [← tripleProduct3_def, tripleProduct3_eq_inner_cross3_left, hf.cross3_b_t]
    have hcr2 : ⟪curveBinormal (realPartCurve γ) s,
          cross3 (deriv (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s)⟫ =
        ⟪curveTangent (realPartCurve γ) s, deriv (dualPartCurve γ) s⟫ := by
      rw [← tripleProduct3_def, tripleProduct3_swap_right, tripleProduct3_eq_inner_cross3_left,
        hf.cross3_b_n, inner_neg_left, neg_neg]
    dsimp [B₁]
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, hcr1, real_inner_smul_right, hcr2,
      curveTangent_unitSpeed_eq (hspd_all s hs), horth_s, real_inner_smul_right, hf.inner_b_b,
      real_inner_comm (principalNormal (realPartCurve γ) s)]
    ring
  have hterm1 : ⟪deriv (principalNormal (realPartCurve γ)) s, B₁⟫ =
      frenetCurvature (realPartCurve γ) s *
        ⟪deriv (dualPartCurve γ) s, curveBinormal (realPartCurve γ) s⟫ := by
    rw [hN_α_has.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left, hTB₁, hBB₁]
    ring
  have hterm2 : ⟪deriv N₁ s, curveBinormal (realPartCurve γ) s⟫ =
      -(deriv (frenetCurvature (realPartCurve γ)) s / frenetCurvature (realPartCurve γ) s ^ 2) *
          ⟪deriv (deriv (dualPartCurve γ)) s, curveBinormal (realPartCurve γ) s⟫ +
        (frenetCurvature (realPartCurve γ) s)⁻¹ *
          (⟪deriv (deriv (deriv (dualPartCurve γ))) s, curveBinormal (realPartCurve γ) s⟫ -
            frenetTorsion (realPartCurve γ) s *
              ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫) := by
    have hwB : ⟪w s, curveBinormal (realPartCurve γ) s⟫ =
        ⟪deriv (deriv (dualPartCurve γ)) s, curveBinormal (realPartCurve γ) s⟫ := by
      dsimp [w]; rw [inner_sub_left, real_inner_smul_left, hf.inner_n_b, mul_zero, sub_zero]
    rw [hN₁_has.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left, hwB,
      inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_n_b, mul_zero, add_zero, hfst]
    dsimp [c]; ring
  have hsnd : ⟪deriv (principalNormal (realPartCurve γ)) s, B₁⟫ +
        ⟪deriv N₁ s, curveBinormal (realPartCurve γ) s⟫ =
      (frenetCurvature (realPartCurve γ) s)⁻¹ *
        (⟪deriv (deriv (deriv (dualPartCurve γ))) s -
            (deriv (frenetCurvature (realPartCurve γ)) s /
              frenetCurvature (realPartCurve γ) s) • deriv (deriv (dualPartCurve γ)) s +
            (frenetCurvature (realPartCurve γ) s ^ 2) • deriv (dualPartCurve γ) s,
          curveBinormal (realPartCurve γ) s⟫ -
          frenetTorsion (realPartCurve γ) s *
            ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫) := by
    rw [hterm1, hterm2, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    field_simp [hκ.ne']; ring
  change TrivSqZeroExt.inl ⟪deriv (principalNormal (realPartCurve γ)) s,
        curveBinormal (realPartCurve γ) s⟫ +
      TrivSqZeroExt.inr (⟪deriv (principalNormal (realPartCurve γ)) s, B₁⟫ +
        ⟪deriv N₁ s, curveBinormal (realPartCurve γ) s⟫) = _
  rw [hfst, hsnd]

/-- Combined real/dual Frenet decomposition in terms of the real part's Euclidean Frenet frame. -/
theorem prop23_frenet_formulas {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualTangent γ s = dualVec (curveTangent (realPartCurve γ) s) (deriv (dualPartCurve γ) s) ∧
      dualNormal γ s =
        dualVec (principalNormal (realPartCurve γ) s)
          ((frenetCurvature (realPartCurve γ) s)⁻¹ •
            (deriv (deriv (dualPartCurve γ)) s -
              ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ •
                principalNormal (realPartCurve γ) s)) ∧
      dualBinormal γ s =
        dualVec (curveBinormal (realPartCurve γ) s)
          ((frenetCurvature (realPartCurve γ) s)⁻¹ •
            (cross3 (curveTangent (realPartCurve γ) s) (deriv (deriv (dualPartCurve γ)) s) +
              frenetCurvature (realPartCurve γ) s •
                cross3 (deriv (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s) -
              ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ •
                curveBinormal (realPartCurve γ) s)) ∧
      dualCurvature γ s =
        TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
          TrivSqZeroExt.inr
            ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫ ∧
      dualTorsion γ s =
        TrivSqZeroExt.inl (frenetTorsion (realPartCurve γ) s) +
          TrivSqZeroExt.inr
            ((frenetCurvature (realPartCurve γ) s)⁻¹ *
              (⟪deriv (deriv (deriv (dualPartCurve γ))) s -
                  (deriv (frenetCurvature (realPartCurve γ)) s /
                    frenetCurvature (realPartCurve γ) s) • deriv (deriv (dualPartCurve γ)) s +
                  (frenetCurvature (realPartCurve γ) s ^ 2) • deriv (dualPartCurve γ) s,
                curveBinormal (realPartCurve γ) s⟫ -
              frenetTorsion (realPartCurve γ) s *
                ⟪deriv (deriv (dualPartCurve γ)) s, principalNormal (realPartCurve γ) s⟫)) :=
  ⟨dualTangent_eq_frenet hI harc hs,
    dualNormal_eq_frenet hI (hγ.of_le (by norm_num)) harc hs hκ,
    dualBinormal_eq_frenet hI (hγ.of_le (by norm_num)) harc hs hκ,
    dualCurvature_eq_frenet hI (hγ.of_le (by norm_num)) harc hs hκ,
    dualTorsion_eq_frenet hI hγ harc hs hκ⟩

/-! ### 4. Normalized Dual Curves -/

private lemma dualPart_unitSpeed_on_open {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : IsOpen I) (hnorm : IsNormalizedDualCurveOn γ I) {s : ℝ} (hs : s ∈ I) :
    ∀ᶠ u in 𝓝 s, ‖deriv (dualPartCurve γ) u‖ = 1 :=
  Filter.eventually_of_mem (hI.mem_nhds hs) (isNormalizedDualCurveOn_iff.mp hnorm).2

theorem normalized_dualTangent_eq {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I) :
    dualTangent γ s =
      dualVec (curveTangent (realPartCurve γ) s) (curveTangent (dualPartCurve γ) s) := by
  have hnorm' := isNormalizedDualCurveOn_iff.mp hnorm
  rw [dualTangent_eq_frenet hI hnorm'.1 hs, curveTangent_unitSpeed_eq (hnorm'.2 s hs)]

theorem normalized_dualNormal_eq {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualNormal γ s =
      dualVec (principalNormal (realPartCurve γ) s)
        ((frenetCurvature (dualPartCurve γ) s / frenetCurvature (realPartCurve γ) s) •
          (principalNormal (dualPartCurve γ) s -
            ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫ •
              principalNormal (realPartCurve γ) s)) := by
  have hβ : ContDiffAt ℝ 2 (dualPartCurve γ) s :=
    (contDiffOn_dualPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  have hβ'' := deriv2_eq_frenetCurvature_smul_principalNormal hβ
    (dualPart_unitSpeed_on_open hI hnorm hs)
  rw [dualNormal_eq_frenet hI hγ (isNormalizedDualCurveOn_iff.mp hnorm).1 hs hκ, hβ'',
    real_inner_smul_left,
    real_inner_comm (principalNormal (realPartCurve γ) s) (principalNormal (dualPartCurve γ) s),
    ← smul_smul, ← smul_sub, smul_smul, mul_comm (frenetCurvature (realPartCurve γ) s)⁻¹,
    ← div_eq_mul_inv]

theorem normalized_dualBinormal_eq {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualBinormal γ s =
      dualVec (curveBinormal (realPartCurve γ) s)
        ((frenetCurvature (realPartCurve γ) s)⁻¹ •
          (frenetCurvature (dualPartCurve γ) s •
              cross3 (curveTangent (realPartCurve γ) s) (principalNormal (dualPartCurve γ) s) +
            frenetCurvature (realPartCurve γ) s •
              cross3 (curveTangent (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s) -
            (frenetCurvature (dualPartCurve γ) s *
                ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫) •
              curveBinormal (realPartCurve γ) s)) := by
  have hnorm' := isNormalizedDualCurveOn_iff.mp hnorm
  have hβ : ContDiffAt ℝ 2 (dualPartCurve γ) s :=
    (contDiffOn_dualPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  have hβ'' := deriv2_eq_frenetCurvature_smul_principalNormal hβ
    (dualPart_unitSpeed_on_open hI hnorm hs)
  rw [dualBinormal_eq_frenet hI hγ hnorm'.1 hs hκ, ← curveTangent_unitSpeed_eq (hnorm'.2 s hs),
    hβ'', cross3_smul_right, real_inner_smul_left]
  congr 5; exact real_inner_comm (principalNormal (realPartCurve γ) s) _

theorem normalized_dualCurvature_eq {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s) :
    dualCurvature γ s =
      TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          (frenetCurvature (dualPartCurve γ) s *
            ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫) := by
  have hβ : ContDiffAt ℝ 2 (dualPartCurve γ) s :=
    (contDiffOn_dualPartCurve hγ).contDiffAt (hI.mem_nhds hs)
  have hβ'' := deriv2_eq_frenetCurvature_smul_principalNormal hβ
    (dualPart_unitSpeed_on_open hI hnorm hs)
  rw [dualCurvature_eq_frenet hI hγ (isNormalizedDualCurveOn_iff.mp hnorm).1 hs hκ, hβ'',
    real_inner_smul_left,
    real_inner_comm (principalNormal (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s)]

theorem normalized_dualTorsion_eq {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I)
    (hκα : 0 < frenetCurvature (realPartCurve γ) s)
    (hκβ : 0 < frenetCurvature (dualPartCurve γ) s) :
    dualTorsion γ s =
      TrivSqZeroExt.inl (frenetTorsion (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          ((frenetCurvature (realPartCurve γ) s)⁻¹ *
            ⟪(frenetCurvature (realPartCurve γ) s ^ 2 - frenetCurvature (dualPartCurve γ) s ^ 2) •
                curveTangent (dualPartCurve γ) s +
              (frenetCurvature (realPartCurve γ) s *
                  deriv (fun u ↦ frenetCurvature (dualPartCurve γ) u /
                    frenetCurvature (realPartCurve γ) u) s) •
                principalNormal (dualPartCurve γ) s +
              (frenetCurvature (dualPartCurve γ) s * frenetTorsion (dualPartCurve γ) s) •
                curveBinormal (dualPartCurve γ) s,
              curveBinormal (realPartCurve γ) s⟫ -
            frenetTorsion (realPartCurve γ) s / frenetCurvature (realPartCurve γ) s *
              frenetCurvature (dualPartCurve γ) s *
              ⟪principalNormal (dualPartCurve γ) s, principalNormal (realPartCurve γ) s⟫) := by
  have hnorm' := isNormalizedDualCurveOn_iff.mp hnorm
  have hα3 : ContDiffOn ℝ 3 (realPartCurve γ) I := contDiffOn_realPartCurve hγ
  have hβ3 : ContDiffOn ℝ 3 (dualPartCurve γ) I := contDiffOn_dualPartCurve hγ
  have hspdα : ∀ u ∈ I, ‖deriv (realPartCurve γ) u‖ = 1 := fun u hu ↦
    (((isArcLengthDualCurveOn_iff hI).mp hnorm'.1).2 u hu).1
  have hκα_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hα3 hspdα hs hκα
  have hκβ_diff := differentiableAt_frenetCurvature_of_unitSpeed hI hβ3 hnorm'.2 hs hκβ
  have hdiv_has : HasDerivAt
      (fun u ↦ frenetCurvature (dualPartCurve γ) u / frenetCurvature (realPartCurve γ) u)
      ((deriv (frenetCurvature (dualPartCurve γ)) s * frenetCurvature (realPartCurve γ) s -
        frenetCurvature (dualPartCurve γ) s * deriv (frenetCurvature (realPartCurve γ)) s) /
          frenetCurvature (realPartCurve γ) s ^ 2) s :=
    hκβ_diff.hasDerivAt.div hκα_diff.hasDerivAt hκα.ne'
  have hdiv_mul : frenetCurvature (realPartCurve γ) s *
      deriv (fun u ↦ frenetCurvature (dualPartCurve γ) u /
        frenetCurvature (realPartCurve γ) u) s =
      deriv (frenetCurvature (dualPartCurve γ)) s -
        deriv (frenetCurvature (realPartCurve γ)) s /
          frenetCurvature (realPartCurve γ) s * frenetCurvature (dualPartCurve γ) s := by
    rw [hdiv_has.deriv]; field_simp [hκα.ne']
  obtain ⟨hregβ, haccβ⟩ := frenetCurvature_pos_iff.mp hκβ
  have hNβ_deriv : deriv (principalNormal (dualPartCurve γ)) s =
      -(frenetCurvature (dualPartCurve γ) s) • curveTangent (dualPartCurve γ) s +
        frenetTorsion (dualPartCurve γ) s • curveBinormal (dualPartCurve γ) s := by
    rw [deriv_principalNormal (hβ3.contDiffAt (hI.mem_nhds hs)) hregβ haccβ, hnorm'.2 s hs,
      one_mul, one_mul, neg_smul]
  have hβ3_has := hasDerivAt_deriv2_unitSpeed hI hβ3 hnorm'.2 hs hκβ
  have hβ''' : deriv (deriv (deriv (dualPartCurve γ))) s =
      -(frenetCurvature (dualPartCurve γ) s ^ 2 • curveTangent (dualPartCurve γ) s) +
        deriv (frenetCurvature (dualPartCurve γ)) s • principalNormal (dualPartCurve γ) s +
        (frenetCurvature (dualPartCurve γ) s * frenetTorsion (dualPartCurve γ) s) •
          curveBinormal (dualPartCurve γ) s := by
    rw [hβ3_has.deriv, hNβ_deriv, smul_add, smul_smul, mul_neg, neg_smul, ← sq, smul_smul]; abel
  have hβ'' := deriv2_eq_frenetCurvature_smul_principalNormal
    ((hβ3.of_le (by norm_num)).contDiffAt (hI.mem_nhds hs))
    (dualPart_unitSpeed_on_open hI hnorm hs)
  have hvec : deriv (deriv (deriv (dualPartCurve γ))) s -
      (deriv (frenetCurvature (realPartCurve γ)) s /
        frenetCurvature (realPartCurve γ) s) • deriv (deriv (dualPartCurve γ)) s +
      (frenetCurvature (realPartCurve γ) s ^ 2) • deriv (dualPartCurve γ) s =
      (frenetCurvature (realPartCurve γ) s ^ 2 -
          frenetCurvature (dualPartCurve γ) s ^ 2) • curveTangent (dualPartCurve γ) s +
        (frenetCurvature (realPartCurve γ) s *
            deriv (fun u ↦ frenetCurvature (dualPartCurve γ) u /
              frenetCurvature (realPartCurve γ) u) s) • principalNormal (dualPartCurve γ) s +
        (frenetCurvature (dualPartCurve γ) s * frenetTorsion (dualPartCurve γ) s) •
          curveBinormal (dualPartCurve γ) s := by
    rw [hβ''', hβ'', curveTangent_unitSpeed_eq (hnorm'.2 s hs), hdiv_mul]
    simp only [sub_smul, smul_smul]; abel
  rw [dualTorsion_eq_frenet hI hγ hnorm'.1 hs hκα, hvec, hβ'', real_inner_smul_left]
  congr 2; ring

/-- Combined Frenet formulas for a normalized $C^3$ dual space curve. -/
theorem cor_normalized_frenet_formulas {γ : ℝ → DualSpace 3} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (hnorm : IsNormalizedDualCurveOn γ I) (hs : s ∈ I)
    (hκα : 0 < frenetCurvature (realPartCurve γ) s)
    (hκβ : 0 < frenetCurvature (dualPartCurve γ) s) :
    dualTangent γ s =
        dualVec (curveTangent (realPartCurve γ) s) (curveTangent (dualPartCurve γ) s) ∧
      dualNormal γ s =
        dualVec (principalNormal (realPartCurve γ) s)
          ((frenetCurvature (dualPartCurve γ) s / frenetCurvature (realPartCurve γ) s) •
            (principalNormal (dualPartCurve γ) s -
              ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫ •
                principalNormal (realPartCurve γ) s)) ∧
      dualBinormal γ s =
        dualVec (curveBinormal (realPartCurve γ) s)
          ((frenetCurvature (realPartCurve γ) s)⁻¹ •
            (frenetCurvature (dualPartCurve γ) s •
                cross3 (curveTangent (realPartCurve γ) s) (principalNormal (dualPartCurve γ) s) +
              frenetCurvature (realPartCurve γ) s •
                cross3 (curveTangent (dualPartCurve γ) s) (principalNormal (realPartCurve γ) s) -
              (frenetCurvature (dualPartCurve γ) s *
                  ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫) •
                curveBinormal (realPartCurve γ) s)) ∧
      dualCurvature γ s =
        TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
          TrivSqZeroExt.inr
            (frenetCurvature (dualPartCurve γ) s *
              ⟪principalNormal (realPartCurve γ) s, principalNormal (dualPartCurve γ) s⟫) ∧
      dualTorsion γ s =
        TrivSqZeroExt.inl (frenetTorsion (realPartCurve γ) s) +
          TrivSqZeroExt.inr
            ((frenetCurvature (realPartCurve γ) s)⁻¹ *
              ⟪(frenetCurvature (realPartCurve γ) s ^ 2 - frenetCurvature (dualPartCurve γ) s ^ 2) •
                  curveTangent (dualPartCurve γ) s +
                (frenetCurvature (realPartCurve γ) s *
                    deriv (fun u ↦ frenetCurvature (dualPartCurve γ) u /
                      frenetCurvature (realPartCurve γ) u) s) •
                  principalNormal (dualPartCurve γ) s +
                (frenetCurvature (dualPartCurve γ) s * frenetTorsion (dualPartCurve γ) s) •
                  curveBinormal (dualPartCurve γ) s,
                curveBinormal (realPartCurve γ) s⟫ -
              frenetTorsion (realPartCurve γ) s / frenetCurvature (realPartCurve γ) s *
                frenetCurvature (dualPartCurve γ) s *
                ⟪principalNormal (dualPartCurve γ) s, principalNormal (realPartCurve γ) s⟫) := by
  have hγ2 : ContDiffOn ℝ 2 γ I := hγ.of_le (by norm_num)
  refine ⟨normalized_dualTangent_eq hI hnorm hs, normalized_dualNormal_eq hI hγ2 hnorm hs hκα,
    normalized_dualBinormal_eq hI hγ2 hnorm hs hκα,
    normalized_dualCurvature_eq hI hγ2 hnorm hs hκα, ?_⟩
  exact normalized_dualTorsion_eq hI hγ hnorm hs hκα hκβ


end Papers.arxiv_2411_19494
