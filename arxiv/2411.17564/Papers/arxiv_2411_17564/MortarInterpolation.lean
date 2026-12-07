module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.BrokenMortarGreen

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Tangential `C^{1,1}` Linear Interpolation Estimates Along a Zero-Measure Interface

This module formalizes Lemma 11 (`\label{lem:interp_error_gamma}`) and the accompanying
`1 / 30` sharp integral remark of Appendix B (`main.tex:1274–1319`) of `arXiv:2411.17564v2`
under standard Lean axioms:

1. **1D `C^{1,1}` linear Lagrange interpolation remainder along `Γ`**:
   `mortar_c11_linear_interp_remainder`.
2. **Lemma 11 (`\label{lem:interp_error_gamma}`)**: nodal quadrature error bound
   `lem_interp_error_gamma_est1` (`1 / 64`), sharp exact-bubble integral bound
   `lem_interp_error_gamma_est2_sharp_thirty` (`1 / 30`, `main.tex:1319`), and literal bound
   `lem_interp_error_gamma_est2` (`1 / 16`).

## Main declarations

* `Papers.«arxiv-2411.17564».mortar_c11_linear_interp_remainder`.
* `Papers.«arxiv-2411.17564».lem_interp_error_gamma_est1`,
  `lem_interp_error_gamma_est2_sharp_thirty`, `lem_interp_error_gamma_est2`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Appendix B
  (`\label{lem:interp_error_gamma}`, `\eqref{lem:interp_error_gamma_est1}`,
  `\eqref{lem:interp_error_gamma_est2}`, and `1 / 30` remark at `main.tex:1319`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section MortarInterpolationErrorGamma

private lemma point_mem_Ω_of_Ioo {M : MortarInterfaceMesh} {s : ℝ}
    (hs0 : 0 < s) (hsL : s < M.L) : M.x₀ + s • M.t_Γ ∈ M.Ω := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  apply M.openSegment_subset; rw [openSegment_eq_image']
  refine ⟨s * M.L⁻¹, ⟨mul_pos hs0 (inv_pos.mpr hL), (mul_inv_lt_iff₀ hL).mpr (by simpa using hsL)⟩,
    ?_⟩
  rw [M.t_Γ_def, smul_smul, mul_comm]

private lemma exists_simplex_covering_point_in_Ω {M : MortarInterfaceMesh} {p : Euc[2]}
    (hpΩ : p ∈ M.Ω) :
    ∃ S : MeshSimplex[2], interior S.closedInterior ⊆ M.Ω ∧ p ∈ interior S.closedInterior := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp M.isOpen p hpΩ
  let e0 : Euc[2] := EuclideanSpace.single 0 1
  let e1 : Euc[2] := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he10 : ⟪e1, e0⟫ = 0 := by simp [e0, e1, PiLp.inner_apply]
  let S := bandCapTriangle he1 he0 he10 (p - (r / 4) • e0 - (r / 4) • e1)
    (by positivity : 0 < r / 2) (1 / 2) 1 one_ne_zero (by positivity : 0 < 3 * r / 4)
  have hS_sub : S.closedInterior ⊆ M.Ω := by
    refine Subset.trans ?_ hr_sub
    rw [← S.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_ball p r)
    rintro _ ⟨i, rfl⟩; rw [Metric.mem_ball, dist_eq_norm]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · dsimp only [S]; rw [bandCapTriangle_points_zero,
        show p - (r / 4) • e0 - (r / 4) • e1 - p = (-1 * (r / 4)) • e0 - (r / 4) • e1 by module]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, he0, he1, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by linarith), abs_of_pos (by positivity)]; linarith
    · dsimp only [S]; rw [bandCapTriangle_points_one,
        show p - (r / 4) • e0 - (r / 4) • e1 + (r / 2) • e0 - p =
          (r / 4) • e0 - (r / 4) • e1 by module]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, he0, he1, Real.norm_of_nonneg (by positivity)]; linarith
    · dsimp only [S]; rw [bandCapTriangle_points_two,
        show p - (r / 4) • e0 - (r / 4) • e1 + (1 / 2 * (r / 2)) • e0 +
          (1 * (3 * r / 4)) • e1 - p = (r / 2) • e1 by module,
        norm_smul, he1, Real.norm_of_nonneg (by positivity)]; linarith
  refine ⟨S, interior_subset.trans hS_sub, ?_⟩
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hp_comb : Finset.univ.affineCombination ℝ S.points w = p := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    dsimp only [w, S]
    rw [bandCapTriangle_points_zero, bandCapTriangle_points_one, bandCapTriangle_points_two]
    module
  let U_pos : Set Euc[2] := ⋂ i : Fin 3, {y | 0 < FiniteElement.barycentricCoord S i y}
  refine mem_interior.mpr ⟨U_pos, fun y hy ↦
    (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg S y).mpr fun i ↦
      (mem_iInter.mp hy i).le,
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      (FiniteElement.barycentricCoord S i).continuous_of_finiteDimensional,
    mem_iInter.mpr fun i ↦ by
      change 0 < FiniteElement.barycentricCoord S i p
      rw [← hp_comb, Finset.univ.map_affineCombination _ _ hw_sum,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      simp [w, FiniteElement.barycentricCoord_apply_vertex]⟩

private lemma hasDerivAt_mortarLipschitzRep_along_gamma (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    {s : ℝ} (hs0 : 0 < s) (hsL : s < M.L) :
    HasDerivAt (fun r : ℝ ↦ mortarLipschitzRep M u u₀ hu (M.x₀ + r • M.t_Γ))
      ⟪mortarInterfaceGrad M u s, M.t_Γ⟫ s := by
  let x := M.x₀ + s • M.t_Γ
  have hxΩ : x ∈ M.Ω := point_mem_Ω_of_Ioo hs0 hsL
  obtain ⟨S, hS_int, hx_int⟩ := exists_simplex_covering_point_in_Ω hxΩ
  have hS_cell := FiniteElement.hasFDerivAt_w2InfRep_of_mem_interior S (cellW2Inf hS_int u) hx_int
  have hpath : HasDerivAt (fun r : ℝ ↦ M.x₀ + r • M.t_Γ) M.t_Γ s := by
    have hp := ((hasDerivAt_id s).smul_const M.t_Γ).const_add M.x₀
    refine (hp.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
    · exact one_smul ℝ M.t_Γ
    · rfl
  have hd_S : HasDerivAt (fun r : ℝ ↦ FiniteElement.w2InfRep S (cellW2Inf hS_int u)
      (M.x₀ + r • M.t_Γ)) ⟪FiniteElement.w2InfGradRep S (cellW2Inf hS_int u) x, M.t_Γ⟫ s := by
    have hcomp := hS_cell.comp_hasDerivAt s hpath
    exact hcomp.congr_deriv (innerSL_apply_apply ℝ _ _)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hev :
      (fun r : ℝ ↦ FiniteElement.w2InfRep S (cellW2Inf hS_int u) (M.x₀ + r • M.t_Γ)) =ᶠ[𝓝 s]
      fun r : ℝ ↦ mortarLipschitzRep M u u₀ hu (M.x₀ + r • M.t_Γ) := by
    filter_upwards [Metric.ball_mem_nhds s hδ_pos] with r hr
    have hr_S : M.x₀ + r • M.t_Γ ∈ S.closedInterior := interior_subset <| hδ_ball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show (M.x₀ + r • M.t_Γ) - x = (r - s) • M.t_Γ by dsimp only [x]; module,
        norm_smul, M.norm_t_Γ, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
      exact hr
    exact w2InfRep_cellW2Inf_eq_on_closedInterior M u u₀ hu hS_int hr_S
  have hgrad_eq :
      FiniteElement.w2InfGradRep S (cellW2Inf hS_int u) x = mortarInterfaceGrad M u s := by
    have hs_in :
        s ∈ ⋃ k : Fin (M.N + 1), Set.Icc (M.nodeParam k.castSucc) (M.nodeParam k.succ) :=
      (mortar_iUnion_node_subsegments M).subset ⟨hs0.le, hsL.le⟩
    rcases mem_iUnion.mp hs_in with ⟨k, hk⟩
    rw [mortarInterfaceGrad_eq_on_subsegment M u k hk]
    exact (w2InfGradRep_cellW2Inf_eq_of_mem_Ω M u _ hS_int
      ((mortar_node_subsegment_mem_closedInterior M k).2.2.2 s hk) (interior_subset hx_int)
      hxΩ).symm
  rw [← hgrad_eq]
  exact hd_S.congr_of_eventuallyEq hev.symm

/-- **1D `C^{1,1}` linear Lagrange interpolation remainder bound**: on any subinterval
`[sa, sc] ⊆ [0, M.L]` (`sa < sc`), the pointwise error between `u` and its linear interpolant on
`[sa, sc]` satisfies `|u(s) - interp(s)| ≤ (1 / 2) * tangSecondDerivInfGamma M u * (s - sa) *
(sc - s)` for every `s ∈ [sa, sc]`. -/
theorem mortar_c11_linear_interp_remainder (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    {sa sc : ℝ} (hsa0 : 0 ≤ sa) (hsac : sa < sc) (hscL : sc ≤ M.L) {s : ℝ}
    (hs : s ∈ Set.Icc sa sc) :
    let g : ℝ → ℝ := fun r ↦ mortarLipschitzRep M u u₀ hu (M.x₀ + r • M.t_Γ)
    let θ := (s - sa) / (sc - sa)
    |g s - ((1 - θ) * g sa + θ * g sc)| ≤
      (1 / 2) * tangSecondDerivInfGamma M u * (s - sa) * (sc - s) := by
  intro g θ
  rcases eq_or_lt_of_le hs.1 with rfl | hlt_left
  · have hθ0 : θ = 0 := by simp [θ]
    simp [hθ0]
  rcases eq_or_lt_of_le hs.2 with rfl | hlt_right
  · have hθ1 : θ = 1 := by
      dsimp only [θ]; rw [div_self (sub_pos.mpr hsac).ne']
    simp [hθ1]
  have hlen : 0 < sc - sa := sub_pos.mpr hsac
  let g' : ℝ → ℝ := fun r ↦ ⟪mortarInterfaceGrad M u r, M.t_Γ⟫
  let G2 := tangSecondDerivInfGamma M u
  have hg_cont : Continuous g :=
    (continuous_mortarLipschitzRep M u u₀ hu).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg'_cont : ContinuousOn g' (Set.Icc 0 M.L) :=
    (continuousOn_mortarInterfaceGrad M u).inner continuousOn_const
  have hFTC : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ M.L →
      ∫ r in a..b, g' r = g b - g a := by
    intro a b ha0 hab hbL
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
      (fun r hr ↦ hasDerivAt_mortarLipschitzRep_along_gamma M u u₀ hu
        (lt_of_le_of_lt ha0 hr.1) (lt_of_lt_of_le hr.2 hbL))
      ((hg'_cont.mono (Set.Icc_subset_Icc ha0 hbL)).intervalIntegrable_of_Icc hab.le)
      (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hI1 : ∫ r in sa..s, g' r = g s - g sa := hFTC hsa0 hlt_left (hs.2.trans hscL)
  have hI2 : ∫ r in s..sc, g' r = g sc - g s := hFTC (hsa0.trans hs.1) hlt_right hscL
  have hdecomp : g s - ((1 - θ) * g sa + θ * g sc) =
      ((s - sa) * (sc - s) / (sc - sa)) *
        ((∫ r in sa..s, g' r) / (s - sa) - (∫ r in s..sc, g' r) / (sc - s)) := by
    have h1 : s - sa ≠ 0 := (sub_pos.mpr hlt_left).ne'
    have h2 : sc - s ≠ 0 := (sub_pos.mpr hlt_right).ne'
    have h3 : sc - sa ≠ 0 := hlen.ne'
    rw [hI1, hI2]
    dsimp only [θ]
    field_simp [h1, h2, h3]
    ring
  have hint_left : IntervalIntegrable (fun _ : ℝ ↦ g' s) volume sa s := intervalIntegrable_const
  have hint_right : IntervalIntegrable (fun _ : ℝ ↦ g' s) volume s sc := intervalIntegrable_const
  have hint1 : IntervalIntegrable g' volume sa s :=
    (hg'_cont.mono (Set.Icc_subset_Icc hsa0 (hs.2.trans hscL))).intervalIntegrable_of_Icc
      hlt_left.le
  have hint2 : IntervalIntegrable g' volume s sc :=
    (hg'_cont.mono (Set.Icc_subset_Icc (hsa0.trans hs.1) hscL)).intervalIntegrable_of_Icc
      hlt_right.le
  have hdiff_int1 : |∫ r in sa..s, (g' r - g' s)| ≤ G2 * (s - sa) ^ 2 / 2 := by
    have hbound1 : ∀ r ∈ Set.Icc sa s, ‖g' r - g' s‖ ≤ G2 * (s - r) := fun r hr ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_tangGrad_sub_le_tangSecondDerivInfGamma M u
        ⟨hsa0.trans hs.1, hs.2.trans hscL⟩
        ⟨hsa0.trans hr.1, hr.2.trans (hs.2.trans hscL)⟩).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    have hlin : IntervalIntegrable (fun r ↦ G2 * (s - r)) volume sa s :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable sa s
    calc |∫ r in sa..s, (g' r - g' s)|
        ≤ ∫ r in sa..s, ‖g' r - g' s‖ := by
          rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hlt_left.le
      _ ≤ ∫ r in sa..s, G2 * (s - r) :=
          intervalIntegral.integral_mono_on hlt_left.le (hint1.sub hint_left).norm hlin hbound1
      _ = G2 * (s - sa) ^ 2 / 2 := by
          have hd : ∀ r ∈ Set.uIcc sa s,
              HasDerivAt (fun x ↦ -(G2 / 2) * (s - x) ^ 2) (G2 * (s - r)) r := fun r _ ↦ by
            have h1 := ((hasDerivAt_id r).const_sub s).pow 2
            have h2 := h1.const_mul (-(G2 / 2))
            refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
            · simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
            · rfl
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin]
          ring
  have hdiff_int2 : |∫ r in s..sc, (g' r - g' s)| ≤ G2 * (sc - s) ^ 2 / 2 := by
    have hbound2 : ∀ r ∈ Set.Icc s sc, ‖g' r - g' s‖ ≤ G2 * (r - s) := fun r hr ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_tangGrad_sub_le_tangSecondDerivInfGamma M u
        ⟨hsa0.trans hs.1, hs.2.trans hscL⟩
        ⟨hsa0.trans (hs.1.trans hr.1), hr.2.trans hscL⟩).trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    have hlin : IntervalIntegrable (fun r ↦ G2 * (r - s)) volume s sc :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable s sc
    calc |∫ r in s..sc, (g' r - g' s)|
        ≤ ∫ r in s..sc, ‖g' r - g' s‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hlt_right.le
      _ ≤ ∫ r in s..sc, G2 * (r - s) :=
          intervalIntegral.integral_mono_on hlt_right.le (hint2.sub hint_right).norm hlin hbound2
      _ = G2 * (sc - s) ^ 2 / 2 := by
          have hd : ∀ r ∈ Set.uIcc s sc,
              HasDerivAt (fun x ↦ (G2 / 2) * (x - s) ^ 2) (G2 * (r - s)) r := fun r _ ↦ by
            have h1 := ((hasDerivAt_id r).sub_const s).pow 2
            have h2 := h1.const_mul (G2 / 2)
            refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
            · simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
            · rfl
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin]
          ring
  have havg1 : |(∫ r in sa..s, g' r) / (s - sa) - g' s| ≤ G2 * (s - sa) / 2 := by
    have hsub : (∫ r in sa..s, g' r) / (s - sa) - g' s =
        (∫ r in sa..s, (g' r - g' s)) / (s - sa) := by
      rw [intervalIntegral.integral_sub hint1 hint_left, intervalIntegral.integral_const,
        smul_eq_mul]
      field_simp [(sub_pos.mpr hlt_left).ne']
    rw [hsub, abs_div, abs_of_pos (sub_pos.mpr hlt_left), div_le_iff₀ (sub_pos.mpr hlt_left)]
    exact hdiff_int1.trans_eq (by ring)
  have havg2 : |(∫ r in s..sc, g' r) / (sc - s) - g' s| ≤ G2 * (sc - s) / 2 := by
    have hsub : (∫ r in s..sc, g' r) / (sc - s) - g' s =
        (∫ r in s..sc, (g' r - g' s)) / (sc - s) := by
      rw [intervalIntegral.integral_sub hint2 hint_right, intervalIntegral.integral_const,
        smul_eq_mul]
      field_simp [(sub_pos.mpr hlt_right).ne']
    rw [hsub, abs_div, abs_of_pos (sub_pos.mpr hlt_right), div_le_iff₀ (sub_pos.mpr hlt_right)]
    exact hdiff_int2.trans_eq (by ring)
  have hdiff_avg : |(∫ r in sa..s, g' r) / (s - sa) - (∫ r in s..sc, g' r) / (sc - s)| ≤
      (1 / 2) * G2 * (sc - sa) := by
    calc |(∫ r in sa..s, g' r) / (s - sa) - (∫ r in s..sc, g' r) / (sc - s)|
        = |((∫ r in sa..s, g' r) / (s - sa) - g' s) -
            ((∫ r in s..sc, g' r) / (sc - s) - g' s)| := by congr 1; ring
      _ ≤ |(∫ r in sa..s, g' r) / (s - sa) - g' s| +
            |(∫ r in s..sc, g' r) / (sc - s) - g' s| := abs_sub _ _
      _ ≤ G2 * (s - sa) / 2 + G2 * (sc - s) / 2 := add_le_add havg1 havg2
      _ = (1 / 2) * G2 * (sc - sa) := by ring
  have hfac_nn : 0 ≤ (s - sa) * (sc - s) / (sc - sa) := by positivity
  rw [hdecomp, abs_mul, abs_of_nonneg hfac_nn]
  calc ((s - sa) * (sc - s) / (sc - sa)) *
          |(∫ r in sa..s, g' r) / (s - sa) - (∫ r in s..sc, g' r) / (sc - s)|
      ≤ ((s - sa) * (sc - s) / (sc - sa)) * ((1 / 2) * G2 * (sc - sa)) :=
        mul_le_mul_of_nonneg_left hdiff_avg hfac_nn
    _ = (1 / 2) * G2 * (s - sa) * (sc - s) := by field_simp [hlen.ne']

/-- Helper for `lem_interp_error_gamma_est1`: at every interior staggered node `x_i`, the pointwise
interpolation error jump satisfies
`|[u - Π_h u]_{x_i}| ≤ (1 / 8) * M.h^2 * tangSecondDerivInfGamma M u`. -/
private lemma abs_interp_jump_at_node_le (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (i : Fin M.N) :
    |mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i)| ≤
      (1 / 8) * M.h ^ 2 * tangSecondDerivInfGamma M u := by
  let g := mortarLipschitzRep M u u₀ hu
  let idxL : Fin (M.N + 2) := i.castSucc.castSucc
  let idxM : Fin (M.N + 2) := M.intNodeIdx i
  let idxR : Fin (M.N + 2) := i.succ.succ
  have hleft_eq : M.x₀ + (((i.castSucc : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node idxL := by
    dsimp only [idxL]; rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul]
    simp only [Fin.val_castSucc]
  have mid_eq : M.x₀ + (((i.succ : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node idxM := by
    dsimp only [idxM]
    rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul, M.val_intNodeIdx, Fin.val_succ]
  have hright_eq : M.x₀ + (((i.succ.succ : ℕ) : ℝ) * (M.h / 2) * (dist M.x₀ M.x_end)⁻¹) •
      (M.x_end - M.x₀) = M.node idxR := by
    dsimp only [idxR]; rw [M.node_def, M.nodeParam_def, M.t_Γ_def, M.L_def, smul_smul]
  have hlt_LR : idxL < idxR := by change i.1 < i.1 + 2; omega
  have hh2 : 0 < M.h / 2 := half_pos M.h_pos
  have hsa0 : 0 ≤ M.nodeParam idxL := mul_nonneg (Nat.cast_nonneg _) hh2.le
  have hscL : M.nodeParam idxR ≤ M.L := by
    rw [M.nodeParam_def, M.L_def, M.L_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ idxR.2) hh2.le
  have hsm_Icc : M.nodeParam idxM ∈ Set.Icc (M.nodeParam idxL) (M.nodeParam idxR) := by
    rw [M.nodeParam_def, M.nodeParam_def, M.nodeParam_def]
    dsimp only [idxL, idxM, idxR]
    rw [M.val_intNodeIdx]
    simp only [Fin.val_castSucc, Fin.val_succ]
    constructor <;> apply mul_le_mul_of_nonneg_right _ hh2.le <;> exact_mod_cast (by omega)
  have hsm_sub1 : M.nodeParam idxM - M.nodeParam idxL = M.h / 2 := by
    rw [M.nodeParam_def, M.nodeParam_def]
    dsimp only [idxL, idxM]
    rw [M.val_intNodeIdx]
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hsm_sub2 : M.nodeParam idxR - M.nodeParam idxM = M.h / 2 := by
    rw [M.nodeParam_def, M.nodeParam_def]
    dsimp only [idxM, idxR]
    rw [M.val_intNodeIdx]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hθ_eq : (M.nodeParam idxM - M.nodeParam idxL) /
      (M.nodeParam idxR - M.nodeParam idxL) = 1 / 2 := by
    have hden : M.nodeParam idxR - M.nodeParam idxL = M.h := by linarith
    rw [hsm_sub1, hden]; field_simp [M.h_pos.ne']
  have hlt_param : M.nodeParam idxL < M.nodeParam idxR :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hlt_LR) hh2
  have hrem := mortar_c11_linear_interp_remainder M u u₀ hu hsa0 hlt_param hscL hsm_Icc
  dsimp only at hrem
  rw [hsm_sub1, hsm_sub2] at hrem
  have hden : M.nodeParam idxR - M.nodeParam idxL = M.h := by linarith
  have hθ_half : (M.h / 2) / (M.nodeParam idxR - M.nodeParam idxL) = 1 / 2 := by
    rw [hden]; field_simp [M.h_pos.ne']
  rw [hθ_half] at hrem
  have hrem' : |g (M.node idxM) - ((1 - (1 / 2 : ℝ)) * g (M.node idxL) +
      (1 / 2 : ℝ) * g (M.node idxR))| ≤
      (1 / 8) * M.h ^ 2 * tangSecondDerivInfGamma M u := by
    have hrhs : (1 / 2) * tangSecondDerivInfGamma M u * (M.h / 2) * (M.h / 2) =
        (1 / 8) * M.h ^ 2 * tangSecondDerivInfGamma M u := by ring
    simpa only [← M.node_def, hrhs] using hrem
  rw [mortarErrorJumpAtNode_eq_neg_jumpAtNode, abs_neg, BrokenMortarP1Space.jumpAtNode_def,
    brokenNodalInterp_minus_coe, brokenNodalInterp_plus_coe]
  rcases M.staggered_nodes i with ⟨⟨Tm, hTm, km, hkm⟩, ⟨bp, hbp, hface⟩⟩ |
      ⟨⟨Tp, hTp, kp, hkp⟩, ⟨bm, hbm, hface⟩⟩
  · rw [mid_eq] at hkm; rw [hleft_eq, hright_eq] at hface
    have hm_val : (globalLagrangeP1FE M.hmesh_minus g) (M.node idxM) = g (M.node idxM) := by
      rw [← hkm, globalLagrangeP1FE_vertex M.hmesh_minus g hTm km]
    have hp_T : bp.1 ∈ M.mesh_plus :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hbp).1).1
    have hp_val : (globalLagrangeP1FE M.hmesh_plus g) (M.node idxM) =
        (1 - (1 / 2 : ℝ)) * g (M.node idxL) + (1 / 2 : ℝ) * g (M.node idxR) := by
      have hlin := globalLagrangeP1FE_on_intFacet_edge M.hmesh_plus hp_T hlt_LR hface g hsm_Icc
      dsimp only at hlin
      rw [← M.node_def, hθ_eq] at hlin
      exact hlin
    rw [hm_val, hp_val]
    exact hrem'
  · rw [mid_eq] at hkp; rw [hleft_eq, hright_eq] at hface
    have hp_val : (globalLagrangeP1FE M.hmesh_plus g) (M.node idxM) = g (M.node idxM) := by
      rw [← hkp, globalLagrangeP1FE_vertex M.hmesh_plus g hTp kp]
    have hm_T : bm.1 ∈ M.mesh_minus :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hbm).1).1
    have hm_val : (globalLagrangeP1FE M.hmesh_minus g) (M.node idxM) =
        (1 - (1 / 2 : ℝ)) * g (M.node idxL) + (1 / 2 : ℝ) * g (M.node idxR) := by
      have hlin := globalLagrangeP1FE_on_intFacet_edge M.hmesh_minus hm_T hlt_LR hface g hsm_Icc
      dsimp only at hlin
      rw [← M.node_def, hθ_eq] at hlin
      exact hlin
    rw [hm_val, hp_val, abs_sub_comm]
    exact hrem'

/-- **Lemma 11, first estimate (`\eqref{lem:interp_error_gamma_est1}`, `main.tex:1279`)**:
`(M.h / 2) * ∑ i : Fin M.N, [u - Π_h u]_{x_i}^2 ≤ (1 / 64) * M.L * M.h^4 * ‖∇_t^2 u‖_{L^∞(Γ)}^2`.
Note `M.h / 2 * M.N ≤ M.L` holds rigorously with `M.L = (M.N + 1) * (M.h / 2)`. -/
theorem lem_interp_error_gamma_est1 (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1) :
    (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2 ≤
      (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  have hh2 : 0 ≤ M.h / 2 := (half_pos M.h_pos).le
  let G2 := tangSecondDerivInfGamma M u
  have hG2_nn : 0 ≤ G2 := tangSecondDerivInfGamma_nonneg M u
  have hpt (i : Fin M.N) :
      mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2 ≤
        (1 / 64) * M.h ^ 4 * G2 ^ 2 := by
    have h1 := abs_interp_jump_at_node_le M u u₀ hu i
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    ring
  have hsum : ∑ i : Fin M.N,
      mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2 ≤
      (M.N : ℝ) * ((1 / 64) * M.h ^ 4 * G2 ^ 2) := by
    calc ∑ i : Fin M.N,
          mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2
        ≤ ∑ _i : Fin M.N, ((1 / 64) * M.h ^ 4 * G2 ^ 2) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (M.N : ℝ) * ((1 / 64) * M.h ^ 4 * G2 ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hNL : (M.N : ℝ) * (M.h / 2) ≤ M.L := by
    rw [M.L_def, M.L_eq]
    have hN1 : (M.N : ℝ) ≤ ((M.N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M.N
    exact mul_le_mul_of_nonneg_right hN1 hh2
  calc (M.h / 2) * ∑ i : Fin M.N,
        mortarErrorJumpAtNode M u u₀ hu (brokenNodalInterp M u u₀ hu) (M.intNodeIdx i) ^ 2
      ≤ (M.h / 2) * ((M.N : ℝ) * ((1 / 64) * M.h ^ 4 * G2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hh2
    _ = ((M.N : ℝ) * (M.h / 2)) * ((1 / 64) * M.h ^ 4 * G2 ^ 2) := by ring
    _ ≤ M.L * ((1 / 64) * M.h ^ 4 * G2 ^ 2) :=
        mul_le_mul_of_nonneg_right hNL (by positivity)
    _ = (1 / 64) * M.L * M.h ^ 4 * G2 ^ 2 := by ring

private lemma exact_integral_quad_bubble_sq (a b : ℝ) (hab : a ≤ b) :
    ∫ s in a..b, ((s - a) * (b - s)) ^ 2 = (b - a) ^ 5 / 30 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hchg := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (fun s ↦ ((s - a) * (b - s)) ^ 2) (sub_pos.mpr hlt).ne' a
    have hcongr : ∫ t in (0 : ℝ)..1, ((((b - a) * t + a) - a) * (b - ((b - a) * t + a))) ^ 2 =
        (b - a) ^ 4 * ∫ t in (0 : ℝ)..1, (t ^ 2 - 2 * t ^ 3 + t ^ 4) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    let F (x : ℝ) : ℝ := x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (t ^ 2 - 2 * t ^ 3 + t ^ 4) t := fun t _ ↦ by
      have hd1 := (hasDerivAt_pow 3 t).div_const 3
      have hd2 := (hasDerivAt_pow 4 t).div_const 2
      have hd3 := (hasDerivAt_pow 5 t).div_const 5
      convert (hd1.sub hd2).add hd3 using 1; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    have hF : F 1 - F 0 = (1 : ℝ) / 30 := by dsimp only [F]; norm_num
    rw [mul_zero, zero_add, mul_one, show b - a + a = b by ring, hcongr, heval, hF,
      smul_eq_mul] at hchg
    have hmul := congrArg ((b - a) * ·) hchg
    have hinv : (b - a) * ((b - a)⁻¹ * ∫ x in a..b, ((x - a) * (b - x)) ^ 2) =
        ∫ x in a..b, ((x - a) * (b - x)) ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hlt).ne', one_mul]
    rw [hinv] at hmul
    linarith

private lemma side_interp_error_sq_integral_bound (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]} (hmesh : IsConformingSimplicialMesh U mesh)
    (hcov_int : (⋃ b ∈ mortarIntFacets U mesh M.gamma,
      FiniteElement.simplexFace b.1 b.2) = M.gamma)
    (hedges_int : ∀ b ∈ mortarIntFacets U mesh M.gamma,
      ∃ a c : Fin (M.N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
        FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c))
    (g_fe : FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1)
    (hg_fe : g_fe = globalLagrangeP1FE hmesh (mortarLipschitzRep M u u₀ hu)) :
    (∫ s in (0 : ℝ)..M.L,
      (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - g_fe (M.x₀ + s • M.t_Γ)) ^ 2 ≤
      (1 / 120) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) ∧
    (∫ s in (0 : ℝ)..M.L,
      (mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - g_fe (M.x₀ + s • M.t_Γ)) ^ 2 ≤
      (1 / 64) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2) := by
  let g := mortarLipschitzRep M u u₀ hu
  let G2 := tangSecondDerivInfGamma M u
  have hG2_nn : 0 ≤ G2 := tangSecondDerivInfGamma_nonneg M u
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hpath : Continuous (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) := by fun_prop
  have hmaps_side : Set.MapsTo (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) (Set.Icc 0 M.L) (closure U) := by
    intro s hs
    have hx : M.x₀ + s • M.t_Γ ∈ M.gamma := by rw [M.gamma_eq_image_Icc]; exact ⟨s, hs, rfl⟩
    rcases mem_iUnion₂.mp (hcov_int.symm ▸ hx) with ⟨b, hb, hxb⟩
    exact hmesh.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hxb).1
  let ψ (x : Euc[2]) : ℝ := (g x - g_fe x) ^ 2
  have hψ_cont : ContinuousOn ψ M.gamma := by
    have hg_c : ContinuousOn g M.gamma := (continuous_mortarLipschitzRep M u u₀ hu).continuousOn
    have hfe_c : ContinuousOn (g_fe : Euc[2] → ℝ) M.gamma := by
      refine g_fe.continuousOn_closure.mono fun x hx ↦ ?_
      rcases mem_iUnion₂.mp (hcov_int.symm ▸ hx) with ⟨b, hb, hxb⟩
      exact hmesh.closedInterior_subset_closure
        ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
        (FiniteElement.mem_simplexFace_iff.mp hxb).1
    exact (hg_c.sub hfe_c).pow 2
  have hint_union : IntegrableOn ψ
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) μHE[2 - 1] := by
    rw [integrableOn_finset_iUnion]
    intro b hb
    have : IsFiniteMeasure ((μHE[2 - 1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
      ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2]⟩
    have hc : ContinuousOn ψ (FiniteElement.simplexFace b.1 b.2) :=
      hψ_cont.mono (mem_mortarIntFacets_iff.mp hb).2
    obtain ⟨C, hC⟩ := (FiniteElement.isCompact_simplexFace b.1 b.2).exists_bound_of_continuousOn hc
    exact MeasureTheory.Integrable.of_bound
      (hc.aestronglyMeasurable (FiniteElement.measurableSet_simplexFace b.1 b.2)) C
      ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace b.1 b.2)).mpr (.of_forall hC))
  have hsplit : (∫ s in (0 : ℝ)..M.L,
      (g (M.x₀ + s • M.t_Γ) - g_fe (M.x₀ + s • M.t_Γ)) ^ 2) =
      ∑ b ∈ mortarIntFacets U mesh M.gamma,
        ∫ x in FiniteElement.simplexFace b.1 b.2, ψ x ∂μHE[2 - 1] := by
    change (∫ s in (0 : ℝ)..M.L, ψ (M.x₀ + s • M.t_Γ)) = _
    rw [← setIntegral_segment_hausdorff_eq_intervalIntegral M hL0, ← M.gamma_eq_image_Icc]
    have hbi := TauCeti.MeasureTheory.integral_biUnion_finset₀ (mortarIntFacets U mesh M.gamma)
      (fun b₁ hb₁ b₂ hb₂ hne ↦ hmesh.toConformingMesh.aeDisjoint_boundaryMeshFacets
        (mem_mortarIntFacets_iff.mp hb₁).1 (mem_mortarIntFacets_iff.mp hb₂).1 hne)
      (fun b _ ↦ (FiniteElement.measurableSet_simplexFace b.1 b.2).nullMeasurableSet)
      hint_union
    rwa [hcov_int] at hbi
  have hface_est (b : MeshSimplex[2] × Fin 3) (hb : b ∈ mortarIntFacets U mesh M.gamma) :
      ∃ a c : Fin (M.N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
        FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c) ∧
        (∫ x in FiniteElement.simplexFace b.1 b.2, ψ x ∂μHE[2 - 1] ≤
          (1 / 120) * (M.nodeParam c - M.nodeParam a) * M.h ^ 4 * G2 ^ 2) := by
    rcases hedges_int b hb with ⟨a, c, hac, hc_le, hface⟩
    have hb_T : b.1 ∈ mesh :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1
    have hh2 : 0 < M.h / 2 := half_pos M.h_pos
    have hsa0 : 0 ≤ M.nodeParam a := mul_nonneg (Nat.cast_nonneg _) hh2.le
    have hsac : M.nodeParam a < M.nodeParam c :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hac) hh2
    have hscL : M.nodeParam c ≤ M.L := by
      rw [M.nodeParam_def, M.L_def, M.L_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ c.2) hh2.le
    have hlen_le : M.nodeParam c - M.nodeParam a ≤ M.h := by
      rw [M.nodeParam_def, M.nodeParam_def]
      have hdiff : (c : ℝ) - (a : ℝ) ≤ 2 := by
        have hnat : (c : ℝ) ≤ (a : ℝ) + 2 := by exact_mod_cast hc_le
        linarith
      nlinarith
    refine ⟨a, c, hac, hc_le, hface, ?_⟩
    rw [hface, node_segment_eq_image_Icc M hac.le,
      setIntegral_segment_hausdorff_eq_intervalIntegral M hsac.le]
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (M.nodeParam a) (M.nodeParam c)) :
        ψ (M.x₀ + s • M.t_Γ) ≤
          ((1 / 2) * G2) ^ 2 * ((s - M.nodeParam a) * (M.nodeParam c - s)) ^ 2 := by
      have hg_fe_eq : g_fe (M.x₀ + s • M.t_Γ) =
          (1 - (s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * g (M.node a) +
            ((s - M.nodeParam a) / (M.nodeParam c - M.nodeParam a)) * g (M.node c) := by
        rw [hg_fe]
        exact globalLagrangeP1FE_on_intFacet_edge hmesh hb_T hac hface g hs
      have hrem := mortar_c11_linear_interp_remainder M u u₀ hu hsa0 hsac hscL hs
      have hrem' : |g (M.x₀ + s • M.t_Γ) - g_fe (M.x₀ + s • M.t_Γ)| ≤
          (1 / 2) * G2 * ((s - M.nodeParam a) * (M.nodeParam c - s)) := by
        rw [hg_fe_eq]
        dsimp only [g, G2]
        rw [M.node_def, M.node_def]
        exact hrem.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hrem' 2
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    have hint_lhs : IntervalIntegrable (fun s ↦ ψ (M.x₀ + s • M.t_Γ)) volume
        (M.nodeParam a) (M.nodeParam c) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hsac.le]
      exact hψ_cont.comp hpath.continuousOn fun s hs ↦ by
        rw [M.gamma_eq_image_Icc]; exact ⟨s, ⟨hsa0.trans hs.1, hs.2.trans hscL⟩, rfl⟩
    have hint_rhs : IntervalIntegrable (fun s ↦
        ((1 / 2) * G2) ^ 2 * ((s - M.nodeParam a) * (M.nodeParam c - s)) ^ 2) volume
        (M.nodeParam a) (M.nodeParam c) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    calc ∫ s in M.nodeParam a..M.nodeParam c, ψ (M.x₀ + s • M.t_Γ)
        ≤ ∫ s in M.nodeParam a..M.nodeParam c,
            ((1 / 2) * G2) ^ 2 * ((s - M.nodeParam a) * (M.nodeParam c - s)) ^ 2 :=
          intervalIntegral.integral_mono_on hsac.le hint_lhs hint_rhs hpt
      _ = ((1 / 2) * G2) ^ 2 * ((M.nodeParam c - M.nodeParam a) ^ 5 / 30) := by
          rw [intervalIntegral.integral_const_mul,
            exact_integral_quad_bubble_sq (M.nodeParam a) (M.nodeParam c) hsac.le]
      _ ≤ ((1 / 2) * G2) ^ 2 * ((M.nodeParam c - M.nodeParam a) * M.h ^ 4 / 30) := by
          have hpow : (M.nodeParam c - M.nodeParam a) ^ 5 =
              (M.nodeParam c - M.nodeParam a) * (M.nodeParam c - M.nodeParam a) ^ 4 := by ring
          have hp4 : (M.nodeParam c - M.nodeParam a) ^ 4 ≤ M.h ^ 4 :=
            pow_le_pow_left₀ (sub_nonneg.mpr hsac.le) hlen_le 4
          have hdiv : (M.nodeParam c - M.nodeParam a) ^ 5 / 30 ≤
              (M.nodeParam c - M.nodeParam a) * M.h ^ 4 / 30 := by
            rw [hpow]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp4 (sub_nonneg.mpr hsac.le)) (by norm_num)
          exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      _ = (1 / 120) * (M.nodeParam c - M.nodeParam a) * M.h ^ 4 * G2 ^ 2 := by ring
  let lenFace (b : MeshSimplex[2] × Fin 3) : ℝ :=
    ∫ _x in FiniteElement.simplexFace b.1 b.2, (1 : ℝ) ∂μHE[2 - 1]
  have hface_len (b : MeshSimplex[2] × Fin 3) (hb : b ∈ mortarIntFacets U mesh M.gamma) :
      ∫ x in FiniteElement.simplexFace b.1 b.2, ψ x ∂μHE[2 - 1] ≤
        ((1 / 120) * M.h ^ 4 * G2 ^ 2) * lenFace b := by
    obtain ⟨a, c, hac, _, hface, hle⟩ := hface_est b hb
    have hsac : M.nodeParam a ≤ M.nodeParam c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hac.le) (half_pos M.h_pos).le
    have hlen_eq : lenFace b = M.nodeParam c - M.nodeParam a := by
      dsimp only [lenFace]
      rw [hface, node_segment_eq_image_Icc M hac.le,
        setIntegral_segment_hausdorff_eq_intervalIntegral M hsac]
      simp
    rw [hlen_eq]
    exact hle.trans_eq (by ring)
  have hint_one : IntegrableOn (fun _ : Euc[2] ↦ (1 : ℝ))
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) μHE[2 - 1] := by
    rw [integrableOn_finset_iUnion]
    intro b _
    have : IsFiniteMeasure ((μHE[2 - 1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
      ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2]⟩
    obtain ⟨C, hC⟩ := (FiniteElement.isCompact_simplexFace b.1 b.2).exists_bound_of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : Euc[2] ↦ (1 : ℝ)) _)
    exact MeasureTheory.Integrable.of_bound
      (continuousOn_const.aestronglyMeasurable (FiniteElement.measurableSet_simplexFace b.1 b.2))
      C ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace b.1 b.2)).mpr (.of_forall hC))
  have hsum_len : ∑ b ∈ mortarIntFacets U mesh M.gamma, lenFace b = M.L := by
    dsimp only [lenFace]
    have hbi := TauCeti.MeasureTheory.integral_biUnion_finset₀ (mortarIntFacets U mesh M.gamma)
      (fun b₁ hb₁ b₂ hb₂ hne ↦ hmesh.toConformingMesh.aeDisjoint_boundaryMeshFacets
        (mem_mortarIntFacets_iff.mp hb₁).1 (mem_mortarIntFacets_iff.mp hb₂).1 hne)
      (fun b _ ↦ (FiniteElement.measurableSet_simplexFace b.1 b.2).nullMeasurableSet)
      hint_one
    rw [← hbi, hcov_int, M.gamma_eq_image_Icc,
      setIntegral_segment_hausdorff_eq_intervalIntegral M hL0]
    simp
  have h120 : ∫ s in (0 : ℝ)..M.L,
      (g (M.x₀ + s • M.t_Γ) - g_fe (M.x₀ + s • M.t_Γ)) ^ 2 ≤
      (1 / 120) * M.L * M.h ^ 4 * G2 ^ 2 := by
    rw [hsplit]
    calc ∑ b ∈ mortarIntFacets U mesh M.gamma,
          ∫ x in FiniteElement.simplexFace b.1 b.2, ψ x ∂μHE[2 - 1]
        ≤ ∑ b ∈ mortarIntFacets U mesh M.gamma,
            ((1 / 120) * M.h ^ 4 * G2 ^ 2) * lenFace b := Finset.sum_le_sum hface_len
      _ = ((1 / 120) * M.h ^ 4 * G2 ^ 2) * ∑ b ∈ mortarIntFacets U mesh M.gamma, lenFace b :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / 120) * M.L * M.h ^ 4 * G2 ^ 2 := by rw [hsum_len]; ring
  exact ⟨h120, h120.trans (by
    have hcoeff : ((1 : ℝ) / 120) ≤ 1 / 64 := by norm_num
    have hnn : 0 ≤ M.L * M.h ^ 4 * G2 ^ 2 := by positivity
    nlinarith)⟩

/-- **Sharp `1 / 30` version of Lemma 11 second estimate (`main.tex:1319`)**: evaluating the
`1D` bubble integral `∫ (s - sa)^2 (sc - s)^2 = (sc - sa)^5 / 30` yields `1 / 30` instead of
`1 / 16`. -/
theorem lem_interp_error_gamma_est2_sharp_thirty (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1) :
    ∫ s in (0 : ℝ)..M.L,
        mortarErrorJumpParam M u u₀ hu (brokenNodalInterp M u u₀ hu) s ^ 2 ≤
      (1 / 30) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  let uI := brokenNodalInterp M u u₀ hu
  have hm := (side_interp_error_sq_integral_bound M u u₀ hu M.hmesh_minus
    (M.gamma_def ▸ M.iUnion_intFacets_minus)
    (fun b hb ↦ by
      simpa only [MortarInterfaceMesh.gamma_def, MortarInterfaceMesh.node_def,
        MortarInterfaceMesh.nodeParam_def, MortarInterfaceMesh.t_Γ_def,
        MortarInterfaceMesh.L_def, smul_smul, mul_assoc] using M.intFacets_minus_edges b hb)
    uI.minus.1 rfl).1
  have hp := (side_interp_error_sq_integral_bound M u u₀ hu M.hmesh_plus
    (M.gamma_def ▸ M.iUnion_intFacets_plus)
    (fun b hb ↦ by
      simpa only [MortarInterfaceMesh.gamma_def, MortarInterfaceMesh.node_def,
        MortarInterfaceMesh.nodeParam_def, MortarInterfaceMesh.t_Γ_def,
        MortarInterfaceMesh.L_def, smul_smul, mul_assoc] using M.intFacets_plus_edges b hb)
    uI.plus.1 rfl).1
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hpath : Continuous (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) := by fun_prop
  have hmaps_side : ∀ {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
      (hmesh : IsConformingSimplicialMesh U mesh),
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) = M.gamma →
      Set.MapsTo (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) (Set.Icc 0 M.L) (closure U) := by
    intro U mesh hmesh hcov s hs
    have hx : M.x₀ + s • M.t_Γ ∈ M.gamma := by rw [M.gamma_eq_image_Icc]; exact ⟨s, hs, rfl⟩
    rcases mem_iUnion₂.mp (hcov.symm ▸ hx) with ⟨b, hb, hxb⟩
    exact hmesh.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hxb).1
  let em (s : ℝ) : ℝ :=
    mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - uI.minus.1 (M.x₀ + s • M.t_Γ)
  let ep (s : ℝ) : ℝ :=
    mortarLipschitzRep M u u₀ hu (M.x₀ + s • M.t_Γ) - uI.plus.1 (M.x₀ + s • M.t_Γ)
  have hcm : ContinuousOn em (Set.Icc 0 M.L) :=
    ((continuous_mortarLipschitzRep M u u₀ hu).comp hpath).continuousOn.sub
      (uI.minus.1.continuousOn_closure.comp hpath.continuousOn
        (hmaps_side M.hmesh_minus (M.gamma_def ▸ M.iUnion_intFacets_minus)))
  have hcp : ContinuousOn ep (Set.Icc 0 M.L) :=
    ((continuous_mortarLipschitzRep M u u₀ hu).comp hpath).continuousOn.sub
      (uI.plus.1.continuousOn_closure.comp hpath.continuousOn
        (hmaps_side M.hmesh_plus (M.gamma_def ▸ M.iUnion_intFacets_plus)))
  have him : IntervalIntegrable (fun s ↦ em s ^ 2) volume 0 M.L := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]; exact hcm.pow 2
  have hip : IntervalIntegrable (fun s ↦ ep s ^ 2) volume 0 M.L := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]; exact hcp.pow 2
  have hij : IntervalIntegrable (fun s ↦
      mortarErrorJumpParam M u u₀ hu uI s ^ 2) volume 0 M.L := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
    exact (uI.continuousOn_jumpParam.neg.congr fun s _ ↦
      mortarErrorJumpParam_eq_neg_jumpParam M u u₀ hu uI s).pow 2
  have hmono : ∫ s in (0 : ℝ)..M.L, mortarErrorJumpParam M u u₀ hu uI s ^ 2 ≤
      ∫ s in (0 : ℝ)..M.L, (2 * em s ^ 2 + 2 * ep s ^ 2) := by
    refine intervalIntegral.integral_mono_on hL0 hij ((him.const_mul 2).add (hip.const_mul 2))
      fun s _ ↦ ?_
    dsimp only [em, ep]
    rw [mortarErrorJumpParam_def, BrokenMortarP1Space.traceMinus_def,
      BrokenMortarP1Space.tracePlus_def]
    nlinarith [sq_nonneg (em s + ep s)]
  rw [intervalIntegral.integral_add (him.const_mul 2) (hip.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith

/-- **Lemma 11, second estimate (`\eqref{lem:interp_error_gamma_est2}`, `main.tex:1281`)**:
`∫_0^{M.L} [u - Π_h u]^2 ds ≤ (1 / 16) * M.L * M.h^4 * ‖∇_t^2 u‖_{L^∞(Γ)}^2`. -/
theorem lem_interp_error_gamma_est2 (M : MortarInterfaceMesh)
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1) :
    ∫ s in (0 : ℝ)..M.L,
        mortarErrorJumpParam M u u₀ hu (brokenNodalInterp M u u₀ hu) s ^ 2 ≤
      (1 / 16) * M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by
  have h30 := lem_interp_error_gamma_est2_sharp_thirty M u u₀ hu
  have hG2 := tangSecondDerivInfGamma_nonneg M u
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hnn : 0 ≤ M.L * M.h ^ 4 * tangSecondDerivInfGamma M u ^ 2 := by positivity
  linarith

end MortarInterpolationErrorGamma

end Papers.arxiv_2411_17564

end
