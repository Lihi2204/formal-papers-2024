/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hieu Giang, "Existence and uniqueness
   results for a nonlinear Budiansky-Sanders shell model", arXiv:2411.17405,
   https://arxiv.org/abs/2411.17405. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WkpReflexive
public import Papers.arxiv_2411_17405.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Reflexivity and Weak Lower Semicontinuity of `J_{BS}`

Formalizes the reflexivity of the admissible displacement space $\mathbb{X}_0 =
(W^{1,2}_0(\Omega))^2 \times W^{2,2}_0(\Omega)$ and the sequential weak lower semicontinuity of the
nonlinear Budiansky--Sanders shell energy functional $J_{BS}$ from Section 2 (p. 5) of
Trung Hieu Giang, *Existence and uniqueness results for a nonlinear Budiansky-Sanders shell model*
(`arXiv:2411.17405v1`):

## Main declarations

* `Papers.arxiv_2411_17405.surjective_inclusionInDoubleDual_admissibleSpace`: reflexivity of the
  admissible displacement space `AdmissibleSpace G`.
* `Papers.arxiv_2411_17405.totalEnergy_isWeakSeqLowerSemicontinuous`: sequential weak lower
  semicontinuity of `totalEnergy G ε lam mu f` on `AdmissibleSpace G` (Section 2, p. 5).

## Source correspondence

* Section 2 (p. 5, weak lower semicontinuity of $J_{BS}$):
  `Papers.arxiv_2411_17405.surjective_inclusionInDoubleDual_admissibleSpace`,
  `Papers.arxiv_2411_17405.totalEnergy_isWeakSeqLowerSemicontinuous`.

## Formalization Notes

* None in the declarations formalized in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric ParametricSurface Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_17405

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Reflexivity of the admissible displacement space `𝕏₀` -/

/-- The admissible displacement space `𝕏₀ = (W^{1,2}_0(Ω))^2 × W^{2,2}_0(Ω)` is reflexive:
the canonical evaluation map into its continuous bidual is surjective. -/
theorem surjective_inclusionInDoubleDual_admissibleSpace (G : ShellGeometry) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (AdmissibleSpace G)) :=
  Prod.surjective_inclusionInDoubleDual
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := SobolevH10Vec G.Ω))
    (TauCeti.Wkp0.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) 2)

/-! ### Sequential weak lower semicontinuity of `J_{BS}` -/

section WeakLowerSemicontinuity

private lemma tendsto_toWeakSpace_clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {u : ℕ → E} {x : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (T (u n))) atTop (𝓝 (toWeakSpace ℝ F (T x))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (φ.comp T)

private lemma tendsto_of_tendsto_toWeakSpace_of_isCompactOperator {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space (WeakSpace ℝ F)]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact (max 1 R)
  have hmem : ∀ᶠ n in atTop, K (u n) ∈ C :=
    Eventually.of_forall fun n ↦ hKC (mem_image_of_mem K (mem_closedBall_zero_iff.mpr
      ((hR (u n) (mem_range_self n)).trans (le_max_right 1 R))))
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hC hmem (tendsto_toWeakSpace_clm K hlim)

private lemma lp2_inner_sub_mulBound {μ : Measure ℝ²}
    (s : Lp ℝ 2 μ) (Smul : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hSmul : ∀ z : Lp ℝ 2 μ, Smul z =ᵐ[μ] fun y ↦ s y * z y)
    (w mn m0 un u0 vn v0 : Lp ℝ 2 μ)
    (hw : w = mn - m0)
    (hmn : mn =ᵐ[μ] fun y ↦ un y * vn y)
    (hm0 : m0 =ᵐ[μ] fun y ↦ u0 y * v0 y) :
    ⟪w, s⟫_ℝ = ⟪un - u0, Smul vn⟫_ℝ + ⟪u0, Smul (vn - v0)⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← integral_add (lp2_integrable_mul _ _) (lp2_integrable_mul _ _)]
  have hall := (((Lp.coeFn_sub mn m0).and (hmn.and hm0)).and
    ((Lp.coeFn_sub un u0).and (Lp.coeFn_sub vn v0))).and ((hSmul vn).and (hSmul (vn - v0)))
  refine integral_congr_ae ?_
  filter_upwards [hall] with y ⟨⟨⟨hsub, ⟨huv, huv₀⟩⟩, ⟨hu_sub, hv_sub⟩⟩, ⟨hsm1, hsm2⟩⟩
  have hw_y : w y = un y * vn y - u0 y * v0 y :=
    (congrFun (congrArg (fun f : Lp ℝ 2 μ ↦ (f : ℝ² → ℝ)) hw) y).trans
      (hsub.trans (congrArg₂ (· - ·) huv huv₀))
  have hsm2_y : Smul (vn - v0) y = s y * (vn y - v0 y) :=
    hsm2.trans (congrArg (s y * ·) hv_sub)
  exact (congrArg (s y * ·) hw_y).trans
    (((by ring : s y * (un y * vn y - u0 y * v0 y) =
        (s y * vn y) * (un y - u0 y) + (s y * (vn y - v0 y)) * u0 y).trans
      (congrArg₂ (· + ·)
        (congrArg₂ (· * ·) hsm1.symm hu_sub.symm)
        (congrArg (· * u0 y) hsm2_y.symm))))

private lemma tendsto_toWeakSpace_w1p0MulL2 (G : ShellGeometry)
    {u v : ℕ → W1p0 volume G.Ω 2} {u₀ v₀ : W1p0 volume G.Ω 2}
    (hu_bdd : ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ n, ‖(u n : W1p volume G.Ω 2)‖ ≤ Cu)
    (hv_bdd : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ n, ‖(v n : W1p volume G.Ω 2)‖ ≤ Cv)
    (hu_conv : Tendsto (fun n ↦ W1p.value (u n : W1p volume G.Ω 2)) atTop
      (𝓝 (W1p.value (u₀ : W1p volume G.Ω 2))))
    (hv_conv : Tendsto (fun n ↦ W1p.value (v n : W1p volume G.Ω 2)) atTop
      (𝓝 (W1p.value (v₀ : W1p volume G.Ω 2)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
        (w1p0MulL2 G (u n) (v n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) (w1p0MulL2 G u₀ v₀))) := by
  obtain ⟨Cu, hCu0, hCu⟩ := hu_bdd
  obtain ⟨Cv, hCv0, hCv⟩ := hv_bdd
  obtain ⟨C₄, hC₄0, hC₄⟩ := exists_w1p0_L4_bound G
  let B : ℝ := (C₄ * Cu) * (C₄ * Cv) + ‖w1p0MulL2 G u₀ v₀‖
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (mul_nonneg hC₄0.le hCu0) (mul_nonneg hC₄0.le hCv0))
    (norm_nonneg _)
  let w : ℕ → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun n ↦ w1p0MulL2 G (u n) (v n) - w1p0MulL2 G u₀ v₀
  have hw_def (n : ℕ) : w n = w1p0MulL2 G (u n) (v n) - w1p0MulL2 G u₀ v₀ := rfl
  have hw_bdd (n : ℕ) : ‖w n‖ ≤ B := by
    have hmul : ‖w1p0MulL2 G (u n) (v n)‖ ≤ (C₄ * Cu) * (C₄ * Cv) :=
      (norm_w1p0MulL2_le G (u n) (v n)).trans <| mul_le_mul
        ((hC₄ (u n)).trans (mul_le_mul_of_nonneg_left (hCu n) hC₄0.le))
        ((hC₄ (v n)).trans (mul_le_mul_of_nonneg_left (hCv n) hC₄0.le))
        ENNReal.toReal_nonneg (mul_nonneg hC₄0.le hCu0)
    have hsub := norm_sub_le (w1p0MulL2 G (u n) (v n)) (w1p0MulL2 G u₀ v₀)
    dsimp only [w, B]; linarith
  clear_value B w
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))).surjective φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨s, hs⟩ :=
    (Lp.simpleFunc.denseRange (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (E := ℝ)
      (μ := volume.restrict (G.Ω : Set ℝ²))).exists_dist_lt ψ hδ
  rw [dist_eq_norm] at hs
  let M : ℝ := ∑ r ∈ (Lp.simpleFunc.toSimpleFunc s).range, ‖r‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun (r : ℝ) _ ↦ norm_nonneg r
  have hs_bdd : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      ‖(s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) y‖ ≤ M := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun s] with y hy
    rw [← hy]
    exact Finset.single_le_sum (fun (r : ℝ) _ ↦ norm_nonneg r)
      (SimpleFunc.mem_range_self (Lp.simpleFunc.toSimpleFunc s) y)
  clear_value M
  have hmeas_s : AEStronglyMeasurable (s : ℝ² → ℝ) (volume.restrict (G.Ω : Set ℝ²)) :=
    Lp.aestronglyMeasurable _
  let Smul := lpMulBound (s : ℝ² → ℝ) hmeas_s hM0 hs_bdd
  have hSmul_ae (z : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
      Smul z =ᵐ[volume.restrict (G.Ω : Set ℝ²)]
        fun y ↦ (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) y * z y :=
    lpMulBound_apply_ae (s : ℝ² → ℝ) hmeas_s hM0 hs_bdd z
  have hSmul_norm (z : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) : ‖Smul z‖ ≤ M * ‖z‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hSmul_ae z)]
    have hmono : eLpNorm (fun y ↦ (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) y * z y) 2
        (volume.restrict (G.Ω : Set ℝ²)) ≤
        eLpNorm (fun y ↦ M * z y) 2 (volume.restrict (G.Ω : Set ℝ²)) := by
      refine eLpNorm_mono_ae
        ((Lp.aestronglyMeasurable (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))).mul
          (Lp.aestronglyMeasurable z)) ?_
      filter_upwards [hs_bdd] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have hsmul : eLpNorm (fun y ↦ M * z y) 2 (volume.restrict (G.Ω : Set ℝ²)) =
        ENNReal.ofReal M * eLpNorm (z : ℝ² → ℝ) 2 (volume.restrict (G.Ω : Set ℝ²)) :=
      (eLpNorm_const_smul (c := M) (f := (z : ℝ² → ℝ)) (p := 2)
        (μ := volume.restrict (G.Ω : Set ℝ²))).trans
        (congrArg (· * _)
          ((Real.eNorm_eq_ofReal_abs M).trans (congrArg ENNReal.ofReal (abs_of_nonneg hM0))))
    have hfin : ENNReal.ofReal M * eLpNorm (z : ℝ² → ℝ) 2 (volume.restrict (G.Ω : Set ℝ²)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top z)
    have hto := (ENNReal.toReal_mono hfin (hmono.trans_eq hsmul)).trans
      (ENNReal.toReal_mul (a := ENNReal.ofReal M)
        (b := eLpNorm (z : ℝ² → ℝ) 2 (volume.restrict (G.Ω : Set ℝ²)))).le
    exact hto.trans_eq (congrArg (· * _) (ENNReal.toReal_ofReal hM0))
  clear_value Smul
  let un : ℕ → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun n ↦ W1p.value (u n : W1p volume G.Ω 2)
  let vn : ℕ → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun n ↦ W1p.value (v n : W1p volume G.Ω 2)
  let u0 : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) := W1p.value (u₀ : W1p volume G.Ω 2)
  let v0 : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) := W1p.value (v₀ : W1p volume G.Ω 2)
  let mn : ℕ → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) := fun n ↦ w1p0MulL2 G (u n) (v n)
  let m0 : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) := w1p0MulL2 G u₀ v₀
  have hw_eq (n : ℕ) : w n = mn n - m0 := hw_def n
  have hmn_ae (n : ℕ) : mn n =ᵐ[volume.restrict (G.Ω : Set ℝ²)] fun y ↦ un n y * vn n y :=
    w1p0MulL2_apply_ae G (u n) (v n)
  have hm0_ae : m0 =ᵐ[volume.restrict (G.Ω : Set ℝ²)] fun y ↦ u0 y * v0 y :=
    w1p0MulL2_apply_ae G u₀ v₀
  have hvn_norm (n : ℕ) : ‖vn n‖ ≤ Cv := (W1p.norm_value_le _).trans (hCv n)
  have hun_conv : Tendsto un atTop (𝓝 u0) := hu_conv
  have hvn_conv : Tendsto vn atTop (𝓝 v0) := hv_conv
  clear_value un vn u0 v0 mn m0
  have hinner_split (n : ℕ) :
      ⟪w n, (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ =
        ⟪un n - u0, Smul (vn n)⟫_ℝ + ⟪u0, Smul (vn n - v0)⟫_ℝ :=
    lp2_inner_sub_mulBound (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) Smul hSmul_ae
      (w n) (mn n) m0 (un n) u0 (vn n) v0 (hw_eq n) (hmn_ae n) hm0_ae
  have hterm1 : Tendsto (fun n ↦ ⟪un n - u0, Smul (vn n)⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim1 : Tendsto (fun n ↦ ‖un n - u0‖ * (M * Cv)) atTop (𝓝 0) :=
      (congrArg (fun x ↦ Tendsto _ atTop (𝓝 x))
        ((congrArg (· * (M * Cv))
          (norm_zero (E := Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))))).trans
          (zero_mul (M * Cv)))).mp
        ((tendsto_sub_nhds_zero_iff.mpr hun_conv).norm.mul_const (M * Cv))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim1
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hvn_smul : ‖Smul (vn n)‖ ≤ M * Cv :=
      (hSmul_norm _).trans (mul_le_mul_of_nonneg_left (hvn_norm n) hM0)
    exact mul_le_mul_of_nonneg_left hvn_smul (norm_nonneg _)
  have hterm2 : Tendsto (fun n ↦ ⟪u0, Smul (vn n - v0)⟫_ℝ) atTop (𝓝 0) := by
    have hsm : Tendsto (fun n ↦ Smul (vn n - v0)) atTop (𝓝 0) :=
      (congrArg (fun x ↦ Tendsto _ atTop (𝓝 x)) (map_zero Smul)).mp
        (Smul.continuous.tendsto 0 |>.comp (tendsto_sub_nhds_zero_iff.mpr hvn_conv))
    exact (congrArg (fun x ↦ Tendsto _ atTop (𝓝 x)) (inner_zero_right u0)).mp
      ((Continuous.inner continuous_const continuous_id).tendsto 0 |>.comp hsm)
  have hsmall := Metric.tendsto_nhds.mp (hterm1.add hterm2) (ε / 2) (half_pos hε)
  filter_upwards [hsmall] with n hn
  rw [add_zero, Real.dist_eq, ← hinner_split n] at hn
  have hn0 : |⟪w n, (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ| < ε / 2 :=
    (congrArg abs (sub_zero _)).symm.trans_lt hn
  have hdiff :
      InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) ψ
          (w1p0MulL2 G (u n) (v n)) -
        InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) ψ
          (w1p0MulL2 G u₀ v₀) =
      ⟪w n, (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ +
        ⟪w n, ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ := by
    rw [← map_sub, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      ← inner_add_right, add_sub_cancel, hw_def]
  rw [Real.dist_eq, hdiff]
  have happ : |⟪w n, ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ| < ε / 2 := by
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    calc ‖w n‖ * ‖ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))‖
        ≤ B * ‖ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))‖ :=
          mul_le_mul_of_nonneg_right (hw_bdd n) (norm_nonneg _)
      _ ≤ B * (ε / (2 * (B + 1))) :=
          mul_le_mul_of_nonneg_left
            (a := B)
            (b := ‖ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))‖)
            (c := ε / (2 * (B + 1)))
            hs.le hB0
      _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_right (lt_add_one B) hδ
      _ = ε / 2 := by field_simp
  calc |⟪w n, (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ +
        ⟪w n, ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ|
      ≤ |⟪w n, (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ| +
        |⟪w n, ψ - (s : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))⟫_ℝ| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn0 happ
    _ = ε := add_halves ε

private lemma tendsto_toWeakSpace_fin2_pi {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → (Fin 2 × Fin 2) → E}
    {x : (Fin 2 × Fin 2) → E}
    (h : ∀ p, Tendsto (fun n ↦ toWeakSpace ℝ E (u n p)) atTop (𝓝 (toWeakSpace ℝ E (x p)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ ((Fin 2 × Fin 2) → E) (u n)) atTop
      (𝓝 (toWeakSpace ℝ ((Fin 2 × Fin 2) → E) x)) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_
  have heval (z : (Fin 2 × Fin 2) → E) :
      φ z = ((φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (0, 0))) (z (0, 0)) +
        (φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (0, 1))) (z (0, 1))) +
        ((φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (1, 0))) (z (1, 0)) +
          (φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (1, 1)))
            (z (1, 1))) := by
    have hz : z = (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (0, 0) (z (0, 0)) +
        ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (0, 1) (z (0, 1))) +
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (1, 0) (z (1, 0)) +
          ContinuousLinearMap.single ℝ (fun _ : Fin 2 × Fin 2 ↦ E) (1, 1) (z (1, 1))) := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, ContinuousLinearMap.comp_apply]
  simp_rw [heval]
  exact ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h (0, 0)) _).add
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h (0, 1)) _)).add
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h (1, 0)) _).add
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h (1, 1)) _))

private lemma tendsto_toWeakSpace_prod {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℕ → X} {x : X} {v : ℕ → Y} {y : Y}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ Y (v n)) atTop (𝓝 (toWeakSpace ℝ Y y))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (u n, v n)) atTop
      (𝓝 (toWeakSpace ℝ (X × Y) (x, y))) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_
  have heval (a : X) (b : Y) :
      φ (a, b) = (φ.comp (ContinuousLinearMap.inl ℝ X Y)) a +
        (φ.comp (ContinuousLinearMap.inr ℝ X Y)) b := by
    simp [← map_add]
  simp_rw [heval]
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu _).add
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv _)

private lemma integrable_sum2 {μ : Measure ℝ²} (f : Fin 2 → ℝ² → ℝ)
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun y ↦ ∑ i : Fin 2, f i y) μ := by
  simp only [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

private lemma integral_sum2 {μ : Measure ℝ²} (f : Fin 2 → ℝ² → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ y, ∑ i : Fin 2, f i y ∂μ) = ∑ i : Fin 2, ∫ y, f i y ∂μ := by
  simp only [Fin.sum_univ_two]; exact integral_add (hf 0) (hf 1)

private lemma continuous_sum2 {X : Type*} [TopologicalSpace X] (f : Fin 2 → X → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin 2, f i x) := by
  simp only [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

/-- Continuous linear external-work functional `-f(·)` on `AdmissibleSpace G`. -/
def forceFunctional (G : ShellGeometry) (f : ForceField G) :
    StrongDual ℝ (AdmissibleSpace G) :=
  -∑ i : Fin 3,
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
      (continuousOnClosureMulL G.hb G.harea_cont (f i))).comp (dispCompL G i)

private lemma neg_sum3_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 3 → StrongDual ℝ E) (x : E) :
    (-∑ i : Fin 3, L i) x = -(L 0 x + L 1 x + L 2 x) := by
  rw [Fin.sum_univ_three]
  rfl

private lemma toDual_comp_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (w : H) (T : E →L[ℝ] H) (x : E) :
    ((InnerProductSpace.toDual ℝ H w).comp T) x = ⟪w, T x⟫_ℝ :=
  InnerProductSpace.toDual_apply_apply

/-- Integral evaluation of `forceFunctional G f η` on `Ω`. -/
lemma forceFunctional_apply (G : ShellGeometry) (f : ForceField G)
    (η : AdmissibleSpace G) :
    forceFunctional G f η =
      -(∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) := by
  have hterm (i : Fin 3) :
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
        (continuousOnClosureMulL G.hb G.harea_cont (f i))).comp (dispCompL G i)) η =
      ∫ y in (G.Ω : Set ℝ²),
        (continuousOnClosureMulL G.hb G.harea_cont (f i)) y * dispComp G η i y := by
    rw [toDual_comp_apply, dispCompL_apply, MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; ext y; exact mul_comm _ _
  have hint (i : Fin 3) :
      Integrable (fun y ↦ (continuousOnClosureMulL G.hb G.harea_cont (f i)) y * dispComp G η i y)
        (volume.restrict (G.Ω : Set ℝ²)) :=
    lp2_integrable_mul (continuousOnClosureMulL G.hb G.harea_cont (f i)) (dispComp G η i)
  have hff : forceFunctional G f η =
      (-∑ i : Fin 3,
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
          (continuousOnClosureMulL G.hb G.harea_cont (f i))).comp (dispCompL G i)) η := rfl
  have h1 : forceFunctional G f η =
      -(∫ y in (G.Ω : Set ℝ²),
        ((continuousOnClosureMulL G.hb G.harea_cont (f 0)) y * dispComp G η 0 y +
          (continuousOnClosureMulL G.hb G.harea_cont (f 1)) y * dispComp G η 1 y) +
          (continuousOnClosureMulL G.hb G.harea_cont (f 2)) y * dispComp G η 2 y) := by
    refine hff.trans ((neg_sum3_clm_apply _ η).trans (congrArg Neg.neg ?_))
    have h012 :
        ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (continuousOnClosureMulL G.hb G.harea_cont (f 0))).comp (dispCompL G 0)) η +
          ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (continuousOnClosureMulL G.hb G.harea_cont (f 1))).comp (dispCompL G 1)) η +
          ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (continuousOnClosureMulL G.hb G.harea_cont (f 2))).comp (dispCompL G 2)) η =
        ((∫ y in (G.Ω : Set ℝ²),
            (continuousOnClosureMulL G.hb G.harea_cont (f 0)) y * dispComp G η 0 y) +
          (∫ y in (G.Ω : Set ℝ²),
            (continuousOnClosureMulL G.hb G.harea_cont (f 1)) y * dispComp G η 1 y)) +
          (∫ y in (G.Ω : Set ℝ²),
            (continuousOnClosureMulL G.hb G.harea_cont (f 2)) y * dispComp G η 2 y) :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (hterm 0) (hterm 1)) (hterm 2)
    exact h012.trans ((congrArg (· + _) (integral_add (hint 0) (hint 1)).symm).trans
      (integral_add ((hint 0).add (hint 1)) (hint 2)).symm)
  refine h1.trans (congrArg Neg.neg ?_)
  have ha0 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (f 0)
  have ha1 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (f 1)
  have ha2 := continuousOnClosureMulL_apply_ae G.hb G.harea_cont (f 2)
  have hall := (ha0.and ha1).and ha2
  refine integral_congr_ae ?_
  filter_upwards [hall] with y ⟨⟨h0, h1y⟩, h2y⟩
  have hsum : (∑ i : Fin 3, f i y * dispComp G η i y) =
      f 0 y * dispComp G η 0 y + f 1 y * dispComp G η 1 y + f 2 y * dispComp G η 2 y := by
    simp only [Fin.sum_univ_three, add_assoc]
  exact (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg (· * dispComp G η 0 y) h0)
        (congrArg (· * dispComp G η 1 y) h1y))
      (congrArg (· * dispComp G η 2 y) h2y)).trans
    ((by ring : (areaElement G.θ y * f 0 y) * dispComp G η 0 y +
        (areaElement G.θ y * f 1 y) * dispComp G η 1 y +
        (areaElement G.θ y * f 2 y) * dispComp G η 2 y =
      (f 0 y * dispComp G η 0 y + f 1 y * dispComp G η 1 y + f 2 y * dispComp G η 2 y) *
        areaElement G.θ y).trans (congrArg (· * areaElement G.θ y) hsum.symm))

/-- Product $L^2(\Omega)$ space of membrane and bending strain tensors. -/
abbrev StrainSpace (G : ShellGeometry) :=
  ((Fin 2 × Fin 2) → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) ×
    ((Fin 2 × Fin 2) → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))

/-- Pair `(G^{BS}(η), ρ^{BS}(η))` in `StrainSpace G`. -/
def strainTuple (G : ShellGeometry) (η : AdmissibleSpace G) : StrainSpace G :=
  (fun p ↦ modifiedMembraneStrain G η p.1 p.2, fun p ↦ modifiedBendingStrain G η p.1 p.2)

private lemma continuousOn_elasticityTensor_mul_area' (G : ShellGeometry) (lam mu : ℝ)
    (α β σ τ : Fin 2) :
    ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ * areaElement G.θ y)
      (closure (G.Ω : Set ℝ²)) := by
  have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hI_cont (i j : Fin 2) : ContinuousOn (fun p ↦ invFirstFundForm G.θ p i j)
      (closure (G.Ω : Set ℝ²)) := by
    have hI0 (a b : Fin 2) : ContinuousOn (fun p ↦ firstFundForm G.θ p a b) G.V := by
      have ha := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
      exact ((ContinuousLinearMap.apply ℝ ℝ³
        (EuclideanSpace.single (𝕜 := ℝ) a 1)).continuous.comp_continuousOn ha).inner
        ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (𝕜 := ℝ) b 1)).continuous.comp_continuousOn ha)
    have hdet : ContinuousOn (fun p ↦ (firstFundForm G.θ p).det) G.V := by
      simp_rw [Matrix.det_fin_two]
      exact ((hI0 0 0).mul (hI0 1 1)).sub ((hI0 0 1).mul (hI0 1 0))
    have hadj : ContinuousOn (fun p ↦ (firstFundForm G.θ p).adjugate i j) G.V := by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
      · exact hI0 1 1
      · exact (hI0 0 1).neg
      · exact (hI0 1 0).neg
      · exact hI0 0 0
    refine ContinuousOn.mono ?_ G.hclV
    refine ((hdet.inv₀ fun p hp ↦ ((firstFundForm_det_pos_iff G.θ p).mpr (G.hnc p hp)).ne').mul
      hadj).congr fun p _ ↦ ?_
    change invFirstFundForm G.θ p i j =
      (firstFundForm G.θ p).det⁻¹ * (firstFundForm G.θ p).adjugate i j
    rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have h1 : ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ)
      (closure (G.Ω : Set ℝ²)) := by
    simp_rw [elasticityTensor_def, shellElasticTensor_def]
    refine ((((hI_cont α β).mul (hI_cont σ τ)).const_mul (4 * lam * mu / (lam + 2 * mu))).add
      ((((hI_cont α σ).mul (hI_cont β τ)).add ((hI_cont α τ).mul (hI_cont β σ))).const_mul
        (2 * mu))).congr fun _ _ ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply, mul_assoc]
  exact h1.mul G.harea_cont

/-- Integrability on `Ω` of `(g * √a) * (u * v)` for `g` continuous on `closure Ω` and
`u, v ∈ L²(Ω)`. -/
lemma integrable_continuousOn_mul_area_mul_lp2 (G : ShellGeometry) {g : ℝ² → ℝ}
    (hg : ContinuousOn g (closure (G.Ω : Set ℝ²)))
    (u v : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    Integrable (fun y ↦ (g y * areaElement G.θ y) * (u y * v y))
      (volume.restrict (G.Ω : Set ℝ²)) := by
  have hg_area : ContinuousOn (fun y ↦ g y * areaElement G.θ y) (closure (G.Ω : Set ℝ²)) :=
    hg.mul G.harea_cont
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ (G.Ω : Set ℝ²), |g y * areaElement G.θ y| ≤ M := by
    rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun y hy ↦ by rw [hemp] at hy; exact False.elim hy⟩
    · obtain ⟨y₀, _, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure hg_area.norm
      refine ⟨‖g y₀ * areaElement G.θ y₀‖, norm_nonneg _, fun y hy ↦ ?_⟩
      have hle : ‖g y * areaElement G.θ y‖ ≤ ‖g y₀ * areaElement G.θ y₀‖ :=
        hmax (subset_closure hy)
      simpa only [Real.norm_eq_abs] using hle
  obtain ⟨M, _, hM⟩ := hM
  exact (lp2_integrable_mul u v).bdd_mul
    ((hg_area.mono subset_closure).aestronglyMeasurable G.Ω.isOpen.measurableSet)
    ((ae_restrict_mem G.Ω.isOpen.measurableSet).mono fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using hM y hy)

/-- Integrated elasticity bilinear form `∫_Ω a^{αβστ} u_{αβ} v_{στ} √a dy`. -/
@[expose] def elasticityQuadIntegral (G : ShellGeometry) (lam mu : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) : ℝ :=
  ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
    ∫ y in (G.Ω : Set ℝ²),
      (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u (α, β) y * v (σ, τ) y)

lemma elasticityQuadIntegral_def (G : ShellGeometry) (lam mu : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu u v =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ y in (G.Ω : Set ℝ²),
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u (α, β) y * v (σ, τ) y) :=
  rfl

private lemma integrable_elasticity_quad_term (G : ShellGeometry) (lam mu : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) (α β σ τ : Fin 2) :
    Integrable (fun y ↦
      (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u (α, β) y * v (σ, τ) y))
      (volume.restrict (G.Ω : Set ℝ²)) := by
  obtain ⟨M, _, hM⟩ := elasticityTensor_bdd_on_Ω G lam mu
  exact (lp2_integrable_mul (u (α, β)) (v (σ, τ))).bdd_mul
    (((continuousOn_elasticityTensor_mul_area' G lam mu α β σ τ).mono
      subset_closure).aestronglyMeasurable G.Ω.isOpen.measurableSet)
    ((ae_restrict_mem G.Ω.isOpen.measurableSet).mono fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using hM y hy α β σ τ)

/-- Pulls the finite sum and scalar `c` out of the `Ω`-integral in `elasticityQuadIntegral`. -/
lemma integral_elasticity_sum_eq (G : ShellGeometry) (lam mu c : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    (∫ y in (G.Ω : Set ℝ²),
      (c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * u (α, β) y * v (σ, τ) y) *
      areaElement G.θ y) =
    c * elasticityQuadIntegral G lam mu u v := by
  have hrew : (fun y ↦
      (c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * u (α, β) y * v (σ, τ) y) *
      areaElement G.θ y) =
      fun y ↦ c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u (α, β) y * v (σ, τ) y) := by
    ext y
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hrew, integral_const_mul]
  congr 1
  rw [integral_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ integrable_sum2 _ fun σ ↦
    integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu u v α β σ τ]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_sum2 _ fun β ↦ integrable_sum2 _ fun σ ↦
    integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu u v α β σ τ]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_sum2 _ fun σ ↦
    integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu u v α β σ τ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu u v α β σ τ]

private lemma elasticityTensor_major_symm (G : ShellGeometry) (lam mu : ℝ) (y : ℝ²)
    (α β σ τ : Fin 2) :
    elasticityTensor G lam mu y α β σ τ = elasticityTensor G lam mu y σ τ α β := by
  have h01 : invFirstFundForm G.θ y 0 1 = invFirstFundForm G.θ y 1 0 :=
    congrFun (congrFun (invFirstFundForm_isSymm G.θ y) 1) 0
  rw [elasticityTensor_def, elasticityTensor_def]
  fin_cases α <;> fin_cases β <;> fin_cases σ <;> fin_cases τ <;>
    simp only [shellElasticTensor_def, Fin.zero_eta, Fin.mk_one, h01] <;> ring

/-- Major symmetry of `elasticityQuadIntegral`. -/
lemma elasticityQuadIntegral_symm (G : ShellGeometry) (lam mu : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu u v = elasticityQuadIntegral G lam mu v u := by
  have hterm (α β σ τ : Fin 2) :
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u (α, β) y * v (σ, τ) y)) =
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y σ τ α β * areaElement G.θ y) * (v (σ, τ) y * u (α, β) y)) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [elasticityTensor_major_symm G lam mu y α β σ τ]; ring
  dsimp only [elasticityQuadIntegral]
  simp_rw [hterm, Fin.sum_univ_two]
  ring

/-- Left additivity of `elasticityQuadIntegral`. -/
lemma elasticityQuadIntegral_add_left (G : ShellGeometry) (lam mu : ℝ)
    (u₁ u₂ v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu (u₁ + u₂) v =
      elasticityQuadIntegral G lam mu u₁ v + elasticityQuadIntegral G lam mu u₂ v := by
  dsimp only [elasticityQuadIntegral]
  have hterm (α β σ τ : Fin 2) :
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          ((u₁ + u₂) (α, β) y * v (σ, τ) y)) =
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          (u₁ (α, β) y * v (σ, τ) y)) +
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          (u₂ (α, β) y * v (σ, τ) y)) := by
    rw [← integral_add (integrable_elasticity_quad_term G lam mu u₁ v α β σ τ)
      (integrable_elasticity_quad_term G lam mu u₂ v α β σ τ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (u₁ (α, β)) (u₂ (α, β))] with y hy
    simp only [Pi.add_apply, hy]; ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Right additivity of `elasticityQuadIntegral`. -/
lemma elasticityQuadIntegral_add_right (G : ShellGeometry) (lam mu : ℝ)
    (u v₁ v₂ : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu u (v₁ + v₂) =
      elasticityQuadIntegral G lam mu u v₁ + elasticityQuadIntegral G lam mu u v₂ := by
  rw [elasticityQuadIntegral_symm, elasticityQuadIntegral_add_left,
    elasticityQuadIntegral_symm G lam mu v₁ u, elasticityQuadIntegral_symm G lam mu v₂ u]

/-- Left homogeneity of `elasticityQuadIntegral`. -/
lemma elasticityQuadIntegral_smul_left (G : ShellGeometry) (lam mu c : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu (c • u) v = c * elasticityQuadIntegral G lam mu u v := by
  dsimp only [elasticityQuadIntegral]
  have hterm (α β σ τ : Fin 2) :
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          ((c • u) (α, β) y * v (σ, τ) y)) =
      c * (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          (u (α, β) y * v (σ, τ) y)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (u (α, β))] with y hy
    simp only [Pi.smul_apply, hy, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Right homogeneity of `elasticityQuadIntegral`. -/
lemma elasticityQuadIntegral_smul_right (G : ShellGeometry) (lam mu c : ℝ)
    (u v : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu u (c • v) = c * elasticityQuadIntegral G lam mu u v := by
  rw [elasticityQuadIntegral_symm, elasticityQuadIntegral_smul_left,
    elasticityQuadIntegral_symm G lam mu v u]

/-- Integrated elastic strain energy on `StrainSpace G`. -/
def strainEnergy (G : ShellGeometry) (ε lam mu : ℝ) (S : StrainSpace G) : ℝ :=
  (ε / 2) * elasticityQuadIntegral G lam mu S.1 S.1 +
    (ε ^ 3 / 6) * elasticityQuadIntegral G lam mu S.2 S.2

/-- Rewrites `strainEnergy` of `strainTuple G η` as the surface integral of `storedEnergy`. -/
lemma strainEnergy_eq_integral (G : ShellGeometry) (ε lam mu : ℝ)
    (η : AdmissibleSpace G) :
    strainEnergy G ε lam mu (strainTuple G η) =
      ∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu η y * areaElement G.θ y := by
  unfold strainEnergy
  dsimp only [strainTuple]
  rw [← integral_elasticity_sum_eq, ← integral_elasticity_sum_eq]
  have h1 : Integrable (fun y ↦
      ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
      areaElement G.θ y) (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : (fun y ↦
        ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
        areaElement G.θ y) =
        fun y ↦ (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) := by
      ext y; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hrew]
    exact (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ integrable_sum2 _ fun σ ↦
      integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu
        (fun p ↦ modifiedMembraneStrain G η p.1 p.2)
        (fun p ↦ modifiedMembraneStrain G η p.1 p.2) α β σ τ).const_mul _
  have h2 : Integrable (fun y ↦
      ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
      areaElement G.θ y) (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : (fun y ↦
        ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
        areaElement G.θ y) =
        fun y ↦ (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) := by
      ext y; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hrew]
    exact (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ integrable_sum2 _ fun σ ↦
      integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu
        (fun p ↦ modifiedBendingStrain G η p.1 p.2)
        (fun p ↦ modifiedBendingStrain G η p.1 p.2) α β σ τ).const_mul _
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [storedEnergy_def]
  simp only [div_eq_mul_inv]
  ring

private lemma continuous_strainEnergy (G : ShellGeometry) (ε lam mu : ℝ) :
    Continuous (strainEnergy G ε lam mu) := by
  have hterm (u v : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) (α β σ τ : Fin 2) :
      (∫ y in (G.Ω : Set ℝ²),
        (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (u y * v y)) =
      ⟪continuousOnClosureMulL G.hb
        (continuousOn_elasticityTensor_mul_area' G lam mu α β σ τ) u, v⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb
      (continuousOn_elasticityTensor_mul_area' G lam mu α β σ τ) u] with y hy
    rw [hy]; ring
  have hquad_cont (proj : StrainSpace G → (Fin 2 × Fin 2) → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
      (hproj : Continuous proj) :
      Continuous (fun S : StrainSpace G ↦ elasticityQuadIntegral G lam mu (proj S) (proj S)) := by
    dsimp only [elasticityQuadIntegral]
    simp_rw [hterm]
    exact continuous_sum2 _ fun α ↦ continuous_sum2 _ fun β ↦
      continuous_sum2 _ fun σ ↦ continuous_sum2 _ fun τ ↦
        ((continuousOnClosureMulL G.hb _).continuous.comp
          ((continuous_apply (α, β)).comp hproj)).inner ((continuous_apply (σ, τ)).comp hproj)
  unfold strainEnergy
  exact (continuous_const.mul (hquad_cont Prod.fst continuous_fst)).add
    (continuous_const.mul (hquad_cont Prod.snd continuous_snd))

private lemma elasticityTensor_nonneg_general (G : ShellGeometry) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {y : ℝ²} (hy : y ∈ (G.Ω : Set ℝ²))
    (T : Fin 2 → Fin 2 → ℝ) :
    0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ * T α β * T σ τ := by
  obtain ⟨c_e, hc_e, hcoerc⟩ := elasticityTensor_coercive G hlam hmu
  let Tsym : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun α β ↦ (1 / 2 : ℝ) * (T α β + T β α)
  have hTsym : Tsym.IsSymm := by
    ext α β; fin_cases α <;> fin_cases β <;> simp [Tsym, add_comm]
  have heq : (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * T α β * T σ τ) =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * Tsym σ τ * Tsym α β := by
    have h01 : invFirstFundForm G.θ y 0 1 = invFirstFundForm G.θ y 1 0 :=
      congrFun (congrFun (invFirstFundForm_isSymm G.θ y) 1) 0
    simp_rw [elasticityTensor_def, shellElasticTensor_def]
    dsimp only [Tsym]
    simp only [Fin.sum_univ_two, Matrix.of_apply, h01]
    ring
  rw [heq]
  have hnn : 0 ≤ c_e * ∑ α : Fin 2, ∑ β : Fin 2, (Tsym α β) ^ 2 :=
    mul_nonneg hc_e.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hnn.trans (hcoerc y hy Tsym hTsym)

private lemma strainEnergy_nonneg (G : ShellGeometry) {ε lam mu : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hmu : 0 < mu) (S : StrainSpace G) :
    0 ≤ strainEnergy G ε lam mu S := by
  unfold strainEnergy
  dsimp only [elasticityQuadIntegral]
  have hquad_nn (U : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
      0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ y in (G.Ω : Set ℝ²),
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (U (α, β) y * U (σ, τ) y) := by
    have hint_τ (α β σ : Fin 2) :
        Integrable (fun y ↦ ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (U (α, β) y * U (σ, τ) y)) (volume.restrict (G.Ω : Set ℝ²)) :=
      integrable_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu U U α β σ τ
    have hint_σ (α β : Fin 2) :
        Integrable (fun y ↦ ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (U (α, β) y * U (σ, τ) y)) (volume.restrict (G.Ω : Set ℝ²)) :=
      integrable_sum2 _ fun σ ↦ hint_τ α β σ
    have hint_β (α : Fin 2) :
        Integrable (fun y ↦ ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (U (α, β) y * U (σ, τ) y)) (volume.restrict (G.Ω : Set ℝ²)) :=
      integrable_sum2 _ fun β ↦ hint_σ α β
    have hsum_eq :
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y)) =
        ∫ y in (G.Ω : Set ℝ²),
          ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y) := by
      have h3 (α β σ : Fin 2) :
          (∑ τ : Fin 2, ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y)) =
          ∫ y in (G.Ω : Set ℝ²), ∑ τ : Fin 2,
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y) :=
        (integral_sum2 _ fun τ ↦ integrable_elasticity_quad_term G lam mu U U α β σ τ).symm
      have h2 (α β : Fin 2) :
          (∑ σ : Fin 2, ∑ τ : Fin 2, ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y)) =
          ∫ y in (G.Ω : Set ℝ²), ∑ σ : Fin 2, ∑ τ : Fin 2,
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y) :=
        (Finset.sum_congr rfl fun σ _ ↦ h3 α β σ).trans (integral_sum2 _ (hint_τ α β)).symm
      have h1 (α : Fin 2) :
          (∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y)) =
          ∫ y in (G.Ω : Set ℝ²), ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (U (α, β) y * U (σ, τ) y) :=
        (Finset.sum_congr rfl fun β _ ↦ h2 α β).trans (integral_sum2 _ (hint_σ α)).symm
      exact (Finset.sum_congr rfl fun α _ ↦ h1 α).trans (integral_sum2 _ hint_β).symm
    rw [hsum_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem G.Ω.isOpen.measurableSet] with y hy
    have hpt := elasticityTensor_nonneg_general G hlam hmu hy (fun α β ↦ U (α, β) y)
    have ha := (G.harea_pos (subset_closure hy)).le
    have hrew : (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (U (α, β) y * U (σ, τ) y)) =
        areaElement G.θ y * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * U (α, β) y * U (σ, τ) y) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hrew]; exact mul_nonneg ha hpt
  have h1 := hquad_nn S.1
  have h2 := hquad_nn S.2
  positivity

private lemma convexOn_strainEnergy (G : ShellGeometry) {ε lam mu : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ConvexOn ℝ univ (strainEnergy G ε lam mu) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let B : StrainSpace G → StrainSpace G → ℝ := fun U V ↦
    (ε / 2) * elasticityQuadIntegral G lam mu U.1 V.1 +
      (ε ^ 3 / 6) * elasticityQuadIntegral G lam mu U.2 V.2
  have hBQ (U : StrainSpace G) : strainEnergy G ε lam mu U = B U U := rfl
  have hB_symm (U V : StrainSpace G) : B U V = B V U := by
    dsimp only [B]; rw [elasticityQuadIntegral_symm G lam mu U.1 V.1,
      elasticityQuadIntegral_symm G lam mu U.2 V.2]
  have hB_add_left (U₁ U₂ V : StrainSpace G) : B (U₁ + U₂) V = B U₁ V + B U₂ V := by
    dsimp only [B, Prod.fst_add, Prod.snd_add]
    rw [elasticityQuadIntegral_add_left, elasticityQuadIntegral_add_left]; ring
  have hB_add_right (U V₁ V₂ : StrainSpace G) : B U (V₁ + V₂) = B U V₁ + B U V₂ := by
    rw [hB_symm, hB_add_left, hB_symm V₁ U, hB_symm V₂ U]
  have hB_smul_left (c : ℝ) (U V : StrainSpace G) : B (c • U) V = c * B U V := by
    dsimp only [B, Prod.smul_fst, Prod.smul_snd]
    rw [elasticityQuadIntegral_smul_left, elasticityQuadIntegral_smul_left]; ring
  have hB_smul_right (c : ℝ) (U V : StrainSpace G) : B U (c • V) = c * B U V := by
    rw [hB_symm, hB_smul_left, hB_symm V U]
  have hB_sub_left (U₁ U₂ V : StrainSpace G) : B (U₁ - U₂) V = B U₁ V - B U₂ V := by
    rw [sub_eq_add_neg, hB_add_left, ← neg_one_smul ℝ U₂, hB_smul_left]; ring
  have hB_sub_right (U V₁ V₂ : StrainSpace G) : B U (V₁ - V₂) = B U V₁ - B U V₂ := by
    rw [hB_symm, hB_sub_left, hB_symm V₁ U, hB_symm V₂ U]
  have hquad : B (a • x + b • y) (a • x + b • y) + a * b * B (x - y) (x - y) =
      a * B x x + b * B y y := by
    have h1 : B (a • x + b • y) (a • x + b • y) =
        a * (a * B x x) + a * (b * B x y) + b * (a * B x y) + b * (b * B y y) := by
      simp_rw [hB_add_left, hB_add_right, hB_smul_left, hB_smul_right, hB_symm y x]
      ring
    have h2 : B (x - y) (x - y) = B x x - 2 * B x y + B y y := by
      simp_rw [hB_sub_left, hB_sub_right, hB_symm y x]
      ring
    rw [h1, h2]
    have ha1 : a * a + a * b = a := by linear_combination a * hab
    have hb1 : b * b + a * b = b := by linear_combination b * hab
    linear_combination B x x * ha1 + B y y * hb1
  have hnonneg : 0 ≤ a * b * B (x - y) (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (strainEnergy_nonneg G hε hlam hmu (x - y))
  rw [hBQ, hBQ, hBQ, smul_eq_mul, smul_eq_mul]
  linarith

/-- The nonlinear Budiansky--Sanders shell energy functional `J_{BS}` is sequentially weakly lower
semicontinuous on `AdmissibleSpace G` (Section 2, p. 5 of `main.tex`). -/
theorem totalEnergy_isWeakSeqLowerSemicontinuous (G : ShellGeometry) {ε lam mu : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hmu : 0 < mu) (f : ForceField G) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun η : AdmissibleSpace G ↦ (totalEnergy G ε lam mu f η : EReal)) := by
  have hforce : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun η : AdmissibleSpace G ↦ (forceFunctional G f η : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual (forceFunctional G f)
  have hstored : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun η : AdmissibleSpace G ↦ (strainEnergy G ε lam mu (strainTuple G η) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro η₀ η hlim
    have hrot_weak (α : Fin 2) :
        Tendsto (fun n ↦ toWeakSpace ℝ (W1p0 volume G.Ω 2) (normalRot G (η n) α)) atTop
          (𝓝 (toWeakSpace ℝ (W1p0 volume G.Ω 2) (normalRot G η₀ α))) := by
      let φL : AdmissibleSpace G →L[ℝ] W1p0 volume G.Ω 2 :=
        (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume G.Ω 2) α).comp (normalRotL G)
      have hterm (ζ : AdmissibleSpace G) : normalRot G ζ α = φL ζ :=
        congrFun (congrArg WithLp.ofLp (normalRotL_apply G ζ).symm) α
      have hfn : (fun n ↦ toWeakSpace ℝ (W1p0 volume G.Ω 2) (normalRot G (η n) α)) =
          fun n ↦ toWeakSpace ℝ (W1p0 volume G.Ω 2) (φL (η n)) :=
        funext fun n ↦ congrArg (toWeakSpace ℝ (W1p0 volume G.Ω 2)) (hterm (η n))
      exact (tendsto_congr fun n ↦
          (congrArg (toWeakSpace ℝ (W1p0 volume G.Ω 2)) (hterm (η n))).symm).mp
        ((congrArg (fun x ↦ Tendsto _ atTop (𝓝 (toWeakSpace ℝ (W1p0 volume G.Ω 2) x)))
          (hterm η₀)).mpr (tendsto_toWeakSpace_clm φL hlim))
    have hrot_bdd (α : Fin 2) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(normalRot G (η n) α : W1p volume G.Ω 2)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hrot_weak α).isBounded_range_of_toWeakSpace
      exact ⟨max 0 C, le_max_left 0 C, fun n ↦ (hC _ (mem_range_self n)).trans (le_max_right 0 C)⟩
    have hrot_strong (α : Fin 2) :
        Tendsto (fun n ↦ W1p.value (normalRot G (η n) α : W1p volume G.Ω 2)) atTop
          (𝓝 (W1p.value (normalRot G η₀ α : W1p volume G.Ω 2))) :=
      (tendsto_congr fun n ↦ W1p0.valueL_apply (normalRot G (η n) α)).mp
        ((congrArg (fun x ↦ Tendsto _ atTop (𝓝 x))
            (W1p0.valueL_apply (normalRot G η₀ α)).symm).mpr
          (tendsto_of_tendsto_toWeakSpace_of_isCompactOperator
            (TauCeti.W1p0.isCompactOperator_valueL (by norm_num) G.hb) (hrot_weak α)))
    have hmem_weak (α β : Fin 2) :
        Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (modifiedMembraneStrain G (η n) α β)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (modifiedMembraneStrain G η₀ α β))) := by
      have hlin_weak :
          Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              (linearMembraneStrain G (η n) α β)) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              (linearMembraneStrain G η₀ α β))) := by
        let γL := linearMembraneStrainL G α β
        have hterm (ζ : AdmissibleSpace G) : linearMembraneStrain G ζ α β = γL ζ :=
          (linearMembraneStrainL_apply G α β ζ).symm
        exact (tendsto_congr fun n ↦
            (congrArg (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))))
              (hterm (η n))).symm).mp
          ((congrArg (fun x ↦
              Tendsto _ atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) x)))
            (hterm η₀)).mpr (tendsto_toWeakSpace_clm γL hlim))
      have hprod_weak := tendsto_toWeakSpace_w1p0MulL2 G
        (hrot_bdd α) (hrot_bdd β) (hrot_strong α) (hrot_strong β)
      have hsmul_weak :
          Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              ((1 / 2 : ℝ) • w1p0MulL2 G (normalRot G (η n) α) (normalRot G (η n) β))) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              ((1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η₀ α) (normalRot G η₀ β)))) :=
        tendsto_toWeakSpace_clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ
          (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))) hprod_weak
      have hterm_mem (ζ : AdmissibleSpace G) :
          toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (modifiedMembraneStrain G ζ α β) =
          toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              (linearMembraneStrain G ζ α β) +
            toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
              ((1 / 2 : ℝ) • w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β)) :=
        (congrArg (toWeakSpace ℝ _) (modifiedMembraneStrain_def G ζ α β)).trans (map_add _ _ _)
      exact (tendsto_congr fun n ↦ (hterm_mem (η n)).symm).mp
        ((congrArg (fun x ↦ Tendsto _ atTop (𝓝 x)) (hterm_mem η₀)).mpr (hlin_weak.add hsmul_weak))
    have hbend_weak (α β : Fin 2) :
        Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (modifiedBendingStrain G (η n) α β)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
            (modifiedBendingStrain G η₀ α β))) := by
      let ρL := modifiedBendingStrainL G α β
      have hterm (ζ : AdmissibleSpace G) : modifiedBendingStrain G ζ α β = ρL ζ :=
        (modifiedBendingStrainL_apply G α β ζ).symm
      exact (tendsto_congr fun n ↦
          (congrArg (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))))
            (hterm (η n))).symm).mp
        ((congrArg (fun x ↦
            Tendsto _ atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) x)))
          (hterm η₀)).mpr (tendsto_toWeakSpace_clm ρL hlim))
    have hstrain_weak :
        Tendsto (fun n ↦ toWeakSpace ℝ (StrainSpace G) (strainTuple G (η n))) atTop
          (𝓝 (toWeakSpace ℝ (StrainSpace G) (strainTuple G η₀))) :=
      tendsto_toWeakSpace_prod
        (tendsto_toWeakSpace_fin2_pi fun p ↦ hmem_weak p.1 p.2)
        (tendsto_toWeakSpace_fin2_pi fun p ↦ hbend_weak p.1 p.2)
    have hconv := (convexOn_strainEnergy G hε hlam hmu).isWeakSeqLowerSemicontinuousOn_coe
      isClosed_univ
      ((continuous_strainEnergy G ε lam mu).lowerSemicontinuous.lowerSemicontinuousOn univ)
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff] at hconv
    exact hconv (mem_univ η₀) (fun _ ↦ mem_univ _) hstrain_weak
  have heq (ζ : AdmissibleSpace G) :
      (totalEnergy G ε lam mu f ζ : EReal) =
        (strainEnergy G ε lam mu (strainTuple G ζ) : EReal) +
          (forceFunctional G f ζ : EReal) := by
    have hforce_neg :
        (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G ζ i y) * areaElement G.θ y) =
          -forceFunctional G f ζ :=
      (neg_neg _).symm.trans (congrArg Neg.neg (forceFunctional_apply G f ζ)).symm
    have hreal : totalEnergy G ε lam mu f ζ =
        strainEnergy G ε lam mu (strainTuple G ζ) + forceFunctional G f ζ :=
      (totalEnergy_def G ε lam mu f ζ).trans
        ((congrArg₂ (· - ·) (strainEnergy_eq_integral G ε lam mu ζ).symm hforce_neg).trans
          (sub_neg_eq_add _ _))
    exact (congrArg (fun r : ℝ ↦ (r : EReal)) hreal).trans (EReal.coe_add _ _)
  exact (congrArg (TauCeti.IsWeakSeqLowerSemicontinuous (E := AdmissibleSpace G)) (funext heq)).mpr
    (hstored.add hforce)

end WeakLowerSemicontinuity

end Papers.arxiv_2411_17405

end
