/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kakol, Arkady Leiderman, "On the
   product of Weak Asplund locally convex spaces", arXiv:2412.10221,
   https://arxiv.org/abs/2412.10221v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Asplund.Defs

/-!
# Epigraph Cone Seminorms on $E \times \mathbb{R}$

This module provides the continuous cone-seminorm construction on $E \times \mathbb{R}$ used in
Section 1 of Jerzy Kąkol and Arkady Leiderman, *"On the product of Weak
Asplund locally convex spaces"* (`arXiv:2412.10221v1`) to reduce Gâteaux and Fréchet
differentiability of continuous convex functions on a locally convex space $E$ to continuous
seminorms on $E \times \mathbb{R}$ (Eyland–Sharp 1992).
-/

namespace Papers.arxiv_2412_10221

public section

open Filter Set Topology
open scoped Pointwise NNReal

/-- Algebraic difference-quotient identity relating directional derivatives of a seminorm $q$ on
$E \times \mathbb{R}$ at $(x_0, 1)$ in direction $(u, \tau)$ to directional derivatives of
$x \mapsto q(x, 1)$ at $x_0$ in direction $u - \tau x_0$. -/
theorem seminorm_quotient_diff_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ (E × ℝ)) (x₀ u : E) (τ t : ℝ) (ht : t ≠ 0) (hpos : 0 < 1 + t * τ) :
    let s : ℝ := t / (1 + t * τ)
    (q (x₀ + t • u, 1 + t * τ) - q (x₀, 1)) / t =
      (q (x₀ + s • (u - τ • x₀), 1) - q (x₀, 1)) / s + τ * q (x₀, 1) := by
  intro s
  have hs_ne : s ≠ 0 := div_ne_zero ht hpos.ne'
  have hvec : (x₀ + t • u, 1 + t * τ) = (1 + t * τ) • (x₀ + s • (u - τ • x₀), (1 : ℝ)) := by
    refine Prod.ext ?_ (by simp)
    change x₀ + t • u = (1 + t * τ) • (x₀ + s • (u - τ • x₀))
    rw [smul_add, smul_smul]
    have hmul : (1 + t * τ) * s = t := mul_div_cancel₀ t hpos.ne'
    rw [hmul, add_smul, one_smul, smul_sub, mul_smul]
    abel_nf
  have hq : q (x₀ + t • u, 1 + t * τ) = (1 + t * τ) * q (x₀ + s • (u - τ • x₀), 1) := by
    rw [hvec, map_smul_eq_mul, Real.norm_of_nonneg hpos.le]
  rw [hq]
  have hs_inv : s⁻¹ = (1 + t * τ) / t := inv_div t (1 + t * τ)
  calc ((1 + t * τ) * q (x₀ + s • (u - τ • x₀), 1) - q (x₀, 1)) / t
      = ((1 + t * τ) / t) * (q (x₀ + s • (u - τ • x₀), 1) - q (x₀, 1)) + τ * q (x₀, 1) := by
        field_simp [ht]; ring
    _ = (q (x₀ + s • (u - τ • x₀), 1) - q (x₀, 1)) / s + τ * q (x₀, 1) := by
        rw [← hs_inv, div_eq_inv_mul]

/-- If $x \mapsto q(x, 1)$ is Gâteaux differentiable at $x_0$, then the seminorm $q$ on
$E \times \mathbb{R}$ is Gâteaux differentiable at $(x_0, 1)$. -/
theorem seminorm_gateaux_at_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (q : Seminorm ℝ (E × ℝ)) {x₀ : E}
    (hx₀ : TVSGateauxDifferentiableAt ℝ (fun x ↦ q (x, 1)) x₀) :
    TVSGateauxDifferentiableAt ℝ q (x₀, 1) := by
  obtain ⟨L, hL⟩ := hx₀
  let f₀ : ℝ := q (x₀, 1)
  let M : StrongDual ℝ (E × ℝ) :=
    L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      ((f₀ - L x₀) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)
  refine ⟨M, hasTVSGateauxDerivAt_real_iff.mpr fun ⟨u, τ⟩ ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hL_w⟩ := hasTVSGateauxDerivAt_real_iff.mp hL (u - τ • x₀) ε hε
  let δ : ℝ := min ((2 * (|τ| + 1))⁻¹) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos hδ₁)
  refine ⟨δ, hδ, fun t ht0 htd ↦ ?_⟩
  have htau : |t * τ| < 1 / 2 := by
    rw [abs_mul]
    calc |t| * |τ| ≤ |t| * (|τ| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < (2 * (|τ| + 1))⁻¹ * (|τ| + 1) :=
          mul_lt_mul_of_pos_right (htd.trans_le (min_le_left _ _)) (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : 0 < |τ| + 1).ne']
  have hpos : 0 < 1 + t * τ := by linarith [(abs_lt.mp htau).1]
  let s : ℝ := t / (1 + t * τ)
  have hs0 : 0 < |s| := by
    dsimp [s]; rw [abs_div, abs_of_pos hpos]; exact div_pos ht0 hpos
  have hsd : |s| < δ₁ := by
    dsimp [s]; rw [abs_div, abs_of_pos hpos]
    have h1 : |t| / (1 + t * τ) ≤ |t| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) (by linarith [(abs_lt.mp htau).1])
    have h2 : |t| / (1 / 2) = 2 * |t| := by ring
    have h3 : 2 * |t| < δ₁ := by linarith [htd.trans_le (min_le_right _ _)]
    exact h1.trans_lt (h2 ▸ h3)
  have hid := seminorm_quotient_diff_id q x₀ u τ t (abs_pos.mp ht0) hpos
  have hM_eq : M (u, τ) = L (u - τ • x₀) + τ * f₀ := by
    change L u + (f₀ - L x₀) * τ = L (u - τ • x₀) + τ * f₀
    rw [map_sub, map_smul, smul_eq_mul]; ring
  change |(q (x₀ + t • u, 1 + t * τ) - q (x₀, 1)) / t - M (u, τ)| < ε
  rw [hid, hM_eq]
  convert hL_w s hs0 hsd using 2
  ring

/-- If $x \mapsto q(x, 1)$ is bornologically Fréchet differentiable at $x_0$, then the seminorm
$q$ on $E \times \mathbb{R}$ is bornologically Fréchet differentiable at $(x_0, 1)$. -/
theorem seminorm_born_at_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (q : Seminorm ℝ (E × ℝ)) {x₀ : E}
    (hx₀ : BornDifferentiableAt ℝ (fun x ↦ q (x, 1)) x₀) :
    BornDifferentiableAt ℝ q (x₀, 1) := by
  obtain ⟨L, hL⟩ := hx₀
  let f₀ : ℝ := q (x₀, 1)
  let M : StrongDual ℝ (E × ℝ) :=
    L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      ((f₀ - L x₀) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)
  refine ⟨M, hasBornFDerivAt_real_iff.mpr fun B hB ε hε ↦ ?_⟩
  have hB_snd : Bornology.IsVonNBounded ℝ (Prod.snd '' B) :=
    hB.image (ContinuousLinearMap.snd ℝ E ℝ)
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ B, |z.2| ≤ K := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp
      ((NormedSpace.isVonNBounded_iff ℝ).mp hB_snd)
    refine ⟨max 1 r, le_max_left _ _, fun z hz ↦ ?_⟩
    have h1 : |z.2| ≤ r := by simpa [Real.norm_eq_abs] using hr z.2 (mem_image_of_mem _ hz)
    exact h1.trans (le_max_right _ _)
  let C : Set E := (fun z : E × ℝ ↦ z.1 - z.2 • x₀) '' B
  have hC : Bornology.IsVonNBounded ℝ C := by
    have h1 : Bornology.IsVonNBounded ℝ (Prod.fst '' B) :=
      hB.image (ContinuousLinearMap.fst ℝ E ℝ)
    have h2 : Bornology.IsVonNBounded ℝ ((fun r : ℝ ↦ r • x₀) '' (Prod.snd '' B)) :=
      hB_snd.image (ContinuousLinearMap.toSpanSingleton ℝ x₀)
    refine (h1.sub h2).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, mem_image_of_mem _ hz, z.2 • x₀, ⟨z.2, mem_image_of_mem _ hz, rfl⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hL_C⟩ := hasBornFDerivAt_real_iff.mp hL C hC ε hε
  let δ : ℝ := min ((2 * K)⁻¹) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos hδ₁)
  refine ⟨δ, hδ, fun t ht0 htd z hz ↦ ?_⟩
  have htau : |t * z.2| < 1 / 2 := by
    rw [abs_mul]
    calc |t| * |z.2| ≤ |t| * K := mul_le_mul_of_nonneg_left (hK z hz) (abs_nonneg t)
      _ < (2 * K)⁻¹ * K := mul_lt_mul_of_pos_right (htd.trans_le (min_le_left _ _)) (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : 0 < K).ne']
  have hpos : 0 < 1 + t * z.2 := by linarith [(abs_lt.mp htau).1]
  let s : ℝ := t / (1 + t * z.2)
  have hs0 : 0 < |s| := by
    dsimp [s]; rw [abs_div, abs_of_pos hpos]; exact div_pos ht0 hpos
  have hsd : |s| < δ₁ := by
    dsimp [s]; rw [abs_div, abs_of_pos hpos]
    have h1 : |t| / (1 + t * z.2) ≤ |t| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) (by linarith [(abs_lt.mp htau).1])
    have h2 : |t| / (1 / 2) = 2 * |t| := by ring
    have h3 : 2 * |t| < δ₁ := by linarith [htd.trans_le (min_le_right _ _)]
    exact h1.trans_lt (h2 ▸ h3)
  have hid := seminorm_quotient_diff_id q x₀ z.1 z.2 t (abs_pos.mp ht0) hpos
  have hM_eq : M z = L (z.1 - z.2 • x₀) + z.2 * f₀ := by
    change L z.1 + (f₀ - L x₀) * z.2 = L (z.1 - z.2 • x₀) + z.2 * f₀
    rw [map_sub, map_smul, smul_eq_mul]; ring
  change |(q (x₀ + t • z.1, 1 + t * z.2) - q (x₀, 1)) / t - M z| < ε
  rw [hid, hM_eq]
  convert hL_C s hs0 hsd (z.1 - z.2 • x₀) ⟨z, hz, rfl⟩ using 2
  ring

/-- Radial scale invariance of Gâteaux differentiability for a seminorm $q$. -/
theorem seminorm_gateaux_smul_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (q : Seminorm ℝ F) (z : F) {r : ℝ} (hr : r ≠ 0) :
    TVSGateauxDifferentiableAt ℝ q (r • z) ↔ TVSGateauxDifferentiableAt ℝ q z := by
  let e : F →L[ℝ] F := r • ContinuousLinearMap.id ℝ F
  let e' : F →L[ℝ] F := r⁻¹ • ContinuousLinearMap.id ℝ F
  have hq : EqOn (fun w : F ↦ |r⁻¹| * q (e w)) q Set.univ := fun w _ ↦ by
    change |r⁻¹| * q (r • w) = q w
    rw [map_smul_eq_mul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, inv_mul_cancel₀ hr,
      abs_one, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, hL⟩ := h
    have h1 : TVSGateauxDifferentiableAt ℝ (fun w : F ↦ |r⁻¹| * q (e w)) z :=
      ⟨|r⁻¹| • (L.comp e), fun v ↦ ((hL.comp_continuousLinearMap e) v).const_smul |r⁻¹|⟩
    exact h1.congr_of_isOpen hq isOpen_univ (mem_univ z)
  · have hq' : EqOn (fun w : F ↦ |r| * q (e' w)) q Set.univ := fun w _ ↦ by
      change |r| * q (r⁻¹ • w) = q w
      rw [map_smul_eq_mul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hr,
        abs_one, one_mul]
    obtain ⟨L, hL⟩ := h
    have hz : e' (r • z) = z := by
      change r⁻¹ • (r • z) = z
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    have h1 : TVSGateauxDifferentiableAt ℝ (fun w : F ↦ |r| * q (e' w)) (r • z) :=
      ⟨|r| • (L.comp e'), fun v ↦ (((hz ▸ hL).comp_continuousLinearMap e') v).const_smul |r|⟩
    exact h1.congr_of_isOpen hq' isOpen_univ (mem_univ (r • z))

/-- Radial scale invariance of bornological Fréchet differentiability for a seminorm $q$. -/
theorem seminorm_born_smul_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (q : Seminorm ℝ F) (z : F) {r : ℝ} (hr : r ≠ 0) :
    BornDifferentiableAt ℝ q (r • z) ↔ BornDifferentiableAt ℝ q z := by
  let e : F →L[ℝ] F := r • ContinuousLinearMap.id ℝ F
  let e' : F →L[ℝ] F := r⁻¹ • ContinuousLinearMap.id ℝ F
  have hq : EqOn (fun w : F ↦ |r⁻¹| * q (e w)) q Set.univ := fun w _ ↦ by
    change |r⁻¹| * q (r • w) = q w
    rw [map_smul_eq_mul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, inv_mul_cancel₀ hr,
      abs_one, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : BornDifferentiableAt ℝ (fun w : F ↦ |r⁻¹| * q (e w)) z :=
      (h.comp_continuousLinearMap e).const_smul |r⁻¹|
    exact h1.congr_of_isOpen hq isOpen_univ (mem_univ z)
  · have hq' : EqOn (fun w : F ↦ |r| * q (e' w)) q Set.univ := fun w _ ↦ by
      change |r| * q (r⁻¹ • w) = q w
      rw [map_smul_eq_mul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hr,
        abs_one, one_mul]
    have hz : e' (r • z) = z := by
      change r⁻¹ • (r • z) = z
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    have h1 : BornDifferentiableAt ℝ (fun w : F ↦ |r| * q (e' w)) (r • z) :=
      ((hz ▸ h).comp_continuousLinearMap e').const_smul |r|
    exact h1.congr_of_isOpen hq' isOpen_univ (mem_univ (r • z))

/-- **Epigraph cone seminorm construction**: Given a continuous convex function
$f : E \to \mathbb{R}$ on a locally convex space $E$ and $x_0 \in E$, there exist a continuous
seminorm $p_0$ on $E$ and a continuous seminorm $q_h$ on $E \times \mathbb{R}$ such that
$q_h(u, 1) = f(x_0 + u) - f(x_0) + 9/2$ on the open neighborhood $\{u \in E : p_0(u) < 1/2\}$. -/
theorem exists_cone_seminorm_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (f : E → ℝ) (hf_cont : Continuous f)
    (hf_conv : ConvexOn ℝ Set.univ f) (x₀ : E) :
    ∃ (p₀ : Seminorm ℝ E) (q_h : Seminorm ℝ (E × ℝ)),
      Continuous p₀ ∧ Continuous q_h ∧
      EqOn (fun u : E ↦ q_h (u, 1)) (fun u : E ↦ f (x₀ + u) - f x₀ + 9 / 2)
        {u : E | p₀ u < 1 / 2} := by
  let f₀ : E → ℝ := fun u ↦ f (x₀ + u) - f x₀
  have hf₀_cont : Continuous f₀ := (hf_cont.comp (continuous_const_add x₀)).sub continuous_const
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hcomb : x₀ + (a • u + b • v) = a • (x₀ + u) + b • (x₀ + v) := by
      calc x₀ + (a • u + b • v) = (a + b) • x₀ + (a • u + b • v) := by rw [hab, one_smul]
        _ = a • (x₀ + u) + b • (x₀ + v) := by rw [add_smul, smul_add, smul_add]; abel
    dsimp only [f₀]; rw [hcomb]
    have hcv := hf_conv.2 (mem_univ (x₀ + u)) (mem_univ (x₀ + v)) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    have hsum : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
    linarith
  have hW_nhds : {u : E | |f₀ u| ≤ 1} ∈ 𝓝 (0 : E) := by
    have hsub : f₀ ⁻¹' Metric.closedBall (f₀ 0) 1 ⊆ {u : E | |f₀ u| ≤ 1} := fun u hu ↦ by
      simpa [Metric.closedBall, Real.dist_eq, hf₀_zero] using hu
    exact Filter.mem_of_superset
      (hf₀_cont.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (f₀ 0) zero_lt_one)) hsub
  rcases (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp
    (Filter.inter_mem hW_nhds (neg_mem_nhds_zero E hW_nhds)) with ⟨S, ⟨hS0, hSo, hSc⟩, hSW⟩
  let U₀ : Set E := S ∩ -S
  have hU₀_zero : (0 : E) ∈ U₀ := ⟨hS0, by simpa using hS0⟩
  have hU₀_open : IsOpen U₀ := hSo.inter hSo.neg
  have hU₀_conv : Convex ℝ U₀ := hSc.inter hSc.neg
  have hU₀_symm : ∀ {u : E}, u ∈ U₀ → -u ∈ U₀ := fun ⟨h1, h2⟩ ↦
    ⟨by simpa using h2, by simpa using h1⟩
  have hU₀_bal : Balanced ℝ U₀ := by
    intro r hr x hx
    rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
    rw [Real.norm_eq_abs] at hr
    rcases le_or_gt 0 r with hr0 | hr0
    · have hr1 : r ≤ 1 := (le_abs_self r).trans hr
      have hmem := hU₀_conv hU₀_zero hu (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
      simpa using hmem
    · have hnr0 : 0 ≤ -r := by linarith
      have hnr1 : -r ≤ 1 := (neg_le_abs r).trans hr
      have hmem := hU₀_conv hU₀_zero (hU₀_symm hu) (sub_nonneg.mpr hnr1) hnr0
        (sub_add_cancel 1 (-r))
      simpa [neg_smul, smul_neg] using hmem
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : E) := hU₀_open.mem_nhds hU₀_zero
  have hU₀_abs : Absorbent ℝ U₀ := absorbent_nhds_zero hU₀_nhds
  let p₀ : Seminorm ℝ E := gaugeSeminorm hU₀_bal hU₀_conv hU₀_abs
  have hp₀_coe : (p₀ : E → ℝ) = gauge U₀ := rfl
  have hp₀_cont : Continuous p₀ := hp₀_coe ▸ continuous_gauge hU₀_conv hU₀_nhds
  have hp₀_lt : {u : E | p₀ u < 1} = U₀ := by
    simpa [hp₀_coe] using setOfPred_gauge_lt_one_eq_self_of_isOpen hU₀_conv hU₀_zero hU₀_open
  have hp₀_sub : ∀ u : E, p₀ u < 1 → |f₀ u| ≤ 1 := fun u hu ↦
    (hSW (show u ∈ id S from (hp₀_lt ▸ hu : u ∈ U₀).1)).1
  let W₀ : Set E := {u : E | p₀ u < 1 / 2}
  have h0W₀ : (0 : E) ∈ W₀ := by change p₀ 0 < 1 / 2; simp
  have hW₀_conv : Convex ℝ W₀ := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    change p₀ (a • u₁ + b • u₂) < 1 / 2
    have h1 : p₀ u₁ < 1 / 2 := hu₁
    have h2 : p₀ u₂ < 1 / 2 := hu₂
    calc p₀ (a • u₁ + b • u₂) ≤ p₀ (a • u₁) + p₀ (b • u₂) := map_add_le_add p₀ _ _
      _ = a * p₀ u₁ + b * p₀ u₂ := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * (1 / 2) + b * (1 / 2) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using h2
          · have : b * p₀ u₂ ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left h2.le hb
            nlinarith
      _ = 1 / 2 := by nlinarith
  have hf₀_lip : ∀ {x u : E}, x ∈ W₀ → u ∈ W₀ → f₀ x - f₀ u ≤ 4 * p₀ (x - u) := by
    intro x u hxW₀ huW₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ρ : ℝ := p₀ (x - u) + ε / 4
    have hρ_pos : 0 < ρ := add_pos_of_nonneg_of_pos (apply_nonneg p₀ _) (by positivity)
    have h12ρ_pos : 0 < 1 + 2 * ρ := by positivity
    let z : E := x + (2 * ρ)⁻¹ • (x - u)
    have hpz : p₀ z < 1 := by
      have hpx : p₀ x < 1 / 2 := hxW₀
      have hpxu : p₀ (x - u) < ρ := lt_add_of_pos_right _ (by positivity)
      calc p₀ z ≤ p₀ x + p₀ ((2 * ρ)⁻¹ • (x - u)) := map_add_le_add p₀ _ _
        _ = p₀ x + (2 * ρ)⁻¹ * p₀ (x - u) := by
            rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
        _ < 1 / 2 + (2 * ρ)⁻¹ * ρ := by gcongr
        _ = 1 := by field_simp [hρ_pos.ne']; ring
    have hcomb : (1 / (1 + 2 * ρ)) • u + (2 * ρ / (1 + 2 * ρ)) • z = x := by
      dsimp only [z]; rw [smul_add, smul_smul]
      have hmul : (2 * ρ / (1 + 2 * ρ)) * (2 * ρ)⁻¹ = 1 / (1 + 2 * ρ) := by
        field_simp [hρ_pos.ne', h12ρ_pos.ne']
      rw [hmul, smul_sub]
      have hsum : (2 * ρ / (1 + 2 * ρ)) + (1 / (1 + 2 * ρ)) = 1 := by
        field_simp [h12ρ_pos.ne']; ring
      calc (1 / (1 + 2 * ρ)) • u + ((2 * ρ / (1 + 2 * ρ)) • x +
            ((1 / (1 + 2 * ρ)) • x - (1 / (1 + 2 * ρ)) • u))
          = (2 * ρ / (1 + 2 * ρ) + 1 / (1 + 2 * ρ)) • x + 0 := by rw [add_smul]; abel
        _ = x := by rw [hsum, one_smul, add_zero]
    have hc := hf₀_conv.2 (mem_univ u) (mem_univ z)
      (div_nonneg zero_le_one h12ρ_pos.le)
      (div_nonneg (mul_nonneg zero_le_two hρ_pos.le) h12ρ_pos.le)
      (by field_simp [h12ρ_pos.ne'])
    rw [hcomb] at hc; simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_left hc h12ρ_pos.le
    have hsimp : (1 + 2 * ρ) * (1 / (1 + 2 * ρ) * f₀ u + 2 * ρ / (1 + 2 * ρ) * f₀ z) =
        f₀ u + 2 * ρ * f₀ z := by field_simp [h12ρ_pos.ne']
    rw [hsimp] at hmul
    have hfz : f₀ z ≤ 1 := (abs_le.mp (hp₀_sub z hpz)).2
    have hfx : -1 ≤ f₀ x := (abs_le.mp (hp₀_sub x (lt_trans hxW₀ (by norm_num)))).1
    have h4ρ : 4 * ρ = 4 * p₀ (x - u) + ε := by dsimp only [ρ]; ring
    nlinarith
  let S_inf : E → Set ℝ := fun x ↦ (fun u ↦ f₀ u + 5 * p₀ (x - u)) '' W₀
  have hS_ne : ∀ x : E, (S_inf x).Nonempty := fun x ↦ ⟨_, 0, h0W₀, rfl⟩
  have hS_lb : ∀ (x : E) {u : E}, u ∈ W₀ → 5 * p₀ x - 7 / 2 ≤ f₀ u + 5 * p₀ (x - u) := by
    intro x u huW₀
    have hpu : p₀ u < 1 / 2 := huW₀
    have hfu : -1 ≤ f₀ u := (abs_le.mp (hp₀_sub u (lt_trans hpu (by norm_num)))).1
    have htri : p₀ x ≤ p₀ (x - u) + p₀ u := by
      simpa only [sub_add_cancel] using map_add_le_add p₀ (x - u) u
    linarith
  have hS_bdd : ∀ x : E, BddBelow (S_inf x) := fun x ↦
    ⟨5 * p₀ x - 7 / 2, by rintro _ ⟨u, hu, rfl⟩; exact hS_lb x hu⟩
  let g₀ : E → ℝ := fun x ↦ sInf (S_inf x)
  have hg₀_bounds : ∀ x : E, 5 * p₀ x - 7 / 2 ≤ g₀ x ∧ g₀ x ≤ 5 * p₀ x := fun x ↦ by
    refine ⟨le_csInf (hS_ne x) (by rintro _ ⟨u, hu, rfl⟩; exact hS_lb x hu), ?_⟩
    simpa [hf₀_zero] using csInf_le (hS_bdd x) ⟨0, h0W₀, rfl⟩
  have hg₀_lip : ∀ x y : E, |g₀ x - g₀ y| ≤ 5 * p₀ (x - y) := by
    have hone : ∀ x y : E, g₀ x - g₀ y ≤ 5 * p₀ (x - y) := fun x y ↦ by
      suffices g₀ x - 5 * p₀ (x - y) ≤ g₀ y by linarith
      refine le_csInf (hS_ne y) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hle : g₀ x ≤ f₀ u + 5 * p₀ (x - u) := csInf_le (hS_bdd x) ⟨u, hu, rfl⟩
      have htri : p₀ (x - u) ≤ p₀ (x - y) + p₀ (y - u) := by
        simpa [sub_add_sub_cancel] using map_add_le_add p₀ (x - y) (y - u)
      linarith
    intro x y
    refine abs_le.mpr ⟨?_, hone x y⟩
    have hsym : p₀ (y - x) = p₀ (x - y) := by
      simpa [neg_sub] using map_neg_eq_map p₀ (x - y)
    linarith [hone y x]
  have hg₀_cont : Continuous g₀ := by
    rw [continuous_iff_continuousAt]; intro y
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have h0 : ContinuousAt (fun x : E ↦ 5 * p₀ (x - y)) y := by fun_prop
    filter_upwards [h0.eventually (gt_mem_nhds (by simpa using hε : 5 * p₀ (y - y) < ε))] with x hx
    rw [Real.dist_eq]; exact (hg₀_lip x y).trans_lt hx
  have hg₀_conv : ConvexOn ℝ Set.univ g₀ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hlt₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₁) (lt_add_of_pos_right (g₀ x₁) (half_pos hε))
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hlt₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₂) (lt_add_of_pos_right (g₀ x₂) (half_pos hε))
    let u : E := a • u₁ + b • u₂
    have hgle : g₀ (a • x₁ + b • x₂) ≤ f₀ u + 5 * p₀ ((a • x₁ + b • x₂) - u) :=
      csInf_le (hS_bdd _) ⟨u, hW₀_conv hu₁ hu₂ ha hb hab, rfl⟩
    have hfu : f₀ u ≤ a * f₀ u₁ + b * f₀ u₂ := by
      simpa only [smul_eq_mul] using hf₀_conv.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    have hsub : (a • x₁ + b • x₂) - u = a • (x₁ - u₁) + b • (x₂ - u₂) := by
      dsimp only [u]; rw [smul_sub, smul_sub]; abel
    have hp_le : p₀ ((a • x₁ + b • x₂) - u) ≤ a * p₀ (x₁ - u₁) + b * p₀ (x₂ - u₂) := by
      rw [hsub]
      refine (map_add_le_add p₀ _ _).trans_eq ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 : a * (f₀ u₁ + 5 * p₀ (x₁ - u₁)) ≤ a * (g₀ x₁ + ε / 2) :=
      mul_le_mul_of_nonneg_left hlt₁.le ha
    have h2 : b * (f₀ u₂ + 5 * p₀ (x₂ - u₂)) ≤ b * (g₀ x₂ + ε / 2) :=
      mul_le_mul_of_nonneg_left hlt₂.le hb
    have hsum_ε : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; linarith
  let p : Seminorm ℝ E := (5 : ℝ≥0) • p₀
  have hp_apply : ∀ x : E, p x = 5 * p₀ x := fun _ ↦ rfl
  let h : E → ℝ := fun x ↦ g₀ x + 9 / 2
  have hh_bounds : ∀ x : E, p x + 1 ≤ h x ∧ h x ≤ p x + 9 / 2 := fun x ↦ by
    obtain ⟨hb1, hb2⟩ := hg₀_bounds x
    dsimp only [h]; rw [hp_apply]; constructor <;> linarith
  have hh_lip : ∀ x y : E, |h x - h y| ≤ p (x - y) := fun x y ↦ by
    dsimp only [h]; rw [hp_apply]; simpa [add_sub_add_right_eq_sub] using hg₀_lip x y
  have hh_conv : ConvexOn ℝ Set.univ h := hg₀_conv.add_const (9 / 2)
  let q_fun : E × ℝ → ℝ := fun z ↦ if z.2 = 0 then p z.1 else |z.2| * h (z.2⁻¹ • z.1)
  have hq_nn : ∀ z : E × ℝ, 0 ≤ q_fun z := fun z ↦ by
    dsimp only [q_fun]; split_ifs with hr
    · exact apply_nonneg p z.1
    · have : 0 ≤ h (z.2⁻¹ • z.1) := by
        linarith [apply_nonneg p (z.2⁻¹ • z.1), (hh_bounds (z.2⁻¹ • z.1)).1]
      exact mul_nonneg (abs_nonneg z.2) this
  have hq_ge_p : ∀ z : E × ℝ, p z.1 ≤ q_fun z := fun z ↦ by
    dsimp only [q_fun]; split_ifs with hr
    · exact le_rfl
    · have h1 : p (z.2⁻¹ • z.1) ≤ h (z.2⁻¹ • z.1) := by linarith [(hh_bounds (z.2⁻¹ • z.1)).1]
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg z.2)
      rwa [← Real.norm_eq_abs, ← map_smul_eq_mul, smul_smul,
        mul_inv_cancel₀ hr, one_smul] at h2
  have hq_le_p : ∀ z : E × ℝ, q_fun z ≤ p z.1 + (9 / 2) * |z.2| := fun z ↦ by
    dsimp only [q_fun]; split_ifs with hr
    · simp [hr]
    · have h1 := mul_le_mul_of_nonneg_left (hh_bounds (z.2⁻¹ • z.1)).2 (abs_nonneg z.2)
      have h2 : |z.2| * p (z.2⁻¹ • z.1) = p z.1 := by
        rw [← Real.norm_eq_abs, ← map_smul_eq_mul, smul_smul, mul_inv_cancel₀ hr, one_smul]
      linarith [show |z.2| * (p (z.2⁻¹ • z.1) + 9 / 2) =
        |z.2| * p (z.2⁻¹ • z.1) + (9 / 2) * |z.2| by ring]
  have hq_smul : ∀ (c : ℝ) (z : E × ℝ), q_fun (c • z) = |c| * q_fun z := fun c z ↦ by
    by_cases hc : c = 0
    · simp [hc, q_fun]
    · by_cases hz2 : z.2 = 0
      · dsimp only [q_fun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        simp [hz2, map_smul_eq_mul, Real.norm_eq_abs]
      · have hcz2 : c * z.2 ≠ 0 := mul_ne_zero hc hz2
        dsimp only [q_fun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        simp only [hcz2, hz2, ↓reduceIte, abs_mul, mul_assoc]
        congr 2
        rw [mul_inv, mul_comm c⁻¹ z.2⁻¹, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hq_pos_add : ∀ {x₁ x₂ : E} {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ →
      q_fun (x₁ + x₂, r₁ + r₂) ≤ q_fun (x₁, r₁) + q_fun (x₂, r₂) := by
    intro x₁ x₂ r₁ r₂ hr₁ hr₂
    have hr12 : 0 < r₁ + r₂ := by linarith
    dsimp only [q_fun]
    simp only [hr12.ne', hr₁.ne', hr₂.ne', ↓reduceIte,
      abs_of_pos hr12, abs_of_pos hr₁, abs_of_pos hr₂]
    let a : ℝ := r₁ / (r₁ + r₂)
    let b : ℝ := r₂ / (r₁ + r₂)
    have ha : 0 ≤ a := div_nonneg hr₁.le hr12.le
    have hb : 0 ≤ b := div_nonneg hr₂.le hr12.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hr12.ne']
    have hcomb : (r₁ + r₂)⁻¹ • (x₁ + x₂) = a • (r₁⁻¹ • x₁) + b • (r₂⁻¹ • x₂) := by
      dsimp only [a, b]; rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp [hr₁.ne', hr₂.ne', hr12.ne']
    rw [hcomb]
    have hc := hh_conv.2 (mem_univ (r₁⁻¹ • x₁)) (mem_univ (r₂⁻¹ • x₂)) ha hb hab
    simp only [smul_eq_mul] at hc
    have h1 : (r₁ + r₂) * a = r₁ := mul_div_cancel₀ r₁ hr12.ne'
    have h2 : (r₁ + r₂) * b = r₂ := mul_div_cancel₀ r₂ hr12.ne'
    calc (r₁ + r₂) * h (a • r₁⁻¹ • x₁ + b • r₂⁻¹ • x₂)
        ≤ (r₁ + r₂) * (a * h (r₁⁻¹ • x₁) + b * h (r₂⁻¹ • x₂)) :=
          mul_le_mul_of_nonneg_left hc hr12.le
      _ = r₁ * h (r₁⁻¹ • x₁) + r₂ * h (r₂⁻¹ • x₂) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
  have hq_opp_pos : ∀ {x₁ x₂ : E} {r₁ s : ℝ}, 0 < r₁ → 0 < s → s < r₁ →
      q_fun (x₁ + x₂, r₁ - s) ≤ q_fun (x₁, r₁) + q_fun (x₂, -s) := by
    intro x₁ x₂ r₁ s hr₁ hs hsr
    have hrs : 0 < r₁ - s := by linarith
    have hns : -s ≠ 0 := neg_ne_zero.mpr hs.ne'
    dsimp only [q_fun]
    simp only [hrs.ne', hr₁.ne', hns, ↓reduceIte,
      abs_of_pos hrs, abs_of_pos hr₁, abs_neg, abs_of_pos hs]
    have hlip := (abs_le.mp (hh_lip ((r₁ - s)⁻¹ • (x₁ + x₂)) (r₁⁻¹ • x₁))).2
    have hdiff : (r₁ - s)⁻¹ • (x₁ + x₂) - r₁⁻¹ • x₁ =
        (r₁ - s)⁻¹ • ((s / r₁) • x₁ + x₂) := by
      rw [smul_add, smul_add, smul_smul]
      have heq : (r₁ - s)⁻¹ - r₁⁻¹ = (r₁ - s)⁻¹ * (s / r₁) := by
        field_simp [hrs.ne', hr₁.ne']; ring
      calc (r₁ - s)⁻¹ • x₁ + (r₁ - s)⁻¹ • x₂ - r₁⁻¹ • x₁
          = ((r₁ - s)⁻¹ - r₁⁻¹) • x₁ + (r₁ - s)⁻¹ • x₂ := by rw [sub_smul]; abel
        _ = ((r₁ - s)⁻¹ * (s / r₁)) • x₁ + (r₁ - s)⁻¹ • x₂ := by rw [heq]
    rw [hdiff, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hrs.le)] at hlip
    have hmul := mul_le_mul_of_nonneg_left hlip hrs.le
    have hcancel : (r₁ - s) * ((r₁ - s)⁻¹ * p ((s / r₁) • x₁ + x₂)) = p ((s / r₁) • x₁ + x₂) := by
      rw [← mul_assoc, mul_inv_cancel₀ hrs.ne', one_mul]
    rw [mul_sub, hcancel] at hmul
    have htri : p ((s / r₁) • x₁ + x₂) ≤ s * q_fun (x₁, r₁) / r₁ + s * h ((-s)⁻¹ • x₂) := by
      have hp1 : p ((s / r₁) • x₁ + x₂) ≤ p ((s / r₁) • x₁) + p x₂ := map_add_le_add p _ _
      have hp2 : p ((s / r₁) • x₁) = (s / r₁) * p x₁ := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (div_nonneg hs.le hr₁.le)]
      have hp3 : p x₁ ≤ q_fun (x₁, r₁) := hq_ge_p (x₁, r₁)
      have hp4 : p x₂ ≤ s * h ((-s)⁻¹ • x₂) := by
        have h4a := hq_ge_p (x₂, -s)
        dsimp only [q_fun] at h4a
        simpa only [hns, ↓reduceIte, abs_neg, abs_of_pos hs] using h4a
      have hsr_mul : (s / r₁) * p x₁ ≤ s * q_fun (x₁, r₁) / r₁ := by
        calc (s / r₁) * p x₁ ≤ (s / r₁) * q_fun (x₁, r₁) :=
              mul_le_mul_of_nonneg_left hp3 (div_nonneg hs.le hr₁.le)
          _ = s * q_fun (x₁, r₁) / r₁ := by ring
      linarith
    have hqr1 : q_fun (x₁, r₁) = r₁ * h (r₁⁻¹ • x₁) := by
      dsimp only [q_fun]; simp only [hr₁.ne', ↓reduceIte, abs_of_pos hr₁]
    have hsr1 : (r₁ - s) * h (r₁⁻¹ • x₁) + s * q_fun (x₁, r₁) / r₁ = r₁ * h (r₁⁻¹ • x₁) := by
      rw [hqr1]; field_simp [hr₁.ne']; ring
    linarith
  have hq_zero_right : ∀ (x₁ x₂ : E) (r₁ : ℝ),
      q_fun (x₁ + x₂, r₁) ≤ q_fun (x₁, r₁) + p x₂ := by
    intro x₁ x₂ r₁
    by_cases hr₁ : r₁ = 0
    · subst hr₁
      dsimp only [q_fun]
      simp [map_add_le_add p x₁ x₂]
    · dsimp only [q_fun]
      simp only [hr₁, ↓reduceIte]
      have hlip := (abs_le.mp (hh_lip (r₁⁻¹ • (x₁ + x₂)) (r₁⁻¹ • x₁))).2
      have hdiff : r₁⁻¹ • (x₁ + x₂) - r₁⁻¹ • x₁ = r₁⁻¹ • x₂ := by
        rw [smul_add, add_sub_cancel_left]
      rw [hdiff, map_smul_eq_mul, Real.norm_eq_abs] at hlip
      have hmul := mul_le_mul_of_nonneg_left hlip (abs_nonneg r₁)
      have hcancel : |r₁| * (|r₁⁻¹| * p x₂) = p x₂ := by
        rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hr₁, abs_one, one_mul]
      linarith
  have hq_add : ∀ z₁ z₂ : E × ℝ, q_fun (z₁ + z₂) ≤ q_fun z₁ + q_fun z₂ := by
    suffices h_ge : ∀ (x₁ x₂ : E) (r₁ r₂ : ℝ), |r₂| ≤ |r₁| →
        q_fun (x₁ + x₂, r₁ + r₂) ≤ q_fun (x₁, r₁) + q_fun (x₂, r₂) by
      intro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
      rcases le_total |r₂| |r₁| with hle | hle
      · exact h_ge x₁ x₂ r₁ r₂ hle
      · rw [add_comm (x₁, r₁) (x₂, r₂), add_comm (q_fun (x₁, r₁))]
        exact h_ge x₂ x₁ r₂ r₁ hle
    have h_pos_r1 : ∀ (x₁ x₂ : E) (r₁ r₂ : ℝ), 0 < r₁ → |r₂| ≤ r₁ →
        q_fun (x₁ + x₂, r₁ + r₂) ≤ q_fun (x₁, r₁) + q_fun (x₂, r₂) := by
      intro x₁ x₂ r₁ r₂ hr₁ hle
      by_cases hr₂ : r₂ = 0
      · subst hr₂
        have h0 : q_fun (x₂, (0 : ℝ)) = p x₂ := by simp [q_fun]
        rw [add_zero, h0]
        exact hq_zero_right x₁ x₂ r₁
      · rcases lt_or_gt_of_ne hr₂ with hr₂_neg | hr₂_pos
        · let s : ℝ := -r₂
          have hs : 0 < s := neg_pos.mpr hr₂_neg
          have hs_le : s ≤ r₁ := by simpa [s, abs_of_neg hr₂_neg] using hle
          rcases eq_or_lt_of_le hs_le with hsr | hsr
          · have hr12 : r₁ + r₂ = 0 := by dsimp only [s] at hsr; linarith
            rw [hr12]
            have h0 : q_fun (x₁ + x₂, (0 : ℝ)) = p (x₁ + x₂) := by simp [q_fun]
            rw [h0]
            exact (map_add_le_add p x₁ x₂).trans (add_le_add (hq_ge_p (x₁, r₁)) (hq_ge_p (x₂, r₂)))
          · simpa [s, sub_eq_add_neg] using hq_opp_pos hr₁ hs hsr
        · exact hq_pos_add hr₁ hr₂_pos
    intro x₁ x₂ r₁ r₂ hle
    by_cases hr₁ : r₁ = 0
    · subst hr₁
      have hr₂ : r₂ = 0 := abs_nonpos_iff.mp (by simpa using hle)
      subst hr₂
      dsimp only [q_fun]
      simp [map_add_le_add p x₁ x₂]
    · rcases lt_or_gt_of_ne hr₁ with hr₁_neg | hr₁_pos
      · have hnr₁ : 0 < -r₁ := neg_pos.mpr hr₁_neg
        have hle' : |-r₂| ≤ -r₁ := by simpa [abs_neg, abs_of_neg hr₁_neg] using hle
        have hstep := h_pos_r1 (-x₁) (-x₂) (-r₁) (-r₂) hnr₁ hle'
        have hneg0 : q_fun (-x₁ + -x₂, -r₁ + -r₂) = q_fun (x₁ + x₂, r₁ + r₂) := by
          have heq : (-x₁ + -x₂, -r₁ + -r₂) = (-1 : ℝ) • (x₁ + x₂, r₁ + r₂) := by
            ext <;> simp [add_comm]
          rw [heq, hq_smul]; simp
        have hneg1 : q_fun (-x₁, -r₁) = q_fun (x₁, r₁) := by
          have heq : (-x₁, -r₁) = (-1 : ℝ) • (x₁, r₁) := by ext <;> simp
          rw [heq, hq_smul]; simp
        have hneg2 : q_fun (-x₂, -r₂) = q_fun (x₂, r₂) := by
          have heq : (-x₂, -r₂) = (-1 : ℝ) • (x₂, r₂) := by ext <;> simp
          rw [heq, hq_smul]; simp
        linarith
      · exact h_pos_r1 x₁ x₂ r₁ r₂ hr₁_pos (by rwa [abs_of_pos hr₁_pos] at hle)
  let q_h : Seminorm ℝ (E × ℝ) :=
    { toFun := q_fun
      map_zero' := by simp [q_fun]
      add_le' := hq_add
      neg' := fun z ↦ by simpa [neg_one_smul] using hq_smul (-1) z
      smul' := fun c z ↦ by simpa [Real.norm_eq_abs] using hq_smul c z }
  have hq_cont : Continuous q_h := by
    rw [continuous_iff_continuousAt]
    intro w
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let bound : E × ℝ → ℝ := fun z ↦ p (z.1 - w.1) + (9 / 2) * |z.2 - w.2|
    have hp_cont : Continuous p := by
      have : (p : E → ℝ) = fun x ↦ 5 * p₀ x := rfl
      rw [continuous_iff_continuousAt]
      intro x
      change ContinuousAt (fun y ↦ 5 * p₀ y) x
      fun_prop
    have hb_cont : Continuous bound := by
      dsimp only [bound]
      fun_prop
    have hb_zero : bound w = 0 := by simp [bound]
    filter_upwards [hb_cont.continuousAt.eventually
      (gt_mem_nhds (by simpa [hb_zero] using hε : bound w < ε))] with z hz
    rw [Real.dist_eq]
    have htri : |q_h z - q_h w| ≤ q_h (z - w) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : q_h w ≤ q_h (w - z) + q_h z := by
          simpa only [sub_add_cancel] using map_add_le_add q_h (w - z) z
        have h2 : q_h (w - z) = q_h (z - w) := by
          simpa only [neg_sub] using map_neg_eq_map q_h (z - w)
        linarith
      · have h1 : q_h z ≤ q_h (z - w) + q_h w := by
          simpa only [sub_add_cancel] using map_add_le_add q_h (z - w) w
        linarith
    exact (htri.trans (hq_le_p (z - w))).trans_lt hz
  refine ⟨p₀, q_h, hp₀_cont, hq_cont, fun u hu ↦ ?_⟩
  have huW₀ : u ∈ W₀ := hu
  have hg_eq : g₀ u = f₀ u := by
    refine le_antisymm ?_ (le_csInf (hS_ne u) ?_)
    · simpa using csInf_le (hS_bdd u) ⟨u, huW₀, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hlip := hf₀_lip huW₀ hv
      have hp_nn : 0 ≤ p₀ (u - v) := apply_nonneg p₀ _
      linarith
  change q_fun (u, 1) = f₀ u + 9 / 2
  dsimp only [q_fun, h]
  simp only [one_ne_zero, ↓reduceIte, abs_one, inv_one, one_smul, one_mul, hg_eq]

/-- Convex majorization criterion for Gâteaux differentiability: if a convex function $g$ on an
open set $U$ is majorized by $\psi$ on $U$ with $g(z_0) = \psi(z_0)$ at $z_0 \in U$, and $\psi$ is
Gâteaux differentiable at $z_0$, then $g$ is Gâteaux differentiable at $z_0$ with the same
derivative. -/
theorem convexOn_tvsGateauxDifferentiableAt_of_le {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] [ContinuousAdd Z] [ContinuousSMul ℝ Z] {g ψ : Z → ℝ} {U : Set Z}
    (hUo : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (hg : ConvexOn ℝ U g) (hle : ∀ z ∈ U, g z ≤ ψ z)
    (heq : g z₀ = ψ z₀) (hψ : TVSGateauxDifferentiableAt ℝ ψ z₀) :
    TVSGateauxDifferentiableAt ℝ g z₀ := by
  obtain ⟨L, hL⟩ := hψ
  refine ⟨L, hasTVSGateauxDerivAt_real_iff.mpr fun v ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hasTVSGateauxDerivAt_real_iff.mp hL v ε hε
  have hcont_line : Continuous (fun t : ℝ ↦ z₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds0 : {t : ℝ | z₀ + t • v ∈ U} ∈ 𝓝 (0 : ℝ) :=
    (hUo.preimage hcont_line).mem_nhds (by simpa using hz₀)
  obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds0
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht₀ ht ↦ ?_⟩
  have ht₁ : |t| < δ₁ := ht.trans_le (min_le_left _ _)
  have ht₂ : |t| < δ₂ := ht.trans_le (min_le_right _ _)
  have hz_pos : z₀ + t • v ∈ U := hs₂ (by simpa [Real.dist_eq] using ht₂)
  have hz_neg : z₀ + (-t) • v ∈ U := hs₂ (by simpa [Real.dist_eq, abs_neg] using ht₂)
  have hmid : (1 / 2 : ℝ) • (z₀ + t • v) + (1 / 2 : ℝ) • (z₀ + (-t) • v) = z₀ := by module
  have hconv := hg.2 hz_pos hz_neg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  have h_lower : -(g (z₀ + (-t) • v) - g z₀) ≤ g (z₀ + t • v) - g z₀ := by linarith
  have h_up1 : g (z₀ + t • v) - g z₀ ≤ ψ (z₀ + t • v) - ψ z₀ := by linarith [hle _ hz_pos]
  have h_up2 : g (z₀ + (-t) • v) - g z₀ ≤ ψ (z₀ + (-t) • v) - ψ z₀ := by linarith [hle _ hz_neg]
  have h_b1 := abs_lt.mp (hs₁ t ht₀ ht₁)
  have h_b2 := abs_lt.mp (hs₁ (-t) (by simpa using ht₀) (by simpa using ht₁))
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h_quot_lo : (ψ (z₀ + t • v) - ψ z₀) / t ≤ (g (z₀ + t • v) - g z₀) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_up1
    have h1_neg : (g (z₀ + t • v) - g z₀) / t ≤ (-(g (z₀ + (-t) • v) - g z₀)) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_lower
    have h2_neg : (ψ (z₀ + (-t) • v) - ψ z₀) / t ≤ (g (z₀ + (-t) • v) - g z₀) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_up2
    rw [div_neg] at h_b2
    rw [neg_div] at h1_neg
    exact abs_lt.mpr ⟨by linarith [h_b1.1], by linarith [h_b2.2]⟩
  · simp at ht₀
  · have h_quot_hi : (g (z₀ + t • v) - g z₀) / t ≤ (ψ (z₀ + t • v) - ψ z₀) / t :=
      div_le_div_of_nonneg_right h_up1 ht_pos.le
    have h1_pos : (-(g (z₀ + (-t) • v) - g z₀)) / t ≤ (g (z₀ + t • v) - g z₀) / t :=
      div_le_div_of_nonneg_right h_lower ht_pos.le
    have h2_pos : (g (z₀ + (-t) • v) - g z₀) / t ≤ (ψ (z₀ + (-t) • v) - ψ z₀) / t :=
      div_le_div_of_nonneg_right h_up2 ht_pos.le
    rw [div_neg] at h_b2
    rw [neg_div] at h1_pos
    exact abs_lt.mpr ⟨by linarith [h_b2.1], by linarith [h_b1.2]⟩

private lemma isVonNBounded_neg {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] {B : Set Z} (hB : Bornology.IsVonNBounded ℝ B) :
    Bornology.IsVonNBounded ℝ (-B) := by
  intro V hV
  filter_upwards [hB (neg_mem_nhds_zero Z hV)] with c hc x hx
  obtain ⟨v, hv, hcv⟩ := hc hx
  refine ⟨-v, by simpa using hv, ?_⟩
  dsimp only at hcv ⊢
  rw [smul_neg, hcv, neg_neg]

/-- Convex majorization criterion for bornological Fréchet differentiability: if a convex function
$g$ on an open set $U$ is majorized by $\psi$ on $U$ with $g(z_0) = \psi(z_0)$ at $z_0 \in U$, and
$\psi$ is bornologically Fréchet differentiable at $z_0$, then $g$ is bornologically Fréchet
differentiable at $z_0$ with the same derivative. -/
theorem convexOn_bornDifferentiableAt_of_le {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] {g ψ : Z → ℝ} {U : Set Z}
    (hUo : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (hg : ConvexOn ℝ U g) (hle : ∀ z ∈ U, g z ≤ ψ z)
    (heq : g z₀ = ψ z₀) (hψ : BornDifferentiableAt ℝ ψ z₀) :
    BornDifferentiableAt ℝ g z₀ := by
  obtain ⟨L, hL⟩ := hψ
  refine ⟨L, fun B hB_bdd V hV ↦ ?_⟩
  obtain ⟨ε, hε, hballV⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  let B' : Set Z := B ∪ (-B)
  have hB'_bdd : Bornology.IsVonNBounded ℝ B' := hB_bdd.union (isVonNBounded_neg hB_bdd)
  have hU0 : {w : Z | z₀ + w ∈ U} ∈ 𝓝 (0 : Z) :=
    (hUo.preimage (continuous_const_add z₀)).mem_nhds (by simpa using hz₀)
  have hS₁ := hL B' hB'_bdd (Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε)
  obtain ⟨S_cob, hS_cob, hS_sub⟩ := Filter.eventually_iff_exists_mem.mp (hB'_bdd hU0)
  have hS_bdd : Bornology.IsBounded S_cobᶜ :=
    Bornology.isBounded_def.mpr (by simpa using hS_cob)
  obtain ⟨R_cob, hR_cob⟩ := hS_bdd.subset_closedBall (0 : ℝ)
  let r₀ : ℝ := |R_cob| + 1
  have hr₀_pos : 0 < r₀ := by positivity
  have hS₂ : Metric.ball (0 : ℝ) r₀⁻¹ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hr₀_pos))
  filter_upwards [hS₁, hS₂, self_mem_nhdsWithin] with t ht₁ ht₂ ht₀ x hxB
  have ht₀' : t ≠ 0 := ht₀
  have htinv_mem : t⁻¹ ∈ S_cob := by
    by_contra hnot
    have hle : |t⁻¹| ≤ R_cob := by simpa [Real.dist_eq] using hR_cob hnot
    have ht_lt : |t| < r₀⁻¹ := by simpa [Real.dist_eq] using ht₂
    have hlt_inv : r₀ < |t|⁻¹ := (lt_inv_comm₀ (abs_pos.mpr ht₀') hr₀_pos).mp ht_lt
    rw [abs_inv] at hle
    have hR_le : R_cob ≤ |R_cob| := le_abs_self R_cob
    have hr₀_def : r₀ = |R_cob| + 1 := rfl
    linarith
  have hmem_U : ∀ y ∈ B', z₀ + t • y ∈ U := fun y hyB' ↦ by
    obtain ⟨w, hwU, htw⟩ := hS_sub t⁻¹ htinv_mem hyB'
    have hyw : t • y = w := by
      rw [← htw, smul_inv_smul₀ ht₀']
    simpa [hyw] using hwU
  have hz_pos : z₀ + t • x ∈ U := hmem_U x (Or.inl hxB)
  have hz_neg : z₀ + (-t) • x ∈ U := by
    simpa [neg_smul, smul_neg] using hmem_U (-x) (Or.inr (by simpa using hxB))
  have hmid : (1 / 2 : ℝ) • (z₀ + t • x) + (1 / 2 : ℝ) • (z₀ + (-t) • x) = z₀ := by module
  have hconv := hg.2 hz_pos hz_neg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  have h_lower : -(g (z₀ + (-t) • x) - g z₀) ≤ g (z₀ + t • x) - g z₀ := by linarith
  have h_up1 : g (z₀ + t • x) - g z₀ ≤ ψ (z₀ + t • x) - ψ z₀ := by linarith [hle _ hz_pos]
  have h_up2 : g (z₀ + (-t) • x) - g z₀ ≤ ψ (z₀ + (-t) • x) - ψ z₀ := by linarith [hle _ hz_neg]
  have hb_pos : |t⁻¹ • (ψ (z₀ + t • x) - ψ z₀) - L x| < ε := by
    simpa [Real.dist_eq] using ht₁ x (Or.inl hxB)
  have hb_neg : |(-t)⁻¹ • (ψ (z₀ + (-t) • x) - ψ z₀) - L x| < ε := by
    have h0 : |t⁻¹ • (ψ (z₀ + t • (-x)) - ψ z₀) - L (-x)| < ε := by
      simpa [Real.dist_eq] using ht₁ (-x) (Or.inr (by simpa using hxB))
    have heq_neg : (-t)⁻¹ • (ψ (z₀ + (-t) • x) - ψ z₀) - L x =
        -(t⁻¹ • (ψ (z₀ + t • (-x)) - ψ z₀) - L (-x)) := by
      rw [map_neg, smul_eq_mul, smul_eq_mul, neg_smul, ← smul_neg, inv_neg]
      ring
    rwa [heq_neg, abs_neg]
  have h1 := abs_lt.mp hb_pos
  have h2 := abs_lt.mp hb_neg
  apply hballV
  rw [Metric.mem_ball, Real.dist_eq, smul_eq_mul, ← div_eq_inv_mul]
  rw [smul_eq_mul, ← div_eq_inv_mul] at hb_pos hb_neg
  rw [smul_eq_mul, ← div_eq_inv_mul] at h1 h2
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h_quot_lo : (ψ (z₀ + t • x) - ψ z₀) / t ≤ (g (z₀ + t • x) - g z₀) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_up1
    have h1_neg : (g (z₀ + t • x) - g z₀) / t ≤ (-(g (z₀ + (-t) • x) - g z₀)) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_lower
    have h2_neg : (ψ (z₀ + (-t) • x) - ψ z₀) / t ≤ (g (z₀ + (-t) • x) - g z₀) / t :=
      div_le_div_of_nonpos_of_le ht_neg.le h_up2
    rw [div_neg] at h2
    rw [neg_div] at h1_neg
    exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h2.2]⟩
  · exact (ht₀' rfl).elim
  · have h_quot_hi : (g (z₀ + t • x) - g z₀) / t ≤ (ψ (z₀ + t • x) - ψ z₀) / t :=
      div_le_div_of_nonneg_right h_up1 ht_pos.le
    have h1_pos : (-(g (z₀ + (-t) • x) - g z₀)) / t ≤ (g (z₀ + t • x) - g z₀) / t :=
      div_le_div_of_nonneg_right h_lower ht_pos.le
    have h2_pos : (g (z₀ + (-t) • x) - g z₀) / t ≤ (ψ (z₀ + (-t) • x) - ψ z₀) / t :=
      div_le_div_of_nonneg_right h_up2 ht_pos.le
    rw [div_neg] at h2
    rw [neg_div] at h1_pos
    exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h1.2]⟩

/-- Separate Gâteaux differentiability implies joint Gâteaux differentiability for a convex
function on $E \times \mathbb{R}$. -/
theorem convexOn_prod_real_gateaux {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E × ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ : E) (s₀ : ℝ)
    {L₁ : StrongDual ℝ E} {L₂ : StrongDual ℝ ℝ}
    (hL₁ : HasTVSGateauxDerivAt (fun x ↦ f (x, s₀)) L₁ x₀)
    (hL₂ : HasTVSGateauxDerivAt (fun s ↦ f (x₀, s)) L₂ s₀) :
    HasTVSGateauxDerivAt f
      (L₁.comp (ContinuousLinearMap.fst ℝ E ℝ) + L₂.comp (ContinuousLinearMap.snd ℝ E ℝ))
      (x₀, s₀) := by
  refine hasTVSGateauxDerivAt_real_iff.mpr fun ⟨u, τ⟩ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hasTVSGateauxDerivAt_real_iff.mp hL₁ u (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hasTVSGateauxDerivAt_real_iff.mp hL₂ τ (ε / 2) (half_pos hε)
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun t ht₀ ht ↦ ?_⟩
  have ht₁ : |2 * t| < δ₁ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [ht.trans_le (min_le_left _ _)]
  have ht₂ : |2 * t| < δ₂ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [ht.trans_le (min_le_right _ _)]
  have h2t₀ : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero two_ne_zero (abs_pos.mp ht₀))
  have h1 := abs_lt.mp (hs₁ (2 * t) h2t₀ ht₁)
  have h2 := abs_lt.mp (hs₂ (2 * t) h2t₀ ht₂)
  have h1n := abs_lt.mp (hs₁ (-(2 * t)) (by simpa using h2t₀) (by simpa using ht₁))
  have h2n := abs_lt.mp (hs₂ (-(2 * t)) (by simpa using h2t₀) (by simpa using ht₂))
  have hmid_symm : (1 / 2 : ℝ) • ((x₀, s₀) + t • (u, τ)) +
      (1 / 2 : ℝ) • ((x₀, s₀) + (-t) • (u, τ)) = (x₀, s₀) := by module
  have hc_symm := hf.2 (mem_univ ((x₀, s₀) + t • (u, τ))) (mem_univ ((x₀, s₀) + (-t) • (u, τ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_symm] at hc_symm
  have hmid_hi : (1 / 2 : ℝ) • (x₀ + (2 * t) • u, s₀) + (1 / 2 : ℝ) • (x₀, s₀ + (2 * t) • τ) =
      (x₀, s₀) + t • (u, τ) := by
    ext
    · simp [Prod.add_def, Prod.smul_def]; module
    · simp [Prod.add_def, Prod.smul_def, smul_eq_mul]; ring
  have hc_hi := hf.2 (mem_univ (x₀ + (2 * t) • u, s₀)) (mem_univ (x₀, s₀ + (2 * t) • τ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_hi] at hc_hi
  have hmid_lo : (1 / 2 : ℝ) • (x₀ + (-(2 * t)) • u, s₀) +
      (1 / 2 : ℝ) • (x₀, s₀ + (-(2 * t)) • τ) = (x₀, s₀) + (-t) • (u, τ) := by
    ext
    · simp [Prod.add_def, Prod.smul_def]; module
    · simp [Prod.add_def, Prod.smul_def, smul_eq_mul]; ring
  have hc_lo := hf.2 (mem_univ (x₀ + (-(2 * t)) • u, s₀)) (mem_univ (x₀, s₀ + (-(2 * t)) • τ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_lo] at hc_lo
  have h_upper : f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀) ≤
      (1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
        (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) := by
    simp only [smul_eq_mul] at hc_hi ⊢; linarith
  have h_lower :
      -((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
        (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀))) ≤
      f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀) := by
    simp only [smul_eq_mul] at hc_symm hc_lo ⊢; linarith
  have hL_val : (L₁.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      L₂.comp (ContinuousLinearMap.snd ℝ E ℝ)) (u, τ) = L₁ u + L₂ τ := rfl
  rw [hL_val]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hq_lo : (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
        (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) ≤
        (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t := by
      have hdiv := div_le_div_of_nonpos_of_le ht_neg.le h_upper
      have hrw : ((1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀))) / t =
          (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
            (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by ring
      linarith
    have hq_hi : (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t ≤
        (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
          (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by
      have hdiv := div_le_div_of_nonpos_of_le ht_neg.le h_lower
      have hrw : (-((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)))) / t =
          (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
            (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by ring
      linarith
    exact abs_lt.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1n.2, h2n.2]⟩
  · simp at ht₀
  · have hq_hi : (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t ≤
        (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
          (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by
      have hdiv := div_le_div_of_nonneg_right h_upper ht_pos.le
      have hrw : ((1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀))) / t =
          (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
            (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by ring
      linarith
    have hq_lo : (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
        (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) ≤
        (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t := by
      have hdiv := div_le_div_of_nonneg_right h_lower ht_pos.le
      have hrw : (-((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)))) / t =
          (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
            (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by ring
      linarith
    exact abs_lt.mpr ⟨by linarith [h1n.1, h2n.1], by linarith [h1.2, h2.2]⟩

/-- Separate bornological Fréchet differentiability implies joint bornological Fréchet
differentiability for a convex function on $E \times \mathbb{R}$. -/
theorem convexOn_prod_real_born {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E × ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x₀ : E) (s₀ : ℝ)
    {L₁ : StrongDual ℝ E} {L₂ : StrongDual ℝ ℝ}
    (hL₁ : HasBornFDerivAt (fun x ↦ f (x, s₀)) L₁ x₀)
    (hL₂ : HasBornFDerivAt (fun s ↦ f (x₀, s)) L₂ s₀) :
    HasBornFDerivAt f
      (L₁.comp (ContinuousLinearMap.fst ℝ E ℝ) + L₂.comp (ContinuousLinearMap.snd ℝ E ℝ))
      (x₀, s₀) := by
  intro B hB_bdd V hV
  obtain ⟨ε, hε, hballV⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  let B₁ : Set E := Prod.fst '' B
  let B₂ : Set ℝ := Prod.snd '' B
  have hB₁_bdd : Bornology.IsVonNBounded ℝ B₁ :=
    hB_bdd.image (ContinuousLinearMap.fst ℝ E ℝ)
  have hB₂_bdd : Bornology.IsVonNBounded ℝ B₂ :=
    hB_bdd.image (ContinuousLinearMap.snd ℝ E ℝ)
  have hS₁ : {s : ℝ | ∀ u ∈ B₁, s⁻¹ • (f (x₀ + s • u, s₀) - f (x₀, s₀)) - L₁ u ∈
      Metric.ball (0 : ℝ) (ε / 2)} ∈ 𝓝[≠] (0 : ℝ) :=
    hL₁ B₁ hB₁_bdd (Metric.ball (0 : ℝ) (ε / 2)) (Metric.ball_mem_nhds 0 (half_pos hε))
  have hS₂ : {s : ℝ | ∀ τ ∈ B₂, s⁻¹ • (f (x₀, s₀ + s • τ) - f (x₀, s₀)) - L₂ τ ∈
      Metric.ball (0 : ℝ) (ε / 2)} ∈ 𝓝[≠] (0 : ℝ) :=
    hL₂ B₂ hB₂_bdd (Metric.ball (0 : ℝ) (ε / 2)) (Metric.ball_mem_nhds 0 (half_pos hε))
  have h_tendsto_2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * 0)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero two_ne_zero ht
  have h_tendsto_m2t : Tendsto (fun t : ℝ ↦ -(2 * t)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (h_tendsto_2t.mono_right nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero ht)
  filter_upwards [h_tendsto_2t hS₁, h_tendsto_2t hS₂, h_tendsto_m2t hS₁, h_tendsto_m2t hS₂,
    self_mem_nhdsWithin] with t ht₁ ht₂ ht₁n ht₂n ht₀ ⟨u, τ⟩ hzB
  have ht₀' : t ≠ 0 := ht₀
  have huB₁ : u ∈ B₁ := ⟨(u, τ), hzB, rfl⟩
  have hτB₂ : τ ∈ B₂ := ⟨(u, τ), hzB, rfl⟩
  have h1 := abs_lt.mp (by
    have h0 := ht₁ u huB₁
    dsimp only at h0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h0
    exact h0)
  have h2 := abs_lt.mp (by
    have h0 := ht₂ τ hτB₂
    dsimp only at h0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h0
    exact h0)
  have h1n := abs_lt.mp (by
    have h0 := ht₁n u huB₁
    dsimp only at h0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h0
    exact h0)
  have h2n := abs_lt.mp (by
    have h0 := ht₂n τ hτB₂
    dsimp only at h0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h0
    exact h0)
  have hmid_symm : (1 / 2 : ℝ) • ((x₀, s₀) + t • (u, τ)) +
      (1 / 2 : ℝ) • ((x₀, s₀) + (-t) • (u, τ)) = (x₀, s₀) := by module
  have hc_symm := hf.2 (mem_univ ((x₀, s₀) + t • (u, τ))) (mem_univ ((x₀, s₀) + (-t) • (u, τ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_symm] at hc_symm
  have hmid_hi : (1 / 2 : ℝ) • (x₀ + (2 * t) • u, s₀) + (1 / 2 : ℝ) • (x₀, s₀ + (2 * t) • τ) =
      (x₀, s₀) + t • (u, τ) := by
    ext
    · simp [Prod.add_def, Prod.smul_def]; module
    · simp [Prod.add_def, Prod.smul_def, smul_eq_mul]; ring
  have hc_hi := hf.2 (mem_univ (x₀ + (2 * t) • u, s₀)) (mem_univ (x₀, s₀ + (2 * t) • τ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_hi] at hc_hi
  have hmid_lo : (1 / 2 : ℝ) • (x₀ + (-(2 * t)) • u, s₀) +
      (1 / 2 : ℝ) • (x₀, s₀ + (-(2 * t)) • τ) = (x₀, s₀) + (-t) • (u, τ) := by
    ext
    · simp [Prod.add_def, Prod.smul_def]; module
    · simp [Prod.add_def, Prod.smul_def, smul_eq_mul]; ring
  have hc_lo := hf.2 (mem_univ (x₀ + (-(2 * t)) • u, s₀)) (mem_univ (x₀, s₀ + (-(2 * t)) • τ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_lo] at hc_lo
  have h_upper : f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀) ≤
      (1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
        (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) := by
    simp only [smul_eq_mul] at hc_hi ⊢; linarith
  have h_lower :
      -((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
        (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀))) ≤
      f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀) := by
    simp only [smul_eq_mul] at hc_symm hc_lo ⊢; linarith
  apply hballV
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
  have hL_val : (L₁.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      L₂.comp (ContinuousLinearMap.snd ℝ E ℝ)) (u, τ) = L₁ u + L₂ τ := rfl
  rw [hL_val]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hq_lo : (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
        (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) ≤
        (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t := by
      have hdiv := div_le_div_of_nonpos_of_le ht_neg.le h_upper
      have hrw : ((1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀))) / t =
          (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
            (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by ring
      linarith
    have hq_hi : (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t ≤
        (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
          (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by
      have hdiv := div_le_div_of_nonpos_of_le ht_neg.le h_lower
      have hrw : (-((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)))) / t =
          (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
            (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by ring
      linarith
    exact abs_lt.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1n.2, h2n.2]⟩
  · exact (ht₀' rfl).elim
  · have hq_hi : (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t ≤
        (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
          (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by
      have hdiv := div_le_div_of_nonneg_right h_upper ht_pos.le
      have hrw : ((1 / 2 : ℝ) * (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀))) / t =
          (f (x₀ + (2 * t) • u, s₀) - f (x₀, s₀)) / (2 * t) +
            (f (x₀, s₀ + (2 * t) • τ) - f (x₀, s₀)) / (2 * t) := by ring
      linarith
    have hq_lo : (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
        (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) ≤
        (f ((x₀, s₀) + t • (u, τ)) - f (x₀, s₀)) / t := by
      have hdiv := div_le_div_of_nonneg_right h_lower ht_pos.le
      have hrw : (-((1 / 2 : ℝ) * (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) +
          (1 / 2 : ℝ) * (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)))) / t =
          (f (x₀ + (-(2 * t)) • u, s₀) - f (x₀, s₀)) / (-(2 * t)) +
            (f (x₀, s₀ + (-(2 * t)) • τ) - f (x₀, s₀)) / (-(2 * t)) := by ring
      linarith
    exact abs_lt.mpr ⟨by linarith [h1n.1, h2n.1], by linarith [h1.2, h2.2]⟩

/-- Bornological Fréchet differentiability of the quadratic function
$s \mapsto c + M (s - t_1)^2$ on $\mathbb{R}$. -/
theorem quad_bornDifferentiableAt (c M t₁ s₀ : ℝ) :
    BornDifferentiableAt ℝ (fun s : ℝ ↦ c + M * (s - t₁) ^ 2) s₀ := by
  let L : StrongDual ℝ ℝ := (2 * M * (s₀ - t₁)) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨L, fun B hB_bdd V hV ↦ ?_⟩
  obtain ⟨ε, hε, hballV⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  obtain ⟨c₀, hc⟩ := (hB_bdd (Metric.ball_mem_nhds 0 zero_lt_one)).exists
  let R₀ : ℝ := |c₀| + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let δ : ℝ := ε / ((|M| + 1) * R₀ ^ 2)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos), self_mem_nhdsWithin]
    with t ht ht₀ x hxB
  have ht₀' : t ≠ 0 := ht₀
  apply hballV
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
  have hxR₀ : |x| ≤ R₀ := by
    obtain ⟨y, hy, rfl⟩ := hc hxB
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    dsimp only
    rw [smul_eq_mul, abs_mul]
    nlinarith [abs_nonneg c₀, abs_nonneg y]
  have hrew : ((c + M * ((s₀ + t • x) - t₁) ^ 2) - (c + M * (s₀ - t₁) ^ 2)) / t - L x =
      M * t * x ^ 2 := by
    have hLx : L x = 2 * M * (s₀ - t₁) * x := by
      simp [L, smul_eq_mul]
    rw [hLx, smul_eq_mul]
    field_simp [ht₀']
    ring
  rw [hrew, abs_mul, abs_mul, abs_sq]
  have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht
  have hx2 : x ^ 2 ≤ R₀ ^ 2 := by
    have hsq : |x| ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_nonneg x]
    simpa [sq_abs] using hsq
  calc
    |M| * |t| * x ^ 2 ≤ (|M| + 1) * |t| * R₀ ^ 2 :=
      mul_le_mul (by nlinarith [abs_nonneg t]) hx2 (sq_nonneg x) (by positivity)
    _ = (|M| + 1) * R₀ ^ 2 * |t| := by ring
    _ < (|M| + 1) * R₀ ^ 2 * δ := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

end

end Papers.arxiv_2412_10221
