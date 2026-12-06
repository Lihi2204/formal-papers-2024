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

public import PaperLib.Analysis.PDE.ShellCoercivity
public import PaperLib.Analysis.Variational.DirectMethod

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Sobolev.Trudinger

/-!
# Nonlinear Budiansky--Sanders Shell Model: Geometry, Kinematics, and Energy

Formalizes Section 2 of Trung Hieu Giang,
*Existence and uniqueness results for a nonlinear Budiansky-Sanders shell model*
(`arXiv:2411.17405v2`):

* `Papers.arxiv_2411_17405.ShellGeometry`: bounded open parameter domain
  $\Omega \subset \mathbb{R}^2$ and $C^3$ immersion $\theta : V \to \mathbb{R}^3$ on an open
  neighborhood $V \supseteq \overline{\Omega}$, together with a concrete curved paraboloid
  witness `ellipticParaboloidShell`.
* `Papers.arxiv_2411_17405.AdmissibleSpace` ($\mathbb{X}_0$) and `admissibleNorm`
  ($\|\boldsymbol{\eta}\|_{\mathbb{X}_0} = \|\eta_1\|_{1,2} + \|\eta_2\|_{1,2} + \|\eta_3\|_{2,2}$).
* `Papers.arxiv_2411_17405.normalRot` ($\varphi_\beta(\boldsymbol{\eta})$),
  `linearMembraneStrain` ($\gamma_{\alpha\beta}(\boldsymbol{\eta})$),
  `modifiedMembraneStrain` ($G^{BS}_{\alpha\beta}(\boldsymbol{\eta})$),
  `modifiedBendingStrain` ($\rho^{BS}_{\alpha\beta}(\boldsymbol{\eta})$),
  `elasticityTensor` ($a^{\alpha\beta\sigma\tau}$),
  `storedEnergy` ($W_{BS}(\boldsymbol{\eta})$), and
  `totalEnergy` ($J_{BS}(\boldsymbol{\eta})$).
* Coercivity of $a^{\alpha\beta\sigma\tau}$ (`elasticityTensor_coercive`), lower bound on the
  stored energy (`storedEnergy_lower_bound`), $W^{1,2}_0(\Omega) \hookrightarrow L^4(\Omega)$
  product bound (`w1p0MulL2`), sequential weak lower semicontinuity of $J_{BS}$,
  and reflexivity of `AdmissibleSpace G`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric ParametricSurface Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_17405

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Reference shell middle surface geometry -/

/-- Reference middle-surface geometry `S = θ(closure Ω)` on a bounded open parameter domain
`Ω ⊂ ℝ²`, parametrized by a `C³` immersion `θ : V → ℝ³` on an open neighborhood `V ⊇ closure Ω`. -/
structure ShellGeometry where
  /-- Bounded open parameter domain `Ω ⊂ ℝ²`. -/
  Ω : Opens ℝ²
  hb : IsBounded (Ω : Set ℝ²)
  /-- Open neighborhood `V ⊇ closure Ω` on which the chart `θ` is `C³`. -/
  V : Set ℝ²
  hV : IsOpen V
  hclV : closure (Ω : Set ℝ²) ⊆ V
  /-- Smooth (`C³`) regular parametrization `θ : V → ℝ³` of the middle surface. -/
  θ : ℝ² → ℝ³
  hθ : ContDiffOn ℝ 3 θ V
  hnc : ∀ p ∈ V, normalCross θ p ≠ 0

namespace ShellGeometry

variable (G : ShellGeometry)

lemma hΓ (σ α β : Fin 2) :
    ContinuousOn (fun p ↦ christoffelSecond G.θ p σ α β) (closure (G.Ω : Set ℝ²)) :=
  (contDiffOn_christoffelSecond_of_contDiffOn G.hV G.hθ G.hnc σ α β).continuousOn.mono G.hclV

lemma hb_cov (α β : Fin 2) :
    ContinuousOn (fun p ↦ secondFundFormMat G.θ p α β) (closure (G.Ω : Set ℝ²)) :=
  (contDiffOn_secondFundForm_of_contDiffOn G.hV G.hθ G.hnc α β).continuousOn.mono G.hclV

lemma hb_mix (α β : Fin 2) :
    ContinuousOn (fun p ↦ mixedSecondFundForm G.θ p α β) (closure (G.Ω : Set ℝ²)) :=
  (contDiffOn_mixedSecondFundForm_of_contDiffOn G.hV G.hθ G.hnc α β).continuousOn.mono G.hclV

private def crossBilinL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hvu : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v :=
          dotProduct_comm _ _
        rw [hu, hv, hvu]
        nlinarith [sq_nonneg (WithLp.ofLp u ⬝ᵥ WithLp.ofLp v)]
      have hle : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using hle

lemma harea_cont : ContinuousOn (areaElement G.θ) (closure (G.Ω : Set ℝ²)) := by
  have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hf := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  have ht0 : ContinuousOn (fun p ↦ paramTangent G.θ p 0) G.V :=
    (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn hf
  have ht1 : ContinuousOn (fun p ↦ paramTangent G.θ p 1) G.V :=
    (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn hf
  have hnc_cont : ContinuousOn (normalCross G.θ) (closure (G.Ω : Set ℝ²)) :=
    (crossBilinL.continuous₂.comp_continuousOn (ht0.prodMk ht1)).mono G.hclV
  exact hnc_cont.norm.congr fun p _ ↦ areaElement_eq_norm_normalCross G.θ p

lemma harea_pos {p : ℝ²} (hp : p ∈ closure (G.Ω : Set ℝ²)) : 0 < areaElement G.θ p :=
  (areaElement_pos_iff G.θ p).mpr (G.hnc p (G.hclV hp))

/-- Uniform positive lower and upper bounds `0 < aMin ≤ √a(y) ≤ aMax` on `G.Ω`. -/
theorem areaBounds :
    ∃ aMin aMax : ℝ, 0 < aMin ∧ aMin ≤ aMax ∧
      ∀ p ∈ (G.Ω : Set ℝ²), aMin ≤ areaElement G.θ p ∧ areaElement G.θ p ≤ aMax := by
  rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun p hp ↦ by rw [hemp] at hp; exact False.elim hp⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := G.hb.isCompact_closure.exists_isMinOn hne.closure G.harea_cont
    obtain ⟨p₁, hp₁, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure G.harea_cont
    refine ⟨areaElement G.θ p₀, areaElement G.θ p₁, G.harea_pos hp₀,
      hmin hp₁, fun p hp ↦ ⟨hmin (subset_closure hp), hmax (subset_closure hp)⟩⟩

end ShellGeometry

/-! ### Admissible displacement space `𝕏₀` and force fields -/

/-- Admissible displacement space `𝕏₀ = (W^{1,2}_0(Ω))^2 × W^{2,2}_0(Ω)` of covariant
displacement components `(η₁, η₂, η₃)` (Section 2, `main.tex`). -/
abbrev AdmissibleSpace (G : ShellGeometry) :=
  SobolevH10Vec G.Ω × Wkp0 volume G.Ω 2 2

/-- Applied surface force density `f = f^i a_i` represented by its contravariant components
`f^1, f^2, f^3 ∈ L²(Ω)`. -/
abbrev ForceField (G : ShellGeometry) :=
  Fin 3 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))

/-- Canonical norm `‖η‖_{𝕏₀} = ‖η₁‖_{1,2} + ‖η₂‖_{1,2} + ‖η₃‖_{2,2}` on `AdmissibleSpace G`. -/
@[expose] def admissibleNorm (G : ShellGeometry) (η : AdmissibleSpace G) : ℝ :=
  (∑ α : Fin 2, ‖(η.1 α : W1p volume G.Ω 2)‖) + ‖(η.2 : Wkp volume G.Ω 2 2)‖

lemma admissibleNorm_def (G : ShellGeometry) (η : AdmissibleSpace G) :
    admissibleNorm G η =
      (∑ α : Fin 2, ‖(η.1 α : W1p volume G.Ω 2)‖) + ‖(η.2 : Wkp volume G.Ω 2 2)‖ := rfl

lemma admissibleNorm_nonneg (G : ShellGeometry) (η : AdmissibleSpace G) :
    0 ≤ admissibleNorm G η := by
  rw [admissibleNorm_def G η]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

section NormEquiv

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

lemma norm_le_admissibleNorm (G : ShellGeometry) (η : AdmissibleSpace G) :
    ‖η‖ ≤ admissibleNorm G η := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)⟩
  have h1 : ‖η.1‖ ≤ ∑ α : Fin 2, ‖(η.1 α : W1p volume G.Ω 2)‖ := by
    have hsq : ‖η.1‖ ^ 2 ≤ (∑ α : Fin 2, ‖(η.1 α : W1p volume G.Ω 2)‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖(η.1 0 : W1p volume G.Ω 2)‖ ^ 2 + ‖(η.1 1 : W1p volume G.Ω 2)‖ ^ 2 ≤
        (‖(η.1 0 : W1p volume G.Ω 2)‖ + ‖(η.1 1 : W1p volume G.Ω 2)‖) ^ 2
      have hn0 := norm_nonneg (η.1 0 : W1p volume G.Ω 2)
      have hn1 := norm_nonneg (η.1 1 : W1p volume G.Ω 2)
      nlinarith [mul_nonneg hn0 hn1]
    have hs : 0 ≤ ∑ α : Fin 2, ‖(η.1 α : W1p volume G.Ω 2)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg η.1, hs]
  exact h1.trans (le_add_of_nonneg_right (norm_nonneg _))

lemma admissibleNorm_le_two_mul_norm (G : ShellGeometry) (η : AdmissibleSpace G) :
    admissibleNorm G η ≤ 3 * ‖η‖ := by
  dsimp only [admissibleNorm]
  rw [Fin.sum_univ_two]
  have h0 : ‖(η.1 0 : W1p volume G.Ω 2)‖ ≤ ‖η‖ :=
    (PiLp.norm_apply_le η.1 0).trans (le_max_left _ _)
  have h1 : ‖(η.1 1 : W1p volume G.Ω 2)‖ ≤ ‖η‖ :=
    (PiLp.norm_apply_le η.1 1).trans (le_max_left _ _)
  have h2 : ‖(η.2 : Wkp volume G.Ω 2 2)‖ ≤ ‖η‖ := le_max_right _ _
  linarith

end NormEquiv

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The `i`-th covariant displacement component `η_i ∈ L²(Ω)` (`i = 0, 1, 2`). -/
@[expose] def dispComp (G : ShellGeometry) (η : AdmissibleSpace G) (i : Fin 3) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  match i with
  | 0 => W1p.value (η.1 0 : W1p volume G.Ω 2)
  | 1 => W1p.value (η.1 1 : W1p volume G.Ω 2)
  | 2 => Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2)

lemma dispComp_zero (G : ShellGeometry) (η : AdmissibleSpace G) :
    dispComp G η 0 = W1p.value (η.1 0 : W1p volume G.Ω 2) := rfl

lemma dispComp_one (G : ShellGeometry) (η : AdmissibleSpace G) :
    dispComp G η 1 = W1p.value (η.1 1 : W1p volume G.Ω 2) := rfl

lemma dispComp_two (G : ShellGeometry) (η : AdmissibleSpace G) :
    dispComp G η 2 = Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2) := rfl

private def dispComp0L (G : ShellGeometry) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  (W1p0.valueL (mu := volume) (Omega := G.Ω) (p := 2)).comp
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume G.Ω 2) 0).comp
      (ContinuousLinearMap.fst ℝ (SobolevH10Vec G.Ω) (Wkp0 volume G.Ω 2 2)))

private def dispComp1L (G : ShellGeometry) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  (W1p0.valueL (mu := volume) (Omega := G.Ω) (p := 2)).comp
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume G.Ω 2) 1).comp
      (ContinuousLinearMap.fst ℝ (SobolevH10Vec G.Ω) (Wkp0 volume G.Ω 2 2)))

private def dispComp2L (G : ShellGeometry) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  (Wkp.valueL 2).comp ((wkp0Submodule volume G.Ω 2 2).toSubmodule.subtypeL.comp
    (ContinuousLinearMap.snd ℝ (SobolevH10Vec G.Ω) (Wkp0 volume G.Ω 2 2)))

/-- Continuous linear map extracting the `i`-th covariant displacement component in `L²(Ω)`. -/
def dispCompL (G : ShellGeometry) (i : Fin 3) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  ![dispComp0L G, dispComp1L G, dispComp2L G] i

lemma dispCompL_apply (G : ShellGeometry) (i : Fin 3) (η : AdmissibleSpace G) :
    dispCompL G i η = dispComp G η i := by
  fin_cases i
  · change dispComp0L G η = dispComp G η 0
    dsimp only [dispComp0L, dispComp]
    exact W1p0.valueL_apply _
  · change dispComp1L G η = dispComp G η 1
    dsimp only [dispComp1L, dispComp]
    exact W1p0.valueL_apply _
  · change dispComp2L G η = dispComp G η 2
    dsimp only [dispComp2L, dispComp]
    exact Wkp.valueL_apply 2 _

/-! ### `W^{1,2}_0(Ω) ↪ L^4(Ω)` Sobolev embedding and pointwise `L²` products -/

/-- `W^{1,2}_0(Ω) ↪ L^4(Ω)` membership via Trudinger's borderline moment inequality (`n = 2`). -/
lemma w1p0_memLp_four (G : ShellGeometry) (u : W1p0 volume G.Ω 2) :
    MemLp (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) 4
      (volume.restrict (G.Ω : Set ℝ²)) := by
  rw [MemLp]
  have h := TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient
    (mu := volume) (Omega := G.Ω) (p := 2) (q := 4)
    (by simp) G.hb.measure_lt_top.ne (by norm_num) u.property
  refine h.trans_lt (ENNReal.mul_lt_top ?_ eNorm_lt_top)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) G.hb.measure_lt_top.ne)

/-- Explicit `L^4` norm bound `‖u‖_{L^4(Ω)} ≤ C_4 * ‖u‖_{W^{1,2}(Ω)}` on `W^{1,2}_0(Ω)`. -/
theorem exists_w1p0_L4_bound (G : ShellGeometry) :
    ∃ C_4 : ℝ, 0 < C_4 ∧ ∀ u : W1p0 volume G.Ω 2,
      (eLpNorm (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal ≤
        C_4 * ‖(u : W1p volume G.Ω 2)‖ := by
  let c0 : ℝ := (2 : ℝ)⁻¹ * volume.real (ball (0 : ℝ²) 1) ^ (-(2 : ℝ)⁻¹) *
    ((4 : ℝ≥0) * (1 - (2 : ℝ)⁻¹) + 1) ^ (1 - (2 : ℝ)⁻¹ + ((4 : ℝ≥0) : ℝ)⁻¹) *
    (volume (G.Ω : Set ℝ²) ^ (((4 : ℝ≥0) : ℝ)⁻¹)).toReal
  refine ⟨max 1 c0, by positivity, fun u ↦ ?_⟩
  have h := TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient
    (mu := volume) (Omega := G.Ω) (p := 2) (q := 4)
    (by simp) G.hb.measure_lt_top.ne (by norm_num) u.property
  have hfr : (Module.finrank ℝ ℝ² : ℝ) = 2 := by simp
  rw [hfr] at h
  have hreal : (eLpNorm (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) 4
      (volume.restrict (G.Ω : Set ℝ²))).toReal ≤
      c0 * ‖W1p.gradient (u : W1p volume G.Ω 2)‖ := by
    have hfin : ENNReal.ofReal ((2 : ℝ)⁻¹ *
        volume.real (ball (0 : ℝ²) 1) ^ (-(2 : ℝ)⁻¹) *
        ((4 : ℝ≥0) * (1 - (2 : ℝ)⁻¹) + 1) ^ (1 - (2 : ℝ)⁻¹ + ((4 : ℝ≥0) : ℝ)⁻¹)) *
        volume (G.Ω : Set ℝ²) ^ (((4 : ℝ≥0) : ℝ)⁻¹) *
        ‖W1p.gradient (u : W1p volume G.Ω 2)‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) G.hb.measure_lt_top.ne)) eNorm_ne_top
    have hto := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), eNorm_eq_nnNorm, ENNReal.coe_toReal,
      coe_nnNorm] at hto
    exact hto
  exact hreal.trans (mul_le_mul (le_max_right 1 c0) (W1p.norm_gradient_le _)
    (norm_nonneg _) (by positivity))

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1
    norm_num

/-- Pointwise product of two `W^{1,2}_0(Ω)` functions as an element of `L²(Ω)`. -/
def w1p0MulL2 (G : ShellGeometry) (u v : W1p0 volume G.Ω 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  have := holderTriple_4_4_2
  ((w1p0_memLp_four G u).mul (w1p0_memLp_four G v)).toLp
    ((W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) * (W1p.value (v : W1p volume G.Ω 2) : ℝ² → ℝ))

lemma w1p0MulL2_apply_ae (G : ShellGeometry) (u v : W1p0 volume G.Ω 2) :
    w1p0MulL2 G u v =ᵐ[volume.restrict (G.Ω : Set ℝ²)]
      fun y ↦ W1p.value (u : W1p volume G.Ω 2) y * W1p.value (v : W1p volume G.Ω 2) y := by
  have := holderTriple_4_4_2
  exact MemLp.coeFn_toLp ((w1p0_memLp_four G u).mul (w1p0_memLp_four G v))

lemma norm_w1p0MulL2_le (G : ShellGeometry) (u v : W1p0 volume G.Ω 2) :
    ‖w1p0MulL2 G u v‖ ≤
      (eLpNorm (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal *
      (eLpNorm (W1p.value (v : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal := by
  have := holderTriple_4_4_2
  rw [Lp.norm_def, eLpNorm_congr_ae (w1p0MulL2_apply_ae G u v)]
  have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm
    (f := (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ))
    (g := (W1p.value (v : W1p volume G.Ω 2) : ℝ² → ℝ))
    (fun x y : ℝ ↦ x * y) 1 continuous_mul
    (μ := volume.restrict (G.Ω : Set ℝ²)) (p := 4) (q := 4) (r := 2)
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (Eventually.of_forall fun _ ↦ (nnNorm_mul _ _).le.trans_eq (by rw [one_mul]))
  rw [ENNReal.coe_one, one_mul] at hmul
  have hfin : eLpNorm (W1p.value (u : W1p volume G.Ω 2) : ℝ² → ℝ) 4
      (volume.restrict (G.Ω : Set ℝ²)) *
      eLpNorm (W1p.value (v : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²)) ≠ ⊤ :=
    ENNReal.mul_ne_top (w1p0_memLp_four G u).eLpNorm_ne_top (w1p0_memLp_four G v).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hmul).trans_eq ENNReal.toReal_mul

attribute [irreducible] w1p0MulL2

section W1p0Mul

variable {Ω : Opens ℝ²}

private lemma w1p_value_coe_add_open (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.value ((u₁ + u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.value (u₁ : W1p volume Ω 2) + W1p.value (u₂ : W1p volume Ω 2) :=
  (W1p0.valueL_apply (u₁ + u₂)).symm.trans
    (((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).map_add u₁ u₂).trans
      (congrArg₂ (· + ·) (W1p0.valueL_apply u₁) (W1p0.valueL_apply u₂)))

private lemma w1p_value_coe_sub_open (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.value ((u₁ - u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.value (u₁ : W1p volume Ω 2) - W1p.value (u₂ : W1p volume Ω 2) :=
  (W1p0.valueL_apply (u₁ - u₂)).symm.trans
    (((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).map_sub u₁ u₂).trans
      (congrArg₂ (· - ·) (W1p0.valueL_apply u₁) (W1p0.valueL_apply u₂)))

private lemma w1p_value_coe_smul_open (c : ℝ) (u : W1p0 volume Ω 2) :
    W1p.value ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2) =
      c • W1p.value (u : W1p volume Ω 2) :=
  (W1p0.valueL_apply (c • u)).symm.trans
    (((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul c u).trans
      (congrArg (c • ·) (W1p0.valueL_apply u)))

private lemma lp2_mul_add_left_open {m12 m1 m2 f1 f2 g : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))}
    (ha1 : m12 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ (f1 + f2) y * g y)
    (ha3 : m1 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f1 y * g y)
    (ha4 : m2 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f2 y * g y) :
    m12 = m1 + m2 := by
  have ha2 := Lp.coeFn_add m1 m2
  have ha5 := Lp.coeFn_add f1 f2
  have hall := ((ha1.and ha2).and (ha3.and ha4)).and ha5
  refine MeasureTheory.Lp.ext_iff.mpr ?_
  filter_upwards [hall] with y ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
  have hlhs : m12 y = (f1 y + f2 y) * g y :=
    h1.trans (congrArg (· * g y) h5)
  have hrhs : (m1 + m2) y = f1 y * g y + f2 y * g y :=
    h2.trans (congrArg₂ (· + ·) h3 h4)
  exact hlhs.trans ((add_mul _ _ _).trans hrhs.symm)

private lemma lp2_mul_add_right_open {m12 m1 m2 f g1 g2 : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))}
    (ha1 : m12 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * (g1 + g2) y)
    (ha3 : m1 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * g1 y)
    (ha4 : m2 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * g2 y) :
    m12 = m1 + m2 := by
  have ha2 := Lp.coeFn_add m1 m2
  have ha5 := Lp.coeFn_add g1 g2
  have hall := ((ha1.and ha2).and (ha3.and ha4)).and ha5
  refine MeasureTheory.Lp.ext_iff.mpr ?_
  filter_upwards [hall] with y ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
  have hlhs : m12 y = f y * (g1 y + g2 y) :=
    h1.trans (congrArg (f y * ·) h5)
  have hrhs : (m1 + m2) y = f y * g1 y + f y * g2 y :=
    h2.trans (congrArg₂ (· + ·) h3 h4)
  exact hlhs.trans ((mul_add _ _ _).trans hrhs.symm)

private lemma lp2_mul_smul_left_open {mc m0 f g : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))}
    (c : ℝ)
    (ha1 : mc =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ (c • f) y * g y)
    (ha3 : m0 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * g y) :
    mc = c • m0 := by
  have ha2 := Lp.coeFn_smul c m0
  have ha4 := Lp.coeFn_smul c f
  have hall := (ha1.and ha2).and (ha3.and ha4)
  refine MeasureTheory.Lp.ext_iff.mpr ?_
  filter_upwards [hall] with y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hlhs : mc y = (c * f y) * g y :=
    h1.trans (congrArg (· * g y) h4)
  have hrhs : (c • m0) y = c * (f y * g y) :=
    h2.trans (congrArg (c * ·) h3)
  exact hlhs.trans ((mul_assoc _ _ _).trans hrhs.symm)

private lemma lp2_mul_smul_right_open {mc m0 f g : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))}
    (c : ℝ)
    (ha1 : mc =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * (c • g) y)
    (ha3 : m0 =ᵐ[volume.restrict (Ω : Set ℝ²)] fun y ↦ f y * g y) :
    mc = c • m0 := by
  have ha2 := Lp.coeFn_smul c m0
  have ha4 := Lp.coeFn_smul c g
  have hall := (ha1.and ha2).and (ha3.and ha4)
  refine MeasureTheory.Lp.ext_iff.mpr ?_
  filter_upwards [hall] with y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hlhs : mc y = f y * (c * g y) :=
    h1.trans (congrArg (f y * ·) h4)
  have hrhs : (c • m0) y = c * (f y * g y) :=
    h2.trans (congrArg (c * ·) h3)
  exact hlhs.trans ((mul_left_comm _ _ _).trans hrhs.symm)

end W1p0Mul

lemma w1p0MulL2_add_left (G : ShellGeometry) (u₁ u₂ v : W1p0 volume G.Ω 2) :
    w1p0MulL2 G (u₁ + u₂) v = w1p0MulL2 G u₁ v + w1p0MulL2 G u₂ v :=
  lp2_mul_add_left_open
    ((w1p0MulL2_apply_ae G (u₁ + u₂) v).trans
      (EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) ↦
          fun y ↦ f y * W1p.value (v : W1p volume G.Ω 2) y)
        (w1p_value_coe_add_open u₁ u₂))))
    (w1p0MulL2_apply_ae G u₁ v) (w1p0MulL2_apply_ae G u₂ v)

lemma w1p0MulL2_add_right (G : ShellGeometry) (u v₁ v₂ : W1p0 volume G.Ω 2) :
    w1p0MulL2 G u (v₁ + v₂) = w1p0MulL2 G u v₁ + w1p0MulL2 G u v₂ :=
  lp2_mul_add_right_open
    ((w1p0MulL2_apply_ae G u (v₁ + v₂)).trans
      (EventuallyEq.of_eq (congrArg
        (fun g : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) ↦
          fun y ↦ W1p.value (u : W1p volume G.Ω 2) y * g y)
        (w1p_value_coe_add_open v₁ v₂))))
    (w1p0MulL2_apply_ae G u v₁) (w1p0MulL2_apply_ae G u v₂)

lemma w1p0MulL2_smul_left (G : ShellGeometry) (c : ℝ) (u v : W1p0 volume G.Ω 2) :
    w1p0MulL2 G (c • u) v = c • w1p0MulL2 G u v :=
  lp2_mul_smul_left_open c
    ((w1p0MulL2_apply_ae G (c • u) v).trans
      (EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) ↦
          fun y ↦ f y * W1p.value (v : W1p volume G.Ω 2) y)
        (w1p_value_coe_smul_open c u))))
    (w1p0MulL2_apply_ae G u v)

lemma w1p0MulL2_smul_right (G : ShellGeometry) (c : ℝ) (u v : W1p0 volume G.Ω 2) :
    w1p0MulL2 G u (c • v) = c • w1p0MulL2 G u v :=
  lp2_mul_smul_right_open c
    ((w1p0MulL2_apply_ae G u (c • v)).trans
      (EventuallyEq.of_eq (congrArg
        (fun g : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) ↦
          fun y ↦ W1p.value (u : W1p volume G.Ω 2) y * g y)
        (w1p_value_coe_smul_open c v))))
    (w1p0MulL2_apply_ae G u v)

/-! ### Nonlinear Budiansky--Sanders shell kinematics and energy functional `J_{BS}` -/

/-- Linearized normal-rotation covector `φ(η) ∈ (W^{1,2}_0(Ω))^2`. -/
@[expose] def normalRot (G : ShellGeometry) (η : AdmissibleSpace G) : SobolevH10Vec G.Ω :=
  shellNormalRotW1p0 G.hb G.hV G.hclV G.hθ G.hnc η.1 η.2

/-- Continuous linear normal-rotation operator `φ : 𝕏₀ →L[ℝ] (W^{1,2}_0(Ω))^2`. -/
def normalRotL (G : ShellGeometry) : AdmissibleSpace G →L[ℝ] SobolevH10Vec G.Ω :=
  shellNormalRotW1p0L G.hb G.hV G.hclV G.hθ G.hnc

lemma normalRotL_apply (G : ShellGeometry) (η : AdmissibleSpace G) :
    normalRotL G η = normalRot G η := by
  unfold normalRotL normalRot
  exact shellNormalRotW1p0L_apply G.hb G.hV G.hclV G.hθ G.hnc η

lemma value_normalRot_apply (G : ShellGeometry) (η : AdmissibleSpace G) (β : Fin 2) :
    W1p.value (normalRot G η β : W1p volume G.Ω 2) =
      w1pPartialDerivL β (Wkp.lowerOrder 1 (η.2 : Wkp volume G.Ω 2 2)) -
        ∑ σ : Fin 2,
          continuousOnClosureMulL G.hb (G.hb_mix σ β)
            (W1p.value (η.1 σ : W1p volume G.Ω 2)) := by
  let v₀ : W1p0 volume G.Ω 2 := wkp0SecondToW1p0L β η.2
  let v₁ : W1p0 volume G.Ω 2 :=
    c1OnNeighMulW1p0L G.hb G.hV G.hclV
      (contDiffOn_mixedSecondFundForm_of_contDiffOn G.hV G.hθ G.hnc 0 β) (η.1 0)
  let v₂ : W1p0 volume G.Ω 2 :=
    c1OnNeighMulW1p0L G.hb G.hV G.hclV
      (contDiffOn_mixedSecondFundForm_of_contDiffOn G.hV G.hθ G.hnc 1 β) (η.1 1)
  have hrot : normalRot G η β = v₀ - (v₁ + v₂) := by
    unfold normalRot
    rw [shellNormalRotW1p0_apply]
    simp only [Fin.sum_univ_two, v₀, v₁, v₂]
  have hv₀ : W1p.value (v₀ : W1p volume G.Ω 2) =
      w1pPartialDerivL β (Wkp.lowerOrder 1 (η.2 : Wkp volume G.Ω 2 2)) :=
    value_wkp0SecondToW1p0L β η.2
  have hv₁ : W1p.value (v₁ : W1p volume G.Ω 2) =
      continuousOnClosureMulL G.hb (G.hb_mix 0 β) (W1p.value (η.1 0 : W1p volume G.Ω 2)) :=
    value_c1OnNeighMulW1p0L G.hb G.hV G.hclV _ _
  have hv₂ : W1p.value (v₂ : W1p volume G.Ω 2) =
      continuousOnClosureMulL G.hb (G.hb_mix 1 β) (W1p.value (η.1 1 : W1p volume G.Ω 2)) :=
    value_c1OnNeighMulW1p0L G.hb G.hV G.hclV _ _
  clear_value v₀ v₁ v₂
  have hsub := (w1p_value_coe_sub_open v₀ (v₁ + v₂)).trans
    (congrArg (W1p.value (v₀ : W1p volume G.Ω 2) - ·) (w1p_value_coe_add_open v₁ v₂))
  calc W1p.value (normalRot G η β : W1p volume G.Ω 2)
      = W1p.value ((v₀ - (v₁ + v₂) : W1p0 volume G.Ω 2) : W1p volume G.Ω 2) :=
        congrArg (fun u : W1p0 volume G.Ω 2 ↦ W1p.value (u : W1p volume G.Ω 2)) hrot
    _ = W1p.value (v₀ : W1p volume G.Ω 2) -
          (W1p.value (v₁ : W1p volume G.Ω 2) + W1p.value (v₂ : W1p volume G.Ω 2)) := hsub
    _ = w1pPartialDerivL β (Wkp.lowerOrder 1 (η.2 : Wkp volume G.Ω 2 2)) -
          ∑ σ : Fin 2,
            continuousOnClosureMulL G.hb (G.hb_mix σ β)
              (W1p.value (η.1 σ : W1p volume G.Ω 2)) :=
        (congrArg₂ (· - ·) hv₀ (congrArg₂ (· + ·) hv₁ hv₂)).trans
          (congrArg (w1pPartialDerivL β (Wkp.lowerOrder 1 (η.2 : Wkp volume G.Ω 2 2)) - ·)
            (Fin.sum_univ_two fun σ : Fin 2 ↦
              continuousOnClosureMulL G.hb (G.hb_mix σ β)
                (W1p.value (η.1 σ : W1p volume G.Ω 2))).symm)

/-- Linearized change-of-metric tensor `γ_{αβ}(η) ∈ L²(Ω)`. -/
def linearMembraneStrain (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  shellLinearMembraneStrain G.hb G.θ G.hΓ G.hb_cov η.1 η.2 α β

lemma linearMembraneStrain_def (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    linearMembraneStrain G η α β =
      covariantDeriv2D G.hb G.θ G.hΓ η.1 α β -
        continuousOnClosureMulL G.hb (G.hb_cov α β) (Wkp.value 2 (η.2 : Wkp volume G.Ω 2 2)) := by
  show linearMembraneStrain G η α β = _
  unfold linearMembraneStrain; rfl

/-- Continuous linear linearized membrane strain operator `γ_{αβ} : 𝕏₀ →L[ℝ] L²(Ω)`. -/
def linearMembraneStrainL (G : ShellGeometry) (α β : Fin 2) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  shellLinearMembraneStrainL G.hb G.θ G.hΓ G.hb_cov α β

lemma linearMembraneStrainL_apply (G : ShellGeometry) (α β : Fin 2) (η : AdmissibleSpace G) :
    linearMembraneStrainL G α β η = linearMembraneStrain G η α β := by
  unfold linearMembraneStrainL linearMembraneStrain
  exact shellLinearMembraneStrainL_apply G.hb G.θ G.hΓ G.hb_cov α β η

/-- Modified nonlinear change-of-metric tensor
`G^{BS}_{αβ}(η) = γ_{αβ}(η) + (1/2) φ_α(η) φ_β(η) ∈ L²(Ω)`. -/
def modifiedMembraneStrain (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  linearMembraneStrain G η α β +
    (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η α) (normalRot G η β)

lemma modifiedMembraneStrain_def (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    modifiedMembraneStrain G η α β =
      linearMembraneStrain G η α β +
        (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G η α) (normalRot G η β) := by
  show modifiedMembraneStrain G η α β = _
  unfold modifiedMembraneStrain; rfl

/-- Modified linearized change-of-curvature tensor
`ρ^{BS}_{αβ}(η) = (1/2)((φ_α(η))_{|β} + (φ_β(η))_{|α}) ∈ L²(Ω)`. -/
def modifiedBendingStrain (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  shellModifiedBendingStrain G.hb G.hV G.hclV G.hθ G.hnc G.hΓ η.1 η.2 α β

lemma modifiedBendingStrain_def (G : ShellGeometry) (η : AdmissibleSpace G) (α β : Fin 2) :
    modifiedBendingStrain G η α β =
      (1 / 2 : ℝ) •
        (covariantDeriv2D G.hb G.θ G.hΓ (normalRot G η) α β +
          covariantDeriv2D G.hb G.θ G.hΓ (normalRot G η) β α) := by
  show modifiedBendingStrain G η α β = _
  unfold modifiedBendingStrain; rfl

/-- Continuous linear modified bending strain operator `ρ^{BS}_{αβ} : 𝕏₀ →L[ℝ] L²(Ω)`. -/
def modifiedBendingStrainL (G : ShellGeometry) (α β : Fin 2) :
    AdmissibleSpace G →L[ℝ] Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  shellModifiedBendingStrainL G.hb G.hV G.hclV G.hθ G.hnc G.hΓ α β

lemma modifiedBendingStrainL_apply (G : ShellGeometry) (α β : Fin 2) (η : AdmissibleSpace G) :
    modifiedBendingStrainL G α β η = modifiedBendingStrain G η α β := by
  unfold modifiedBendingStrainL modifiedBendingStrain
  exact shellModifiedBendingStrainL_apply G.hb G.hV G.hclV G.hθ G.hnc G.hΓ α β η

/-- Contravariant shell elasticity tensor `a^{αβστ}(y)` (Section 2, `main.tex`). -/
def elasticityTensor (G : ShellGeometry) (lam mu : ℝ) (y : ℝ²)
    (α β σ τ : Fin 2) : ℝ :=
  shellElasticTensor G.θ lam mu y α β σ τ

lemma elasticityTensor_def (G : ShellGeometry) (lam mu : ℝ) (y : ℝ²)
    (α β σ τ : Fin 2) :
    elasticityTensor G lam mu y α β σ τ = shellElasticTensor G.θ lam mu y α β σ τ := by
  show elasticityTensor G lam mu y α β σ τ = _
  unfold elasticityTensor; rfl

/-- Stored energy density `W_{BS}(η)(y)` (eq. `(1.1)` / `(2.2)` of `main.tex`). -/
def storedEnergy (G : ShellGeometry) (ε lam mu : ℝ) (η : AdmissibleSpace G)
    (y : ℝ²) : ℝ :=
  (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
    elasticityTensor G lam mu y α β σ τ *
      modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y +
  (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
    elasticityTensor G lam mu y α β σ τ *
      modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y

lemma storedEnergy_def (G : ShellGeometry) (ε lam mu : ℝ) (η : AdmissibleSpace G)
    (y : ℝ²) :
    storedEnergy G ε lam mu η y =
      (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y +
      (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y := by
  show storedEnergy G ε lam mu η y = _
  unfold storedEnergy; rfl

/-- Total Budiansky--Sanders shell energy functional `J_{BS}(η)` (eq. (P) /
eq. (2.1) of `main.tex`). -/
def totalEnergy (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    (η : AdmissibleSpace G) : ℝ :=
  (∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu η y * areaElement G.θ y) -
    (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y)

lemma totalEnergy_def (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    (η : AdmissibleSpace G) :
    totalEnergy G ε lam mu f η =
      (∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu η y * areaElement G.θ y) -
        (∫ y in (G.Ω : Set ℝ²),
          (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) := by
  show totalEnergy G ε lam mu f η = _
  unfold totalEnergy; rfl

@[simp]
lemma totalEnergy_zero (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G) :
    totalEnergy G ε lam mu f 0 = 0 := by
  have hval0 : ∀ (w : W1p0 volume G.Ω 2), w = 0 →
      (W1p.value (w : W1p volume G.Ω 2) : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) = 0 := by
    rintro w rfl
    rw [← W1p.valueL_apply]
    exact map_zero _
  have hmem0 (α β : Fin 2) : modifiedMembraneStrain G 0 α β = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (linearMembraneStrain G 0 α β)
        ((1 / 2 : ℝ) • w1p0MulL2 G (normalRot G 0 α) (normalRot G 0 β)),
      Lp.coeFn_smul (1 / 2 : ℝ) (w1p0MulL2 G (normalRot G 0 α) (normalRot G 0 β)),
      w1p0MulL2_apply_ae G (normalRot G 0 α) (normalRot G 0 β),
      Lp.coeFn_zero ℝ 2 (volume.restrict (G.Ω : Set ℝ²))] with x h1 h2 h3 hz
    have hlin0 : linearMembraneStrain G 0 α β = 0 := by
      dsimp only [linearMembraneStrain]
      rw [← shellLinearMembraneStrainL_apply]; exact map_zero _
    have hrot0 : normalRot G 0 = 0 := by
      rw [← normalRotL_apply]; exact map_zero _
    dsimp only [modifiedMembraneStrain]
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, hlin0,
      hval0 _ (congrFun (congrArg WithLp.ofLp hrot0) α),
      hval0 _ (congrFun (congrArg WithLp.ofLp hrot0) β), hz]
    simp
  have hbend0 (α β : Fin 2) : modifiedBendingStrain G 0 α β = 0 := by
    dsimp only [modifiedBendingStrain]
    rw [← shellModifiedBendingStrainL_apply]; exact map_zero _
  have hdisp0 (i : Fin 3) : dispComp G 0 i = 0 := by
    rw [← dispCompL_apply]; exact map_zero _
  dsimp only [totalEnergy]
  have hI1 : (∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu 0 y * areaElement G.θ y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmem0 0 0 ▸ Lp.coeFn_zero ℝ 2 _, hmem0 0 1 ▸ Lp.coeFn_zero ℝ 2 _,
      hmem0 1 0 ▸ Lp.coeFn_zero ℝ 2 _, hmem0 1 1 ▸ Lp.coeFn_zero ℝ 2 _,
      hbend0 0 0 ▸ Lp.coeFn_zero ℝ 2 _, hbend0 0 1 ▸ Lp.coeFn_zero ℝ 2 _,
      hbend0 1 0 ▸ Lp.coeFn_zero ℝ 2 _, hbend0 1 1 ▸ Lp.coeFn_zero ℝ 2 _]
      with y hm00 hm01 hm10 hm11 hb00 hb01 hb10 hb11
    dsimp only [storedEnergy]
    simp only [Fin.sum_univ_two, hm00, hm01, hm10, hm11, hb00, hb01, hb10, hb11,
      Pi.zero_apply, mul_zero, zero_mul, add_zero]
  have hI2 : (∫ y in (G.Ω : Set ℝ²),
      (∑ i : Fin 3, f i y * dispComp G 0 i y) * areaElement G.θ y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hdisp0 0 ▸ Lp.coeFn_zero ℝ 2 _, hdisp0 1 ▸ Lp.coeFn_zero ℝ 2 _,
      hdisp0 2 ▸ Lp.coeFn_zero ℝ 2 _] with y hd0 hd1 hd2
    simp only [Fin.sum_univ_three, hd0, hd1, hd2, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  rw [hI1, hI2, sub_zero]

/-! ### Uniform ellipticity of `a^{αβστ}` and lower bound on stored energy -/

/-- Uniform ellipticity of the 2D shell elasticity tensor `a^{αβστ}` on `G.Ω`
(eq. (2.2) of `main.tex`). -/
theorem elasticityTensor_coercive (G : ShellGeometry) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ c_e : ℝ, 0 < c_e ∧
      ∀ p ∈ (G.Ω : Set ℝ²), ∀ T : Matrix (Fin 2) (Fin 2) ℝ, T.IsSymm →
        c_e * ∑ α : Fin 2, ∑ β : Fin 2, (T α β) ^ 2 ≤
          ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu p α β σ τ * T σ τ * T α β := by
  obtain ⟨c_e, hc_e, hcoerc⟩ :=
    shellElasticTensor_uniform_coercive G.hb.isCompact_closure G.hV G.hclV
      (G.hθ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) (fun p hp ↦ G.hnc p (G.hclV hp)) hlam hmu
  exact ⟨c_e, hc_e, fun p hp _ hT ↦ hcoerc p (subset_closure hp) hT⟩

private lemma linearMembraneStrain_symm (G : ShellGeometry) (η : AdmissibleSpace G)
    (α β : Fin 2) :
    linearMembraneStrain G η α β = linearMembraneStrain G η β α := by
  dsimp only [linearMembraneStrain]
  rw [shellLinearMembraneStrain_def, shellLinearMembraneStrain_def,
    covariantDeriv2D_def, covariantDeriv2D_def]
  congr 1
  · rw [add_comm (w1pPartialDerivL α _)]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ Lp.ext ?_
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb (G.hΓ σ α β) _,
      continuousOnClosureMulL_apply_ae G.hb (G.hΓ σ β α) _,
      ae_restrict_mem G.Ω.isOpen.measurableSet] with z hz1 hz2 hzΩ
    rw [hz1, hz2]
    have hθ2 : ContDiffAt ℝ 2 G.θ z :=
      (G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
        (G.hV.mem_nhds (G.hclV (subset_closure hzΩ)))
    rw [christoffelSecond_comm hθ2 σ α β]
  · refine Lp.ext ?_
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb (G.hb_cov α β) _,
      continuousOnClosureMulL_apply_ae G.hb (G.hb_cov β α) _,
      ae_restrict_mem G.Ω.isOpen.measurableSet] with z hz1 hz2 hzΩ
    rw [hz1, hz2]
    have hθ2 : ContDiffAt ℝ 2 G.θ z :=
      (G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
        (G.hV.mem_nhds (G.hclV (subset_closure hzΩ)))
    simp only [secondFundFormMat_def, Matrix.of_apply, paramSecondDeriv_comm hθ2 α β]

private lemma modifiedMembraneStrain_symm (G : ShellGeometry) (η : AdmissibleSpace G)
    (α β : Fin 2) :
    modifiedMembraneStrain G η α β = modifiedMembraneStrain G η β α := by
  have hw : w1p0MulL2 G (normalRot G η α) (normalRot G η β) =
      w1p0MulL2 G (normalRot G η β) (normalRot G η α) := by
    apply Lp.ext
    filter_upwards [w1p0MulL2_apply_ae G (normalRot G η α) (normalRot G η β),
      w1p0MulL2_apply_ae G (normalRot G η β) (normalRot G η α)] with y h1 h2
    rw [h1, h2, mul_comm]
  dsimp only [modifiedMembraneStrain]
  rw [linearMembraneStrain_symm G η α β, hw]

lemma modifiedMembraneStrain_symm_ae (G : ShellGeometry) (η : AdmissibleSpace G) :
    ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (Matrix.of fun α β ↦ modifiedMembraneStrain G η α β y).IsSymm := by
  have hae01 : (modifiedMembraneStrain G η 0 1 : ℝ² → ℝ) =ᵐ[volume.restrict (G.Ω : Set ℝ²)]
      modifiedMembraneStrain G η 1 0 :=
    EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ))
      (modifiedMembraneStrain_symm G η 0 1))
  filter_upwards [hae01] with y h01
  ext α β
  fin_cases α <;> fin_cases β <;> simp [h01]

lemma modifiedBendingStrain_symm_ae (G : ShellGeometry) (η : AdmissibleSpace G) :
    ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (Matrix.of fun α β ↦ modifiedBendingStrain G η α β y).IsSymm := by
  have hsym (α β : Fin 2) :
      modifiedBendingStrain G η α β = modifiedBendingStrain G η β α := by
    dsimp only [modifiedBendingStrain]
    simp only [shellModifiedBendingStrain_def, add_comm]
  have hae01 : (modifiedBendingStrain G η 0 1 : ℝ² → ℝ) =ᵐ[volume.restrict (G.Ω : Set ℝ²)]
      modifiedBendingStrain G η 1 0 :=
    EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ)) (hsym 0 1))
  filter_upwards [hae01] with y h01
  ext α β
  fin_cases α <;> fin_cases β <;> simp [h01]

lemma lp2_norm_sq_eq_integral {μ : Measure ℝ²} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ y, f y * f y ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]

lemma lp2_integrable_mul {μ : Measure ℝ²} (f g : Lp ℝ 2 μ) :
    Integrable (fun y ↦ f y * g y) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private lemma integrable_sum2 {μ : Measure ℝ²} (f : Fin 2 → ℝ² → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i : Fin 2, f i y) μ := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private lemma continuousOn_elasticityTensor_mul_area (G : ShellGeometry) (lam mu : ℝ)
    (α β σ τ : Fin 2) :
    ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ * areaElement G.θ y)
      (closure (G.Ω : Set ℝ²)) := by
  have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hI_cont (i j : Fin 2) : ContinuousOn (fun p ↦ invFirstFundForm G.θ p i j)
      (closure (G.Ω : Set ℝ²)) := by
    have hI0 (a b : Fin 2) : ContinuousOn (fun p ↦ firstFundForm G.θ p a b) G.V := by
      have ha := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
      have hb := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
      exact ((ContinuousLinearMap.apply ℝ ℝ³
        (EuclideanSpace.single (𝕜 := ℝ) a 1)).continuous.comp_continuousOn ha).inner
        ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (𝕜 := ℝ) b 1)).continuous.comp_continuousOn hb)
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
    dsimp only [elasticityTensor]
    simp_rw [shellElasticTensor_def]
    refine ((((hI_cont α β).mul (hI_cont σ τ)).const_mul (4 * lam * mu / (lam + 2 * mu))).add
      ((((hI_cont α σ).mul (hI_cont β τ)).add ((hI_cont α τ).mul (hI_cont β σ))).const_mul
        (2 * mu))).congr fun _ _ ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply, mul_assoc]
  exact h1.mul G.harea_cont

lemma elasticityTensor_bdd_on_Ω (G : ShellGeometry) (lam mu : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ (G.Ω : Set ℝ²), ∀ α β σ τ : Fin 2,
      |elasticityTensor G lam mu y α β σ τ * areaElement G.θ y| ≤ M := by
  rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun y hy ↦ by rw [hemp] at hy; exact False.elim hy⟩
  · have hbound (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
        ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ y ∈ (G.Ω : Set ℝ²),
          |elasticityTensor G lam mu y p.1.1 p.1.2 p.2.1 p.2.2 * areaElement G.θ y| ≤ Mp := by
      obtain ⟨y₀, _, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure
        (continuousOn_elasticityTensor_mul_area G lam mu p.1.1 p.1.2 p.2.1 p.2.2).norm
      refine ⟨‖elasticityTensor G lam mu y₀ p.1.1 p.1.2 p.2.1 p.2.2 * areaElement G.θ y₀‖,
        norm_nonneg _, fun y hy ↦ ?_⟩
      exact (hmax (subset_closure hy) : _ ≤ _)
    choose Mp hMp_nn hMp using hbound
    refine ⟨∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), Mp p,
      Finset.sum_nonneg fun p _ ↦ hMp_nn p, fun y hy α β σ τ ↦ ?_⟩
    exact (hMp ((α, β), (σ, τ)) y hy).trans
      (Finset.single_le_sum (fun p _ ↦ hMp_nn p) (Finset.mem_univ ((α, β), (σ, τ))))

lemma integrable_storedEnergy_mul_area (G : ShellGeometry) (ε lam mu : ℝ)
    (η : AdmissibleSpace G) :
    Integrable (fun y ↦ storedEnergy G ε lam mu η y * areaElement G.θ y)
      (volume.restrict (G.Ω : Set ℝ²)) := by
  obtain ⟨M, _, hM⟩ := elasticityTensor_bdd_on_Ω G lam mu
  have hmeas_coeff (α β σ τ : Fin 2) :
      AEStronglyMeasurable (fun y ↦ elasticityTensor G lam mu y α β σ τ * areaElement G.θ y)
        (volume.restrict (G.Ω : Set ℝ²)) :=
    ((continuousOn_elasticityTensor_mul_area G lam mu α β σ τ).mono
      subset_closure).aestronglyMeasurable G.Ω.isOpen.measurableSet
  have hterm (f g : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) (α β σ τ : Fin 2) :
      Integrable (fun y ↦ (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (f y * g y))
        (volume.restrict (G.Ω : Set ℝ²)) :=
    (lp2_integrable_mul f g).bdd_mul (hmeas_coeff α β σ τ)
      ((ae_restrict_mem G.Ω.isOpen.measurableSet).mono fun y hy ↦ by
        simpa only [Real.norm_eq_abs] using hM y hy α β σ τ)
  have hmem_int : Integrable (fun y ↦ (ε / 2) *
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
      areaElement G.θ y) (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : (fun y ↦ (ε / 2) *
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
        areaElement G.θ y) =
        fun y ↦ (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) := by
      ext y
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [hrew]
    refine Integrable.const_mul ?_ _
    exact integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
      integrable_sum2 _ fun σ ↦ integrable_sum2 _ fun τ ↦ hterm _ _ α β σ τ
  have hbend_int : Integrable (fun y ↦ (ε ^ 3 / 6) *
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
      areaElement G.θ y) (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : (fun y ↦ (ε ^ 3 / 6) *
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
        areaElement G.θ y) =
        fun y ↦ (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) := by
      ext y
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [hrew]
    refine Integrable.const_mul ?_ _
    exact integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
      integrable_sum2 _ fun σ ↦ integrable_sum2 _ fun τ ↦ hterm _ _ α β σ τ
  have htot : (fun y ↦ storedEnergy G ε lam mu η y * areaElement G.θ y) =
      fun y ↦ ((ε / 2) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
          areaElement G.θ y) +
        ((ε ^ 3 / 6) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
          areaElement G.θ y) := by
    ext y; dsimp only [storedEnergy]; ring
  rw [htot]
  exact hmem_int.add hbend_int

/-- Coercivity lower bound on the integrated stored energy `∫_Ω W_{BS}(η) √a dy`
(used in Step 1 (eq. (3.3)) and Step 2 (eq. (3.9)) of `main.tex`). -/
theorem storedEnergy_lower_bound (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ c_W : ℝ, 0 < c_W ∧
      ∀ η : AdmissibleSpace G,
        c_W * (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖ ^ 2 +
            ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) ≤
          ∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu η y * areaElement G.θ y := by
  obtain ⟨c_e, hc_e, hcoerc⟩ := elasticityTensor_coercive G hlam hmu
  obtain ⟨aMin, _, haMin_pos, _, haMin⟩ := G.areaBounds
  let c_m : ℝ := min (ε / 2) (ε ^ 3 / 6)
  have hcm_pos : 0 < c_m := lt_min (by positivity) (by positivity)
  have hcm_le_M : c_m ≤ ε / 2 := min_le_left _ _
  have hcm_le_F : c_m ≤ ε ^ 3 / 6 := min_le_right _ _
  refine ⟨c_e * aMin * c_m, by positivity, fun η ↦ ?_⟩
  have hae : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (c_e * aMin * c_m) *
        ((∑ α : Fin 2, ∑ β : Fin 2,
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
          (∑ α : Fin 2, ∑ β : Fin 2,
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y)) ≤
      storedEnergy G ε lam mu η y * areaElement G.θ y := by
    filter_upwards [ae_restrict_mem G.Ω.isOpen.measurableSet,
      modifiedMembraneStrain_symm_ae G η, modifiedBendingStrain_symm_ae G η]
      with y hyΩ hm_sym hb_sym
    have hm_ell := hcoerc y hyΩ (Matrix.of fun α β ↦ modifiedMembraneStrain G η α β y) hm_sym
    have hb_ell := hcoerc y hyΩ (Matrix.of fun α β ↦ modifiedBendingStrain G η α β y) hb_sym
    have hm_nonneg : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2,
        modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hb_nonneg : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2,
        modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hm_quad : c_e * ∑ α : Fin 2, ∑ β : Fin 2,
        modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y := by
      calc c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y
          = c_e * ∑ α : Fin 2, ∑ β : Fin 2, (modifiedMembraneStrain G η α β y) ^ 2 := by
            simp_rw [sq]
        _ ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ *
                modifiedMembraneStrain G η σ τ y * modifiedMembraneStrain G η α β y := hm_ell
        _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ *
                modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have hb_quad : c_e * ∑ α : Fin 2, ∑ β : Fin 2,
        modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y := by
      calc c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y
          = c_e * ∑ α : Fin 2, ∑ β : Fin 2, (modifiedBendingStrain G η α β y) ^ 2 := by
            simp_rw [sq]
        _ ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ *
                modifiedBendingStrain G η σ τ y * modifiedBendingStrain G η α β y := hb_ell
        _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ *
                modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have ha_le : aMin ≤ areaElement G.θ y := (haMin y hyΩ).1
    dsimp only [storedEnergy]
    have hm_le : c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) ≤
        (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y := by
      have h1 : c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) ≤
          (ε / 2) * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) :=
        mul_le_mul_of_nonneg_right hcm_le_M (mul_nonneg hc_e.le hm_nonneg)
      exact h1.trans (mul_le_mul_of_nonneg_left hm_quad (by positivity))
    have hb_le : c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y) ≤
        (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y := by
      have h1 : c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y) ≤
          (ε ^ 3 / 6) * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y) :=
        mul_le_mul_of_nonneg_right hcm_le_F (mul_nonneg hc_e.le hb_nonneg)
      exact h1.trans (mul_le_mul_of_nonneg_left hb_quad (by positivity))
    have hstep1 : c_m * (c_e *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            (∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y))) ≤
        (ε / 2) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) +
          (ε ^ 3 / 6) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) := by
      linarith [show c_m * (c_e *
            ((∑ α : Fin 2, ∑ β : Fin 2,
                modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
              (∑ α : Fin 2, ∑ β : Fin 2,
                modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y))) =
          c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            c_m * (c_e * ∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y) by ring]
    have hstep2 : aMin * (c_m * (c_e *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            (∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y)))) ≤
        ((ε / 2) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) +
          (ε ^ 3 / 6) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y)) *
          areaElement G.θ y := by
      have hpos_lhs : 0 ≤ c_m * (c_e *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            (∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y))) := by
        positivity
      nlinarith
    linarith [show (c_e * aMin * c_m) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            (∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y)) =
        aMin * (c_m * (c_e *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
            (∑ α : Fin 2, ∑ β : Fin 2,
              modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y)))) by ring]
  have hint_l : Integrable (fun y ↦ (c_e * aMin * c_m) *
      ((∑ α : Fin 2, ∑ β : Fin 2,
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
        (∑ α : Fin 2, ∑ β : Fin 2,
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y)))
      (volume.restrict (G.Ω : Set ℝ²)) :=
    ((integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
        lp2_integrable_mul (modifiedMembraneStrain G η α β) (modifiedMembraneStrain G η α β)).add
      (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
        lp2_integrable_mul (modifiedBendingStrain G η α β)
          (modifiedBendingStrain G η α β))).const_mul _
  have hsum4 (a b c d : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
      (∫ y in (G.Ω : Set ℝ²), ((a y * a y + b y * b y) + (c y * c y + d y * d y))) =
        (‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    rw [integral_add
        (f := fun y ↦ a y * a y + b y * b y)
        (g := fun y ↦ c y * c y + d y * d y)
        ((lp2_integrable_mul a a).add (lp2_integrable_mul b b))
        ((lp2_integrable_mul c c).add (lp2_integrable_mul d d)),
      integral_add (f := fun y ↦ a y * a y) (g := fun y ↦ b y * b y)
        (lp2_integrable_mul a a) (lp2_integrable_mul b b),
      integral_add (f := fun y ↦ c y * c y) (g := fun y ↦ d y * d y)
        (lp2_integrable_mul c c) (lp2_integrable_mul d d),
      ← lp2_norm_sq_eq_integral, ← lp2_norm_sq_eq_integral,
      ← lp2_norm_sq_eq_integral, ← lp2_norm_sq_eq_integral]
  have hint_eq : (∫ y in (G.Ω : Set ℝ²), (c_e * aMin * c_m) *
      ((∑ α : Fin 2, ∑ β : Fin 2,
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η α β y) +
        (∑ α : Fin 2, ∑ β : Fin 2,
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η α β y))) =
      (c_e * aMin * c_m) *
        (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η α β‖ ^ 2 +
          ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η α β‖ ^ 2) := by
    rw [integral_const_mul, integral_add
      (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ lp2_integrable_mul _ _)
      (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ lp2_integrable_mul _ _)]
    simp only [Fin.sum_univ_two, hsum4]
  rw [← hint_eq]
  exact integral_mono_ae hint_l (integrable_storedEnergy_mul_area G ε lam mu η) hae

/-! ### Concrete non-degenerate shell geometry witnesses -/

/-- Continuous linear equivalence between `Fin 3 → ℝ` and `ℝ³`. -/
@[expose] def toR3CLE : (Fin 3 → ℝ) ≃L[ℝ] ℝ³ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

/-- Explicit Monge chart `θ(y₁, y₂) = (y₁, y₂, (1/2)(y₁² + y₂²))` of the elliptic paraboloid. -/
@[expose] def paraboloidMap (p : ℝ²) : ℝ³ :=
  toR3CLE ![p 0, p 1, (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2)]

/-- Curved elliptic paraboloid shell `θ(y₁, y₂) = (y₁, y₂, (1/2)(y₁² + y₂²))` over the open unit
disk `Ω = B(0, 1) ⊂ ℝ²`. -/
@[expose] def ellipticParaboloidShell : ShellGeometry where
  Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  hb := Metric.isBounded_ball
  V := Set.univ
  hV := isOpen_univ
  hclV := subset_univ _
  θ := paraboloidMap
  hθ := by
    rw [contDiffOn_univ]
    refine (toR3CLE.toContinuousLinearMap.contDiff (n := (3 : ℕ∞))).comp ?_
    rw [contDiff_pi]
    intro i
    have h0 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ² ↦ q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (3 : ℕ∞))
    have h1 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ² ↦ q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (3 : ℕ∞))
    fin_cases i
    · simpa [paraboloidMap] using h0
    · simpa [paraboloidMap] using h1
    · simpa [paraboloidMap] using contDiff_const.mul ((h0.pow 2).add (h1.pow 2))
  hnc p _ := by
    have hp0 : HasFDerivAt paraboloidMap
        (toR3CLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
            | 0 => EuclideanSpace.proj (𝕜 := ℝ) 0
            | 1 => EuclideanSpace.proj (𝕜 := ℝ) 1
            | 2 => (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
                (p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) p := by
      have h0 : HasFDerivAt (fun q : ℝ² ↦ q 0) (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun q : ℝ² ↦ q 1) (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ² ↦ (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2))
          ((p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
        have hraw : HasFDerivAt (fun q : ℝ² ↦ (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2))
            ((1 / 2 : ℝ) • ((p 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
                p 0 • EuclideanSpace.proj (𝕜 := ℝ) 0) +
              (p 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
                p 1 • EuclideanSpace.proj (𝕜 := ℝ) 1))) p := by
          simpa [sq] using ((h0.mul h0).add (h1.mul h1)).const_mul (1 / 2 : ℝ)
        convert hraw using 1
        ext v; simp; ring
      have hpi : HasFDerivAt (fun q : ℝ² ↦ ![q 0, q 1, (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2)])
          (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
            | 0 => EuclideanSpace.proj (𝕜 := ℝ) 0
            | 1 => EuclideanSpace.proj (𝕜 := ℝ) 1
            | 2 => (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
                (p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
        rw [hasFDerivAt_pi]
        intro i; fin_cases i <;> assumption
      exact toR3CLE.hasFDerivAt.comp p hpi
    intro hzero
    have hcomp2 := congrArg (fun v : ℝ³ ↦ v 2) hzero
    have ht0 : paramTangent paraboloidMap p 0 =
        WithLp.toLp 2 ![1, 0, p 0] := by
      rw [paramTangent_def, hp0.fderiv]
      ext i; fin_cases i <;> simp [toR3CLE]
    have ht1 : paramTangent paraboloidMap p 1 =
        WithLp.toLp 2 ![0, 1, p 1] := by
      rw [paramTangent_def, hp0.fderiv]
      ext i; fin_cases i <;> simp [toR3CLE]
    rw [normalCross_def, ht0, ht1] at hcomp2
    simp [crossProduct] at hcomp2

lemma nonempty_ellipticParaboloidShell :
    (ellipticParaboloidShell.Ω : Set ℝ²).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

lemma ellipticParaboloidShell_domain :
    (ellipticParaboloidShell.Ω : Set ℝ²) = Metric.ball 0 1 := rfl

lemma ellipticParaboloidShell_chart :
    ellipticParaboloidShell.θ =
      fun p : ℝ² ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
        ![p 0, p 1, (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2)] := rfl

end Papers.arxiv_2411_17405

end
