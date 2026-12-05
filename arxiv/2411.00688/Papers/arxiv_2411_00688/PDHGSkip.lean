module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2411_00688.DiscreteTotalVariation
public import Papers.arxiv_2411_00688.InverseProblem
public import Papers.arxiv_2411_00688.ProxSkip

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Primal–Dual Hybrid Gradient, PDHGSkip, and Implicit/Explicit $\ell^2$-TV Formulations
Formalization of Section 3.2 (`\label{eq:pd_objective}`, Algorithm 5 `\label{alg:PDHGSkip_Condat}`,
Algorithm 6 `\label{alg:PDHGSkip}`, implicit/explicit $\ell^2$-TV, lines 505–577) and line 601
(`\sigma \tau \|\mathcal{K}\|^2 \le 1`) from `arXiv:2411.00688`.
## Main declarations
* **Linear PDHG**: `ImagingInverse.pdObj`, `ImagingInverse.IsLinearPrimalDualSaddle`,
  `ImagingInverse.isLinearPrimalDualSaddle_id_iff`,
  `ImagingInverse.isLinearPrimalDualSaddle_iff_duality_gap_zero`,
  `ImagingInverse.IsLinearPrimalDualSaddle.isMinOn_primal`,
  `ImagingInverse.IsLinearPrimalDualSaddle.isMinOn_dual`, `ImagingInverse.pdhgStep`,
  `ImagingInverse.pdhgIter`, `ImagingInverse.pdhgStep_eq_self_iff_isLinearPrimalDualSaddle`,
  `ImagingInverse.pdhgEnergy`, `ImagingInverse.pdhgEnergy_nonneg`,
  `ImagingInverse.pdhgEnergy_step_le`, `ImagingInverse.tendsto_pdhgIter`.
* **PDHGSkip-1 / PDHGSkip-2**: `ImagingInverse.bernoulliOp`,
  `ImagingInverse.condExp_bernoulliOp_eq`, `ImagingInverse.condExp_norm_sq_bernoulliOp_eq`,
  `ImagingInverse.PDHGSkip1Trajectory`, `ImagingInverse.exists_pdhgSkip1Trajectory`,
  `ImagingInverse.PDHGSkip1Trajectory.fixed_at_saddle`,
  `ImagingInverse.PDHGSkip1Trajectory.ae_eq_pdhgIter_of_p_eq_one`,
  `ImagingInverse.pdhgSkip2ProxStep`, `ImagingInverse.pdhgSkip2SkipStep`,
  `ImagingInverse.PDHGSkip2Trajectory`, `ImagingInverse.exists_pdhgSkip2Trajectory`,
  `ImagingInverse.pdhgSkip2_common_fixedPoint_iff`,
  `ImagingInverse.PDHGSkip2Trajectory.ae_eq_pdhgIter_of_p_eq_one`,
  `ImagingInverse.literalPdhgSkip2Step0`.
* **$\ell^2$-TV & Witness**: `ImagingInverse.halfNormSqSub`,
  `ImagingInverse.fenchelConjugate_halfNormSqSub`,
  `ImagingInverse.proximalMap_fenchelConjugate_halfNormSqSub`, `ImagingInverse.explicitBlockOp`,
  `ImagingInverse.explicitDataTV`, `ImagingInverse.fenchelConjugate_explicitDataTV`,
  `ImagingInverse.proximalMap_fenchelConjugate_explicitDataTV`, `ImagingInverse.nonnegOrthant`,
  `ImagingInverse.posPartImage`, `ImagingInverse.pdObj_implicit_eq_explicit`,
  `ImagingInverse.tomoRowSumOp`, `ImagingInverse.exists_nontrivial_ell2TV_pdhg_witness`.
## Source correspondence & errata
Read against `arxiv_version.tex`: `\label{eq:pd_objective}` & line
601 (`pdObj`, `IsLinearPrimalDualSaddle`, `pdhgStep`, `pdhgIter`, `pdhgEnergy`, `tendsto_pdhgIter`);
`\label{alg:PDHGSkip_Condat}` (`bernoulliOp`, `PDHGSkip1Trajectory`, `exists_pdhgSkip1Trajectory`,
`fixed_at_saddle`, `ae_eq_pdhgIter_of_p_eq_one`); `\label{alg:PDHGSkip}` (`pdhgSkip2ProxStep`,
`pdhgSkip2SkipStep`, `PDHGSkip2Trajectory`, `exists_pdhgSkip2Trajectory`,
`pdhgSkip2_common_fixedPoint_iff`, `ae_eq_pdhgIter_of_p_eq_one`, `literalPdhgSkip2Step0`); lines
576–577 & Sec. 3.3 (`halfNormSqSub`, `explicitBlockOp`, `explicitDataTV`, `nonnegOrthant`,
`posPartImage`, `pdObj_implicit_eq_explicit`). Errata: Algorithm 6 (lines 547–549) evaluates
$\mathbf{y}_{k+1}$ at $\bar{\mathbf{x}}_k$ instead of $\bar{\mathbf{x}}_{k+1}$ and updates
$\mathbf{h}_{k+1}$ with $\hat{\mathbf{x}}_{k+1}$ instead of $\hat{\mathbf{x}}_k$.
`PDHGSkip2Trajectory` formalizes the repaired causal indices; `literalPdhgSkip2Step0` records the
literal line 548 formula at `k = 0`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Linear-composite primal–dual saddle points and classical PDHG -/

section LinearPDDefs
variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
/-- Linear-composite primal objective `pdObj K f g x = f (K x) + g x`. -/
def pdObj (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X) : EReal := f (K x) + g x
theorem pdObj_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X) :
    pdObj K f g x = f (K x) + g x := rfl
@[simp, grind =] theorem pdObj_id (f g : X → EReal) (x : X) :
    pdObj (ContinuousLinearMap.id ℝ X) f g x = f x + g x := rfl
end LinearPDDefs

section PDHGEnergyDefs
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- PDHG Lyapunov energy `‖x - x*‖^2 / (2σ) + ‖y - y*‖^2 / (2τ) - ⟪K (x - x*), y - y*⟫`. -/
def pdhgEnergy (K : X →L[ℝ] Y) (σ τ : ℝ) (x : X) (y : Y) (xStar : X) (yStar : Y) : ℝ :=
  ‖x - xStar‖ ^ 2 / (2 * σ) + ‖y - yStar‖ ^ 2 / (2 * τ) - ⟪K (x - xStar), y - yStar⟫
theorem pdhgEnergy_def (K : X →L[ℝ] Y) (σ τ : ℝ) (x : X) (y : Y) (xStar : X) (yStar : Y) :
    pdhgEnergy K σ τ x y xStar yStar =
      ‖x - xStar‖ ^ 2 / (2 * σ) + ‖y - yStar‖ ^ 2 / (2 * τ) - ⟪K (x - xStar), y - yStar⟫ := rfl
@[simp, grind =] theorem pdhgEnergy_self (K : X →L[ℝ] Y) (σ τ : ℝ) (xStar : X) (yStar : Y) :
    pdhgEnergy K σ τ xStar yStar xStar yStar = 0 := by simp [pdhgEnergy_def]
/-- Coercive lower bound on `pdhgEnergy`. -/
theorem mul_le_pdhgEnergy (K : X →L[ℝ] Y) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (x : X) (y : Y) (xStar : X) (yStar : Y) : (1 - Real.sqrt (σ * τ) * ‖K‖) *
      (‖x - xStar‖ ^ 2 / (2 * σ) + ‖y - yStar‖ ^ 2 / (2 * τ)) ≤
      pdhgEnergy K σ τ x y xStar yStar := by
  have hcs := (real_inner_le_norm (K (x - xStar)) (y - yStar)).trans
    (mul_le_mul_of_nonneg_right (K.le_opNorm (x - xStar)) (norm_nonneg _))
  set a := ‖x - xStar‖ / Real.sqrt σ; set b := ‖y - yStar‖ / Real.sqrt τ
  have hmul := mul_le_mul_of_nonneg_left (show 2 * (a * b) ≤ a ^ 2 + b ^ 2 by
    nlinarith [sq_nonneg (a - b)]) (by positivity : 0 ≤ Real.sqrt (σ * τ) * ‖K‖)
  have hsne : Real.sqrt (σ * τ) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hσ hτ)).ne'
  rw [show (Real.sqrt (σ * τ) * ‖K‖) * (2 * (a * b)) = 2 * (‖K‖ * ‖x - xStar‖ * ‖y - yStar‖) from
      by simp only [a, b, div_mul_div_comm, ← Real.sqrt_mul hσ.le]; field_simp,
    show (Real.sqrt (σ * τ) * ‖K‖) * (a ^ 2 + b ^ 2) = 2 * (Real.sqrt (σ * τ) * ‖K‖ *
      (‖x - xStar‖ ^ 2 / (2 * σ) + ‖y - yStar‖ ^ 2 / (2 * τ))) from by
      simp only [a, b, div_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hτ.le]; ring] at hmul
  rw [pdhgEnergy_def]; linarith
/-- Nonnegativity of `pdhgEnergy` under `σ * τ * ‖K‖ ^ 2 ≤ 1`. -/
theorem pdhgEnergy_nonneg (K : X →L[ℝ] Y) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : σ * τ * ‖K‖ ^ 2 ≤ 1) (x : X) (y : Y) (xStar : X) (yStar : Y) :
    0 ≤ pdhgEnergy K σ τ x y xStar yStar :=
  (mul_nonneg (sub_nonneg.2 ((sq_le_sq₀ (by positivity) zero_le_one).1
    (by rw [mul_pow, Real.sq_sqrt (mul_pos hσ hτ).le]; simpa))) (by positivity)).trans
    (mul_le_pdhgEnergy K hσ hτ x y xStar yStar)
/-- Continuity of `p ↦ pdhgEnergy K σ τ p.1 p.2 xStar yStar` on `X × Y`. -/
theorem continuous_pdhgEnergy (K : X →L[ℝ] Y) (σ τ : ℝ) (xStar : X) (yStar : Y) :
    Continuous (fun p : X × Y ↦ pdhgEnergy K σ τ p.1 p.2 xStar yStar) := by
  rw [show (fun p : X × Y ↦ pdhgEnergy K σ τ p.1 p.2 xStar yStar) = fun p ↦ ‖p.1 - xStar‖ ^ 2 /
    (2 * σ) + ‖p.2 - yStar‖ ^ 2 / (2 * τ) - ⟪K (p.1 - xStar), p.2 - yStar⟫ from funext fun p ↦
    pdhgEnergy_def _ _ _ _ _ _ _]; fun_prop
private lemma tendsto_norm_sub_of_pdhgEnergy_tendsto (K : X →L[ℝ] Y) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (hstep : σ * τ * ‖K‖ ^ 2 < 1) {x xStar : ℕ → X} {y yStar : ℕ → Y}
    (hE : Tendsto (fun n ↦ pdhgEnergy K σ τ (x n) (y n) (xStar n) (yStar n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n - xStar n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖y n - yStar n‖) atTop (𝓝 0) := by
  set s := 1 - Real.sqrt (σ * τ) * ‖K‖
  have hs_pos : 0 < s := sub_pos.2 ((sq_lt_sq₀ (by positivity) zero_le_one).1
    (by rw [mul_pow, Real.sq_sqrt (mul_pos hσ hτ).le]; simpa))
  have hdiv {a b μ E : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ) (hle : s * (a ^ 2 / (2 * μ) + b) ≤ E) :
      a ^ 2 ≤ 2 * μ / s * E := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * μ)).1 ((le_div_iff₀' hs_pos).2
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) hs_pos.le).trans hle))
    nlinarith [show E / s * (2 * μ) = 2 * μ / s * E by field_simp [hs_pos.ne']]
  have hlim (c : ℝ) : Tendsto (fun n ↦ c * pdhgEnergy K σ τ (x n) (y n) (xStar n) (yStar n))
      atTop (𝓝 0) := by simpa only [mul_zero] using hE.const_mul c
  have hx_sq := squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ hdiv (by positivity) hσ
    (mul_le_pdhgEnergy K hσ hτ (x n) (y n) (xStar n) (yStar n))) (hlim _)
  have hy_sq := squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
    have hlow := mul_le_pdhgEnergy K hσ hτ (x n) (y n) (xStar n) (yStar n); rw [add_comm] at hlow
    exact hdiv (by positivity) hτ hlow) (hlim _)
  exact ⟨by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hx_sq,
    by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hy_sq⟩
end PDHGEnergyDefs

section LinearSaddlePoints
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Primal–dual saddle point `(x, y)` for `min_x f (K x) + g x`. -/
def IsLinearPrimalDualSaddle (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X) (y : Y) :
    Prop := -(K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) g x ∧
  K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) f) y
theorem isLinearPrimalDualSaddle_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal)
    (x : X) (y : Y) : IsLinearPrimalDualSaddle K f g x y ↔ -(K.adjoint y) ∈ TauCeti.subdifferential
      (innerₗ X) g x ∧ K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate
      (innerₗ Y) f) y := Iff.rfl
@[simp, grind =] theorem isLinearPrimalDualSaddle_iff {K : X →L[ℝ] Y} {f : Y → EReal}
    {g : X → EReal} {x : X} {y : Y} : IsLinearPrimalDualSaddle K f g x y ↔
      -(K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) g x ∧
        K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) f) y :=
  Iff.rfl
/-- Coincidence with `Optimization.IsPrimalDualSaddle` when `K = ContinuousLinearMap.id ℝ X`. -/
theorem isLinearPrimalDualSaddle_id_iff {f g : X → EReal} {x y : X} :
    IsLinearPrimalDualSaddle (ContinuousLinearMap.id ℝ X) f g x y ↔
      Optimization.IsPrimalDualSaddle g f x y := by
  rw [isLinearPrimalDualSaddle_iff, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, Optimization.isPrimalDualSaddle_iff]
/-- Equivalent primal–dual subdifferential form under Fenchel–Moreau (`f** = f`). -/
theorem isLinearPrimalDualSaddle_iff_mem_subdifferential {K : X →L[ℝ] Y} {f : Y → EReal}
    {g : X → EReal} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {x : X} {y : Y} :
    IsLinearPrimalDualSaddle K f g x y ↔ -(K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) g x ∧
      y ∈ TauCeti.subdifferential (innerₗ Y) f (K x) := by
  have hb : TauCeti.fenchelConjugate (innerₗ Y).flip (TauCeti.fenchelConjugate (innerₗ Y) f)
      (K x) = f (K x) := by
    rw [flip_innerₗ]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf.ne_bot) (K x)
  have hr := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ Y) (f := f) (y := y) hb
  rw [flip_innerₗ] at hr; rw [isLinearPrimalDualSaddle_iff, hr]
/-- Weak duality for `pdObj K f g`: `-(f*(y) + g*(-K* y)) ≤ f (K x) + g x`. -/
theorem neg_add_fenchelConjugate_le_pdObj (K : X →L[ℝ] Y) {f : Y → EReal} {g : X → EReal}
    (hf_bot : ∀ w, f w ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥) (x : X) (y : Y) :
    -(TauCeti.fenchelConjugate (innerₗ Y) f y +
        TauCeti.fenchelConjugate (innerₗ X) g (-(K.adjoint y))) ≤ pdObj K f g x := by
  rw [pdObj_def]
  rcases eq_or_ne (f (K x)) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot x)]; exact le_top
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf_bot (K x))]; exact le_top
  have h₁ := TauCeti.sub_le_fenchelConjugate (innerₗ Y) f (K x) y
  have h₂ := TauCeti.sub_le_fenchelConjugate (innerₗ X) g x (-(K.adjoint y))
  have hr₁ := (EReal.coe_toReal hfx (hf_bot (K x))).symm
  have hr₂ := (EReal.coe_toReal hgx (hg_bot x)).symm
  rw [innerₗ_apply_apply, hr₁, ← EReal.coe_sub] at h₁
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hr₂,
    ← EReal.coe_sub] at h₂
  have hsum := add_le_add h₁ h₂
  rw [← EReal.coe_add, show (⟪K x, y⟫ - (f (K x)).toReal) + (-⟪K x, y⟫ - (g x).toReal) =
    -((f (K x)).toReal + (g x).toReal) by ring, EReal.coe_neg] at hsum
  have hneg := EReal.neg_le_neg_iff.2 hsum; rwa [neg_neg, EReal.coe_add, ← hr₁, ← hr₂] at hneg
/-- **Zero-duality-gap characterization** of `IsLinearPrimalDualSaddle`. -/
theorem isLinearPrimalDualSaddle_iff_duality_gap_zero {K : X →L[ℝ] Y} {f : Y → EReal}
    {g : X → EReal} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g) {x : X} {y : Y} :
    IsLinearPrimalDualSaddle K f g x y ↔ f (K x) ≠ ⊤ ∧ g x ≠ ⊤ ∧ TauCeti.fenchelConjugate
      (innerₗ Y) f y ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ X) g (-(K.adjoint y)) ≠ ⊤ ∧
      pdObj K f g x = -(TauCeti.fenchelConjugate (innerₗ Y) f y +
        TauCeti.fenchelConjugate (innerₗ X) g (-(K.adjoint y))) := by
  rw [isLinearPrimalDualSaddle_iff_mem_subdifferential hf hf_conv hf_lsc]
  have hkt := TauCeti.kuhn_tucker_fenchel_iff (innerₗ X) (innerₗ Y) K.toLinearMap
    K.adjoint.toLinearMap (fun u v ↦ by simp [innerₗ_apply_apply,
      ContinuousLinearMap.adjoint_inner_right]) hg.ne_bot hf.ne_bot x (-y)
  simp only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] at hkt; rw [← hkt, pdObj_def]
  refine ⟨fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h2, h1, h4, h3, ?_⟩,
    fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h2, h1, h4, h3, ?_⟩⟩ <;>
    · first | rw [add_comm (f (K x)), hgap] | rw [add_comm (g x), hgap]
      rw [← EReal.coe_toReal h3 (TauCeti.fenchelConjugate_ne_bot _ h1 _),
        ← EReal.coe_toReal h4 (TauCeti.fenchelConjugate_ne_bot _ h2 _)]; norm_cast; ring
/-- Any linear primal–dual saddle point `(x, y)` globally minimizes `pdObj K f g`. -/
theorem IsLinearPrimalDualSaddle.isMinOn_primal {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g) {x : X} {y : Y}
    (hsad : IsLinearPrimalDualSaddle K f g x y) : IsMinOn (pdObj K f g) Set.univ x :=
  have ⟨_, _, _, _, hgap⟩ := (isLinearPrimalDualSaddle_iff_duality_gap_zero hf hf_conv hf_lsc hg).1
    hsad; isMinOn_univ_iff.2 fun z ↦ hgap ▸ neg_add_fenchelConjugate_le_pdObj K hf.ne_bot hg.ne_bot
    z y
/-- Any linear primal–dual saddle point `(x, y)` globally minimizes `ξ ↦ f*(ξ) + g*(-K* ξ)`. -/
theorem IsLinearPrimalDualSaddle.isMinOn_dual {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g) {x : X} {y : Y}
    (hsad : IsLinearPrimalDualSaddle K f g x y) : IsMinOn (fun ξ ↦ TauCeti.fenchelConjugate
      (innerₗ Y) f ξ + TauCeti.fenchelConjugate (innerₗ X) g (-(K.adjoint ξ))) Set.univ y :=
  have ⟨_, _, _, _, hgap⟩ := (isLinearPrimalDualSaddle_iff_duality_gap_zero hf hf_conv hf_lsc hg).1
    hsad; isMinOn_univ_iff.2 fun ξ ↦ EReal.neg_le_neg_iff.1 (hgap ▸
    neg_add_fenchelConjugate_le_pdObj K hf.ne_bot hg.ne_bot x ξ)
/-- Single extrapolated PDHG step. -/
def pdhgStep (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ) (p : X × Y) : X × Y :=
  let xNext := TauCeti.proximalMap g (Real.toNNReal σ) (p.1 - σ • K.adjoint p.2)
  (xNext, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
    (p.2 + τ • K ((2 : ℝ) • xNext - p.1)))
theorem pdhgStep_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ) (p : X × Y) :
    pdhgStep K f g σ τ p = (TauCeti.proximalMap g (Real.toNNReal σ) (p.1 - σ • K.adjoint p.2),
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ) (p.2 + τ • K
        ((2 : ℝ) • TauCeti.proximalMap g (Real.toNNReal σ) (p.1 - σ • K.adjoint p.2) - p.1))) :=
  rfl
@[simp, grind =] theorem pdhgStep_fst (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ)
    (p : X × Y) : (pdhgStep K f g σ τ p).1 =
      TauCeti.proximalMap g (Real.toNNReal σ) (p.1 - σ • K.adjoint p.2) := rfl
theorem pdhgStep_snd (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ) (p : X × Y) :
    (pdhgStep K f g σ τ p).2 = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f)
      (Real.toNNReal τ) (p.2 + τ • K ((2 : ℝ) • (pdhgStep K f g σ τ p).1 - p.1)) := rfl
/-- Deterministic PDHG iterate sequence starting from `(x₀, y₀) : X × Y`. -/
def pdhgIter (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ)
    (x₀ : X) (y₀ : Y) : ℕ → X × Y
  | 0 => (x₀, y₀) | k + 1 => pdhgStep K f g σ τ (pdhgIter K f g σ τ x₀ y₀ k)
theorem pdhgIter_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ)
    (x₀ : X) (y₀ : Y) (k : ℕ) : pdhgIter K f g σ τ x₀ y₀ k =
      Nat.casesOn k (x₀, y₀) (fun m ↦ pdhgStep K f g σ τ (pdhgIter K f g σ τ x₀ y₀ m)) := by
  cases k <;> rfl
@[simp, grind =] theorem pdhgIter_zero (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ)
    (x₀ : X) (y₀ : Y) : pdhgIter K f g σ τ x₀ y₀ 0 = (x₀, y₀) := rfl
@[simp, grind =] theorem pdhgIter_succ (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ : ℝ)
    (x₀ : X) (y₀ : Y) (k : ℕ) :
    pdhgIter K f g σ τ x₀ y₀ (k + 1) = pdhgStep K f g σ τ (pdhgIter K f g σ τ x₀ y₀ k) := rfl
private lemma proximalMap_sub_adjoint_eq_self_iff {K : X →L[ℝ] Y} {g : X → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {σ : ℝ} (hσ : 0 < σ) (x : X) (y : Y) :
    TauCeti.proximalMap g (Real.toNNReal σ) (x - σ • K.adjoint y) = x ↔
      -(K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) g x := by
  have hσn := Real.toNNReal_pos.2 hσ
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg hg_conv hg_lsc hσn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg hg_conv hσn,
    Real.coe_toNNReal σ hσ.le, show x - σ • K.adjoint y - x = -(σ • K.adjoint y) by abel,
    smul_neg, inv_smul_smul₀ hσ.ne']
omit [CompleteSpace X] in
private lemma proximalMap_fenchelConjugate_add_eq_self_iff {K : X →L[ℝ] Y} {f : Y → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {τ : ℝ} (hτ : 0 < τ) (x : X) (y : Y) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ) (y + τ • K x) =
      y ↔ K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) f) y := by
  have hτn := Real.toNNReal_pos.2 hτ
  have hfc := TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hfc
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) f)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hτn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hfc
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) f) hτn,
    Real.coe_toNNReal τ hτ.le, show y + τ • K x - y = τ • K x by abel, inv_smul_smul₀ hτ.ne']
/-- **Fixed-point characterization of `pdhgStep`.** -/
theorem pdhgStep_eq_self_iff_isLinearPrimalDualSaddle {K : X →L[ℝ] Y} {f : Y → EReal}
    {g : X → EReal} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (p : X × Y) :
    pdhgStep K f g σ τ p = p ↔ IsLinearPrimalDualSaddle K f g p.1 p.2 := by
  rw [Prod.ext_iff, pdhgStep_fst, pdhgStep_snd, pdhgStep_fst, isLinearPrimalDualSaddle_iff,
    ← proximalMap_sub_adjoint_eq_self_iff hg hg_conv hg_lsc hσ p.1 p.2,
    ← proximalMap_fenchelConjugate_add_eq_self_iff hf hf_conv hf_lsc hτ p.1 p.2]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa only [h1, two_smul, add_sub_cancel_right] using h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa only [h1, two_smul, add_sub_cancel_right] using h2⟩⟩
/-- Continuity of `pdhgStep K f g σ τ` for proper lsc convex `f, g` and `0 < σ, τ`. -/
theorem continuous_pdhgStep {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : Continuous (pdhgStep K f g σ τ) := by
  have hfst := (TauCeti.lipschitzWith_proximalMap hg hg_conv hg_lsc
    (Real.toNNReal_pos.2 hσ)).continuous.comp (continuous_fst.sub
      ((continuous_const (y := σ)).smul (K.adjoint.continuous.comp continuous_snd)))
  exact hfst.prodMk ((TauCeti.lipschitzWith_proximalMap (TauCeti.isProper_fenchelConjugate_innerₗ
    hf hf_conv hf_lsc) (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f)
    (Real.toNNReal_pos.2 hτ)).continuous.comp (continuous_snd.add
      ((continuous_const (y := τ)).smul (K.continuous.comp
        (((continuous_const (y := (2 : ℝ))).smul hfst).sub continuous_fst)))))
private lemma inner_div_polar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) (a b c : E) : μ⁻¹ * ⟪b - c, a - b⟫ =
      ‖a - c‖ ^ 2 / (2 * μ) - ‖b - c‖ ^ 2 / (2 * μ) - ‖b - a‖ ^ 2 / (2 * μ) := by
  have h := norm_add_sq_real (b - c) (a - b)
  rw [show (b - c) + (a - b) = a - c by abel, norm_sub_rev a b] at h; field_simp [hμ.ne']; linarith
/-- **One-step Fejér descent for PDHG:** `E(x⁺, y⁺; x*, y*) + E(x⁺, y⁺; x, y) ≤ E(x, y; x*, y*)`.
-/
theorem pdhgEnergy_step_le {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {xStar : X} {yStar : Y}
    (hsad : IsLinearPrimalDualSaddle K f g xStar yStar) (p : X × Y) :
    pdhgEnergy K σ τ (pdhgStep K f g σ τ p).1 (pdhgStep K f g σ τ p).2 xStar yStar +
        pdhgEnergy K σ τ (pdhgStep K f g σ τ p).1 (pdhgStep K f g σ τ p).2 p.1 p.2 ≤
      pdhgEnergy K σ τ p.1 p.2 xStar yStar := by
  set x := p.1; set y := p.2; set x₁ := (pdhgStep K f g σ τ p).1; set y₁ := (pdhgStep K f g σ τ p).2
  have hx₁_sub : (σ⁻¹ • (x - x₁) - K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) g x₁ := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hg hg_conv hg_lsc
      (Real.toNNReal_pos.2 hσ) (x - σ • K.adjoint y)
    rwa [Real.coe_toNNReal σ hσ.le, show x - σ • K.adjoint y - TauCeti.proximalMap g
      (Real.toNNReal σ) (x - σ • K.adjoint y) = (x - x₁) - σ • K.adjoint y by
      rw [← pdhgStep_fst]; abel, smul_sub, inv_smul_smul₀ hσ.ne'] at h
  have hy₁_sub : (τ⁻¹ • (y - y₁) + K ((2 : ℝ) • x₁ - x)) ∈ TauCeti.subdifferential (innerₗ Y)
      (TauCeti.fenchelConjugate (innerₗ Y) f) y₁ := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential
      (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) f)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) (Real.toNNReal_pos.2 hτ)
      (y + τ • K ((2 : ℝ) • x₁ - x))
    rwa [Real.coe_toNNReal τ hτ.le, (pdhgStep_snd K f g σ τ p).symm, show y + τ • K ((2 : ℝ) •
      x₁ - x) - y₁ = (y - y₁) + τ • K ((2 : ℝ) • x₁ - x) by abel, smul_add, inv_smul_smul₀
      hτ.ne'] at h
  have hmg := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ X) hsad.1 hx₁_sub
  have hmf := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ Y) hsad.2 hy₁_sub
  simp only [innerₗ_apply_apply, inner_sub_right, inner_add_right, inner_neg_right,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right] at hmg hmf
  rw [← inner_sub_right, inner_div_polar hσ x x₁ xStar] at hmg
  rw [← inner_sub_right, inner_div_polar hτ y y₁ yStar] at hmf
  have hcross : ⟪K (x₁ - xStar), y - yStar⟫ - ⟪K ((2 : ℝ) • x₁ - x - xStar), y₁ - yStar⟫ =
      ⟪K (x - xStar), y - yStar⟫ - ⟪K (x₁ - xStar), y₁ - yStar⟫ - ⟪K (x₁ - x), y₁ - y⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left]; ring
  have hlin_f : ⟪y₁ - yStar, K ((2 : ℝ) • x₁ - x)⟫ - ⟪y₁ - yStar, K xStar⟫ =
      ⟪K ((2 : ℝ) • x₁ - x - xStar), y₁ - yStar⟫ := by rw [← inner_sub_right, ← map_sub K,
    real_inner_comm]
  have hKy : ⟪K (x₁ - xStar), y⟫ - ⟪K (x₁ - xStar), yStar⟫ = ⟪K (x₁ - xStar), y - yStar⟫ :=
    (inner_sub_right _ _ _).symm
  simp only [pdhgEnergy_def]; linarith
private lemma antitone_pdhgEnergy_iter {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hstep : σ * τ * ‖K‖ ^ 2 ≤ 1)
    {xStar : X} {yStar : Y} (hsad : IsLinearPrimalDualSaddle K f g xStar yStar) (x₀ : X) (y₀ : Y) :
    Antitone (fun n ↦ pdhgEnergy K σ τ (pdhgIter K f g σ τ x₀ y₀ n).1
      (pdhgIter K f g σ τ x₀ y₀ n).2 xStar yStar) := antitone_nat_of_succ_le fun n ↦ by
  rw [pdhgIter_succ]; linarith [pdhgEnergy_step_le hf hf_conv hf_lsc hg hg_conv hg_lsc hσ hτ hsad
    (pdhgIter K f g σ τ x₀ y₀ n), pdhgEnergy_nonneg K hσ hτ hstep (pdhgStep K f g σ τ (pdhgIter K
    f g σ τ x₀ y₀ n)).1 (pdhgStep K f g σ τ (pdhgIter K f g σ τ x₀ y₀ n)).2
    (pdhgIter K f g σ τ x₀ y₀ n).1 (pdhgIter K f g σ τ x₀ y₀ n).2]
private lemma norm_le_add_sqrt_of_sub_sq_div_le {E : Type*} [NormedAddCommGroup E]
    {z w : E} {μ C : ℝ} (hμ : 0 < μ) (hle : ‖z - w‖ ^ 2 / (2 * μ) ≤ C) :
    ‖z‖ ≤ ‖w‖ + Real.sqrt (2 * μ * C) := by
  have hsq : ‖z - w‖ ^ 2 ≤ 2 * μ * C := by rwa [div_le_iff₀ (by positivity), mul_comm] at hle
  have htri := norm_add_le (z - w) w; rw [sub_add_cancel] at htri
  linarith [Real.le_sqrt_of_sq_le hsq]
/-- **PDHG convergence theorem in finite-dimensional Hilbert spaces.** -/
theorem tendsto_pdhgIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hstep : σ * τ * ‖K‖ ^ 2 < 1)
    (hex : ∃ xStar : X, ∃ yStar : Y, IsLinearPrimalDualSaddle K f g xStar yStar)
    (x₀ : X) (y₀ : Y) : ∃ xHat : X, ∃ yHat : Y, IsLinearPrimalDualSaddle K f g xHat yHat ∧
      Tendsto (pdhgIter K f g σ τ x₀ y₀) atTop (𝓝 (xHat, yHat)) := by
  obtain ⟨xStar, yStar, hsad⟩ := hex; set u := pdhgIter K f g σ τ x₀ y₀
  have hc_pos : 0 < 1 - Real.sqrt (σ * τ) * ‖K‖ := sub_pos.2 ((sq_lt_sq₀ (by positivity)
    zero_le_one).1 (by rw [mul_pow, Real.sq_sqrt (mul_pos hσ hτ).le]; simpa))
  set C := pdhgEnergy K σ τ x₀ y₀ xStar yStar / (1 - Real.sqrt (σ * τ) * ‖K‖)
  have hbdd : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R := by
    refine ⟨max (‖xStar‖ + Real.sqrt (2 * σ * C)) (‖yStar‖ + Real.sqrt (2 * τ * C)), fun n ↦ ?_⟩
    have hsum := (le_div_iff₀' hc_pos).2 ((mul_le_pdhgEnergy K hσ hτ (u n).1 (u n).2
      xStar yStar).trans (antitone_pdhgEnergy_iter hf hf_conv hf_lsc hg hg_conv hg_lsc hσ hτ
        hstep.le hsad x₀ y₀ (Nat.zero_le n)))
    dsimp only [u, pdhgIter_zero] at hsum
    exact max_le
      ((norm_le_add_sqrt_of_sub_sq_div_le hσ
        (by linarith [show 0 ≤ ‖(u n).2 - yStar‖ ^ 2 / (2 * τ) by positivity])).trans
          (le_max_left _ _))
      ((norm_le_add_sqrt_of_sub_sq_div_le hτ
        (by linarith [show 0 ≤ ‖(u n).1 - xStar‖ ^ 2 / (2 * σ) by positivity])).trans
          (le_max_right _ _))
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, pdhgEnergy K σ τ (u (n + 1)).1 (u (n + 1)).2
      (u n).1 (u n).2 ≤ pdhgEnergy K σ τ x₀ y₀ xStar yStar := fun N ↦ by
    have hsum_tel : ∀ M : ℕ, (∑ n ∈ Finset.range M, pdhgEnergy K σ τ (u (n + 1)).1
        (u (n + 1)).2 (u n).1 (u n).2) + pdhgEnergy K σ τ (u M).1 (u M).2 xStar yStar ≤
        pdhgEnergy K σ τ x₀ y₀ xStar yStar := fun M ↦ by
      induction M with
      | zero => simp [u]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk := pdhgEnergy_step_le hf hf_conv hf_lsc hg hg_conv hg_lsc hσ hτ hsad (u k)
        rw [← pdhgIter_succ] at hk; linarith
    linarith [hsum_tel N, pdhgEnergy_nonneg K hσ hτ hstep.le (u N).1 (u N).2 xStar yStar]
  obtain ⟨hx_zero, hy_zero⟩ := tendsto_norm_sub_of_pdhgEnergy_tendsto K hσ hτ hstep
    (summable_of_sum_range_le (fun n ↦ pdhgEnergy_nonneg K hσ hτ hstep.le
      (u (n + 1)).1 (u (n + 1)).2 (u n).1 (u n).2) htel).tendsto_atTop_zero
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨pHat, _, κ, hκ_mono, hκ_lim⟩ := (isCompact_closedBall (0 : X × Y) R).tendsto_subseq
    fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR n
  have hu_step : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 (0 : X × Y)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; have hsum := hx_zero.add hy_zero; rw [add_zero] at hsum
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ max_le (le_add_of_nonneg_right
      (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))) hsum
  have hκ_succ : Tendsto (fun k ↦ u (κ k + 1)) atTop (𝓝 pHat) := by
    simpa only [Function.comp_def, add_sub_cancel, add_zero] using
      hκ_lim.add (hu_step.comp hκ_mono.tendsto_atTop)
  have hpHat_sad := (pdhgStep_eq_self_iff_isLinearPrimalDualSaddle hf hf_conv hf_lsc hg hg_conv
    hg_lsc hσ hτ pHat).1 (tendsto_nhds_unique (((continuous_pdhgStep hf hf_conv hf_lsc hg hg_conv
    hg_lsc hσ hτ).tendsto pHat).comp hκ_lim) hκ_succ)
  have hE_lim : Tendsto (fun n ↦ pdhgEnergy K σ τ (u n).1 (u n).2 pHat.1 pHat.2) atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf (antitone_pdhgEnergy_iter hf hf_conv hf_lsc hg hg_conv
      hg_lsc hσ hτ hstep.le hpHat_sad x₀ y₀)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact pdhgEnergy_nonneg K hσ hτ hstep.le _ _ _ _⟩
    have hc := (continuous_pdhgEnergy K σ τ pHat.1 pHat.2).tendsto pHat; rw [pdhgEnergy_self] at hc
    rwa [tendsto_nhds_unique (hlim.comp hκ_mono.tendsto_atTop) (hc.comp hκ_lim)] at hlim
  obtain ⟨hx_conv, hy_conv⟩ := tendsto_norm_sub_of_pdhgEnergy_tendsto K hσ hτ hstep hE_lim
  rw [← tendsto_iff_norm_sub_tendsto_zero] at hx_conv hy_conv
  exact ⟨pHat.1, pHat.2, hpHat_sad, hx_conv.prodMk_nhds hy_conv⟩
end LinearSaddlePoints

/-! ### 2. Bernoulli compression operator and shared coin helpers -/

section BernoulliCompression
/-- Bernoulli compression operator `B_p(z) = p⁻¹ • z` when `b = true` and `0` when `b = false`. -/
def bernoulliOp {X : Type*} [Zero X] [SMul ℝ X] (p : ℝ) (b : Bool) (z : X) : X :=
  if b then p⁻¹ • z else 0
theorem bernoulliOp_def {X : Type*} [Zero X] [SMul ℝ X] (p : ℝ) (b : Bool) (z : X) :
    bernoulliOp p b z = if b then p⁻¹ • z else 0 := rfl
@[simp, grind =] theorem bernoulliOp_true {X : Type*} [Zero X] [SMul ℝ X] (p : ℝ) (z : X) :
    bernoulliOp p true z = p⁻¹ • z := rfl
@[simp, grind =] theorem bernoulliOp_false {X : Type*} [Zero X] [SMul ℝ X] (p : ℝ) (z : X) :
    bernoulliOp p false z = 0 := rfl
@[simp, grind =] theorem bernoulliOp_zero {X : Type*} [AddCommMonoid X] [Module ℝ X] (p : ℝ)
    (b : Bool) : bernoulliOp p b (0 : X) = 0 := by cases b <;> simp [bernoulliOp_def]
private lemma condExp_indicator_smul_coin {E Ω₀ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀}
    [IsFiniteMeasure μ₀] {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool} {p c : ℝ}
    (h : IsBernoulliLaw μ₀ ℱ θ p) {k : ℕ}
    (hmeas : MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = true})
    {Z : Ω₀ → E} (hZm : StronglyMeasurable[ℱ k] Z) (hZi : Integrable Z μ₀) :
    μ₀[fun s ↦ if θ k s = true then c • Z s else 0 | ℱ k] =ᵐ[μ₀] fun s ↦ (c * p) • Z s := by
  have hS : MeasurableSet {s : Ω₀ | θ k s = true} := ℱ.le (k + 1) _ hmeas
  let ind1 : Ω₀ → ℝ := {s : Ω₀ | θ k s = true}.indicator (fun _ ↦ (1 : ℝ))
  let indC : Ω₀ → ℝ := {s : Ω₀ | θ k s = true}.indicator (fun _ ↦ c)
  have hpi : Integrable (indC • Z) μ₀ := (hZi.norm.const_mul |c|).mono'
    (((StronglyMeasurable.indicator stronglyMeasurable_const hS).aestronglyMeasurable).smul
      hZi.aestronglyMeasurable) (Eventually.of_forall fun s ↦ by
      rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]; by_cases hs : θ k s = true
      · rw [show indC s = c by simp [indC, hs]]
      · rw [show indC s = 0 by simp [indC, hs], abs_zero, zero_mul]
        exact mul_nonneg (abs_nonneg c) (norm_nonneg (Z s)))
  have hci : indC = c • ind1 := by ext s; by_cases hs : θ k s = true <;> simp [indC, ind1, hs]
  rw [show (fun s ↦ if θ k s = true then c • Z s else 0) = indC • Z by
    ext s; by_cases hs : θ k s = true <;> simp [indC, hs]]
  have hpull := condExp_smul_of_aestronglyMeasurable_right
    (hci ▸ ((integrable_const 1).indicator hS).smul c) hpi hZm.aestronglyMeasurable
  have hcond : μ₀[indC | ℱ k] =ᵐ[μ₀] fun _ ↦ c * p := by
    rw [hci]; refine (condExp_smul c ind1 (ℱ k)).trans ?_
    filter_upwards [h.condExp_coin_eq k] with s hs; change c * μ₀[ind1 | ℱ k] s = c * p; rw [hs]
  filter_upwards [hpull, hcond] with s hp hc
  rw [hp]; change μ₀[indC | ℱ k] s • Z s = _; rw [hc]
/-- **Unbiasedness of `bernoulliOp`:** `𝔼[B_p(Z) | ℱ k] = Z` almost surely. -/
theorem condExp_bernoulliOp_eq {X Ω₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool} {p : ℝ} (hp : p ≠ 0)
    (h : IsBernoulliLaw μ₀ ℱ θ p) {k : ℕ} (hm : MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = true})
    {Z : Ω₀ → X} (hZm : StronglyMeasurable[ℱ k] Z) (hZi : Integrable Z μ₀) :
    μ₀[fun s ↦ bernoulliOp p (θ k s) (Z s) | ℱ k] =ᵐ[μ₀] Z := by
  rw [show (fun s ↦ bernoulliOp p (θ k s) (Z s)) = fun s ↦ if θ k s = true then p⁻¹ • Z s else 0
    from funext fun s ↦ by cases θ k s <;> simp [bernoulliOp_def]]
  filter_upwards [condExp_indicator_smul_coin (c := p⁻¹) h hm hZm hZi] with s hs
  simpa [inv_mul_cancel₀ hp] using hs
/-- **Second-moment identity for `bernoulliOp`:** `𝔼[‖B_p(Z)‖ ^ 2 | ℱ k] = p⁻¹ * ‖Z‖ ^ 2` a.e. -/
theorem condExp_norm_sq_bernoulliOp_eq {X Ω₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool} {p : ℝ} (hp : p ≠ 0)
    (h : IsBernoulliLaw μ₀ ℱ θ p) {k : ℕ} (hm : MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = true})
    {Z : Ω₀ → X} (hZm : StronglyMeasurable[ℱ k] Z)
    (hZsq : Integrable (fun s ↦ ‖Z s‖ ^ 2) μ₀) :
    μ₀[fun s ↦ ‖bernoulliOp p (θ k s) (Z s)‖ ^ 2 | ℱ k] =ᵐ[μ₀] fun s ↦ p⁻¹ * ‖Z s‖ ^ 2 := by
  rw [show (fun s ↦ ‖bernoulliOp p (θ k s) (Z s)‖ ^ 2) = fun s ↦ if θ k s = true then
      (p⁻¹) ^ 2 • ‖Z s‖ ^ 2 else 0 from funext fun s ↦ by
    by_cases hs : θ k s = true
    · simp [hs, bernoulliOp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · simp [hs, bernoulliOp_def]]
  filter_upwards [condExp_indicator_smul_coin (c := (p⁻¹) ^ 2) (Z := fun s ↦ ‖Z s‖ ^ 2)
    h hm ((continuous_norm.pow 2).comp_stronglyMeasurable hZm) hZsq] with s hs
  rw [hs, smul_eq_mul]; congr 1; field_simp [hp]
end BernoulliCompression

section SharedStochasticHelpers
private def coinPrefix {Ω₀ : Type*} (θ : ℕ → Ω₀ → Bool) (k : ℕ) (s : Ω₀) : Fin k → Bool :=
  fun i ↦ θ i.1 s
private lemma stronglyMeasurable_of_coinPrefix {Ω₀ E : Type*} [TopologicalSpace E]
    {mΩ₀ : MeasurableSpace Ω₀} {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool}
    (hmeas : ∀ k b, MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = b})
    {k : ℕ} {f : Ω₀ → E} {g : (Fin k → Bool) → E} (hfg : ∀ s, f s = g (coinPrefix θ k s)) :
    StronglyMeasurable[ℱ k] f := by
  have hm : Measurable[ℱ k] (coinPrefix θ k) := by
    rw [@measurable_pi_iff _ _ _ (ℱ k)]; intro i t _
    rw [show (fun s ↦ coinPrefix θ k s i) ⁻¹' t = ⋃ b ∈ t, {s : Ω₀ | θ i.1 s = b} by
      ext s; simp [coinPrefix]]
    exact MeasurableSet.biUnion t.to_countable fun b _ ↦ ℱ.mono (Nat.succ_le_of_lt i.2) _
      (hmeas i.1 b)
  rw [show f = g ∘ coinPrefix θ k from funext hfg]
  exact StronglyMeasurable.of_discrete.comp_measurable hm
private lemma integrable_of_coinPrefix {Ω₀ E : Type*} [NormedAddCommGroup E]
    {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool}
    (hmeas : ∀ k b, MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = b})
    {k : ℕ} {f : Ω₀ → E} {g : (Fin k → Bool) → E} (hfg : ∀ s, f s = g (coinPrefix θ k s)) :
    Integrable f μ₀ :=
  Integrable.of_bound ((stronglyMeasurable_of_coinPrefix hmeas hfg).mono
    (ℱ.le k)).aestronglyMeasurable
    ((Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖g b‖₊) : ℝ≥0) : ℝ)
    (Eventually.of_forall fun s ↦ by
      rw [hfg s]
      exact NNReal.coe_le_coe.2
        (Finset.le_sup' (f := fun b ↦ ‖g b‖₊) (Finset.mem_univ (coinPrefix θ k s))))
private lemma ae_coin_true_of_p_eq_one_gen {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀] {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool}
    (hcoin : IsBernoulliLaw μ₀ ℱ θ 1) (hm : ∀ k b, MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = b})
    (k : ℕ) : ∀ᵐ s ∂μ₀, θ k s = true := by
  have hint : ∫ s, Set.indicator {s : Ω₀ | θ k s = false} (fun _ ↦ (1 : ℝ)) s ∂μ₀ = 0 := by
    rw [← integral_condExp (ℱ.le k), integral_congr_ae (by
      filter_upwards [hcoin.condExp_coin_false_eq (ℱ.le (k + 1) _ (hm k true))] with s hs
      simpa using hs), integral_zero]
  rw [integral_indicator_const _ (ℱ.le (k + 1) _ (hm k false)), smul_eq_mul, mul_one,
    Measure.real, ENNReal.toReal_eq_zero_iff] at hint
  rw [ae_iff, show {s : Ω₀ | ¬ θ k s = true} = {s : Ω₀ | θ k s = false} from
    by ext s; cases θ k s <;> simp]
  exact hint.resolve_right (measure_ne_top μ₀ _)
private lemma exists_ne_coin_of_half {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {ℱ : Filtration ℕ mΩ₀}
    {θ : ℕ → Ω₀ → Bool} (hcoin : IsBernoulliLaw μ₀ ℱ θ (1 / 2))
    (hm : MeasurableSet[ℱ 1] {s : Ω₀ | θ 0 s = true}) : ∃ s₁ s₂ : Ω₀, θ 0 s₁ ≠ θ 0 s₂ := by
  have hne : (Set.univ : Set Ω₀).Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    exact one_ne_zero (by rw [← measure_univ (μ := μ₀), h_emp, measure_empty] : (1 : ℝ≥0∞) = 0)
  obtain ⟨s₀, -⟩ := hne; by_contra! hall
  have hint : ∫ s, Set.indicator {s : Ω₀ | θ 0 s = true} (fun _ ↦ (1 : ℝ)) s ∂μ₀ = 1 / 2 := by
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hcoin.condExp_coin_eq 0),
      integral_const, probReal_univ, one_smul]
  have hmeas0 : MeasurableSet {s : Ω₀ | θ 0 s = true} := ℱ.le 1 _ hm
  cases h0 : θ 0 s₀
  · rw [show Set.indicator {s : Ω₀ | θ 0 s = true} (fun _ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) from
      funext fun s ↦ by simp [hall s s₀, h0], integral_zero] at hint; norm_num at hint
  · rw [show Set.indicator {s : Ω₀ | θ 0 s = true} (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from
      funext fun s ↦ by simp [hall s s₀, h0], integral_const, probReal_univ, one_smul] at hint
    norm_num at hint
end SharedStochasticHelpers

/-! ### 3. Algorithm 5: PDHGSkip-1 -/

section PDHGSkip1
/-- Stochastic trajectory of `PDHGSkip-1` on a filtered measure space. -/
structure PDHGSkip1Trajectory {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal)
    (σ τ ω p : ℝ) (μ₀ : Measure Ω₀) where
  /-- Filtration tracking the Bernoulli coin history. -/ ℱ : Filtration ℕ mΩ₀
  /-- Initial primal iterate. -/ x₀ : X
  /-- Initial dual iterate. -/ y₀ : Y
  /-- Primal iterate process. -/ x : ℕ → Ω₀ → X
  /-- Dual iterate process. -/ y : ℕ → Ω₀ → Y
  /-- Bernoulli coin process. -/ θ : ℕ → Ω₀ → Bool
  /-- Positivity of `σ`. -/ σ_pos : 0 < σ
  /-- Positivity of `τ`. -/ τ_pos : 0 < τ
  /-- Nonnegativity of `ω`. -/ ω_nonneg : 0 ≤ ω
  /-- Positivity of `p`. -/ p_pos : 0 < p
  /-- Upper bound `p ≤ 1`. -/ p_le_one : p ≤ 1
  /-- Initial primal value. -/ x_zero : ∀ s, x 0 s = x₀
  /-- Initial dual value. -/ y_zero : ∀ s, y 0 s = y₀
  /-- Primal update `x_{k+1} = x_k + (1 + ω)⁻¹ • xHat_k`. -/
  x_succ : ∀ k s, x (k + 1) s = x k s + (1 + ω)⁻¹ • bernoulliOp p (θ k s)
    (TauCeti.proximalMap g (Real.toNNReal σ) (x k s - σ • K.adjoint (y k s)) - x k s)
  /-- Dual update `y_{k+1} = prox_{τ f*}(y_k + τ • K (x_{k+1} + xHat_k))`. -/
  y_succ : ∀ k s, y (k + 1) s = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f)
    (Real.toNNReal τ) (y k s + τ • K (x (k + 1) s + bernoulliOp p (θ k s)
      (TauCeti.proximalMap g (Real.toNNReal σ) (x k s - σ • K.adjoint (y k s)) - x k s)))
  /-- Measurability of the `k`-th coin outcome with respect to `ℱ (k + 1)`. -/
  measurableSet_coin_eq : ∀ k b, MeasurableSet[ℱ (k + 1)] {s : Ω₀ | θ k s = b}
  /-- Conditional Bernoulli(`p`) distribution of the coin process. -/
  coinLaw : IsBernoulliLaw μ₀ ℱ θ p

namespace PDHGSkip1Trajectory
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
  {σ τ ω p : ℝ} {μ₀ : Measure Ω₀} (R : PDHGSkip1Trajectory K f g σ τ ω p μ₀)
/-- Compressed primal step `xHat_k = B_p(prox_{σ g}(x_k - σ K* y_k) - x_k)` in `PDHGSkip-1`. -/
def xHat (k : ℕ) (s : Ω₀) : X := bernoulliOp p (R.θ k s)
  (TauCeti.proximalMap g (Real.toNNReal σ) (R.x k s - σ • K.adjoint (R.y k s)) - R.x k s)
theorem xHat_def (k : ℕ) (s : Ω₀) : R.xHat k s = bernoulliOp p (R.θ k s)
    (TauCeti.proximalMap g (Real.toNNReal σ) (R.x k s - σ • K.adjoint (R.y k s)) - R.x k s) := rfl
private def detState : (k : ℕ) → (Fin k → Bool) → X × Y
  | 0, _ => (R.x₀, R.y₀)
  | k + 1, b => let st := detState k fun i ↦ b i.castSucc
    let xH := bernoulliOp p (b (Fin.last k))
      (TauCeti.proximalMap g (Real.toNNReal σ) (st.1 - σ • K.adjoint st.2) - st.1)
    (st.1 + (1 + ω)⁻¹ • xH, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f)
      (Real.toNNReal τ) (st.2 + τ • K (st.1 + (1 + ω)⁻¹ • xH + xH)))
private lemma state_eq_detState (k : ℕ) (s : Ω₀) :
    (R.x k s, R.y k s) = R.detState k (coinPrefix R.θ k s) := by
  induction k with
  | zero => simp [detState, R.x_zero, R.y_zero]
  | succ k ih =>
    have hx := congrArg Prod.fst ih; have hy := congrArg Prod.snd ih; dsimp only at hx hy
    have hx1 : R.x (k + 1) s = (R.detState (k + 1) (coinPrefix R.θ (k + 1) s)).1 := by
      rw [R.x_succ k s, hx, hy]; rfl
    exact Prod.ext hx1 (by rw [R.y_succ k s, hx1, hx, hy]; rfl)
/-- Any function of `(R.x k, R.y k)` is `R.ℱ k`-strongly measurable. -/
theorem stronglyMeasurable_comp_state {E : Type*} [TopologicalSpace E] (φ : X → Y → E) (k : ℕ) :
    StronglyMeasurable[R.ℱ k] (fun s ↦ φ (R.x k s) (R.y k s)) :=
  stronglyMeasurable_of_coinPrefix R.measurableSet_coin_eq
    (g := fun b ↦ φ (R.detState k b).1 (R.detState k b).2) fun s ↦ by rw [← R.state_eq_detState k s]
/-- On a finite measure space, any function of `(R.x k, R.y k)` is integrable. -/
theorem integrable_comp_state {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure μ₀]
    (φ : X → Y → E) (k : ℕ) : Integrable (fun s ↦ φ (R.x k s) (R.y k s)) μ₀ :=
  integrable_of_coinPrefix R.measurableSet_coin_eq
    (g := fun b ↦ φ (R.detState k b).1 (R.detState k b).2) fun s ↦ by rw [← R.state_eq_detState k s]
/-- Unbiasedness of `R.xHat k` given `R.ℱ k`. -/
theorem condExp_xHat_eq [IsFiniteMeasure μ₀] (k : ℕ) : μ₀[R.xHat k | R.ℱ k] =ᵐ[μ₀] fun s ↦
    TauCeti.proximalMap g (Real.toNNReal σ) (R.x k s - σ • K.adjoint (R.y k s)) - R.x k s :=
  condExp_bernoulliOp_eq R.p_pos.ne' R.coinLaw (R.measurableSet_coin_eq k true)
    (R.stronglyMeasurable_comp_state
      (fun u v ↦ TauCeti.proximalMap g (Real.toNNReal σ) (u - σ • K.adjoint v) - u) k)
    (R.integrable_comp_state
      (fun u v ↦ TauCeti.proximalMap g (Real.toNNReal σ) (u - σ • K.adjoint v) - u) k)
/-- Conditional second moment of `R.xHat k` given `R.ℱ k`. -/
theorem condExp_norm_sq_xHat_eq [IsFiniteMeasure μ₀] (k : ℕ) :
    μ₀[fun s ↦ ‖R.xHat k s‖ ^ 2 | R.ℱ k] =ᵐ[μ₀] fun s ↦ p⁻¹ * ‖TauCeti.proximalMap g
      (Real.toNNReal σ) (R.x k s - σ • K.adjoint (R.y k s)) - R.x k s‖ ^ 2 :=
  condExp_norm_sq_bernoulliOp_eq R.p_pos.ne' R.coinLaw (R.measurableSet_coin_eq k true)
    (R.stronglyMeasurable_comp_state
      (fun u v ↦ TauCeti.proximalMap g (Real.toNNReal σ) (u - σ • K.adjoint v) - u) k)
    (R.integrable_comp_state
      (fun u v ↦ ‖TauCeti.proximalMap g (Real.toNNReal σ) (u - σ • K.adjoint v) - u‖ ^ 2) k)
/-- Saddle-point invariance for `PDHGSkip-1`. -/
theorem fixed_at_saddle (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {q : Y × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : X} {yStar : Y} (hsad : IsLinearPrimalDualSaddle K f g xStar yStar)
    (hx₀ : R.x₀ = xStar) (hy₀ : R.y₀ = yStar) (k : ℕ) (s : Ω₀) :
    R.x k s = xStar ∧ R.y k s = yStar := by
  have hpx := (proximalMap_sub_adjoint_eq_self_iff hg hg_conv hg_lsc R.σ_pos xStar yStar).2 hsad.1
  have hpy := (proximalMap_fenchelConjugate_add_eq_self_iff hf hf_conv hf_lsc R.τ_pos xStar yStar).2
    hsad.2
  induction k with
  | zero => exact ⟨(R.x_zero s).trans hx₀, (R.y_zero s).trans hy₀⟩
  | succ k ih =>
    have hxH : R.xHat k s = 0 := by rw [R.xHat_def, ih.1, ih.2, hpx, sub_self, bernoulliOp_zero]
    have hxN : R.x (k + 1) s = xStar := by rw [R.x_succ k s, ← R.xHat_def, hxH, smul_zero, add_zero,
      ih.1]
    exact ⟨hxN, by rw [R.y_succ k s, ← R.xHat_def, hxH, hxN, add_zero, ih.2, hpy]⟩
/-- **Exact `p = 1, ω = 0` reduction to deterministic PDHG.** -/
theorem ae_eq_pdhgIter_of_p_eq_one [IsFiniteMeasure μ₀] (hp : p = 1) (hω : ω = 0) :
    ∀ᵐ s ∂μ₀, ∀ k, R.x k s = (pdhgIter K f g σ τ R.x₀ R.y₀ k).1 ∧
        R.y k s = (pdhgIter K f g σ τ R.x₀ R.y₀ k).2 := by
  filter_upwards [ae_all_iff.2 (ae_coin_true_of_p_eq_one_gen (by simpa [hp] using R.coinLaw)
    R.measurableSet_coin_eq)] with s hs k
  have hpi : p⁻¹ = 1 := by rw [hp, inv_one]
  have hωi : (1 + ω)⁻¹ = 1 := by rw [hω, add_zero, inv_one]
  induction k with
  | zero => simp [R.x_zero s, R.y_zero s]
  | succ k ih =>
    have hxH : R.xHat k s = TauCeti.proximalMap g (Real.toNNReal σ) ((pdhgIter K f g σ τ R.x₀
        R.y₀ k).1 - σ • K.adjoint (pdhgIter K f g σ τ R.x₀ R.y₀ k).2) -
        (pdhgIter K f g σ τ R.x₀ R.y₀ k).1 := by
      rw [R.xHat_def, bernoulliOp_def, ite_eq_left (hs k), hpi, one_smul, ih.1, ih.2]
    have hxN : R.x (k + 1) s = (pdhgIter K f g σ τ R.x₀ R.y₀ (k + 1)).1 := by
      rw [R.x_succ k s, ← R.xHat_def, ih.1, hxH, hωi, one_smul, pdhgIter_succ, pdhgStep_fst]; abel
    have hbar : (pdhgIter K f g σ τ R.x₀ R.y₀ (k + 1)).1 + (TauCeti.proximalMap g
        (Real.toNNReal σ) ((pdhgIter K f g σ τ R.x₀ R.y₀ k).1 - σ • K.adjoint (pdhgIter K f g σ τ
        R.x₀ R.y₀ k).2) - (pdhgIter K f g σ τ R.x₀ R.y₀ k).1) = (2 : ℝ) • (pdhgStep K f g σ τ
        (pdhgIter K f g σ τ R.x₀ R.y₀ k)).1 - (pdhgIter K f g σ τ R.x₀ R.y₀ k).1 := by
      rw [pdhgIter_succ, pdhgStep_fst]; module
    exact ⟨hxN, by rw [R.y_succ k s, ← R.xHat_def, ih.2, hxN, hxH, hbar, pdhgIter_succ,
      pdhgStep_snd]⟩
end PDHGSkip1Trajectory

/-- **Canonical existence of a `PDHGSkip-1` trajectory.** -/
theorem exists_pdhgSkip1Trajectory {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal)
    {σ τ ω p : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hω : 0 ≤ ω) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x₀ : X) (y₀ : Y) : ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
      @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧ ∃ R : @PDHGSkip1Trajectory X Y _ _ _ _ _ _ Ω₀ mΩ₀ K f g
      σ τ ω p μ₀, R.x₀ = x₀ ∧ R.y₀ = y₀ ∧ (p = 1 / 2 → ∃ s₁ s₂ : Ω₀, R.θ 0 s₁ ≠ R.θ 0 s₂) := by
  obtain ⟨Ω₀, mΩ₀, μ₀, hprob, S, -, -⟩ := exists_proxSkipTrajectory (id : ℝ → ℝ) 0
    (by norm_num : (0 : ℝ) < 1) hp0 hp1 (0 : ℝ) 0
  let st : ℕ → Ω₀ → X × Y := Nat.rec (fun _ ↦ (x₀, y₀)) fun k prev s ↦
    let xH := bernoulliOp p (S.θ k s) (TauCeti.proximalMap g (Real.toNNReal σ)
      ((prev s).1 - σ • K.adjoint (prev s).2) - (prev s).1)
    ((prev s).1 + (1 + ω)⁻¹ • xH, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f)
      (Real.toNNReal τ) ((prev s).2 + τ • K ((prev s).1 + (1 + ω)⁻¹ • xH + xH)))
  refine ⟨Ω₀, mΩ₀, μ₀, hprob,
    { ℱ := S.ℱ, x₀ := x₀, y₀ := y₀, x := fun k s ↦ (st k s).1, y := fun k s ↦ (st k s).2,
      θ := S.θ, σ_pos := hσ, τ_pos := hτ, ω_nonneg := hω, p_pos := hp0, p_le_one := hp1,
      x_zero := fun _ ↦ rfl, y_zero := fun _ ↦ rfl, x_succ := fun _ _ ↦ rfl,
      y_succ := fun _ _ ↦ rfl, measurableSet_coin_eq := S.measurableSet_coin_eq,
      coinLaw := S.coinLaw }, rfl, rfl, fun hp ↦
    exists_ne_coin_of_half (by simpa [hp] using S.coinLaw) (S.measurableSet_coin_eq 0 true)⟩
end PDHGSkip1

/-! ### 4. Algorithm 6: PDHGSkip-2 -/

section PDHGSkip2
section PDHGSkip2Steps
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Proximal-active branch (`θ_k = true`) of causal `PDHGSkip-2`. -/
def pdhgSkip2ProxStep (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ p : ℝ)
    (s : X × Y × X) : X × Y × X :=
  let xHat := s.1 - σ • (K.adjoint s.2.1 - s.2.2)
  let xNext := TauCeti.proximalMap g (Real.toNNReal (σ / p)) (xHat - (σ / p) • s.2.2)
  (xNext, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
    (s.2.1 + τ • K ((2 : ℝ) • xNext - s.1)), s.2.2 + (p / σ) • (xNext - xHat))
theorem pdhgSkip2ProxStep_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ p : ℝ)
    (s : X × Y × X) : pdhgSkip2ProxStep K f g σ τ p s = let xHat := s.1 - σ • (K.adjoint s.2.1 -
      s.2.2); let xNext := TauCeti.proximalMap g (Real.toNNReal (σ / p)) (xHat - (σ / p) • s.2.2)
      (xNext, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
        (s.2.1 + τ • K ((2 : ℝ) • xNext - s.1)), s.2.2 + (p / σ) • (xNext - xHat)) := rfl
/-- Proximal-skip branch (`θ_k = false`) of causal `PDHGSkip-2`. -/
def pdhgSkip2SkipStep (K : X →L[ℝ] Y) (f : Y → EReal) (σ τ : ℝ) (s : X × Y × X) : X × Y × X :=
  let xNext := s.1 - σ • (K.adjoint s.2.1 - s.2.2)
  (xNext, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
    (s.2.1 + τ • K ((2 : ℝ) • xNext - s.1)), s.2.2)
theorem pdhgSkip2SkipStep_def (K : X →L[ℝ] Y) (f : Y → EReal) (σ τ : ℝ) (s : X × Y × X) :
    pdhgSkip2SkipStep K f σ τ s = let xNext := s.1 - σ • (K.adjoint s.2.1 - s.2.2)
      (xNext, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
        (s.2.1 + τ • K ((2 : ℝ) • xNext - s.1)), s.2.2) := rfl
/-- **Common fixed-point characterization of `PDHGSkip-2`.** -/
theorem pdhgSkip2_common_fixedPoint_iff {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {q : Y × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ p : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hp : 0 < p) (s : X × Y × X) :
    (pdhgSkip2ProxStep K f g σ τ p s = s ∧ pdhgSkip2SkipStep K f σ τ s = s) ↔
      s.2.2 = K.adjoint s.2.1 ∧ IsLinearPrimalDualSaddle K f g s.1 s.2.1 := by
  rcases s with ⟨xStar, yStar, hStar⟩; dsimp only; have hσp : 0 < σ / p := div_pos hσ hp
  constructor
  · rintro ⟨hprox, hskip⟩
    have hh_eq : hStar = K.adjoint yStar := (sub_eq_zero.1 ((smul_eq_zero.1 (sub_eq_self.1
      (congrArg Prod.fst hskip))).resolve_left hσ.ne')).symm
    have hx_p : TauCeti.proximalMap g (Real.toNNReal (σ / p)) ((xStar - σ • (K.adjoint yStar -
      hStar)) - (σ / p) • hStar) = xStar := congrArg Prod.fst hprox
    have hy_s : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
      (yStar + τ • K ((2 : ℝ) • (xStar - σ • (K.adjoint yStar - hStar)) - xStar)) = yStar :=
      congrArg (fun t ↦ t.2.1) hskip
    rw [hh_eq, sub_self, smul_zero, sub_zero] at hx_p
    rw [hh_eq, sub_self, smul_zero, sub_zero, two_smul, add_sub_cancel_right] at hy_s
    exact ⟨hh_eq, (proximalMap_sub_adjoint_eq_self_iff hg hg_conv hg_lsc hσp xStar yStar).1 hx_p,
      (proximalMap_fenchelConjugate_add_eq_self_iff hf hf_conv hf_lsc hτ xStar yStar).1 hy_s⟩
  · rintro ⟨hh_eq, hsad⟩
    have hx_p := (proximalMap_sub_adjoint_eq_self_iff hg hg_conv hg_lsc hσp xStar yStar).2 hsad.1
    have hy_p := (proximalMap_fenchelConjugate_add_eq_self_iff hf hf_conv hf_lsc hτ xStar yStar).2
      hsad.2
    refine ⟨?_, ?_⟩
    · rw [pdhgSkip2ProxStep_def]; dsimp only; rw [hh_eq, sub_self, smul_zero, sub_zero, hx_p,
        two_smul, add_sub_cancel_right, hy_p, sub_self, smul_zero, add_zero]
    · rw [pdhgSkip2SkipStep_def]; dsimp only
      rw [hh_eq, sub_self, smul_zero, sub_zero, two_smul, add_sub_cancel_right, hy_p]
end PDHGSkip2Steps

/-- Stochastic trajectory of causal `PDHGSkip-2` on a filtered measure space,
using `xBar_{k+1}` and `xHat_k`. -/
structure PDHGSkip2Trajectory {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal)
    (σ τ p : ℝ) (μ₀ : Measure Ω₀) where
  /-- Filtration tracking the Bernoulli coin history. -/ ℱ : Filtration ℕ mΩ₀
  /-- Initial primal iterate. -/ x₀ : X
  /-- Initial dual iterate. -/ y₀ : Y
  /-- Initial control variate. -/ h₀ : X
  /-- Primal iterate process. -/ x : ℕ → Ω₀ → X
  /-- Dual iterate process. -/ y : ℕ → Ω₀ → Y
  /-- Control variate process. -/ h : ℕ → Ω₀ → X
  /-- Bernoulli coin process. -/ θ : ℕ → Ω₀ → Bool
  /-- Positivity of `σ`. -/ σ_pos : 0 < σ
  /-- Positivity of `τ`. -/ τ_pos : 0 < τ
  /-- Positivity of `p`. -/ p_pos : 0 < p
  /-- Upper bound `p ≤ 1`. -/ p_le_one : p ≤ 1
  /-- Initial primal value. -/ x_zero : ∀ ω, x 0 ω = x₀
  /-- Initial dual value. -/ y_zero : ∀ ω, y 0 ω = y₀
  /-- Initial control variate value. -/ h_zero : ∀ ω, h 0 ω = h₀
  /-- Primal update `x_{k+1} = prox_{(σ/p) g}(xHat_k - (σ/p) h_k)` if `θ_k` else `xHat_k`. -/
  x_succ : ∀ k ω, x (k + 1) ω = if θ k ω then
    TauCeti.proximalMap g (Real.toNNReal (σ / p))
      ((x k ω - σ • (K.adjoint (y k ω) - h k ω)) - (σ / p) • h k ω)
    else x k ω - σ • (K.adjoint (y k ω) - h k ω)
  /-- Dual update using repaired extrapolated iterate `xBar_{k+1} = 2 x_{k+1} - x_k`. -/
  y_succ : ∀ k ω, y (k + 1) ω = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f)
    (Real.toNNReal τ) (y k ω + τ • K ((2 : ℝ) • x (k + 1) ω - x k ω))
  /-- Control variate update `h_{k+1} = h_k + (p/σ)(x_{k+1} - xHat_k)`. -/
  h_succ : ∀ k ω, h (k + 1) ω =
    h k ω + (p / σ) • (x (k + 1) ω - (x k ω - σ • (K.adjoint (y k ω) - h k ω)))
  /-- Measurability of the `k`-th coin outcome with respect to `ℱ (k + 1)`. -/
  measurableSet_coin_eq : ∀ k b, MeasurableSet[ℱ (k + 1)] {ω : Ω₀ | θ k ω = b}
  /-- Conditional Bernoulli(`p`) distribution of the coin process. -/
  coinLaw : IsBernoulliLaw μ₀ ℱ θ p

namespace PDHGSkip2Trajectory
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
  {σ τ p : ℝ} {μ₀ : Measure Ω₀} (R : PDHGSkip2Trajectory K f g σ τ p μ₀)
/-- Intermediate predictor `xHat_k = x_k - σ (K* y_k - h_k)` in `PDHGSkip-2`. -/
def xHat (k : ℕ) (ω : Ω₀) : X := R.x k ω - σ • (K.adjoint (R.y k ω) - R.h k ω)
theorem xHat_def (k : ℕ) (ω : Ω₀) :
    R.xHat k ω = R.x k ω - σ • (K.adjoint (R.y k ω) - R.h k ω) := rfl
/-- Causal primal extrapolation `xBar_{k+1} = 2 x_{k+1} - x_k` in `PDHGSkip-2`. -/
def xBar (k : ℕ) (ω : Ω₀) : X := (2 : ℝ) • R.x (k + 1) ω - R.x k ω
theorem xBar_def (k : ℕ) (ω : Ω₀) : R.xBar k ω = (2 : ℝ) • R.x (k + 1) ω - R.x k ω := rfl
/-- Branch form of the `PDHGSkip-2` state transition. -/
theorem state_succ_eq_ite (k : ℕ) (ω : Ω₀) :
    (R.x (k + 1) ω, R.y (k + 1) ω, R.h (k + 1) ω) =
      if R.θ k ω then pdhgSkip2ProxStep K f g σ τ p (R.x k ω, R.y k ω, R.h k ω)
      else pdhgSkip2SkipStep K f σ τ (R.x k ω, R.y k ω, R.h k ω) := by
  have hx := R.x_succ k ω; have hy := R.y_succ k ω; have hh := R.h_succ k ω
  cases hθ : R.θ k ω
  · simp only [hθ, Bool.false_eq_true, ↓reduceIte] at hx ⊢; rw [pdhgSkip2SkipStep_def]; dsimp only
    exact Prod.ext hx (Prod.ext (hy.trans (by rw [hx])) (by rw [hh, hx, sub_self, smul_zero,
      add_zero]))
  · simp only [hθ, ↓reduceIte] at hx ⊢; rw [pdhgSkip2ProxStep_def]; dsimp only
    exact Prod.ext hx (Prod.ext (hy.trans (by rw [hx])) (by rw [hh, hx]))
private def detState : (k : ℕ) → (Fin k → Bool) → X × Y × X
  | 0, _ => (R.x₀, R.y₀, R.h₀)
  | k + 1, b => let st := detState k fun i ↦ b i.castSucc
    if b (Fin.last k) then pdhgSkip2ProxStep K f g σ τ p st else pdhgSkip2SkipStep K f σ τ st
private lemma state_eq_detState (k : ℕ) (ω : Ω₀) :
    (R.x k ω, R.y k ω, R.h k ω) = R.detState k (coinPrefix R.θ k ω) := by
  induction k with
  | zero => simp [detState, R.x_zero, R.y_zero, R.h_zero]
  | succ k ih =>
    have hpref : (fun i : Fin k ↦ coinPrefix R.θ (k + 1) ω i.castSucc) = coinPrefix R.θ k ω := rfl
    have hlast : coinPrefix R.θ (k + 1) ω (Fin.last k) = R.θ k ω := rfl
    rw [R.state_succ_eq_ite k ω, detState, hpref, hlast, ← ih]
/-- Any function of `(R.x k, R.y k, R.h k)` is `R.ℱ k`-strongly measurable. -/
theorem stronglyMeasurable_comp_state {E : Type*} [TopologicalSpace E] (φ : X → Y → X → E)
    (k : ℕ) : StronglyMeasurable[R.ℱ k] (fun ω ↦ φ (R.x k ω) (R.y k ω) (R.h k ω)) :=
  stronglyMeasurable_of_coinPrefix R.measurableSet_coin_eq
    (g := fun b ↦ φ (R.detState k b).1 (R.detState k b).2.1 (R.detState k b).2.2) fun ω ↦ by
      have hst := R.state_eq_detState k ω; simp [← hst]
/-- Saddle-point invariance for causal `PDHGSkip-2`. -/
theorem fixed_at_saddle (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {q : Y × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : X} {yStar : Y} (hsad : IsLinearPrimalDualSaddle K f g xStar yStar)
    (hx₀ : R.x₀ = xStar) (hy₀ : R.y₀ = yStar) (hh₀ : R.h₀ = K.adjoint yStar) (k : ℕ) (ω : Ω₀) :
    (R.x k ω, R.y k ω, R.h k ω) = (xStar, yStar, K.adjoint yStar) := by
  have hfix := (pdhgSkip2_common_fixedPoint_iff hf hf_conv hf_lsc hg hg_conv hg_lsc
    R.σ_pos R.τ_pos R.p_pos (xStar, yStar, K.adjoint yStar)).2 ⟨rfl, hsad⟩
  induction k with
  | zero => rw [R.x_zero ω, R.y_zero ω, R.h_zero ω, hx₀, hy₀, hh₀]
  | succ k ih => rw [R.state_succ_eq_ite k ω, ih]; cases R.θ k ω <;> simp [hfix.1, hfix.2]
/-- **Exact `p = 1` reduction of `PDHGSkip-2` to deterministic PDHG for arbitrary `h₀`.** -/
theorem ae_eq_pdhgIter_of_p_eq_one [IsFiniteMeasure μ₀] (hp : p = 1) :
    ∀ᵐ ω ∂μ₀, ∀ k, (R.x k ω, R.y k ω) = pdhgIter K f g σ τ R.x₀ R.y₀ k := by
  filter_upwards [ae_all_iff.2 (ae_coin_true_of_p_eq_one_gen (by simpa [hp] using R.coinLaw)
    R.measurableSet_coin_eq)] with ω hω k
  have hdiv : σ / p = σ := by rw [hp, div_one]
  induction k with
  | zero => rw [R.x_zero ω, R.y_zero ω, pdhgIter_zero]
  | succ k ih =>
    have hx_ih := congrArg Prod.fst ih; have hy_ih := congrArg Prod.snd ih
    dsimp only at hx_ih hy_ih
    have hx_eq : R.x (k + 1) ω = (pdhgIter K f g σ τ R.x₀ R.y₀ (k + 1)).1 := by
      rw [R.x_succ k ω, ite_eq_left (hω k), hdiv, show (R.x k ω - σ • (K.adjoint (R.y k ω) -
        R.h k ω)) - σ • R.h k ω = R.x k ω - σ • K.adjoint (R.y k ω) by rw [smul_sub]; abel,
        hx_ih, hy_ih, pdhgIter_succ, pdhgStep_fst]
    exact Prod.ext hx_eq (by rw [R.y_succ k ω, hx_eq, hx_ih, hy_ih, pdhgIter_succ, pdhgStep_snd])
end PDHGSkip2Trajectory

/-- **Canonical existence of a `PDHGSkip-2` trajectory.** -/
theorem exists_pdhgSkip2Trajectory {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal)
    {σ τ p : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x₀ : X) (y₀ : Y) (h₀ : X) : ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
      @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧ ∃ R : @PDHGSkip2Trajectory X Y _ _ _ _ _ _ Ω₀ mΩ₀ K f g
      σ τ p μ₀, R.x₀ = x₀ ∧ R.y₀ = y₀ ∧ R.h₀ = h₀ ∧
      (p = 1 / 2 → ∃ s₁ s₂ : Ω₀, R.θ 0 s₁ ≠ R.θ 0 s₂) := by
  obtain ⟨Ω₀, mΩ₀, μ₀, hprob, S, -, -⟩ := exists_proxSkipTrajectory (id : ℝ → ℝ) 0
    (by norm_num : (0 : ℝ) < 1) hp0 hp1 (0 : ℝ) 0
  let st : ℕ → Ω₀ → X × Y × X := Nat.rec (fun _ ↦ (x₀, y₀, h₀)) fun k prev ω ↦
    if S.θ k ω then pdhgSkip2ProxStep K f g σ τ p (prev ω) else pdhgSkip2SkipStep K f σ τ (prev ω)
  refine ⟨Ω₀, mΩ₀, μ₀, hprob,
    { ℱ := S.ℱ, x₀ := x₀, y₀ := y₀, h₀ := h₀, x := fun k ω ↦ (st k ω).1,
      y := fun k ω ↦ (st k ω).2.1, h := fun k ω ↦ (st k ω).2.2, θ := S.θ, σ_pos := hσ,
      τ_pos := hτ, p_pos := hp0, p_le_one := hp1, x_zero := fun _ ↦ rfl, y_zero := fun _ ↦ rfl,
      h_zero := fun _ ↦ rfl,
      x_succ := fun k ω ↦ by
        cases hθ : S.θ k ω <;>
          simp [st, hθ, pdhgSkip2ProxStep_def, pdhgSkip2SkipStep_def],
      y_succ := fun k ω ↦ by
        cases hθ : S.θ k ω <;>
          simp [st, hθ, pdhgSkip2ProxStep_def, pdhgSkip2SkipStep_def],
      h_succ := fun k ω ↦ by
        cases hθ : S.θ k ω
        · simp [st, hθ, pdhgSkip2SkipStep_def]
        · dsimp only [st]; rw [ite_eq_left hθ]; rfl
      measurableSet_coin_eq := S.measurableSet_coin_eq, coinLaw := S.coinLaw }, rfl, rfl, rfl,
    fun hp ↦ exists_ne_coin_of_half (by simpa [hp] using S.coinLaw)
      (S.measurableSet_coin_eq 0 true)⟩

section LiteralStep0
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Simultaneous `k = 0` primal–dual step evaluating the dual update at `x₀` rather than `xBar₁`. -/
def literalPdhgSkip2Step0 (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ p : ℝ) (b : Bool)
    (x₀ : X) (y₀ : Y) (h₀ : X) : X × Y := let xHat₀ := x₀ - σ • (K.adjoint y₀ - h₀)
  (if b then TauCeti.proximalMap g (Real.toNNReal (σ / p)) (xHat₀ - (σ / p) • h₀) else xHat₀,
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ) (y₀ + τ • K x₀))
theorem literalPdhgSkip2Step0_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (σ τ p : ℝ)
    (b : Bool) (x₀ : X) (y₀ : Y) (h₀ : X) : literalPdhgSkip2Step0 K f g σ τ p b x₀ y₀ h₀ =
      let xHat₀ := x₀ - σ • (K.adjoint y₀ - h₀)
      (if b then TauCeti.proximalMap g (Real.toNNReal (σ / p)) (xHat₀ - (σ / p) • h₀) else xHat₀,
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) f) (Real.toNNReal τ)
          (y₀ + τ • K x₀)) := rfl
end LiteralStep0
end PDHGSkip2

/-! ### 5. Implicit and explicit $\ell^2$-TV PDHG formulations -/

section ExplicitTVFormulation
section QuadraticTV
variable {Y : Type*} [NormedAddCommGroup Y]
/-- Shifted quadratic data-fidelity functional `halfNormSqSub b z = (1 / 2) * ‖z - b‖ ^ 2`. -/
def halfNormSqSub (b z : Y) : ℝ := 1 / 2 * ‖z - b‖ ^ 2
theorem halfNormSqSub_def (b z : Y) : halfNormSqSub b z = 1 / 2 * ‖z - b‖ ^ 2 := rfl
/-- Properness of `z ↦ (halfNormSqSub b z : EReal)`. -/
theorem isProper_halfNormSqSub (b : Y) :
    TauCeti.IsProper (fun z : Y ↦ (halfNormSqSub b z : EReal)) := TauCeti.isProper_coe _
/-- Lower semicontinuity of `z ↦ (halfNormSqSub b z : EReal)`. -/
theorem lowerSemicontinuous_halfNormSqSub (b : Y) :
    LowerSemicontinuous (fun z : Y ↦ (halfNormSqSub b z : EReal)) := by
  refine Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp ?_)
  rw [show halfNormSqSub b = fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2 from funext (halfNormSqSub_def b)]
  fun_prop
variable [InnerProductSpace ℝ Y]
private lemma convex_epigraph_half_norm_sq_shift_linear (b c : Y) :
    Convex ℝ {p : Y × ℝ | ((1 / 2 * ‖p.1 - b‖ ^ 2 + ⟪c, p.1⟫ : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a r ha hr har
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := TauCeti.convex_epigraph_half_norm_sq (x := (p₁.1 - b, p₁.2 - ⟪c, p₁.1⟫))
    (y := (p₂.1 - b, p₂.2 - ⟪c, p₂.1⟫)) (EReal.coe_le_coe_iff.2 (by linarith))
    (EReal.coe_le_coe_iff.2 (by linarith)) ha hr har
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff] at hc
  rw [show (a • p₁ + r • p₂).1 - b = a • (p₁.1 - b) + r • (p₂.1 - b) by
    simp only [Prod.fst_add, Prod.smul_fst]; conv_lhs => rw [← one_smul ℝ b, ← har, add_smul]
    module]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    inner_add_right, real_inner_smul_right] at hc ⊢; linarith
/-- Epigraph convexity of `z ↦ (halfNormSqSub b z : EReal)`. -/
theorem convex_epigraph_halfNormSqSub (b : Y) :
    Convex ℝ {p : Y × ℝ | (halfNormSqSub b p.1 : EReal) ≤ p.2} := by
  simpa [halfNormSqSub_def] using convex_epigraph_half_norm_sq_shift_linear b 0
/-- **Legendre–Fenchel conjugate of shifted quadratic fidelity.** -/
theorem fenchelConjugate_halfNormSqSub (b y : Y) :
    TauCeti.fenchelConjugate (innerₗ Y) (fun z ↦ (halfNormSqSub b z : EReal)) y =
      ((1 / 2 * ‖y‖ ^ 2 + ⟪b, y⟫ : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ Y) fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, halfNormSqSub_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnorm := norm_sub_sq_real (z - b) y; rw [inner_sub_left] at hnorm
    linarith [show 0 ≤ 1 / 2 * ‖(z - b) - y‖ ^ 2 by positivity]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ Y)
      (fun z ↦ (halfNormSqSub b z : EReal)) (b + y) y
    rw [innerₗ_apply_apply, halfNormSqSub_def, add_sub_cancel_left, ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    rw [inner_add_left, real_inner_self_eq_norm_sq]; linarith
private lemma mem_moreauYosidaResolvent_quadLinear {b : Y} {τ : ℝ≥0} (hτ : 0 < τ) (y : Y) :
    ((1 + (τ : ℝ))⁻¹ • (y - (τ : ℝ) • b)) ∈ TauCeti.moreauYosidaResolvent
      (fun z : Y ↦ ((1 / 2 * ‖z‖ ^ 2 + ⟪b, z⟫ : ℝ) : EReal)) τ y := by
  let p : Y := (1 + (τ : ℝ))⁻¹ • (y - (τ : ℝ) • b)
  have h1 : (1 + (τ : ℝ)) • p = y - (τ : ℝ) • b := smul_inv_smul₀ (by positivity) _
  rw [add_smul, one_smul] at h1
  refine (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _)
    (by simpa using convex_epigraph_half_norm_sq_shift_linear 0 b) hτ).2 ?_
  rw [show (τ : ℝ)⁻¹ • (y - p) = p + b by rw [show y - p = (τ : ℝ) • (p + b) by
    rw [eq_add_of_sub_eq h1.symm, smul_add]; abel, inv_smul_smul₀ (NNReal.coe_pos.2 hτ).ne'],
    TauCeti.mem_subdifferential_coe_iff]; intro z
  simp only [innerₗ_apply_apply, inner_add_right, inner_sub_left]
  have hnorm := norm_sub_sq_real z p
  rw [real_inner_self_eq_norm_sq p, real_inner_comm z b, real_inner_comm p b]
  linarith [show 0 ≤ 1 / 2 * ‖z - p‖ ^ 2 by positivity]
/-- **Closed-form dual proximal operator of shifted quadratic fidelity.** -/
theorem proximalMap_fenchelConjugate_halfNormSqSub (b : Y) {τ : ℝ≥0} (hτ : 0 < τ) (y : Y) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y)
      (fun z ↦ (halfNormSqSub b z : EReal))) τ y = (1 + (τ : ℝ))⁻¹ • (y - (τ : ℝ) • b) := by
  rw [show TauCeti.fenchelConjugate (innerₗ Y) (fun z ↦ (halfNormSqSub b z : EReal)) =
    fun z : Y ↦ ((1 / 2 * ‖z‖ ^ 2 + ⟪b, z⟫ : ℝ) : EReal) from
      funext (fenchelConjugate_halfNormSqSub b)]
  have hres := mem_moreauYosidaResolvent_quadLinear (b := b) hτ y
  exact TauCeti.subsingleton_moreauYosidaResolvent (TauCeti.isProper_coe _)
    (by simpa using convex_epigraph_half_norm_sq_shift_linear 0 b) hτ y
    (TauCeti.proximalMap_mem_of_nonempty ⟨_, hres⟩) hres
end QuadraticTV
private lemma fenchelConjugate_weightedGroupL21_eq_erealIndicator {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (q : DualFieldSpace m n) : TauCeti.fenchelConjugate (innerₗ (DualFieldSpace m n))
      (fun z ↦ (Optimization.weightedGroupL21 α z : EReal)) q =
      TauCeti.erealIndicator (dualBall m n α) q := by
  classical
  by_cases hq : q ∈ dualBall m n α
  · rw [TauCeti.erealIndicator_of_mem hq]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun z ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        PiLp.inner_apply, Optimization.weightedGroupL21_def, Finset.mul_sum]
      linarith [Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ (real_inner_le_norm (z p) (q p)
        ).trans ((mul_le_mul_of_nonneg_left (mem_dualBall_iff.1 hq p) (norm_nonneg _)).trans_eq
        (mul_comm _ _))]
    · simpa [Optimization.weightedGroupL21_zero] using TauCeti.sub_le_fenchelConjugate
        (innerₗ (DualFieldSpace m n)) (fun z ↦ (Optimization.weightedGroupL21 α z : EReal)) 0 q
  · rw [TauCeti.erealIndicator_of_notMem hq, EReal.eq_top_iff_forall_lt]; intro r
    rw [mem_dualBall_iff, not_forall] at hq; obtain ⟨p₀, hp₀⟩ := hq; have hp₀_lt := not_le.1 hp₀
    have hd : 0 < ‖q p₀‖ * (‖q p₀‖ - α) := mul_pos (hα.trans_lt hp₀_lt) (sub_pos.2 hp₀_lt)
    let t := (max r 0 + 1) / (‖q p₀‖ * (‖q p₀‖ - α))
    let z : DualFieldSpace m n := WithLp.toLp 2 (fun p ↦ if p = p₀ then t • q p₀ else 0)
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (DualFieldSpace m n))
      (fun w ↦ (Optimization.weightedGroupL21 α w : EReal)) z q
    have hin : ⟪z, q⟫ = t * ‖q p₀‖ ^ 2 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single p₀]
      · simp [z, real_inner_smul_left]
      · intro p _ hpp; simp [z, hpp]
      · intro hp0; exact absurd (Finset.mem_univ p₀) hp0
    have hwg : Optimization.weightedGroupL21 α z = α * (t * ‖q p₀‖) := by
      rw [Optimization.weightedGroupL21_def, Finset.sum_eq_single p₀]
      · simp only [z, ite_true, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < t from
          div_pos (add_pos_of_nonneg_of_pos (le_max_right r 0) zero_lt_one) hd)]
      · intro p _ hpp; simp [z, hpp]
      · intro hp0; exact absurd (Finset.mem_univ p₀) hp0
    rw [← EReal.coe_sub, innerₗ_apply_apply, hin, hwg, show t * ‖q p₀‖ ^ 2 - α * (t * ‖q p₀‖) =
      max r 0 + 1 by linarith [div_mul_cancel₀ (max r 0 + 1) hd.ne']] at hle
    exact (EReal.coe_lt_coe_iff.2 (by linarith [le_max_left r 0])).trans_le hle
private lemma fenchelConjugate_prod_add {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {φ₁ : H₁ → EReal} {φ₂ : H₂ → EReal} (hφ₁ : ∀ u, φ₁ u ≠ ⊥) (hφ₂ : ∀ v, φ₂ v ≠ ⊥)
    (y : WithLp 2 (H₁ × H₂)) : TauCeti.fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂)))
      (fun z ↦ φ₁ z.fst + φ₂ z.snd) y = TauCeti.fenchelConjugate (innerₗ H₁) φ₁ y.fst +
      TauCeti.fenchelConjugate (innerₗ H₂) φ₂ y.snd := by
  have hsub (z₁ : H₁) (z₂ : H₂) : ((⟪z₁, y.fst⟫ + ⟪z₂, y.snd⟫ : ℝ) : EReal) - (φ₁ z₁ + φ₂ z₂) =
      ((⟪z₁, y.fst⟫ : EReal) - φ₁ z₁) + ((⟪z₂, y.snd⟫ : EReal) - φ₂ z₂) := by
    induction h1 : φ₁ z₁ with
    | bot => exact (hφ₁ z₁ h1).elim
    | top => rw [EReal.top_add_of_ne_bot (hφ₂ z₂), EReal.sub_top, EReal.sub_top, EReal.bot_add]
    | coe r₁ =>
      induction h2 : φ₂ z₂ with
      | bot => exact (hφ₂ z₂ h2).elim
      | top => simp
      | coe r₂ => norm_cast; ring
  have hisup_add (u : H₁ → EReal) (v : H₂ → EReal) :
      (⨆ i, ⨆ j, (u i + v j)) = (⨆ i, u i) + (⨆ j, v j) := le_antisymm (iSup_le fun i ↦
    iSup_le fun j ↦ add_le_add (le_iSup u i) (le_iSup v j)) (EReal.add_le_of_forall_lt fun a ha b
      hb ↦ by obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha; obtain ⟨j, hj⟩ := lt_iSup_iff.1 hb; exact
        (add_le_add hi.le hj.le).trans ((le_iSup _ j).trans (le_iSup (fun i' ↦ ⨆ j', (u i' +
          v j')) i)))
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply,
    TauCeti.fenchelConjugate_apply, ← (WithLp.equiv 2 (H₁ × H₂)).symm.iSup_comp]
  trans ⨆ p : H₁ × H₂, (((⟪p.1, y.fst⟫ : EReal) - φ₁ p.1) + ((⟪p.2, y.snd⟫ : EReal) - φ₂ p.2))
  · refine iSup_congr fun ⟨z₁, z₂⟩ ↦ ?_
    simp only [WithLp.equiv_symm_apply, innerₗ_apply_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    exact hsub z₁ z₂
  · rw [iSup_prod]; dsimp only
    simpa only [innerₗ_apply_apply] using hisup_add (fun z₁ ↦ ((⟪z₁, y.fst⟫ : ℝ) : EReal) - φ₁ z₁)
      (fun z₂ ↦ ((⟪z₂, y.snd⟫ : ℝ) : EReal) - φ₂ z₂)
section ExplicitBlockTV
variable {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
/-- Hilbert-space block operator `[A, gradNeumann m n]^T` into `WithLp 2 (Y × DualFieldSpace m n)`.
-/
def explicitBlockOp [NormedSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) :
    ImageSpace m n →L[ℝ] WithLp 2 (Y × DualFieldSpace m n) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y (DualFieldSpace m n)).symm.toContinuousLinearMap.comp
    (A.prod (gradNeumann m n))
theorem explicitBlockOp_def [NormedSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) : explicitBlockOp A =
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y
      (DualFieldSpace m n)).symm.toContinuousLinearMap.comp (A.prod (gradNeumann m n)) := rfl
@[simp, grind =] theorem explicitBlockOp_apply [NormedSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y)
    (u : ImageSpace m n) : explicitBlockOp A u = WithLp.toLp 2 (A u, gradNeumann m n u) := rfl
/-- Squared operator-norm bound `‖explicitBlockOp A‖ ^ 2 ≤ ‖A‖ ^ 2 + 8`. -/
theorem norm_explicitBlockOp_sq_le [NormedSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) :
    ‖explicitBlockOp A‖ ^ 2 ≤ ‖A‖ ^ 2 + 8 := by
  have hop := ContinuousLinearMap.opNorm_le_bound (explicitBlockOp A)
    (Real.sqrt_nonneg (‖A‖ ^ 2 + 8)) fun u ↦ (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).1 <| by
        rw [mul_pow, Real.sq_sqrt (by positivity), explicitBlockOp_apply,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
        have hA := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u) 2; rw [mul_pow] at hA
        linarith [norm_gradNeumann_apply_sq_le_eight (m := m) (n := n) u]
  simpa only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖A‖ ^ 2 + 8)] using
    pow_le_pow_left₀ (norm_nonneg _) hop 2
/-- Product operator-norm comparison `‖A.prod (gradNeumann m n)‖ ≤ ‖explicitBlockOp A‖`. -/
theorem norm_prod_gradNeumann_le_norm_explicitBlockOp [NormedSpace ℝ Y]
    (A : ImageSpace m n →L[ℝ] Y) : ‖A.prod (gradNeumann m n)‖ ≤ ‖explicitBlockOp A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ((sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _)).1 <| by
      rw [explicitBlockOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        ContinuousLinearMap.prod_apply, Prod.norm_def]
      rcases le_total ‖A u‖ ‖gradNeumann m n u‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖A u‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖gradNeumann m n u‖]).trans
    ((explicitBlockOp A).le_opNorm u)
/-- Separable explicit `ℓ²`-TV functional `z ↦ 1/2 ‖z₁ - b‖^2 + α ‖z₂‖_{2,1}`. -/
def explicitDataTV (b : Y) (α : ℝ) (z : WithLp 2 (Y × DualFieldSpace m n)) : EReal :=
  ((halfNormSqSub b z.fst + Optimization.weightedGroupL21 α z.snd : ℝ) : EReal)
theorem explicitDataTV_def (b : Y) (α : ℝ) (z : WithLp 2 (Y × DualFieldSpace m n)) :
    explicitDataTV b α z =
      ((halfNormSqSub b z.fst + Optimization.weightedGroupL21 α z.snd : ℝ) : EReal) := rfl
/-- Properness of `explicitDataTV b α`. -/
theorem isProper_explicitDataTV (b : Y) (α : ℝ) :
    TauCeti.IsProper (explicitDataTV (m := m) (n := n) b α) := TauCeti.isProper_coe _
/-- Lower semicontinuity of `explicitDataTV b α`. -/
theorem lowerSemicontinuous_explicitDataTV (b : Y) (α : ℝ) :
    LowerSemicontinuous (explicitDataTV (m := m) (n := n) b α) := by
  have h1 : Continuous fun z : WithLp 2 (Y × DualFieldSpace m n) ↦ halfNormSqSub b z.fst := by
    have hf := (WithLp.prod_continuous_ofLp 2 Y (DualFieldSpace m n)).fst
    rw [show (fun z : WithLp 2 (Y × DualFieldSpace m n) ↦ halfNormSqSub b z.fst) =
        fun z ↦ (1 / 2 : ℝ) * ‖z.fst - b‖ ^ 2 from funext fun z ↦ halfNormSqSub_def b z.fst]
    fun_prop
  exact (continuous_coe_real_ereal.comp (h1.add ((Optimization.continuous_weightedGroupL21 α).comp
    (WithLp.prod_continuous_ofLp 2 Y (DualFieldSpace m n)).snd))).lowerSemicontinuous
/-- Epigraph convexity of `explicitDataTV b α` for `0 ≤ α`. -/
theorem convex_epigraph_explicitDataTV [InnerProductSpace ℝ Y] (b : Y) {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {q : WithLp 2 (Y × DualFieldSpace m n) × ℝ | explicitDataTV b α q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a c ha hc hac
  simp only [mem_ofPred_eq, explicitDataTV_def, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, WithLp.add_fst, WithLp.smul_fst,
    WithLp.add_snd, WithLp.smul_snd] at hq₁ hq₂ ⊢
  have h1 := convex_epigraph_halfNormSqSub b (x := (q₁.1.fst, halfNormSqSub b q₁.1.fst))
    (y := (q₂.1.fst, halfNormSqSub b q₂.1.fst)) (EReal.coe_le_coe_iff.2 le_rfl)
    (EReal.coe_le_coe_iff.2 le_rfl) ha hc hac
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff] at h1
  have h2 := (Optimization.convexOn_weightedGroupL21 (H := fun _ : Fin m × Fin n ↦
    EuclideanSpace ℝ (Fin 2)) hα).2 (Set.mem_univ q₁.1.snd) (Set.mem_univ q₂.1.snd) ha hc hac
  simp only [smul_eq_mul] at h2; nlinarith
/-- **Closed-form Fenchel conjugate of `explicitDataTV`.** -/
theorem fenchelConjugate_explicitDataTV [InnerProductSpace ℝ Y] (b : Y) {α : ℝ} (hα : 0 ≤ α)
    (y : WithLp 2 (Y × DualFieldSpace m n)) :
    TauCeti.fenchelConjugate (innerₗ (WithLp 2 (Y × DualFieldSpace m n)))
        (explicitDataTV b α) y = ((1 / 2 * ‖y.fst‖ ^ 2 + ⟪b, y.fst⟫ : ℝ) : EReal) +
      TauCeti.erealIndicator (dualBall m n α) y.snd := by
  rw [show explicitDataTV (m := m) (n := n) b α = fun z ↦ (halfNormSqSub b z.fst : EReal) +
      (Optimization.weightedGroupL21 α z.snd : EReal) by ext z; simp [explicitDataTV_def,
      EReal.coe_add], fenchelConjugate_prod_add (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _), fenchelConjugate_halfNormSqSub,
    fenchelConjugate_weightedGroupL21_eq_erealIndicator hα]
/-- **Closed-form dual proximal operator of `explicitDataTV`.** -/
theorem proximalMap_fenchelConjugate_explicitDataTV [InnerProductSpace ℝ Y] (b : Y) {α : ℝ}
    (hα : 0 ≤ α) {τ : ℝ≥0} (hτ : 0 < τ) (y : WithLp 2 (Y × DualFieldSpace m n)) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ (WithLp 2 (Y × DualFieldSpace m n)))
        (explicitDataTV b α)) τ y =
      WithLp.toLp 2 ((1 + (τ : ℝ))⁻¹ • (y.fst - (τ : ℝ) • b), projL2InfBall α y.snd) := by
  let φ := TauCeti.fenchelConjugate (innerₗ (WithLp 2 (Y × DualFieldSpace m n)))
    (explicitDataTV b α)
  let p : WithLp 2 (Y × DualFieldSpace m n) :=
    WithLp.toLp 2 ((1 + (τ : ℝ))⁻¹ • (y.fst - (τ : ℝ) • b), projL2InfBall α y.snd)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_iff.2 ⟨fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ (WithLp 2 (Y × DualFieldSpace m n)))
      (f := explicitDataTV b α) (x := 0) (EReal.coe_ne_top _) z, 0, by
    rw [show φ 0 = _ from fenchelConjugate_explicitDataTV b hα 0]
    simp [TauCeti.erealIndicator_of_mem (zero_mem_dualBall hα)]⟩
  have hres1 := TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.1
    (mem_moreauYosidaResolvent_quadLinear (b := b) hτ y.fst)
  have hres2 : IsMinOn (fun x ↦ TauCeti.erealIndicator (dualBall m n α) x +
      ((edist y.snd x ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)) Set.univ (projL2InfBall α y.snd) := by
    rw [← TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      ← proximalMap_erealIndicator_dualBall_eq_projL2InfBall hα hτ y.snd]
    exact TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_erealIndicator_dualBall hα)
      (convex_epigraph_erealIndicator_dualBall m n α)
      (lowerSemicontinuous_erealIndicator_dualBall m n α) hτ y.snd
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent φ τ y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    have hsplit (w : WithLp 2 (Y × DualFieldSpace m n)) :
        φ w + ((edist y w ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = (((1 / 2 * ‖w.fst‖ ^ 2 +
            ⟪b, w.fst⟫ : ℝ) : EReal) + (edist y.fst w.fst ^ 2 / (2 * τ) : ℝ≥0∞)) +
          (TauCeti.erealIndicator (dualBall m n α) w.snd + (edist y.snd w.snd ^ 2 / (2 * τ) :
            ℝ≥0∞)) := by
      rw [show φ w = _ from fenchelConjugate_explicitDataTV b hα w,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm, dist_eq_norm,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
        show (((‖y.fst - w.fst‖ ^ 2 + ‖y.snd - w.snd‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal) =
          ((‖y.fst - w.fst‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + ((‖y.snd - w.snd‖ ^ 2 /
            (2 * (τ : ℝ)) : ℝ) : EReal) from by rw [← EReal.coe_add]; congr 1; ring]; ac_rfl
    rw [hsplit p, hsplit z]; exact add_le_add (isMinOn_univ_iff.1 hres1 z.fst)
      (isMinOn_univ_iff.1 hres2 z.snd)
  exact TauCeti.subsingleton_moreauYosidaResolvent hφ_prop (TauCeti.convex_epigraph_fenchelConjugate
    (innerₗ (WithLp 2 (Y × DualFieldSpace m n))) (explicitDataTV b α)) hτ y
    (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_mem⟩) hp_mem
end ExplicitBlockTV

/-- Nonnegative orthant `{u : ImageSpace m n | ∀ p, 0 ≤ u p}`. -/
def nonnegOrthant (m n : ℕ) : Set (ImageSpace m n) := {u | ∀ p, 0 ≤ u p}
@[simp, grind =] theorem mem_nonnegOrthant_iff {m n : ℕ} {u : ImageSpace m n} :
    u ∈ nonnegOrthant m n ↔ ∀ p, 0 ≤ u p := Iff.rfl
/-- Convexity of `nonnegOrthant m n`. -/
theorem convex_nonnegOrthant (m n : ℕ) : Convex ℝ (nonnegOrthant m n) :=
  fun _ hu _ hv a b ha hb _ p ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu p)) (mul_nonneg hb (hv p))
/-- Closedness of `nonnegOrthant m n`. -/
theorem isClosed_nonnegOrthant (m n : ℕ) : IsClosed (nonnegOrthant m n) := by
  rw [show nonnegOrthant m n = ⋂ p : Fin m × Fin n, (fun u : ImageSpace m n ↦ u p) ⁻¹' Ici 0
    from by ext u; simp]
  exact isClosed_iInter fun p ↦ isClosed_Ici.preimage ((continuous_apply p).comp
    (PiLp.continuous_ofLp 2 _))
/-- Properness of `ι_{nonnegOrthant m n}`. -/
theorem isProper_erealIndicator_nonnegOrthant (m n : ℕ) :
    TauCeti.IsProper (TauCeti.erealIndicator (nonnegOrthant m n)) :=
  TauCeti.isProper_erealIndicator_iff.2 ⟨0, fun _ ↦ le_rfl⟩
/-- Epigraph convexity of `ι_{nonnegOrthant m n}`. -/
theorem convex_epigraph_erealIndicator_nonnegOrthant (m n : ℕ) :
    Convex ℝ {p : ImageSpace m n × ℝ | TauCeti.erealIndicator (nonnegOrthant m n) p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_nonnegOrthant m n)
/-- Lower semicontinuity of `ι_{nonnegOrthant m n}`. -/
theorem lowerSemicontinuous_erealIndicator_nonnegOrthant (m n : ℕ) :
    LowerSemicontinuous (TauCeti.erealIndicator (nonnegOrthant m n)) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.2 (isClosed_nonnegOrthant m n)
/-- Pixelwise positive-part projection `posPartImage u p = max (u p) 0` onto `nonnegOrthant m n`.
-/
def posPartImage {m n : ℕ} (u : ImageSpace m n) : ImageSpace m n :=
  WithLp.toLp 2 (fun p ↦ max (u p) 0)
@[simp, grind =] theorem posPartImage_apply {m n : ℕ} (u : ImageSpace m n) (p : Fin m × Fin n) :
    posPartImage u p = max (u p) 0 := rfl
/-- **Proximal operator of the non-negativity indicator.** -/
theorem proximalMap_erealIndicator_nonnegOrthant_eq_posPartImage {m n : ℕ} {τ : ℝ≥0}
    (hτ : 0 < τ) (u : ImageSpace m n) :
    TauCeti.proximalMap (TauCeti.erealIndicator (nonnegOrthant m n)) τ u = posPartImage u := by
  refine (proximalMap_erealIndicator_iff_inner_nonpos ⟨0, fun _ ↦ le_rfl⟩
    (isClosed_nonnegOrthant m n) (convex_nonnegOrthant m n) hτ u (posPartImage u)).2
    ⟨fun p ↦ le_max_right _ _, fun w hw ↦ ?_⟩
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply, posPartImage_apply]
  rcases le_total 0 (u p) with hup | hup
  · simp [max_eq_left hup]
  · rw [max_eq_right hup, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hw p) hup
/-- **Exact equivalence of implicit and explicit `ℓ²`-TV PDHG objectives.** -/
theorem pdObj_implicit_eq_explicit {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ) (gConstraint : ImageSpace m n → EReal)
    (u : ImageSpace m n) : pdObj A (fun z ↦ (halfNormSqSub b z : EReal))
      (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + gConstraint v) u =
      pdObj (explicitBlockOp A) (explicitDataTV b α) gConstraint u := by
  have htv : α * isoTV m n u = Optimization.weightedGroupL21 α (gradNeumann m n u) := by
    rw [isoTV_def, Optimization.weightedGroupL21_def, Optimization.weightedGroupL21_def, one_mul]
  rw [pdObj_def, pdObj_def, explicitBlockOp_apply, explicitDataTV_def, WithLp.toLp_fst,
    WithLp.toLp_snd, ← htv, EReal.coe_add, add_assoc]
end ExplicitTVFormulation

/-! ### 6. Concrete `3 × 3` nontrivial $\ell^2$-TV PDHG / PDHGSkip-1 / PDHGSkip-2 witness -/

section ConcreteWitness3x3
/-- Concrete `3 × 3` tomographic row-sum forward operator. -/
def tomoRowSumOp : ImageSpace 3 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, u (i, j))
      map_add' := fun u v ↦ by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext i; simp [Finset.mul_sum] }
@[simp, grind =] theorem tomoRowSumOp_apply (u : ImageSpace 3 3) (i : Fin 3) :
    tomoRowSumOp u i = ∑ j : Fin 3, u (i, j) := rfl
@[simp, grind =] theorem tomoRowSumOp_adjoint_apply (v : EuclideanSpace ℝ (Fin 3))
    (p : Fin 3 × Fin 3) : tomoRowSumOp.adjoint v p = v p.1 := by
  rw [show tomoRowSumOp.adjoint v = WithLp.toLp 2 (fun q : Fin 3 × Fin 3 ↦ v q.1) from
    (ext_inner_left ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [tomoRowSumOp_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum])]
/-- Nonvanishing of `tomoRowSumOp`. -/
theorem tomoRowSumOp_ne_zero : tomoRowSumOp ≠ 0 := fun h ↦ by
  have h0 : tomoRowSumOp (constImage 3 3 1) 0 = 0 := by rw [h]; rfl
  norm_num [tomoRowSumOp_apply] at h0
/-- Squared operator-norm bound `‖tomoRowSumOp‖ ^ 2 ≤ 3`. -/
theorem norm_tomoRowSumOp_sq_le : ‖tomoRowSumOp‖ ^ 2 ≤ 3 := by
  have hop := ContinuousLinearMap.opNorm_le_bound tomoRowSumOp (Real.sqrt_nonneg 3) fun u ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg u))).1 <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [tomoRowSumOp_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u (i, 0) - u (i, 1)), sq_nonneg (u (i, 1) - u (i, 2)),
        sq_nonneg (u (i, 0) - u (i, 2))]
  simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using pow_le_pow_left₀ (norm_nonneg _) hop 2
/-- Non-constant positive `3 × 3` witness image (`2` on row `0`, `1` on rows `1, 2`). -/
def witnessImage3x3 : ImageSpace 3 3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ if p.1 = 0 then 2 else 1)
/-- Concrete nonzero dual variable `(y₁*, y₂*)` matching `witnessImage3x3`. -/
def witnessDualY3x3 : WithLp 2 (EuclideanSpace ℝ (Fin 3) × DualFieldSpace 3 3) :=
  WithLp.toLp 2 (WithLp.toLp 2 ![-1, 1, 0], gradNeumann 3 3 witnessImage3x3)
/-- Concrete nonzero measurement vector `b = tomoRowSumOp witnessImage3x3 - y₁*`. -/
def witnessMeasurement3 : EuclideanSpace ℝ (Fin 3) :=
  tomoRowSumOp witnessImage3x3 - witnessDualY3x3.fst
/-- **Concrete `3 × 3` nontrivial `ℓ²`-TV PDHG / PDHGSkip-1 / PDHGSkip-2 witness.** -/
theorem exists_nontrivial_ell2TV_pdhg_witness :
    let K := explicitBlockOp tomoRowSumOp
    let f := explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
    let g := TauCeti.erealIndicator (nonnegOrthant 3 3)
    let σ : ℝ := 1 / 4; let τ : ℝ := 1 / 3
    tomoRowSumOp ≠ 0 ∧ 0 < (1 : ℝ) ∧ 0 < σ ∧ 0 < τ ∧ σ * τ * ‖K‖ ^ 2 < 1 ∧
      σ * τ * ‖tomoRowSumOp.prod (gradNeumann 3 3)‖ ^ 2 < 1 ∧ witnessImage3x3 ∈ nonnegOrthant 3 3 ∧
      gradNeumann 3 3 witnessImage3x3 ≠ 0 ∧ witnessDualY3x3.fst ≠ 0 ∧ witnessDualY3x3.snd ≠ 0 ∧
      witnessMeasurement3 ≠ 0 ∧ IsLinearPrimalDualSaddle K f g witnessImage3x3 witnessDualY3x3 ∧
      IsMinOn (pdObj K f g) Set.univ witnessImage3x3 ∧ IsMinOn (pdObj tomoRowSumOp
        (fun z ↦ (halfNormSqSub witnessMeasurement3 z : EReal)) (fun v ↦ ((1 * isoTV 3 3 v : ℝ) :
        EReal) + g v)) Set.univ witnessImage3x3 ∧ pdhgIter K f g σ τ 0 0 1 ≠ (0, 0) ∧
      (∃ xHat yHat, IsLinearPrimalDualSaddle K f g xHat yHat ∧
        Tendsto (pdhgIter K f g σ τ 0 0) atTop (𝓝 (xHat, yHat))) ∧
      (∃ (Ω₁ : Type) (mΩ₁ : MeasurableSpace Ω₁) (μ₁ : @Measure Ω₁ mΩ₁),
        @IsProbabilityMeasure Ω₁ mΩ₁ μ₁ ∧ ∃ R₁ : @PDHGSkip1Trajectory _ _ _ _ _ _ _ _ Ω₁ mΩ₁ K
        f g σ τ 1 (1 / 2) μ₁, R₁.x₀ = 0 ∧ R₁.y₀ = 0 ∧ (∃ s₁ s₂, R₁.θ 0 s₁ ≠ R₁.θ 0 s₂)) ∧
      (∃ (Ω₂ : Type) (mΩ₂ : MeasurableSpace Ω₂) (μ₂ : @Measure Ω₂ mΩ₂),
        @IsProbabilityMeasure Ω₂ mΩ₂ μ₂ ∧ ∃ R₂ : @PDHGSkip2Trajectory _ _ _ _ _ _ _ _ Ω₂ mΩ₂ K
        f g σ τ (1 / 2) μ₂, R₂.x₀ = 0 ∧ R₂.y₀ = 0 ∧ R₂.h₀ = 0 ∧
        (∃ s₁ s₂, R₂.θ 0 s₁ ≠ R₂.θ 0 s₂)) ∧
      literalPdhgSkip2Step0 K f g σ τ 1 true 0 (WithLp.toLp 2 (WithLp.toLp 2 ![-4, 0, 0], 0)) 0 ≠
        pdhgStep K f g σ τ (0, WithLp.toLp 2 (WithLp.toLp 2 ![-4, 0, 0], 0)) := by
  dsimp only; set K := explicitBlockOp tomoRowSumOp
  set f := explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
  set g := TauCeti.erealIndicator (nonnegOrthant 3 3); let σ : ℝ := 1 / 4; let τ : ℝ := 1 / 3
  have hstep_K : σ * τ * ‖K‖ ^ 2 < 1 := by
    have hK : ‖K‖ ^ 2 ≤ 11 := by linarith [norm_explicitBlockOp_sq_le tomoRowSumOp,
      norm_tomoRowSumOp_sq_le]
    have hm := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ σ * τ)
    dsimp only [σ, τ] at hm ⊢; linarith
  have hstep_prod : σ * τ * ‖tomoRowSumOp.prod (gradNeumann 3 3)‖ ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_prod_gradNeumann_le_norm_explicitBlockOp tomoRowSumOp) 2)
      (by norm_num)).trans_lt hstep_K
  have hgv : ∀ i j : Fin 3, gradNeumann 3 3 witnessImage3x3 (i, j) = if i = 0 then WithLp.toLp 2
      ![-1, 0] else 0 := fun i j ↦ by ext k; fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gradNeumann_apply_dy, gradNeumann_apply_dx, witnessImage3x3] <;> norm_num
  have hu_nn : witnessImage3x3 ∈ nonnegOrthant 3 3 := fun p ↦ by
    simp only [witnessImage3x3, WithLp.ofLp_toLp]; split_ifs <;> norm_num
  have hg_ne : gradNeumann 3 3 witnessImage3x3 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun q : DualFieldSpace 3 3 ↦ q (0, 0) 0) h; simp [hgv] at h00
  have hdiv : divNeumann 3 3 witnessDualY3x3.snd = tomoRowSumOp.adjoint witnessDualY3x3.fst := by
    ext ⟨i, j⟩; simp only [witnessDualY3x3, WithLp.toLp_snd, WithLp.toLp_fst, divNeumann_apply,
      tomoRowSumOp_adjoint_apply, hgv]; fin_cases i <;> fin_cases j <;> norm_num
  have hKadj : K.adjoint witnessDualY3x3 = 0 := ext_inner_left ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]; dsimp only [K]
    rw [explicitBlockOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp]; change ⟪tomoRowSumOp u,
      witnessDualY3x3.fst⟫ + ⟪gradNeumann 3 3 u, witnessDualY3x3.snd⟫ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right tomoRowSumOp,
      inner_gradNeumann_eq_neg_inner_divNeumann, hdiv, add_neg_cancel]
  have hsad_g : -(K.adjoint witnessDualY3x3) ∈ TauCeti.subdifferential (innerₗ (ImageSpace 3 3))
      g witnessImage3x3 := by
    rw [hKadj, neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ _)
      (isProper_erealIndicator_nonnegOrthant 3 3)]
    intro z; rw [TauCeti.erealIndicator_of_mem hu_nn]; exact TauCeti.erealIndicator_nonneg _ _
  have hsad_f : witnessDualY3x3 ∈ TauCeti.subdifferential (innerₗ (WithLp 2 (EuclideanSpace ℝ
      (Fin 3) × DualFieldSpace 3 3))) f (K witnessImage3x3) := by
    dsimp only [f]; rw [show explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1 = fun z ↦
      ((halfNormSqSub witnessMeasurement3 z.fst + Optimization.weightedGroupL21 1 z.snd : ℝ) :
        EReal) from funext (explicitDataTV_def _ _), TauCeti.mem_subdifferential_coe_iff]
    intro z; simp only [innerₗ_apply_apply, K, explicitBlockOp_apply, halfNormSqSub_def]
    have hq1 : 1 / 2 * ‖tomoRowSumOp witnessImage3x3 - witnessMeasurement3‖ ^ 2 +
        ⟪z.fst - tomoRowSumOp witnessImage3x3, witnessDualY3x3.fst⟫ ≤
        1 / 2 * ‖z.fst - witnessMeasurement3‖ ^ 2 := by
      have hm : tomoRowSumOp witnessImage3x3 - witnessMeasurement3 = witnessDualY3x3.fst := by
        simp [witnessMeasurement3]
      rw [show z.fst - witnessMeasurement3 = (z.fst - tomoRowSumOp witnessImage3x3) +
        witnessDualY3x3.fst by rw [← hm]; abel, hm, norm_add_sq_real]
      linarith [show 0 ≤ 1 / 2 * ‖z.fst - tomoRowSumOp witnessImage3x3‖ ^ 2 by positivity]
    have hq2s : witnessDualY3x3.snd ∈ TauCeti.subdifferential (innerₗ (DualFieldSpace 3 3))
        (fun w ↦ (Optimization.weightedGroupL21 1 w : EReal)) (gradNeumann 3 3 witnessImage3x3) :=
      by rw [Optimization.mem_subdifferential_weightedGroupL21_iff zero_le_one]
         refine ⟨fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j⟩ hp ↦ ?_⟩
         · simp only [witnessDualY3x3, WithLp.toLp_snd, hgv, EuclideanSpace.norm_eq,
             Fin.sum_univ_two]; split_ifs <;> norm_num
         · rcases eq_or_ne i 0 with rfl | hi
           · simp [witnessDualY3x3, show ‖gradNeumann 3 3 witnessImage3x3 (0, j)‖ = 1 by
               simp [hgv, EuclideanSpace.norm_eq, Fin.sum_univ_two]]
           · exact absurd (by simp [hgv, hi]) hp
    have hq2 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (DualFieldSpace 3 3))
      (Optimization.weightedGroupL21 1)).1 hq2s z.snd
    have hinner : ⟪z - WithLp.toLp 2 (tomoRowSumOp witnessImage3x3, gradNeumann 3 3
        witnessImage3x3), witnessDualY3x3⟫ = ⟪z.fst - tomoRowSumOp witnessImage3x3,
        witnessDualY3x3.fst⟫ + ⟪z.snd - gradNeumann 3 3 witnessImage3x3, witnessDualY3x3.snd⟫ := by
      rw [WithLp.prod_inner_apply]; rfl
    simp only [innerₗ_apply_apply] at hq2; rw [hinner, WithLp.toLp_fst, WithLp.toLp_snd]; linarith
  have hfp := isProper_explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
  have hfc := convex_epigraph_explicitDataTV (m := 3) (n := 3) witnessMeasurement3 zero_le_one
  have hfl := lowerSemicontinuous_explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
  have hgp := isProper_erealIndicator_nonnegOrthant 3 3
  have hsad : IsLinearPrimalDualSaddle K f g witnessImage3x3 witnessDualY3x3 :=
    (isLinearPrimalDualSaddle_iff_mem_subdifferential hfp hfc hfl).2 ⟨hsad_g, hsad_f⟩
  have hmin : IsMinOn (pdObj K f g) Set.univ witnessImage3x3 := hsad.isMinOn_primal hfp hfc hfl hgp
  have hstep1 : pdhgIter K f g σ τ 0 0 1 ≠ (0, 0) := fun h ↦ by
    have hy := congrArg Prod.snd h; rw [pdhgIter_succ, pdhgIter_zero, pdhgStep_snd, pdhgStep_fst]
      at hy; dsimp only [Prod.fst_zero, Prod.snd_zero] at hy; simp_rw [map_zero, smul_zero,
      sub_zero] at hy; rw [proximalMap_erealIndicator_nonnegOrthant_eq_posPartImage
      (Real.toNNReal_pos.2 (by norm_num)), show posPartImage (0 : ImageSpace 3 3) = 0 from by
      ext p; simp, smul_zero, map_zero, smul_zero, zero_add,
      proximalMap_fenchelConjugate_explicitDataTV witnessMeasurement3 zero_le_one
      (Real.toNNReal_pos.2 (by norm_num))] at hy
    have hy0 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × DualFieldSpace 3 3) ↦
      z.fst 0) hy; norm_num [Real.coe_toNNReal, witnessMeasurement3, witnessDualY3x3,
      tomoRowSumOp_apply, Fin.sum_univ_three, witnessImage3x3, τ] at hy0
  have hlit : literalPdhgSkip2Step0 K f g σ τ 1 true 0 (WithLp.toLp 2 (WithLp.toLp 2 ![-4, 0, 0],
      0)) 0 ≠ pdhgStep K f g σ τ (0, WithLp.toLp 2 (WithLp.toLp 2 ![-4, 0, 0], 0)) := by
    intro h; have h2 := congrArg (fun p ↦ p.2.fst 0) h
    dsimp only [literalPdhgSkip2Step0, pdhgStep] at h2
    have hprox0 : TauCeti.proximalMap g (Real.toNNReal σ) (0 - σ • K.adjoint (WithLp.toLp 2
        (WithLp.toLp 2 ![-4, 0, 0], 0))) = WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ if p.1 = 0 then
        (1 : ℝ) else 0) := by
      rw [show K.adjoint (WithLp.toLp 2 (WithLp.toLp 2 ![-4, 0, 0], 0)) = WithLp.toLp 2 (fun p :
          Fin 3 × Fin 3 ↦ if p.1 = 0 then -4 else 0) from (ext_inner_left ℝ fun u ↦ by
          rw [ContinuousLinearMap.adjoint_inner_right]; dsimp only [K]; rw [explicitBlockOp_apply,
            WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]; simp [PiLp.inner_apply,
            Fintype.sum_prod_type, Fin.sum_univ_three, tomoRowSumOp_apply]; ring),
        proximalMap_erealIndicator_nonnegOrthant_eq_posPartImage
          (Real.toNNReal_pos.2 (by norm_num))]
      ext ⟨i, j⟩; simp only [posPartImage_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, σ]; fin_cases i <;> norm_num
    rw [hprox0, proximalMap_fenchelConjugate_explicitDataTV witnessMeasurement3 zero_le_one
        (Real.toNNReal_pos.2 (by norm_num)), proximalMap_fenchelConjugate_explicitDataTV
        witnessMeasurement3 zero_le_one (Real.toNNReal_pos.2 (by norm_num))] at h2
    have hτ' : ((Real.toNNReal τ : ℝ≥0) : ℝ) = 1 / 3 := by rw [Real.coe_toNNReal τ (by norm_num)]
    simp only [K, explicitBlockOp_apply, WithLp.toLp_fst, WithLp.add_fst, WithLp.smul_fst, map_zero,
      smul_zero, add_zero, sub_zero, hτ', witnessMeasurement3, witnessDualY3x3, witnessImage3x3]
      at h2
    norm_num [tomoRowSumOp_apply, Fin.sum_univ_three] at h2
  obtain ⟨Ω₁, mΩ₁, μ₁, hprob₁, R₁, hx₁, hy₁, hc₁⟩ := exists_pdhgSkip1Trajectory K f g
    (by norm_num : 0 < σ) (by norm_num : 0 < τ) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) 0 0
  obtain ⟨Ω₂, mΩ₂, μ₂, hprob₂, R₂, hx₂, hy₂, hh₂, hc₂⟩ := exists_pdhgSkip2Trajectory K f g
    (by norm_num : 0 < σ) (by norm_num : 0 < τ) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) 0 0 0
  refine ⟨tomoRowSumOp_ne_zero, zero_lt_one, by norm_num, by norm_num, hstep_K, hstep_prod, hu_nn,
    hg_ne, fun h ↦ by have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h; norm_num
      [witnessDualY3x3] at h0, by simpa [witnessDualY3x3] using hg_ne, fun h ↦ by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h; norm_num
        [witnessMeasurement3, witnessDualY3x3, tomoRowSumOp_apply, Fin.sum_univ_three,
        witnessImage3x3] at h0, hsad, hmin, fun v hv ↦ by
      change pdObj tomoRowSumOp _ (fun v ↦ ((1 * isoTV 3 3 v : ℝ) : EReal) + g v) witnessImage3x3 ≤
        pdObj tomoRowSumOp _ (fun v ↦ ((1 * isoTV 3 3 v : ℝ) : EReal) + g v) v
      rw [pdObj_implicit_eq_explicit, pdObj_implicit_eq_explicit]; exact hmin hv, hstep1,
    tendsto_pdhgIter hfp hfc hfl hgp (convex_epigraph_erealIndicator_nonnegOrthant 3 3)
      (lowerSemicontinuous_erealIndicator_nonnegOrthant 3 3) (by norm_num : 0 < σ)
      (by norm_num : 0 < τ) hstep_K ⟨_, _, hsad⟩ 0 0, ⟨Ω₁, mΩ₁, μ₁, hprob₁, R₁, hx₁, hy₁, hc₁ rfl⟩,
    ⟨Ω₂, mΩ₂, μ₂, hprob₂, R₂, hx₂, hy₂, hh₂, hc₂ rfl⟩, hlit⟩
end ConcreteWitness3x3

end ImagingInverse
end
