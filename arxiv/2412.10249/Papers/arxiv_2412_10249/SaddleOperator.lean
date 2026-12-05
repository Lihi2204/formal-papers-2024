module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.SaddleReformulation
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Joint Product-Space Saddle Operators, Existence, and Trajectory Equivalence

This module formalizes the joint Hilbert product space `WithLp 2 (X × Y)`, the separable penalty
`h(z) = g̃(x̃) + f̃^*(ỹ)`, the skew-adjoint block saddle operator `B`, its correlation operators
`B̄` and `B̄_p`, existence and uniqueness of saddle points via Banach fixed-point contraction, and
the trajectory-level equivalence between primal-dual normalized SAGA and its single-variable
joint formulation (`Sec3_Convergence_Analysis.tex`, Section 3.4) from `arXiv:2412.10249v1`.

## Main declarations

* `jointPenalty`, `isProper_jointPenalty`, `lowerSemicontinuous_jointPenalty`,
  `convex_epigraph_jointPenalty`, `isStronglyConvex_jointPenalty`,
  `mem_subdifferential_jointPenalty_iff`, `proximalMap_jointPenalty`: separable joint objective
  and componentwise proximal splitting on `WithLp 2 (X × Y)`.
* `saddleBlockOp`, `norm_saddleBlockOp`, `adjoint_saddleBlockOp`, `inner_saddleBlockOp_self`:
  skew-adjoint block operator `B` with `‖B‖ = ‖A‖` and `⟪z, B z⟫ = 0`.
* `saddleCorrOp`, `norm_saddleCorrOp_sq_eq_sSup`, `saddleWeightedCorrOp`,
  `norm_saddleBlockOp_sum_const`, `norm_saddleCorrOp_const`,
  `norm_saddleWeightedCorrOp_const_uniform`: correlation operators `B̄`, `B̄_p` and uniform
  constant-operator evaluations.
* `isSaddlePoint_iff_proximalMap_jointPenalty_eq`,
  `existsUnique_isSaddlePoint_of_isStronglyConvex_one`, `normalizedSaddlePoint`,
  `existsUnique_isSaddlePoint_of_isStronglyConvex`: proximal fixed-point characterization and
  existence/uniqueness of saddle points.
* `normalizedSagaStep`, `normalizedSagaTrajectory`, `normalizedSagaPrimalDualTrajectory`,
  `sagaPrimalDualJointEquiv`, `sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory`:
  joint-variable normalized SAGA iteration and exact trajectory conjugation with primal-dual
  normalized SAGA.

## Source correspondence

Read against `Sec3_Convergence_Analysis.tex` of `arXiv:2412.10249v1`:

* `\label{ch:convergence}`–Remark 3.2 (lines 122–192, 221–225): `jointPenalty`,
  `proximalMap_jointPenalty`, `saddleBlockOp`, `norm_saddleBlockOp`, `adjoint_saddleBlockOp`,
  `inner_saddleBlockOp_self`, `saddleCorrOp`, `norm_saddleCorrOp_sq_eq_sSup`,
  `saddleWeightedCorrOp`, `norm_saddleBlockOp_sum_const`,
  `norm_saddleWeightedCorrOp_const_uniform`, `norm_saddleCorrOp_const`,
  `isSaddlePoint_iff_proximalMap_jointPenalty_eq`,
  `existsUnique_isSaddlePoint_of_isStronglyConvex_one`, `normalizedSagaStep`,
  `normalizedSagaTrajectory`, `sagaPrimalDualJointEquiv_normalizedSagaPrimalDualStep`,
  `sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2412_10249

private lemma ereal_sub_coe_ne_bot {w : EReal} (hw : w ≠ ⊥) (s : ℝ) : w - (s : EReal) ≠ ⊥ := by
  induction w with
  | bot => exact absurd rfl hw
  | coe _ => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  | top => simp

private lemma ereal_coe_le_add_coe_iff (a s : ℝ) (w : EReal) :
    ((a + s : ℝ) : EReal) ≤ w + (s : EReal) ↔ (a : EReal) ≤ w := by
  induction w with
  | bot => simp
  | coe _ => rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, add_le_add_iff_right]
  | top => simp

/-! ### Joint product space and separable penalty -/

section JointPenaltyBasic

variable {X Y : Type*}

/-- Separable joint penalty `h(z) = g̃(z_1) + f̃^*(z_2)` on `WithLp 2 (X × Y)`. -/
def jointPenalty (gTilde : X → EReal) (fStarTilde : Y → EReal) (z : WithLp 2 (X × Y)) : EReal :=
  gTilde z.ofLp.1 + fStarTilde z.ofLp.2

@[simp, grind =] theorem jointPenalty_apply (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (z : WithLp 2 (X × Y)) :
    jointPenalty gTilde fStarTilde z = gTilde z.ofLp.1 + fStarTilde z.ofLp.2 := (rfl)

/-- `jointPenalty gTilde fStarTilde` is proper whenever both `gTilde` and `fStarTilde` are proper.
-/
theorem isProper_jointPenalty {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hf : TauCeti.IsProper fStarTilde) :
    TauCeti.IsProper (jointPenalty gTilde fStarTilde) := by
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top; obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  rw [TauCeti.isProper_iff]
  refine ⟨fun _ hbot ↦ ?_, WithLp.toLp 2 (x₀, y₀), EReal.add_ne_top hx₀ hy₀⟩
  exact (EReal.add_eq_bot_iff.1 hbot).elim (hg.ne_bot _) (hf.ne_bot _)

end JointPenaltyBasic

section JointPenalty

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- `jointPenalty gTilde fStarTilde` is lower semicontinuous whenever `gTilde` and `fStarTilde` are
lower semicontinuous. -/
theorem lowerSemicontinuous_jointPenalty {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : LowerSemicontinuous gTilde) (hf : LowerSemicontinuous fStarTilde) :
    LowerSemicontinuous (jointPenalty gTilde fStarTilde) := by
  have hg' := hg.comp (WithLp.fstL 2 ℝ X Y).continuous
  have hf' := hf.comp (WithLp.sndL 2 ℝ X Y).continuous
  exact lowerSemicontinuous_iff_le_liminf.2 fun z ↦
    (add_le_add (hg'.le_liminf z) (hf'.le_liminf z)).trans EReal.le_liminf_add

/-- `jointPenalty gTilde fStarTilde` has convex real epigraph when `gTilde` and `fStarTilde` avoid
`⊥` and have convex real epigraphs. -/
theorem convex_epigraph_jointPenalty {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg_bot : ∀ x, gTilde x ≠ ⊥) (hf_bot : ∀ y, fStarTilde y ≠ ⊥)
    (hg_conv : Convex ℝ {p : X × ℝ | gTilde p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : Y × ℝ | fStarTilde p.1 ≤ p.2}) :
    Convex ℝ {p : WithLp 2 (X × Y) × ℝ | jointPenalty gTilde fStarTilde p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, jointPenalty_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul] at hp₁ hp₂ ⊢
  have hx₁_top : gTilde p₁.1.ofLp.1 ≠ ⊤ := fun h ↦ by
    have h' := hp₁; rw [h, EReal.top_add_of_ne_bot (hf_bot _)] at h'
    exact not_top_lt (h'.trans_lt (EReal.coe_lt_top _))
  have hy₁_top : fStarTilde p₁.1.ofLp.2 ≠ ⊤ := fun h ↦ by
    have h' := hp₁; rw [h, EReal.add_top_of_ne_bot (hg_bot _)] at h'
    exact not_top_lt (h'.trans_lt (EReal.coe_lt_top _))
  have hx₂_top : gTilde p₂.1.ofLp.1 ≠ ⊤ := fun h ↦ by
    have h' := hp₂; rw [h, EReal.top_add_of_ne_bot (hf_bot _)] at h'
    exact not_top_lt (h'.trans_lt (EReal.coe_lt_top _))
  have hy₂_top : fStarTilde p₂.1.ofLp.2 ≠ ⊤ := fun h ↦ by
    have h' := hp₂; rw [h, EReal.add_top_of_ne_bot (hg_bot _)] at h'
    exact not_top_lt (h'.trans_lt (EReal.coe_lt_top _))
  rw [← EReal.coe_toReal hx₁_top (hg_bot _), ← EReal.coe_toReal hy₁_top (hf_bot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁
  rw [← EReal.coe_toReal hx₂_top (hg_bot _), ← EReal.coe_toReal hy₂_top (hf_bot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hg_conv hx₁_top hx₂_top ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hf_conv hy₁_top hy₂_top ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

private lemma ereal_add_sub_coe_add {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) (a b : ℝ) :
    (u + v) - ((a + b : ℝ) : EReal) = (u - (a : EReal)) + (v - (b : EReal)) := by
  induction u with
  | bot => exact absurd rfl hu
  | coe _ =>
    induction v with
    | bot => exact absurd rfl hv
    | coe _ => norm_cast; ring
    | top => simp [← EReal.coe_sub]
  | top =>
    rw [EReal.top_add_of_ne_bot hv, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (ereal_sub_coe_ne_bot hv b)]

/-- `jointPenalty gTilde fStarTilde` is `μ`-strongly convex whenever `gTilde` and `fStarTilde` avoid
`⊥` and are both `μ`-strongly convex. -/
theorem isStronglyConvex_jointPenalty {μ : ℝ} {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg_bot : ∀ x, gTilde x ≠ ⊥) (hf_bot : ∀ y, fStarTilde y ≠ ⊥)
    (hg_sc : IsStronglyConvex μ gTilde) (hf_sc : IsStronglyConvex μ fStarTilde) :
    IsStronglyConvex μ (jointPenalty gTilde fStarTilde) := by
  rw [isStronglyConvex_iff] at hg_sc hf_sc ⊢
  have hconv := convex_epigraph_jointPenalty
    (gTilde := fun x ↦ gTilde x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
    (fStarTilde := fun y ↦ fStarTilde y - ((μ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
    (fun x ↦ ereal_sub_coe_ne_bot (hg_bot x) _)
    (fun y ↦ ereal_sub_coe_ne_bot (hf_bot y) _) hg_sc hf_sc
  convert hconv using 1; ext p; simp only [Set.mem_ofPred_eq, jointPenalty_apply]
  rw [show μ / 2 * ‖p.1‖ ^ 2 = μ / 2 * ‖p.1.ofLp.1‖ ^ 2 + μ / 2 * ‖p.1.ofLp.2‖ ^ 2 by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd, mul_add],
    ereal_add_sub_coe_add (hg_bot _) (hf_bot _)]

/-- `jointPenalty gTilde fStarTilde` is `1`-strongly convex when `gTilde` and `fStarTilde` are
proper and `1`-strongly convex. -/
theorem isStronglyConvex_one_jointPenalty {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hf : TauCeti.IsProper fStarTilde)
    (hg_sc : IsStronglyConvex 1 gTilde) (hf_sc : IsStronglyConvex 1 fStarTilde) :
    IsStronglyConvex 1 (jointPenalty gTilde fStarTilde) :=
  isStronglyConvex_jointPenalty hg.ne_bot hf.ne_bot hg_sc hf_sc

/-- Componentwise splitting of the subdifferential of `jointPenalty gTilde fStarTilde` on
`WithLp 2 (X × Y)` when neither factor takes the value `⊥`. -/
theorem mem_subdifferential_jointPenalty_iff {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg_bot : ∀ x, gTilde x ≠ ⊥) (hf_bot : ∀ y, fStarTilde y ≠ ⊥) (z w : WithLp 2 (X × Y)) :
    w ∈ TauCeti.subdifferential (innerₗ (WithLp 2 (X × Y))) (jointPenalty gTilde fStarTilde) z ↔
      w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X) gTilde z.ofLp.1 ∧
        w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Y) fStarTilde z.ofLp.2 := by
  refine ⟨fun hw ↦ ?_, fun ⟨hw₁, hw₂⟩ ↦ ?_⟩
  · rw [TauCeti.mem_subdifferential_iff] at hw; rcases hw with ⟨_, hz_top, hle⟩
    have hzx_top : gTilde z.ofLp.1 ≠ ⊤ := fun h ↦
      hz_top (by rw [jointPenalty_apply, h, EReal.top_add_of_ne_bot (hf_bot _)])
    have hzy_top : fStarTilde z.ofLp.2 ≠ ⊤ := fun h ↦
      hz_top (by rw [jointPenalty_apply, h, EReal.add_top_of_ne_bot (hg_bot _)])
    refine ⟨(TauCeti.mem_subdifferential_iff (innerₗ X)).2 ⟨hg_bot _, hzx_top, fun x' ↦ ?_⟩,
      (TauCeti.mem_subdifferential_iff (innerₗ Y)).2 ⟨hf_bot _, hzy_top, fun y' ↦ ?_⟩⟩
    · have hx' := hle (WithLp.toLp 2 (x', z.ofLp.2))
      simp only [jointPenalty_apply, innerₗ_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub,
        Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left, add_zero] at hx'
      rw [← EReal.coe_toReal hzx_top (hg_bot _), ← EReal.coe_toReal hzy_top (hf_bot _),
        ← EReal.coe_add, ← EReal.coe_add] at hx'
      rw [← EReal.coe_toReal hzx_top (hg_bot _), ← EReal.coe_add, innerₗ_apply_apply,
        ← ereal_coe_le_add_coe_iff _ (fStarTilde z.ofLp.2).toReal]
      exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hx'
    · have hy' := hle (WithLp.toLp 2 (z.ofLp.1, y'))
      simp only [jointPenalty_apply, innerₗ_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub,
        Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left, zero_add] at hy'
      rw [← EReal.coe_toReal hzx_top (hg_bot _), ← EReal.coe_toReal hzy_top (hf_bot _),
        ← EReal.coe_add, ← EReal.coe_add, add_comm ((gTilde z.ofLp.1).toReal : EReal)] at hy'
      rw [← EReal.coe_toReal hzy_top (hf_bot _), ← EReal.coe_add, innerₗ_apply_apply,
        ← ereal_coe_le_add_coe_iff _ (gTilde z.ofLp.1).toReal]
      exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hy'
  · rw [TauCeti.mem_subdifferential_iff] at hw₁ hw₂ ⊢
    rcases hw₁ with ⟨hx_bot, hx_top, hle₁⟩; rcases hw₂ with ⟨hy_bot, hy_top, hle₂⟩
    refine ⟨fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hx_bot hy_bot,
      EReal.add_ne_top hx_top hy_top, fun z' ↦ ?_⟩
    have h1 := hle₁ z'.ofLp.1; have h2 := hle₂ z'.ofLp.2
    rw [jointPenalty_apply, jointPenalty_apply, innerₗ_apply_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_toReal hy_top hy_bot]
    rw [← EReal.coe_toReal hx_top hx_bot, innerₗ_apply_apply] at h1
    rw [← EReal.coe_toReal hy_top hy_bot, innerₗ_apply_apply] at h2
    rw [show ((gTilde z.ofLp.1).toReal : EReal) + ((fStarTilde z.ofLp.2).toReal : EReal) +
        ((⟪z'.ofLp.1 - z.ofLp.1, w.ofLp.1⟫ + ⟪z'.ofLp.2 - z.ofLp.2, w.ofLp.2⟫ : ℝ) : EReal) =
        (((gTilde z.ofLp.1).toReal : EReal) + (⟪z'.ofLp.1 - z.ofLp.1, w.ofLp.1⟫ : EReal)) +
        (((fStarTilde z.ofLp.2).toReal : EReal) + (⟪z'.ofLp.2 - z.ofLp.2, w.ofLp.2⟫ : EReal))
      by norm_cast; ring]
    exact add_le_add h1 h2

/-- Componentwise proximal splitting of `jointPenalty gTilde fStarTilde` on complete real Hilbert
spaces `X` and `Y`. -/
theorem proximalMap_jointPenalty [CompleteSpace X] [CompleteSpace Y]
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_conv : Convex ℝ {p : X × ℝ | gTilde p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_conv : Convex ℝ {p : Y × ℝ | fStarTilde p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous fStarTilde) {σ : ℝ≥0} (hσ : 0 < σ) (z : WithLp 2 (X × Y)) :
    TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ z =
      WithLp.toLp 2 (TauCeti.proximalMap gTilde σ z.ofLp.1,
        TauCeti.proximalMap fStarTilde σ z.ofLp.2) := by
  have hj_prop := isProper_jointPenalty hg hf
  have hj_conv := convex_epigraph_jointPenalty hg.ne_bot hf.ne_bot hg_conv hf_conv
  have hj_lsc := lowerSemicontinuous_jointPenalty hg_lsc hf_lsc; symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hj_prop hj_conv hj_lsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hj_prop hj_conv hσ,
    mem_subdifferential_jointPenalty_iff hg.ne_bot hf.ne_bot]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub]
  exact ⟨TauCeti.smul_sub_proximalMap_mem_subdifferential hg hg_conv hg_lsc hσ z.ofLp.1,
    TauCeti.smul_sub_proximalMap_mem_subdifferential hf hf_conv hf_lsc hσ z.ofLp.2⟩

end JointPenalty

/-! ### Skew-adjoint block saddle operator and correlation operators -/

section SaddleOperators

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Skew-adjoint block saddle operator `B : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y)` mapping
`z = (x, y)` to `((A†) y, -(A x))`. -/
def saddleBlockOp (A : X →L[ℝ] Y) : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap ∘L
    (((A†) ∘L WithLp.sndL 2 ℝ X Y).prod (-(A ∘L WithLp.fstL 2 ℝ X Y)))

@[simp, grind =] theorem saddleBlockOp_apply (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    saddleBlockOp A z = WithLp.toLp 2 ((A†) z.ofLp.2, -(A z.ofLp.1)) := (rfl)

@[simp] theorem saddleBlockOp_zero : saddleBlockOp (0 : X →L[ℝ] Y) = 0 := by
  ext z; exact WithLp.ofLp_injective 2 (by simp)

@[simp] theorem saddleBlockOp_smul (c : ℝ) (A : X →L[ℝ] Y) :
    saddleBlockOp (c • A) = c • saddleBlockOp A := by
  ext z; exact WithLp.ofLp_injective 2 (by simp)

/-- Linearity of `saddleBlockOp` over finite sums: `B = ∑ i, B_i` when `A = ∑ i, A_i`. -/
theorem saddleBlockOp_sum {n : ℕ} (A : Fin n → X →L[ℝ] Y) :
    saddleBlockOp (∑ i : Fin n, A i) = ∑ i : Fin n, saddleBlockOp (A i) := by
  ext z; refine WithLp.ofLp_injective 2 ?_; ext <;> simp [Prod.fst_sum, Prod.snd_sum, map_sum]

/-- Squared `L²` norm of `saddleBlockOp A z`: `‖B z‖ ^ 2 = ‖(A†) z_2‖ ^ 2 + ‖A z_1‖ ^ 2`. -/
theorem norm_saddleBlockOp_apply_sq (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    ‖saddleBlockOp A z‖ ^ 2 = ‖(A†) z.ofLp.2‖ ^ 2 + ‖A z.ofLp.1‖ ^ 2 := by
  rw [saddleBlockOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]

/-- Operator norm identity `‖saddleBlockOp A‖ = ‖A‖` on arbitrary complete real Hilbert spaces. -/
@[simp] theorem norm_saddleBlockOp (A : X →L[ℝ] Y) : ‖saddleBlockOp A‖ = ‖A‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (saddleBlockOp A)) fun x ↦ ?_)
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖saddleBlockOp A z‖ ^ 2
        = ‖(A†) z.ofLp.2‖ ^ 2 + ‖A z.ofLp.1‖ ^ 2 := norm_saddleBlockOp_apply_sq A z
      _ ≤ (‖A†‖ * ‖z.ofLp.2‖) ^ 2 + (‖A‖ * ‖z.ofLp.1‖) ^ 2 := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm (A†) z.ofLp.2
          · exact ContinuousLinearMap.le_opNorm A z.ofLp.1
      _ = ‖A‖ ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
          rw [LinearIsometryEquiv.norm_map, WithLp.ofLp_fst, WithLp.ofLp_snd]; ring
      _ = (‖A‖ * ‖z‖) ^ 2 := by rw [← WithLp.prod_norm_sq_eq_of_L2]; ring
  · simpa [saddleBlockOp_apply] using
      ContinuousLinearMap.le_opNorm (saddleBlockOp A) (WithLp.toLp 2 (x, (0 : Y)))

/-- Skew-adjointness of `saddleBlockOp A`: `(saddleBlockOp A)† = -saddleBlockOp A`. -/
@[simp] theorem adjoint_saddleBlockOp (A : X →L[ℝ] Y) : (saddleBlockOp A)† = -saddleBlockOp A := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro z w
  rw [FunLike.coe_neg, Pi.neg_apply, saddleBlockOp_apply, saddleBlockOp_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.neg_fst, WithLp.neg_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, neg_neg, inner_neg_left, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]; ring

/-- Skew-symmetry quadratic form identity `⟪z, saddleBlockOp A z⟫ = 0`. -/
theorem inner_saddleBlockOp_self (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    ⟪z, saddleBlockOp A z⟫ = 0 := by
  simp only [saddleBlockOp_apply, WithLp.prod_inner_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (A z.ofLp.1) z.ofLp.2, add_neg_cancel]

/-- Orthogonal expansion `‖z - σ • B z‖ ^ 2 = ‖z‖ ^ 2 + σ ^ 2 * ‖B z‖ ^ 2`. -/
theorem norm_sub_smul_saddleBlockOp_sq (A : X →L[ℝ] Y) (σ : ℝ) (z : WithLp 2 (X × Y)) :
    ‖z - σ • saddleBlockOp A z‖ ^ 2 = ‖z‖ ^ 2 + σ ^ 2 * ‖saddleBlockOp A z‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, inner_saddleBlockOp_self, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Operator-norm upper bound `‖z - σ • B z‖ ^ 2 ≤ (1 + σ ^ 2 * ‖B‖ ^ 2) * ‖z‖ ^ 2`. -/
theorem norm_sub_smul_saddleBlockOp_sq_le (A : X →L[ℝ] Y) (σ : ℝ) (z : WithLp 2 (X × Y)) :
    ‖z - σ • saddleBlockOp A z‖ ^ 2 ≤ (1 + σ ^ 2 * ‖saddleBlockOp A‖ ^ 2) * ‖z‖ ^ 2 := by
  rw [norm_sub_smul_saddleBlockOp_sq, add_mul, one_mul, mul_assoc]; gcongr
  nlinarith [ContinuousLinearMap.le_opNorm (saddleBlockOp A) z, norm_nonneg (saddleBlockOp A z)]

/-- Unweighted stacked correlation operator `B̄` with components `(B̄ z)_i = B_i z`. -/
def saddleCorrOp {n : ℕ} (A : Fin n → X →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ WithLp 2 (X × Y)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ WithLp 2 (X × Y))).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.pi (fun i ↦ saddleBlockOp (A i))

@[simp, grind =] theorem saddleCorrOp_apply {n : ℕ} (A : Fin n → X →L[ℝ] Y) (z : WithLp 2 (X × Y))
    (i : Fin n) : saddleCorrOp A z i = saddleBlockOp (A i) z := (rfl)

/-- Squared `L²` norm of `saddleCorrOp A z`: `‖B̄ z‖ ^ 2 = ∑ i, ‖B_i z‖ ^ 2`. -/
theorem norm_saddleCorrOp_apply_sq {n : ℕ} (A : Fin n → X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    ‖saddleCorrOp A z‖ ^ 2 = ∑ i : Fin n, ‖saddleBlockOp (A i) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- Sum-of-squares upper bound `∑ i, ‖B_i z‖ ^ 2 ≤ ‖B̄‖ ^ 2 * ‖z‖ ^ 2`. -/
theorem sum_norm_saddleBlockOp_sq_le {n : ℕ} (A : Fin n → X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    ∑ i : Fin n, ‖saddleBlockOp (A i) z‖ ^ 2 ≤ ‖saddleCorrOp A‖ ^ 2 * ‖z‖ ^ 2 := by
  rw [← norm_saddleCorrOp_apply_sq]
  nlinarith [ContinuousLinearMap.le_opNorm (saddleCorrOp A) z, norm_nonneg (saddleCorrOp A z)]

/-- Variational characterization of `L̄ ^ 2 = ‖saddleCorrOp A‖ ^ 2` over `Metric.closedBall 0 1`. -/
theorem norm_saddleCorrOp_sq_eq_sSup {n : ℕ} (A : Fin n → X →L[ℝ] Y) :
    ‖saddleCorrOp A‖ ^ 2 =
      sSup ((fun z : WithLp 2 (X × Y) ↦ ∑ i : Fin n, ‖saddleBlockOp (A i) z‖ ^ 2) ''
        Metric.closedBall 0 1) := by
  set T := saddleCorrOp A
  set S := (fun z : WithLp 2 (X × Y) ↦ ∑ i : Fin n, ‖saddleBlockOp (A i) z‖ ^ 2) ''
    Metric.closedBall 0 1
  have h0_mem : (0 : WithLp 2 (X × Y)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hS_ub : ∀ r ∈ S, r ≤ ‖T‖ ^ 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.1 hz
    exact (sum_norm_saddleBlockOp_sq_le A z).trans (by grw [hz1]; ring_nf; rfl)
  have hS_bdd : BddAbove S := ⟨‖T‖ ^ 2, hS_ub⟩
  refine le_antisymm ?_ (csSup_le ⟨_, 0, h0_mem, rfl⟩ hS_ub)
  have hT_le_sqrt : ‖T‖ ≤ Real.sqrt (sSup S) := by
    rw [← T.sSup_unitClosedBall_eq_norm]
    refine csSup_le ((Metric.nonempty_closedBall.2 zero_le_one).image _) ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    rw [← Real.sqrt_sq (norm_nonneg (T z)), norm_saddleCorrOp_apply_sq]
    exact Real.sqrt_le_sqrt (le_csSup hS_bdd ⟨z, hz, rfl⟩)
  calc ‖T‖ ^ 2 ≤ (Real.sqrt (sSup S)) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT_le_sqrt 2
    _ = sSup S := Real.sq_sqrt (le_trans (by simp) (le_csSup hS_bdd ⟨0, h0_mem, rfl⟩))

/-- Probability-weighted stacked correlation operator `B̄_p` with components
`(B̄_p z)_i = (√(p_i))⁻¹ • B_i z`. -/
def saddleWeightedCorrOp {n : ℕ} (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) :
    WithLp 2 (X × Y) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ WithLp 2 (X × Y)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ WithLp 2 (X × Y))).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.pi (fun i ↦ (Real.sqrt (p i))⁻¹ • saddleBlockOp (A i))

@[simp, grind =] theorem saddleWeightedCorrOp_apply {n : ℕ} (A : Fin n → X →L[ℝ] Y)
    (p : Fin n → ℝ) (z : WithLp 2 (X × Y)) (i : Fin n) :
    saddleWeightedCorrOp A p z i = (Real.sqrt (p i))⁻¹ • saddleBlockOp (A i) z := (rfl)

/-- Squared `L²` norm of `saddleWeightedCorrOp A p z` for positive probabilities `0 < p i`. -/
theorem norm_saddleWeightedCorrOp_apply_sq {n : ℕ} (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (z : WithLp 2 (X × Y)) :
    ‖saddleWeightedCorrOp A p z‖ ^ 2 = ∑ i : Fin n, (p i)⁻¹ * ‖saddleBlockOp (A i) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [saddleWeightedCorrOp_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt (hp i).le]

/-- Weighted sum-of-squares upper bound
`∑ i, (p i)⁻¹ * ‖B_i z‖ ^ 2 ≤ ‖saddleWeightedCorrOp A p‖ ^ 2 * ‖z‖ ^ 2`. -/
theorem sum_inv_mul_norm_saddleBlockOp_sq_le {n : ℕ} (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (z : WithLp 2 (X × Y)) :
    ∑ i : Fin n, (p i)⁻¹ * ‖saddleBlockOp (A i) z‖ ^ 2 ≤
      ‖saddleWeightedCorrOp A p‖ ^ 2 * ‖z‖ ^ 2 := by
  rw [← norm_saddleWeightedCorrOp_apply_sq A hp]
  nlinarith [ContinuousLinearMap.le_opNorm (saddleWeightedCorrOp A p) z,
    norm_nonneg (saddleWeightedCorrOp A p z)]

private lemma opNorm_eq_of_forall_norm_eq {E F₁ F₂ : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂] (T : E →L[ℝ] F₁) (S : E →L[ℝ] F₂) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, ‖T x‖ = c * ‖S x‖) : ‖T‖ = c * ‖S‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x ↦ by
      rw [h x, mul_assoc]; exact mul_le_mul_of_nonneg_left (S.le_opNorm x) hc) ?_
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, norm_nonneg]
  · have hS : ‖S‖ ≤ c⁻¹ * ‖T‖ := ContinuousLinearMap.opNorm_le_bound S (by positivity) fun x ↦ by
      have hx := T.le_opNorm x; rw [h x] at hx; rw [mul_assoc]; exact (le_inv_mul_iff₀ hc_pos).2 hx
    exact (mul_le_mul_of_nonneg_left hS hc).trans_eq (mul_inv_cancel_left₀ hc_pos.ne' _)

/-- Constant-operator evaluation `L = n * ‖C‖` for `A_i = C` (`i = 1, ..., n`). -/
theorem norm_saddleBlockOp_sum_const (n : ℕ) (C : X →L[ℝ] Y) :
    ‖saddleBlockOp (∑ _ : Fin n, C)‖ = (n : ℝ) * ‖C‖ := by
  rw [norm_saddleBlockOp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-- Constant-operator evaluation `L̄ = √n * ‖C‖` for `A_i = C` (`i = 1, ..., n`). -/
theorem norm_saddleCorrOp_const (n : ℕ) (C : X →L[ℝ] Y) :
    ‖saddleCorrOp (fun _ : Fin n ↦ C)‖ = Real.sqrt n * ‖C‖ := by
  rw [← norm_saddleBlockOp C]
  refine opNorm_eq_of_forall_norm_eq (saddleCorrOp (fun _ : Fin n ↦ C)) (saddleBlockOp C)
    (Real.sqrt_nonneg n) fun z ↦ ?_
  have hsq : ‖saddleCorrOp (fun _ : Fin n ↦ C) z‖ ^ 2 =
      (Real.sqrt n * ‖saddleBlockOp C z‖) ^ 2 := by
    rw [norm_saddleCorrOp_apply_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [norm_nonneg (saddleCorrOp (fun _ : Fin n ↦ C) z),
    mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg (saddleBlockOp C z))]

/-- Uniform-sampling constant-operator evaluation `L̄_p = n * ‖C‖` for `0 < n`, `p_i = n⁻¹`, and
`A_i = C`. -/
theorem norm_saddleWeightedCorrOp_const_uniform {n : ℕ} (hn : 0 < n) (C : X →L[ℝ] Y) :
    ‖saddleWeightedCorrOp (fun _ : Fin n ↦ C) (fun _ : Fin n ↦ (n : ℝ)⁻¹)‖ = (n : ℝ) * ‖C‖ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← norm_saddleBlockOp C]
  refine opNorm_eq_of_forall_norm_eq
    (saddleWeightedCorrOp (fun _ : Fin n ↦ C) (fun _ : Fin n ↦ (n : ℝ)⁻¹))
    (saddleBlockOp C) (Nat.cast_nonneg n) fun z ↦ ?_
  have hsq : ‖saddleWeightedCorrOp (fun _ : Fin n ↦ C) (fun _ : Fin n ↦ (n : ℝ)⁻¹) z‖ ^ 2 =
      ((n : ℝ) * ‖saddleBlockOp C z‖) ^ 2 := by
    rw [norm_saddleWeightedCorrOp_apply_sq _ (fun _ ↦ inv_pos.2 hn'), inv_inv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  nlinarith [norm_nonneg (saddleWeightedCorrOp (fun _ : Fin n ↦ C) (fun _ : Fin n ↦ (n : ℝ)⁻¹) z),
    mul_nonneg (Nat.cast_nonneg n) (norm_nonneg (saddleBlockOp C z))]

end SaddleOperators

/-! ### Saddle-point proximal fixed-point characterization, existence, and uniqueness -/

section SaddleFixedPoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Proximal fixed-point characterization of saddle points on `WithLp 2 (X × Y)`. -/
theorem isSaddlePoint_iff_proximalMap_jointPenalty_eq {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_conv : Convex ℝ {p : X × ℝ | gTilde p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_conv : Convex ℝ {p : Y × ℝ | fStarTilde p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous fStarTilde) (A : X →L[ℝ] Y) {σ : ℝ≥0} (hσ : 0 < σ)
    (zStar : WithLp 2 (X × Y)) :
    IsSaddlePoint fStarTilde gTilde A zStar.ofLp.1 zStar.ofLp.2 ↔
      TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ
        (zStar - (σ : ℝ) • saddleBlockOp A zStar) = zStar := by
  have hσ' : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have hj_prop := isProper_jointPenalty hg hf
  have hj_conv := convex_epigraph_jointPenalty hg.ne_bot hf.ne_bot hg_conv hf_conv
  have hj_lsc := lowerSemicontinuous_jointPenalty hg_lsc hf_lsc
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hj_prop hj_conv hj_lsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hj_prop hj_conv hσ,
    show (σ : ℝ)⁻¹ • ((zStar - (σ : ℝ) • saddleBlockOp A zStar) - zStar) = -saddleBlockOp A zStar
      by rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hσ'],
    mem_subdifferential_jointPenalty_iff hg.ne_bot hf.ne_bot, isSaddlePoint_iff]
  simp [saddleBlockOp_apply]

/-- Existence and uniqueness of the saddle point on `WithLp 2 (X × Y)` when both `gTilde` and
`fStarTilde` are proper, lower semicontinuous, and `1`-strongly convex. -/
theorem existsUnique_isSaddlePoint_of_isStronglyConvex_one
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde) (A : X →L[ℝ] Y) :
    ∃! zStar : WithLp 2 (X × Y), IsSaddlePoint fStarTilde gTilde A zStar.ofLp.1 zStar.ofLp.2 := by
  have hg_conv := hg_sc.convex_epigraph zero_le_one
  have hf_conv := hf_sc.convex_epigraph zero_le_one
  have hj_prop := isProper_jointPenalty hg hf
  have hj_lsc := lowerSemicontinuous_jointPenalty hg_lsc hf_lsc
  have hj_sc := isStronglyConvex_one_jointPenalty hg hf hg_sc hf_sc
  set σ₀ : ℝ≥0 := ⟨(1 + ‖A‖ ^ 2)⁻¹, by positivity⟩
  have hσ₀_eq : (σ₀ : ℝ) = (1 + ‖A‖ ^ 2)⁻¹ := rfl
  have hσ₀_pos_real : (0 : ℝ) < σ₀ := by rw [hσ₀_eq]; positivity
  have hσ₀_pos : 0 < σ₀ := NNReal.coe_pos.1 hσ₀_pos_real
  set T : WithLp 2 (X × Y) → WithLp 2 (X × Y) := fun z ↦
    TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ₀ (z - (σ₀ : ℝ) • saddleBlockOp A z)
  set K : ℝ≥0 := ⟨(1 + (σ₀ : ℝ) / 2) / (1 + (σ₀ : ℝ)), by positivity⟩
  have hK_eq : (K : ℝ) = (1 + (σ₀ : ℝ) / 2) / (1 + (σ₀ : ℝ)) := rfl
  have hK_lt_one : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hK_eq]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hT_lip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    simp only [T, dist_eq_norm]
    have hprox := norm_proximalMap_sub_le_of_isStronglyConvex_one hj_prop hj_lsc hj_sc hσ₀_pos
      (z₁ - (σ₀ : ℝ) • saddleBlockOp A z₁) (z₂ - (σ₀ : ℝ) • saddleBlockOp A z₂)
    rw [show (z₁ - (σ₀ : ℝ) • saddleBlockOp A z₁) - (z₂ - (σ₀ : ℝ) • saddleBlockOp A z₂) =
      (z₁ - z₂) - (σ₀ : ℝ) • saddleBlockOp A (z₁ - z₂) by rw [map_sub, smul_sub]; abel] at hprox
    have hdet := norm_sub_smul_saddleBlockOp_sq_le A (σ₀ : ℝ) (z₁ - z₂)
    rw [norm_saddleBlockOp] at hdet
    have hσA : (σ₀ : ℝ) * ‖A‖ ^ 2 ≤ 1 := by
      rw [hσ₀_eq, inv_mul_le_iff₀ (by positivity), mul_one]; linarith
    have h1 : 1 + (σ₀ : ℝ) ^ 2 * ‖A‖ ^ 2 ≤ (1 + (σ₀ : ℝ) / 2) ^ 2 := by
      have hmul : (σ₀ : ℝ) ^ 2 * ‖A‖ ^ 2 ≤ (σ₀ : ℝ) := by
        calc (σ₀ : ℝ) ^ 2 * ‖A‖ ^ 2 = (σ₀ : ℝ) * ((σ₀ : ℝ) * ‖A‖ ^ 2) := by ring
          _ ≤ (σ₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left hσA hσ₀_pos_real.le
          _ = (σ₀ : ℝ) := mul_one _
      nlinarith [sq_nonneg (σ₀ : ℝ)]
    have hstep : ‖(z₁ - z₂) - (σ₀ : ℝ) • saddleBlockOp A (z₁ - z₂)‖ ≤
        (1 + (σ₀ : ℝ) / 2) * ‖z₁ - z₂‖ :=
      (abs_le_of_sq_le_sq' (hdet.trans ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq
        (by ring))) (by positivity)).2
    exact (hprox.trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq
      (by rw [hK_eq]; ring)
  have hcontr : ContractingWith K T := ⟨hK_lt_one, hT_lip⟩
  refine ⟨ContractingWith.fixedPoint T hcontr,
    (isSaddlePoint_iff_proximalMap_jointPenalty_eq hg hg_conv hg_lsc hf hf_conv hf_lsc A
      hσ₀_pos _).2 hcontr.fixedPoint_isFixedPt,
    fun z hz ↦ hcontr.fixedPoint_unique ((isSaddlePoint_iff_proximalMap_jointPenalty_eq hg hg_conv
      hg_lsc hf hf_conv hf_lsc A hσ₀_pos z).1 hz)⟩

/-- The unique joint saddle point of a `1`-strongly convex normalized saddle-point problem,
returning `0` if the hypotheses are not satisfied. -/
def normalizedSaddlePoint (gTilde : X → EReal) (fStarTilde : Y → EReal) (A : X →L[ℝ] Y) :
    WithLp 2 (X × Y) := by
  classical
  exact if h : ∃! zStar : WithLp 2 (X × Y),
      IsSaddlePoint fStarTilde gTilde A zStar.ofLp.1 zStar.ofLp.2
    then h.exists.choose else 0

/-- `normalizedSaddlePoint gTilde fStarTilde A` satisfies `IsSaddlePoint` whenever `gTilde` and
`fStarTilde` are proper, lower semicontinuous, and `1`-strongly convex. -/
theorem isSaddlePoint_normalizedSaddlePoint {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde) (A : X →L[ℝ] Y) :
    IsSaddlePoint fStarTilde gTilde A (normalizedSaddlePoint gTilde fStarTilde A).ofLp.1
      (normalizedSaddlePoint gTilde fStarTilde A).ofLp.2 := by
  have hex := existsUnique_isSaddlePoint_of_isStronglyConvex_one hg hg_lsc hg_sc hf hf_lsc hf_sc A
  simp only [normalizedSaddlePoint, hex, ↓reduceDIte]; exact hex.exists.choose_spec

/-- Uniqueness characterization for `normalizedSaddlePoint`. -/
theorem eq_normalizedSaddlePoint_of_isSaddlePoint {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde) {A : X →L[ℝ] Y} {z : WithLp 2 (X × Y)}
    (hz : IsSaddlePoint fStarTilde gTilde A z.ofLp.1 z.ofLp.2) :
    z = normalizedSaddlePoint gTilde fStarTilde A :=
  (existsUnique_isSaddlePoint_of_isStronglyConvex_one hg hg_lsc hg_sc hf hf_lsc hf_sc A).unique hz
    (isSaddlePoint_normalizedSaddlePoint hg hg_lsc hg_sc hf hf_lsc hf_sc A)

/-- Proximal fixed-point equation satisfied by `normalizedSaddlePoint` for every `0 < σ`. -/
theorem proximalMap_normalizedSaddlePoint {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde) (A : X →L[ℝ] Y) {σ : ℝ≥0} (hσ : 0 < σ) :
    TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ
      (normalizedSaddlePoint gTilde fStarTilde A -
        (σ : ℝ) • saddleBlockOp A (normalizedSaddlePoint gTilde fStarTilde A)) =
      normalizedSaddlePoint gTilde fStarTilde A :=
  (isSaddlePoint_iff_proximalMap_jointPenalty_eq hg (hg_sc.convex_epigraph zero_le_one) hg_lsc hf
    (hf_sc.convex_epigraph zero_le_one) hf_lsc A hσ _).1
    (isSaddlePoint_normalizedSaddlePoint hg hg_lsc hg_sc hf hf_lsc hf_sc A)

/-- Existence and uniqueness of a saddle point `(x^*, y^*) : X × Y` for general positive
strong-convexity constants `0 < μg` and `0 < μf`, deduced via normalization. -/
theorem existsUnique_isSaddlePoint_of_isStronglyConvex
    {μg μf : ℝ} (hμg : 0 < μg) (hμf : 0 < μf) {g : X → EReal} {fStar : Y → EReal}
    (hg : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvex μg g)
    (hf : TauCeti.IsProper fStar) (hf_lsc : LowerSemicontinuous fStar)
    (hf_sc : IsStronglyConvex μf fStar) (A : X →L[ℝ] Y) :
    ∃! p : X × Y, IsSaddlePoint fStar g A p.1 p.2 := by
  have hsg : Real.sqrt μg ≠ 0 := (Real.sqrt_pos.2 hμg).ne'
  have hsf : Real.sqrt μf ≠ 0 := (Real.sqrt_pos.2 hμf).ne'
  obtain ⟨zTilde, hz_sp, hz_uniq⟩ := existsUnique_isSaddlePoint_of_isStronglyConvex_one
    ((isProper_rescaleFunc_iff hμg g).2 hg) ((lowerSemicontinuous_rescaleFunc_iff hμg g).2 hg_lsc)
    ((isStronglyConvex_one_rescaleFunc_iff hμg g).2 hg_sc)
    ((isProper_rescaleFunc_iff hμf fStar).2 hf)
    ((lowerSemicontinuous_rescaleFunc_iff hμf fStar).2 hf_lsc)
    ((isStronglyConvex_one_rescaleFunc_iff hμf fStar).2 hf_sc) (rescaleOp μg μf A)
  refine ⟨((Real.sqrt μg)⁻¹ • zTilde.ofLp.1, (Real.sqrt μf)⁻¹ • zTilde.ofLp.2),
    (isSaddlePoint_rescale_iff hμg hμf fStar g A _ _).1 hz_sp, ?_⟩
  rintro ⟨x, y⟩ hxy
  have hxy_res : IsSaddlePoint (rescaleFunc μf fStar) (rescaleFunc μg g) (rescaleOp μg μf A)
      (Real.sqrt μg • x) (Real.sqrt μf • y) := by
    rw [isSaddlePoint_rescale_iff hμg hμf, inv_smul_smul₀ hsg, inv_smul_smul₀ hsf]; exact hxy
  have heq := hz_uniq (WithLp.toLp 2 (Real.sqrt μg • x, Real.sqrt μf • y)) hxy_res
  ext
  · rw [← congrArg (fun z ↦ z.ofLp.1) heq, inv_smul_smul₀ hsg]
  · rw [← congrArg (fun z ↦ z.ofLp.2) heq, inv_smul_smul₀ hsf]

end SaddleFixedPoint

/-! ### Joint-variable normalized SAGA iteration and equivalence with primal-dual SAGA -/

section NormalizedSagaJoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-step transition of normalized SAGA in the joint variable `z ∈ WithLp 2 (X × Y)` and
block-operator memory table `gMem : Fin n → WithLp 2 (X × Y)`. -/
def normalizedSagaStep {n : ℕ} (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (idx : Fin n) :
    WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y)) :=
  let gMem' := Function.update state.2 idx (saddleBlockOp (A idx) state.1)
  (TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ
    (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (gMem' idx - state.2 idx) + ∑ i : Fin n, state.2 i)), gMem')

@[simp, grind =] theorem normalizedSagaStep_fst {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (idx : Fin n) :
    (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 =
      TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ
        (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx) +
          ∑ i : Fin n, state.2 i)) := by simp [normalizedSagaStep]

@[simp, grind =] theorem normalizedSagaStep_snd {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (idx : Fin n) :
    (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 =
      Function.update state.2 idx (saddleBlockOp (A idx) state.1) := (rfl)

/-- Sample-path trajectory `(z^k, g^k)_{k ∈ ℕ}` of `normalizedSagaStep` driven by `ω : ℕ → Fin n`.
-/
def normalizedSagaTrajectory {n : ℕ} (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (ω : ℕ → Fin n) :
    ℕ → WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))
  | 0 => init
  | k + 1 => normalizedSagaStep gTilde fStarTilde A p σ
      (normalizedSagaTrajectory gTilde fStarTilde A p σ init ω k) (ω k)

@[simp, grind =] theorem normalizedSagaTrajectory_zero {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (ω : ℕ → Fin n) :
    normalizedSagaTrajectory gTilde fStarTilde A p σ init ω 0 = init := (rfl)

@[simp, grind =] theorem normalizedSagaTrajectory_succ {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (ω : ℕ → Fin n) (k : ℕ) :
    normalizedSagaTrajectory gTilde fStarTilde A p σ init ω (k + 1) =
      normalizedSagaStep gTilde fStarTilde A p σ
        (normalizedSagaTrajectory gTilde fStarTilde A p σ init ω k) (ω k) := (rfl)

/-- Sample-path trajectory of primal-dual normalized SAGA driven by `ω : ℕ → Fin n`. -/
def normalizedSagaPrimalDualTrajectory {n : ℕ} (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : X × Y × (Fin n → Y) × (Fin n → X)) (ω : ℕ → Fin n) :
    ℕ → X × Y × (Fin n → Y) × (Fin n → X)
  | 0 => init
  | k + 1 => normalizedSagaPrimalDualStep gTilde fStarTilde A p σ
      (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init ω k) (ω k)

@[simp, grind =] theorem normalizedSagaPrimalDualTrajectory_zero {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : X × Y × (Fin n → Y) × (Fin n → X)) (ω : ℕ → Fin n) :
    normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init ω 0 = init := (rfl)

@[simp, grind =] theorem normalizedSagaPrimalDualTrajectory_succ {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (init : X × Y × (Fin n → Y) × (Fin n → X)) (ω : ℕ → Fin n) (k : ℕ) :
    normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init ω (k + 1) =
      normalizedSagaPrimalDualStep gTilde fStarTilde A p σ
        (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init ω k) (ω k) := (rfl)

end NormalizedSagaJoint

section SagaEquivalence

/-- State-space equivalence between primal-dual SAGA state `(x̃, ỹ, φ̃, ψ̃)` and joint-variable SAGA
state `(z, g)` via `z = toLp 2 (x̃, ỹ)` and `g_i = toLp 2 (ψ̃_i, -φ̃_i)`. -/
def sagaPrimalDualJointEquiv (X Y : Type*) [AddGroup Y] (n : ℕ) :
    (X × Y × (Fin n → Y) × (Fin n → X)) ≃
      (WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) where
  toFun s := (WithLp.toLp 2 (s.1, s.2.1), fun i ↦ WithLp.toLp 2 (s.2.2.2 i, -s.2.2.1 i))
  invFun s := (s.1.ofLp.1, s.1.ofLp.2, fun i ↦ -(s.2 i).ofLp.2, fun i ↦ (s.2 i).ofLp.1)
  left_inv s := by rcases s with ⟨x, y, φ, ψ⟩; simp
  right_inv s := by
    rcases s with ⟨z, gMem⟩; ext1
    · exact WithLp.ofLp_injective 2 Prod.mk.eta
    · funext i; exact WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg _))

@[simp, grind =] theorem sagaPrimalDualJointEquiv_apply {X Y : Type*} [AddGroup Y] {n : ℕ}
    (s : X × Y × (Fin n → Y) × (Fin n → X)) : sagaPrimalDualJointEquiv X Y n s =
      (WithLp.toLp 2 (s.1, s.2.1), fun i ↦ WithLp.toLp 2 (s.2.2.2 i, -s.2.2.1 i)) := (rfl)

@[simp, grind =] theorem sagaPrimalDualJointEquiv_symm_apply {X Y : Type*} [AddGroup Y] {n : ℕ}
    (s : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) :
    (sagaPrimalDualJointEquiv X Y n).symm s =
      (s.1.ofLp.1, s.1.ofLp.2, fun i ↦ -(s.2 i).ofLp.2, fun i ↦ (s.2 i).ofLp.1) := (rfl)

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact one-step conjugation between `normalizedSagaPrimalDualStep` and `normalizedSagaStep`
under `sagaPrimalDualJointEquiv`. -/
theorem sagaPrimalDualJointEquiv_normalizedSagaPrimalDualStep {n : ℕ}
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_conv : Convex ℝ {p : X × ℝ | gTilde p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_conv : Convex ℝ {p : Y × ℝ | fStarTilde p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous fStarTilde) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ)
    {σ : ℝ≥0} (hσ : 0 < σ) (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    sagaPrimalDualJointEquiv X Y n
      (normalizedSagaPrimalDualStep gTilde fStarTilde A p σ state idx) =
      normalizedSagaStep gTilde fStarTilde A p σ
        (sagaPrimalDualJointEquiv X Y n state) idx := by
  ext1
  · simp only [sagaPrimalDualJointEquiv_apply, normalizedSagaPrimalDualStep_fst,
      normalizedSagaPrimalDualStep_snd_fst, normalizedSagaStep_fst]
    rw [proximalMap_jointPenalty hg hg_conv hg_lsc hf hf_conv hf_lsc hσ]
    refine WithLp.ofLp_injective 2 ?_; ext
    · simp [saddleBlockOp_apply, Prod.fst_sum]
    · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Prod.snd_sub, Prod.smul_snd,
        Prod.snd_add, saddleBlockOp_apply]
      congr 2
      rw [show (∑ i : Fin n, WithLp.toLp 2 (state.2.2.2 i, -state.2.2.1 i)).ofLp.2 =
          -∑ i : Fin n, state.2.2.1 i by simp [Prod.snd_sum]]
      module
  · funext i
    simp only [sagaPrimalDualJointEquiv_apply, normalizedSagaPrimalDualStep_snd_snd_fst,
      normalizedSagaPrimalDualStep_snd_snd_snd, normalizedSagaStep_snd, saddleBlockOp_apply]
    by_cases h : i = idx
    · subst h; exact WithLp.ofLp_injective 2 (by simp)
    · exact WithLp.ofLp_injective 2 (by simp [h])

/-- Exact trajectory-level conjugation between `normalizedSagaPrimalDualTrajectory` and
`normalizedSagaTrajectory` for every iteration `k : ℕ`. -/
theorem sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory {n : ℕ}
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_conv : Convex ℝ {p : X × ℝ | gTilde p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_conv : Convex ℝ {p : Y × ℝ | fStarTilde p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous fStarTilde) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ)
    {σ : ℝ≥0} (hσ : 0 < σ) (init : X × Y × (Fin n → Y) × (Fin n → X)) (ω : ℕ → Fin n) (k : ℕ) :
    sagaPrimalDualJointEquiv X Y n
      (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init ω k) =
      normalizedSagaTrajectory gTilde fStarTilde A p σ
        (sagaPrimalDualJointEquiv X Y n init) ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [normalizedSagaPrimalDualTrajectory_succ, normalizedSagaTrajectory_succ, ← ih]
    exact sagaPrimalDualJointEquiv_normalizedSagaPrimalDualStep hg hg_conv hg_lsc hf hf_conv hf_lsc
      A p hσ _ (ω k)

end SagaEquivalence

end Papers.arxiv_2412_10249

end

end
