module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2405_18577.MoreauBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function

/-!
# Explicit Counterexamples Refuting Literal Proposition 1

Formal disproof, under standard Lean axioms, of the literal smoothness constant claimed in
Proposition 1 (`\label{prop:1}` in `SLDC_arxiv_v3.tex`,
lines 410--412), which asserts that `F_γ = Φ_γ - Ψ_γ` is `L_F`-smooth with
`L_F = 2 / (γ - γ^2 * min δ_ψ δ_ϕ)` whenever `Φ` is `δ_ϕ`-weakly convex and `Ψ` is
`δ_ψ`-weakly convex.

Even under all standing hypotheses (`0 ≤ δ_ϕ`, `0 ≤ δ_ψ`, `0 < γ`, `0 < 1 - δ_ϕ * γ`,
`0 < 1 - δ_ψ * γ`, continuity of `Φ` and `Ψ`, and global lower boundedness of `moreauApprox γ Φ Ψ`),
taking `δ_ϕ = 1`, `δ_ψ = 0`, `γ = 9 / 10`, `Φ x = max (-(1 / 2) * ‖x‖ ^ 2) (-2)`, and `Ψ x = 0`
on any nontrivial real Hilbert space `E` gives `‖∇ F_γ(0) - ∇ F_γ((1 / 10) • e)‖ = 1` for a unit
vector `e`, strictly exceeding `(2 / (γ - γ^2 * min 0 1)) * ‖0 - (1 / 10) • e‖ = 2 / 9`.

## Main declarations

- `errataCounterΦ`, `errataCounterΦ_def`, `errataCounterΦ_apply`, `errataCounterΨ`,
  `errataCounterΨ_def`, `errataCounterΨ_apply`: explicit `1`-weakly convex and `0`-weakly convex
  functions and their definitional/evaluation API.
- `isWeaklyConvex_errataCounterΦ`, `continuous_errataCounterΦ`, `isWeaklyConvex_errataCounterΨ`.
- `proximalMap_errataCounterΨ`, `proximalMap_errataCounterΦ_of_norm_le`,
  `moreauApprox_errataCounter_bddBelow`.
- `prop1_literal_false_of_nontrivial`, `prop1_literal_false_real`,
  `prop1_literal_false_euclidean1`.

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- `\label{prop:1}` (L410--412): refuted by `prop1_literal_false_of_nontrivial`,
  `prop1_literal_false_real`, and `prop1_literal_false_euclidean1`. For the sharp repaired bound,
  see `hasLipschitzGrad_moreauApprox_repaired` and `hasLipschitzGrad_moreauApprox_max` in
  `Papers/arxiv_2405_18577/MoreauBounds.lean`.
-/

public section

noncomputable section

open Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18577

/-! ### Explicit Counterexample Functions and Weak Convexity -/

section CounterexampleDefs

/-- Explicit `1`-weakly convex counterexample component `Φ(x) = max (-(1 / 2) * ‖x‖ ^ 2) (-2)`. -/
@[expose] def errataCounterΦ {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  max (-(1 / 2 : ℝ) * ‖x‖ ^ 2) (-2)

/-- Definitional unfolding of `errataCounterΦ`. -/
theorem errataCounterΦ_def {E : Type*} [NormedAddCommGroup E] :
    (errataCounterΦ (E := E)) = fun x : E ↦ max (-(1 / 2 : ℝ) * ‖x‖ ^ 2) (-2) := rfl

/-- Evaluation formula for `errataCounterΦ`. -/
@[simp]
theorem errataCounterΦ_apply {E : Type*} [NormedAddCommGroup E] (x : E) :
    errataCounterΦ x = max (-(1 / 2 : ℝ) * ‖x‖ ^ 2) (-2) := rfl

/-- Constant zero `0`-weakly convex counterexample component `Ψ(x) = 0`. -/
@[expose] def errataCounterΨ {E : Type*} (_ : E) : ℝ := 0

/-- Definitional unfolding of `errataCounterΨ`. -/
theorem errataCounterΨ_def {E : Type*} :
    (errataCounterΨ (E := E)) = fun _ : E ↦ (0 : ℝ) := rfl

/-- Evaluation formula for `errataCounterΨ`. -/
@[simp]
theorem errataCounterΨ_apply {E : Type*} (x : E) :
    errataCounterΨ x = 0 := rfl

private lemma convexOn_half_norm_sq_sub_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ -2 + (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  have hconst : (-2 : ℝ) = a * (-2) + b * (-2) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- `errataCounterΦ` is globally `1`-weakly convex on any real inner product space. -/
theorem isWeaklyConvex_errataCounterΦ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    NonsmoothOptimization.IsWeaklyConvex 1 (errataCounterΦ (E := E)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hconv : ConvexOn ℝ Set.univ
      (fun x : E ↦ max (0 : ℝ) (-2 + (1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_half_norm_sq_sub_two (E := E))
  have heq : (fun x : E ↦ errataCounterΦ x + (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x : E ↦ max (0 : ℝ) (-2 + (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x
    rw [errataCounterΦ_apply, ← max_add_add_right]
    ring_nf
  rwa [heq]

/-- `errataCounterΦ` is globally continuous on any normed additive commutative group. -/
theorem continuous_errataCounterΦ {E : Type*} [NormedAddCommGroup E] :
    Continuous (errataCounterΦ (E := E)) := by
  rw [errataCounterΦ_def]
  exact (continuous_const.mul (continuous_norm.pow 2)).max continuous_const

/-- `errataCounterΨ` is globally `0`-weakly convex on any real inner product space. -/
theorem isWeaklyConvex_errataCounterΨ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    NonsmoothOptimization.IsWeaklyConvex 0 (errataCounterΨ (E := E)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have heq : (fun x : E ↦ errataCounterΨ x + ((0 : ℝ) / 2) * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x
    simp
  rw [heq]
  exact convexOn_const (0 : ℝ) convex_univ

end CounterexampleDefs

/-! ### Proximal Maps and Moreau Envelope Lower Bound -/

section ProximalAndBounds

/-- The proximal map of `errataCounterΨ = 0` at `γ = 9 / 10` is the identity. -/
theorem proximalMap_errataCounterΨ {E : Type*} [NormedAddCommGroup E] (x : E) :
    TauCeti.proximalMap (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x = x := by
  have hγ : (0 : ℝ≥0) < 9 / 10 := by norm_num
  have hx_mem :
      x ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ]
    simp only [errataCounterΨ_apply, EReal.coe_zero, zero_add, dist_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, dist_eq_norm]
    positivity
  have hp_mem := TauCeti.proximalMap_mem_of_nonempty ⟨x, hx_mem⟩
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hp_mem
  have hle := hp_mem x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ] at hle
  simp only [errataCounterΨ_apply, EReal.coe_zero, zero_add, dist_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, dist_eq_norm] at hle
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  have hnorm : ‖x - TauCeti.proximalMap (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x‖ ^ 2
      ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * ((9 / 10 : ℝ≥0) : ℝ))
    rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at hmul
  have hzero :
      x - TauCeti.proximalMap (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x = 0 :=
    norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (x -
      TauCeti.proximalMap (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x)])
      (norm_nonneg _))
  exact (sub_eq_zero.1 hzero).symm

/-- For `‖x‖ ≤ 1 / 10`, the proximal map of `errataCounterΦ` at `γ = 9 / 10` equals `(10 : ℝ) • x`.
-/
theorem proximalMap_errataCounterΦ_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : ‖x‖ ≤ 1 / 10) :
    TauCeti.proximalMap (fun z ↦ (errataCounterΦ z : EReal)) (9 / 10 : ℝ≥0) x = (10 : ℝ) • x := by
  have hγ : (0 : ℝ≥0) < 9 / 10 := by norm_num
  have hγ_coe : ((9 / 10 : ℝ≥0) : ℝ) = 9 / 10 := by norm_num
  let obj : E → ℝ := fun w ↦ errataCounterΦ w + ‖x - w‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ))
  have hobj_10 : obj ((10 : ℝ) • x) = -5 * ‖x‖ ^ 2 := by
    have hnorm10 : ‖(10 : ℝ) • x‖ = 10 * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hmax10 : errataCounterΦ ((10 : ℝ) • x) = -50 * ‖x‖ ^ 2 := by
      rw [errataCounterΦ_apply, hnorm10]
      have hle : (-2 : ℝ) ≤ -(1 / 2 : ℝ) * (10 * ‖x‖) ^ 2 := by
        have hxsq : ‖x‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg x) hx 2
        nlinarith
      rw [max_eq_left hle]
      ring
    have hdiff10 : ‖x - (10 : ℝ) • x‖ = 9 * ‖x‖ := by
      rw [show x - (10 : ℝ) • x = (-9 : ℝ) • x by module, norm_smul,
        Real.norm_of_nonpos (by norm_num)]
      ring
    rw [show obj ((10 : ℝ) • x) = errataCounterΦ ((10 : ℝ) • x) +
        ‖x - (10 : ℝ) • x‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ)) from rfl,
      hmax10, hdiff10, hγ_coe]
    ring
  have hstrict : ∀ w : E, w ≠ (10 : ℝ) • x → obj ((10 : ℝ) • x) < obj w := by
    intro w hw
    rw [hobj_10]
    by_cases hw2 : ‖w‖ ≤ 2
    · have hmaxw : errataCounterΦ w = -(1 / 2 : ℝ) * ‖w‖ ^ 2 := by
        rw [errataCounterΦ_apply]
        have hwsq : ‖w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
        exact max_eq_left (by linarith)
      have hsq_id : errataCounterΦ w + ‖x - w‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ)) - (-5 * ‖x‖ ^ 2) =
          (1 / 18 : ℝ) * ‖w - (10 : ℝ) • x‖ ^ 2 := by
        rw [hmaxw, hγ_coe, norm_sub_sq_real x w, norm_sub_sq_real w ((10 : ℝ) • x),
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
          real_inner_comm x w]
        ring
      have hpos : 0 < (1 / 18 : ℝ) * ‖w - (10 : ℝ) • x‖ ^ 2 := by
        have hwnz : 0 < ‖w - (10 : ℝ) • x‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
        positivity
      have hobjw : obj w = errataCounterΦ w + ‖x - w‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ)) := rfl
      linarith
    · push Not at hw2
      have hlb_Φ : (-2 : ℝ) ≤ errataCounterΦ w := by
        rw [errataCounterΦ_apply]
        exact le_max_right _ _
      have hdist_gt : (19 / 10 : ℝ) < ‖x - w‖ := by
        have htri : ‖w‖ ≤ ‖x - w‖ + ‖x‖ := by
          calc ‖w‖ = ‖x - (x - w)‖ := by congr 1; abel
            _ ≤ ‖x‖ + ‖x - w‖ := norm_sub_le _ _
            _ = ‖x - w‖ + ‖x‖ := add_comm _ _
        linarith
      have hsq_gt : (19 / 10 : ℝ) ^ 2 < ‖x - w‖ ^ 2 :=
        pow_lt_pow_left₀ hdist_gt (by norm_num) (by norm_num)
      have hdiv_gt : (19 / 10 : ℝ) ^ 2 / (2 * (9 / 10 : ℝ)) <
          ‖x - w‖ ^ 2 / (2 * (9 / 10 : ℝ)) :=
        div_lt_div_of_pos_right hsq_gt (by norm_num)
      have hobjw : obj w = errataCounterΦ w + ‖x - w‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ)) := rfl
      have hnum : (1 / 180 : ℝ) = -2 + (19 / 10 : ℝ) ^ 2 / (2 * (9 / 10 : ℝ)) := by norm_num
      have hxsq_nonneg : -5 * ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
      rw [hobjw, hγ_coe]
      linarith
  have h10_mem :
      (10 : ℝ) • x ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (errataCounterΦ z : EReal))
        (9 / 10 : ℝ≥0) x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    by_cases hz : z = (10 : ℝ) • x
    · subst hz; exact le_rfl
    · exact (hstrict z hz).le
  have hp_mem := TauCeti.proximalMap_mem_of_nonempty ⟨(10 : ℝ) • x, h10_mem⟩
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hp_mem
  by_contra hne
  have hle := hp_mem ((10 : ℝ) • x)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hlt := hstrict _ hne
  exact not_lt_of_ge hle hlt

/-- Global lower bound `-2 ≤ moreauApprox (9 / 10) errataCounterΦ errataCounterΨ x` for all `x`. -/
theorem moreauApprox_errataCounter_bddBelow {E : Type*} [NormedAddCommGroup E] (x : E) :
    -2 ≤ moreauApprox (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x := by
  have hγ : (0 : ℝ≥0) < 9 / 10 := by norm_num
  have hmyΨ :
      TauCeti.moreauYosida (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x = 0 := by
    refine le_antisymm ?_ ?_
    · simpa [errataCounterΨ_apply] using
        TauCeti.moreauYosida_le (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0)
          (x := x) (y := x) (edist_ne_top _ _)
    · refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
      simp [errataCounterΨ_apply, EReal.coe_ennreal_nonneg]
  have hmyΦ_lb :
      ((-2 : ℝ) : EReal) ≤
        TauCeti.moreauYosida (fun z ↦ (errataCounterΦ z : EReal)) (9 / 10 : ℝ≥0) x := by
    refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hΦ_lb : (-2 : ℝ) ≤ errataCounterΦ y := by
      rw [errataCounterΦ_apply]
      exact le_max_right _ _
    have hpen : 0 ≤ ‖x - y‖ ^ 2 / (2 * ((9 / 10 : ℝ≥0) : ℝ)) := by positivity
    linarith
  have hmyΦ_nt :
      TauCeti.moreauYosida (fun z ↦ (errataCounterΦ z : EReal)) (9 / 10 : ℝ≥0) x ≠ ⊤ :=
    TauCeti.moreauYosida_ne_top_of_isProper (TauCeti.isProper_coe _) hγ x
  have hmyΦ_nb :
      TauCeti.moreauYosida (fun z ↦ (errataCounterΦ z : EReal)) (9 / 10 : ℝ≥0) x ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (-2)) hmyΦ_lb)
  have hΦ_env :
      -2 ≤ TauCeti.moreauEnvelope (fun z ↦ (errataCounterΦ z : EReal)) (9 / 10 : ℝ≥0) x := by
    rw [TauCeti.moreauEnvelope_def, ← EReal.coe_le_coe_iff,
      EReal.coe_toReal hmyΦ_nt hmyΦ_nb]
    exact hmyΦ_lb
  have hΨ_env :
      TauCeti.moreauEnvelope (fun z ↦ (errataCounterΨ z : EReal)) (9 / 10 : ℝ≥0) x = 0 := by
    rw [TauCeti.moreauEnvelope_def, hmyΨ, EReal.toReal_zero]
  rw [moreauApprox_def, hΨ_env, sub_zero]
  exact hΦ_env

end ProximalAndBounds

/-! ### Refutation of Literal Proposition 1 -/

section Refutation

/-- **Refutation of literal Proposition 1** (`\label{prop:1}` in `SLDC_arxiv_v3.tex`, L410--412):
on any nontrivial real Hilbert space `E`, there exist continuous `δ_ϕ`- and `δ_ψ`-weakly convex
functions `Φ, Ψ : E → ℝ` with `0 ≤ δ_ϕ`, `0 ≤ δ_ψ`, `0 < γ`, `0 < 1 - δ_ϕ * γ`, `0 < 1 - δ_ψ * γ`,
and `moreauApprox γ Φ Ψ` bounded below everywhere, such that `moreauApprox γ Φ Ψ` has no
`L_F`-Lipschitz gradient for the literal formula `L_F = 2 / (γ - γ^2 * min δ_ψ δ_ϕ)`. -/
theorem prop1_literal_false_of_nontrivial (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (δ_ϕ δ_ψ : ℝ) (γ : ℝ≥0) (Φ Ψ : E → ℝ),
      0 ≤ δ_ϕ ∧ 0 ≤ δ_ψ ∧ 0 < γ ∧ 0 < 1 - δ_ϕ * (γ : ℝ) ∧ 0 < 1 - δ_ψ * (γ : ℝ) ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ ∧
        Continuous Φ ∧ Continuous Ψ ∧
        (∃ c : ℝ, ∀ x, c ≤ moreauApprox γ Φ Ψ x) ∧
        ¬ ∃ g : E → E,
          TauCeti.HasLipschitzGrad (2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ))
            (moreauApprox γ Φ Ψ) g := by
  refine ⟨1, 0, (9 / 10 : ℝ≥0), errataCounterΦ, errataCounterΨ, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, isWeaklyConvex_errataCounterΦ,
    isWeaklyConvex_errataCounterΨ, continuous_errataCounterΦ, ?_,
    ⟨-2, moreauApprox_errataCounter_bddBelow⟩, ?_⟩
  · rw [errataCounterΨ_def]
    exact continuous_const
  · rintro ⟨g, hg⟩
    have hΨ_cont : Continuous (errataCounterΨ (E := E)) := by
      rw [errataCounterΨ_def]
      exact continuous_const
    have hrep := hasLipschitzGrad_moreauApprox_repaired
      (E := E) (δ_ϕ := 1) (δ_ψ := 0) (γ := (9 / 10 : ℝ≥0))
      isWeaklyConvex_errataCounterΦ isWeaklyConvex_errataCounterΨ
      continuous_errataCounterΦ hΨ_cont
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hg_eq : ∀ x : E, g x = moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x :=
      fun x ↦ by
        have hfd : innerSL ℝ (g x) =
            innerSL ℝ (moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x) :=
          (hg.hasFDerivAt x).unique (hrep.hasFDerivAt x)
        have hdiff :
            ⟪g x - moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x,
              g x - moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x⟫ = 0 := by
          have h0 := DFunLike.congr_fun hfd
            (g x - moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x)
          simp only [innerSL_apply_apply] at h0
          rw [inner_sub_left, h0, sub_self]
        exact sub_eq_zero.1 (inner_self_eq_zero.1 hdiff)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    let e : E := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let x₁ : E := 0
    let x₂ : E := (1 / 10 : ℝ) • e
    have hx₁_norm : ‖x₁‖ ≤ 1 / 10 := by
      simp [x₁]
    have hx₂_norm : ‖x₂‖ ≤ 1 / 10 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm, mul_one]
    have hgrad_x₁ :
        moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x₁ = 0 := by
      rw [moreauApproxGrad_def, proximalMap_errataCounterΨ,
        proximalMap_errataCounterΦ_of_norm_le hx₁_norm]
      simp [x₁]
    have hgrad_x₂ :
        moreauApproxGrad (9 / 10 : ℝ≥0) errataCounterΦ errataCounterΨ x₂ = -e := by
      rw [moreauApproxGrad_def, proximalMap_errataCounterΨ,
        proximalMap_errataCounterΦ_of_norm_le hx₂_norm]
      have hγ_coe : ((9 / 10 : ℝ≥0) : ℝ) = 9 / 10 := by norm_num
      rw [hγ_coe]
      simp only [x₂]
      module
    have hlip := hg.lipschitz x₁ x₂
    have hdist : ‖x₁ - x₂‖ = 1 / 10 := by
      rw [show x₁ - x₂ = (-(1 / 10 : ℝ)) • e by simp [x₁, x₂], norm_smul,
        Real.norm_of_nonpos (by norm_num), he_norm]
      norm_num
    rw [hg_eq x₁, hg_eq x₂, hgrad_x₁, hgrad_x₂, zero_sub, neg_neg, he_norm, hdist,
      show ((9 / 10 : ℝ≥0) : ℝ) = 9 / 10 by norm_num] at hlip
    norm_num at hlip

/-- Concrete specialization of `prop1_literal_false_of_nontrivial` to `E = ℝ`. -/
theorem prop1_literal_false_real :
    ∃ (δ_ϕ δ_ψ : ℝ) (γ : ℝ≥0) (Φ Ψ : ℝ → ℝ),
      0 ≤ δ_ϕ ∧ 0 ≤ δ_ψ ∧ 0 < γ ∧ 0 < 1 - δ_ϕ * (γ : ℝ) ∧ 0 < 1 - δ_ψ * (γ : ℝ) ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ ∧
        Continuous Φ ∧ Continuous Ψ ∧
        (∃ c : ℝ, ∀ x, c ≤ moreauApprox γ Φ Ψ x) ∧
        ¬ ∃ g : ℝ → ℝ,
          TauCeti.HasLipschitzGrad (2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ))
            (moreauApprox γ Φ Ψ) g :=
  prop1_literal_false_of_nontrivial ℝ

/-- Concrete specialization of `prop1_literal_false_of_nontrivial` to
`E = EuclideanSpace ℝ (Fin 1)`. -/
theorem prop1_literal_false_euclidean1 :
    ∃ (δ_ϕ δ_ψ : ℝ) (γ : ℝ≥0) (Φ Ψ : EuclideanSpace ℝ (Fin 1) → ℝ),
      0 ≤ δ_ϕ ∧ 0 ≤ δ_ψ ∧ 0 < γ ∧ 0 < 1 - δ_ϕ * (γ : ℝ) ∧ 0 < 1 - δ_ψ * (γ : ℝ) ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ ∧
        NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ ∧
        Continuous Φ ∧ Continuous Ψ ∧
        (∃ c : ℝ, ∀ x, c ≤ moreauApprox γ Φ Ψ x) ∧
        ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          TauCeti.HasLipschitzGrad (2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ))
            (moreauApprox γ Φ Ψ) g :=
  prop1_literal_false_of_nontrivial (EuclideanSpace ℝ (Fin 1))

end Refutation

end Papers.arxiv_2405_18577

end
