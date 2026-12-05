module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_09077.PosDefOps

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Closed Proper Convex Functionals, Minimizers, and Preconditioned Proximal Operators

This module formalizes $\Gamma_0(\mathcal{H})$, global minimizer sets and values, the
`L`-preconditioned proximal subproblem and operator `precondProx`, existence/uniqueness and
subdifferential resolvent equivalence via `CFC.sqrt L` and `TauCeti.moreauYosidaResolvent`, and
non-scalar 2D positive definite operator witnesses for `arXiv:2412.09077v1`.

## Main declarations

* `Papers.arxiv_2412_09077.minimizerSet`, `Papers.arxiv_2412_09077.minValue`,
  `Papers.arxiv_2412_09077.IsClosedProperConvex`: $\Gamma_0(\mathcal{H})$ and minimizers.
* `Papers.arxiv_2412_09077.precondProxObj`, `Papers.arxiv_2412_09077.precondProxSet`,
  `Papers.arxiv_2412_09077.precondProx`,
  `Papers.arxiv_2412_09077.existsUnique_mem_precondProxSet`,
  `Papers.arxiv_2412_09077.eq_precondProx_iff_mem_subdifferential`: preconditioned proximal
  operator and first-order optimality.
* `Papers.arxiv_2412_09077.diagPosDefOp2`, `Papers.arxiv_2412_09077.rankOnePosSemidefOp2`:
  non-scalar 2D operator separation witnesses.

## Source correspondence

* Section 1.1 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 90–108, `\eqref{eq:main}`):
  `Papers.arxiv_2412_09077.IsClosedProperConvex`, `Papers.arxiv_2412_09077.minimizerSet`,
  `Papers.arxiv_2412_09077.minValue`, `Papers.arxiv_2412_09077.precondProx`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2412_09077

section Minimizers

variable {E : Type*}

/-- The set $\Omega = \arg\min_{x \in E} f(x)$ of global minimizers of `f : E → EReal`. -/
def minimizerSet (f : E → EReal) : Set E := {x : E | IsMinOn f univ x}

/-- Definitional formula for `minimizerSet`. -/
theorem minimizerSet_def (f : E → EReal) : minimizerSet f = {x : E | IsMinOn f univ x} := (rfl)

@[simp, grind =]
theorem mem_minimizerSet_iff {f : E → EReal} {x : E} :
    x ∈ minimizerSet f ↔ ∀ y : E, f x ≤ f y := by simp [minimizerSet_def, isMinOn_univ_iff]

/-- Real minimum value `f^* = (⨅ x : E, f x).toReal` of `f : E → EReal`. -/
def minValue (f : E → EReal) : ℝ := (⨅ x : E, f x).toReal

/-- Definitional formula for `minValue`. -/
theorem minValue_def (f : E → EReal) : minValue f = (⨅ x : E, f x).toReal := (rfl)

/-- A global minimizer of a proper functional has finite (non-`⊤`) objective value. -/
theorem minimizer_apply_ne_top {f : E → EReal} (hf : TauCeti.IsProper f) {xStar : E}
    (hxStar : xStar ∈ minimizerSet f) : f xStar ≠ ⊤ :=
  let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ne_top_of_le_ne_top hx₀ (mem_minimizerSet_iff.1 hxStar x₀)

/-- At any global minimizer `xStar ∈ minimizerSet f`, `(f xStar).toReal = minValue f`. -/
theorem minimizer_toReal_eq_minValue {f : E → EReal} {xStar : E}
    (hxStar : xStar ∈ minimizerSet f) : (f xStar).toReal = minValue f := by
  rw [minValue_def, le_antisymm (iInf_le f xStar) (le_iInf (mem_minimizerSet_iff.1 hxStar))]

/-- For proper `f`, `f xStar = (minValue f : EReal)` at every `xStar ∈ minimizerSet f`. -/
theorem minimizer_apply_eq_coe_minValue {f : E → EReal} (hf : TauCeti.IsProper f) {xStar : E}
    (hxStar : xStar ∈ minimizerSet f) : f xStar = (minValue f : EReal) := by
  rw [← minimizer_toReal_eq_minValue hxStar,
    EReal.coe_toReal (minimizer_apply_ne_top hf hxStar) (hf.ne_bot xStar)]

/-- When `f` is proper and has a nonempty minimizer set, `minValue f ≤ (f x).toReal` at every point
`x` in the effective domain `f x ≠ ⊤`. -/
theorem minValue_le_toReal {f : E → EReal} (hf : TauCeti.IsProper f)
    (hΩ : (minimizerSet f).Nonempty) {x : E} (hx : f x ≠ ⊤) : minValue f ≤ (f x).toReal := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  rw [← minimizer_toReal_eq_minValue hxStar]
  exact EReal.toReal_le_toReal (mem_minimizerSet_iff.1 hxStar x) (hf.ne_bot xStar) hx

/-- Nonnegativity of the optimality gap `(f x).toReal - minValue f` on the effective domain when
`f` is proper and `minimizerSet f` is nonempty. -/
theorem sub_minValue_nonneg {f : E → EReal} (hf : TauCeti.IsProper f)
    (hΩ : (minimizerSet f).Nonempty) {x : E} (hx : f x ≠ ⊤) : 0 ≤ (f x).toReal - minValue f :=
  sub_nonneg.2 (minValue_le_toReal hf hΩ hx)

end Minimizers

section ClosedProperConvexAndProxDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Membership in $\Gamma_0(\mathcal{H})$: an extended-real functional `f : H → EReal` is *closed,
proper, and convex* if it is proper (`TauCeti.IsProper f`), lower semicontinuous, and has a convex
real epigraph `{p : H × ℝ | f p.1 ≤ p.2}`. -/
def IsClosedProperConvex (f : H → EReal) : Prop :=
  TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}

/-- Definitional formula for `IsClosedProperConvex`. -/
theorem isClosedProperConvex_def (f : H → EReal) :
    IsClosedProperConvex f ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := (Iff.rfl)

@[simp, grind =]
theorem isClosedProperConvex_iff {f : H → EReal} :
    IsClosedProperConvex f ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := (Iff.rfl)

/-- Properness projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.isProper {f : H → EReal} (hf : IsClosedProperConvex f) :
    TauCeti.IsProper f := hf.1

/-- Lower semicontinuity projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.lowerSemicontinuous {f : H → EReal} (hf : IsClosedProperConvex f) :
    LowerSemicontinuous f := hf.2.1

/-- Epigraph convexity projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.convex_epigraph {f : H → EReal} (hf : IsClosedProperConvex f) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := hf.2.2

/-- A closed proper convex functional never takes the value `⊥`. -/
theorem apply_ne_bot {f : H → EReal} (hf : IsClosedProperConvex f) (x : H) : f x ≠ ⊥ :=
  hf.isProper.ne_bot x

/-- Every continuous convex real-valued function `f : H → ℝ` coerced to `EReal` belongs to
$\Gamma_0(\mathcal{H})$. -/
theorem isClosedProperConvex_coe {f : H → ℝ} (hcont : Continuous f) (hconv : ConvexOn ℝ univ f) :
    IsClosedProperConvex (fun x ↦ (f x : EReal)) := by
  refine ⟨TauCeti.isProper_coe f, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  calc f (a • p.1 + b • q.1)
      ≤ a * f p.1 + b * f q.1 := by simpa [smul_eq_mul] using hconv.2 trivial trivial ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)

/-- Real subgradient inequality: if `g ∈ subdifferential (innerₗ H) f x` and `f z ≠ ⊤`, then
`(f x).toReal - (f z).toReal ≤ ⟪g, x - z⟫_ℝ`. -/
theorem toReal_sub_toReal_le_inner_of_mem_subdifferential {f : H → EReal} {x z g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) f x) (hz : f z ≠ ⊤) :
    (f x).toReal - (f z).toReal ≤ ⟪g, x - z⟫_ℝ := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg hz
  rw [innerₗ_apply_apply, show z - x = -(x - z) by abel, inner_neg_left, real_inner_comm] at hsub
  linarith

/-- Objective functional `x ↦ f x + (2 * τ)⁻¹ * ‖x - y‖_L ^ 2` of the `L`-preconditioned proximal
subproblem at `y` with step parameter `τ`. -/
def precondProxObj (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y x : H) : EReal :=
  f x + (((2 * τ)⁻¹ * normL L (x - y) ^ 2 : ℝ) : EReal)

/-- Definitional formula for `precondProxObj`. -/
theorem precondProxObj_def (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y x : H) :
    precondProxObj L f τ y x = f x + (((2 * τ)⁻¹ * normL L (x - y) ^ 2 : ℝ) : EReal) := (rfl)

/-- Set of global minimizers of `precondProxObj L f τ y` on `H`. -/
def precondProxSet (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y : H) : Set H :=
  {x : H | IsMinOn (precondProxObj L f τ y) univ x}

/-- Definitional formula for `precondProxSet`. -/
theorem precondProxSet_def (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y : H) :
    precondProxSet L f τ y = {x : H | IsMinOn (precondProxObj L f τ y) univ x} := (rfl)

@[simp, grind =]
theorem mem_precondProxSet_iff {L : H →L[ℝ] H} {f : H → EReal} {τ : ℝ} {y x : H} :
    x ∈ precondProxSet L f τ y ↔ ∀ z : H, precondProxObj L f τ y x ≤ precondProxObj L f τ y z := by
  simp [precondProxSet_def, isMinOn_univ_iff]

/-- Single-valued `L`-preconditioned proximal operator choosing an element of
`precondProxSet L f τ y` when nonempty and returning `y` otherwise. -/
def precondProx (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y : H) : H := by
  classical exact if h : (precondProxSet L f τ y).Nonempty then h.some else y

/-- Definitional `dite` formula for `precondProx`. -/
theorem precondProx_def (L : H →L[ℝ] H) (f : H → EReal) (τ : ℝ) (y : H) :
    precondProx L f τ y = @dite H (precondProxSet L f τ y).Nonempty (Classical.propDecidable _)
      (fun h ↦ h.some) (fun _ ↦ y) := (rfl)

/-- Whenever `precondProxSet L f τ y` is nonempty, `precondProx L f τ y` belongs to it. -/
theorem precondProx_mem_of_nonempty {L : H →L[ℝ] H} {f : H → EReal} {τ : ℝ} {y : H}
    (h : (precondProxSet L f τ y).Nonempty) : precondProx L f τ y ∈ precondProxSet L f τ y := by
  rw [precondProx_def]; simp only [h, ↓reduceDIte]; exact h.some_mem

/-- The objective `f` never takes `⊥` at `precondProx L f τ y`. -/
theorem apply_precondProx_ne_bot {L : H →L[ℝ] H} {f : H → EReal} (hf : IsClosedProperConvex f)
    {τ : ℝ} (y : H) : f (precondProx L f τ y) ≠ ⊥ := hf.isProper.ne_bot _

end ClosedProperConvexAndProxDefs

/-! ### Hilbert existence, uniqueness, and subgradient characterization of `precondProx` -/

section PrecondProxHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def posDefSqrtEquiv {L : H →L[ℝ] H} (hL : IsPosDefOp L) : H ≃L[ℝ] H := by
  have hL_nn : 0 ≤ L := ContinuousLinearMap.nonneg_iff_isPositive.mpr hL.isPositive
  have hL_sp : IsStrictlyPositive L := IsStrictlyPositive.iff_of_unital.mpr ⟨hL_nn, hL.isUnit⟩
  exact ContinuousLinearEquiv.ofUnit
    ⟨CFC.sqrt L, L ^ (-(1 / 2 : ℝ)),
      by rw [CFC.sqrt_eq_rpow]; exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hL_sp,
      by rw [CFC.sqrt_eq_rpow]; exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hL_sp⟩

private lemma inner_posDefSqrtEquiv {L : H →L[ℝ] H} (hL : IsPosDefOp L) (u v : H) :
    ⟪posDefSqrtEquiv hL u, posDefSqrtEquiv hL v⟫_ℝ = ⟪L u, v⟫_ℝ := by
  have hL_nn : 0 ≤ L := ContinuousLinearMap.nonneg_iff_isPositive.mpr hL.isPositive
  have hsqrt_pos : (CFC.sqrt L).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (a := L))
  have hmul := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self L hL_nn) u
  rw [mul_apply_eq_comp] at hmul
  change ⟪CFC.sqrt L u, CFC.sqrt L v⟫_ℝ = ⟪L u, v⟫_ℝ
  rw [← hsqrt_pos.isSymmetric.apply_clm (CFC.sqrt L u) v, hmul]

private lemma norm_posDefSqrtEquiv {L : H →L[ℝ] H} (hL : IsPosDefOp L) (u : H) :
    ‖posDefSqrtEquiv hL u‖ = normL L u := by
  rw [normL_def, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_posDefSqrtEquiv]

private lemma isClosedProperConvex_comp_symm {L : H →L[ℝ] H} (hL : IsPosDefOp L)
    {f : H → EReal} (hf : IsClosedProperConvex f) :
    IsClosedProperConvex (fun u ↦ f ((posDefSqrtEquiv hL).symm u)) := by
  set e := posDefSqrtEquiv hL
  refine ⟨TauCeti.isProper_iff.2 ⟨fun u ↦ hf.isProper.ne_bot _,
      let ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top; ⟨e x₀, by simpa using hx₀⟩⟩,
    hf.lowerSemicontinuous.comp e.symm.continuous, ?_⟩
  intro p hp q hq a b ha hb hab
  have hmem := hf.convex_epigraph (x := (e.symm p.1, p.2)) (y := (e.symm q.1, q.2)) hp hq ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, smul_eq_mul] using hmem

private lemma mem_resolvent_posDefSqrtEquiv_iff {L : H →L[ℝ] H} (hL : IsPosDefOp L)
    (f : H → EReal) {τ : ℝ} (hτ : 0 < τ) (y x : H) :
    posDefSqrtEquiv hL x ∈
        TauCeti.moreauYosidaResolvent (fun u ↦ f ((posDefSqrtEquiv hL).symm u))
          (Real.toNNReal τ) (posDefSqrtEquiv hL y) ↔
      x ∈ precondProxSet L f τ y := by
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, mem_precondProxSet_iff]
  have hpen (z : H) :
      ((edist (posDefSqrtEquiv hL y) (posDefSqrtEquiv hL z) ^ 2 /
          (2 * Real.toNNReal τ) : ℝ≥0∞) : EReal) =
        (((2 * τ)⁻¹ * normL L (z - y) ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_nn, dist_eq_norm, ← map_sub,
      norm_posDefSqrtEquiv hL, normL_sub_comm L y z, Real.coe_toNNReal τ hτ.le, div_eq_inv_mul]
  refine ⟨fun h z ↦ ?_, fun h u ↦ ?_⟩
  · have hz := h (posDefSqrtEquiv hL z)
    rwa [(posDefSqrtEquiv hL).symm_apply_apply, (posDefSqrtEquiv hL).symm_apply_apply,
      hpen z, hpen x, ← precondProxObj_def, ← precondProxObj_def] at hz
  · have hu := h ((posDefSqrtEquiv hL).symm u)
    simpa only [precondProxObj_def, ← hpen, (posDefSqrtEquiv hL).apply_symm_apply,
      (posDefSqrtEquiv hL).symm_apply_apply] using hu

private lemma mem_subdifferential_posDefSqrtEquiv_iff {L : H →L[ℝ] H} (hL : IsPosDefOp L)
    (f : H → EReal) (τ : ℝ) (y x : H) :
    τ⁻¹ • (posDefSqrtEquiv hL y - posDefSqrtEquiv hL x) ∈
        TauCeti.subdifferential (innerₗ H) (fun u ↦ f ((posDefSqrtEquiv hL).symm u))
          (posDefSqrtEquiv hL x) ↔
      τ⁻¹ • L (y - x) ∈ TauCeti.subdifferential (innerₗ H) f x := by
  simp only [TauCeti.mem_subdifferential_iff, (posDefSqrtEquiv hL).symm_apply_apply]
  have hpair (z : H) :
      innerₗ H (posDefSqrtEquiv hL z - posDefSqrtEquiv hL x)
          (τ⁻¹ • (posDefSqrtEquiv hL y - posDefSqrtEquiv hL x)) =
        innerₗ H (z - x) (τ⁻¹ • L (y - x)) := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, ← map_sub, ← map_sub, real_inner_smul_right,
      inner_posDefSqrtEquiv hL, hL.isSymmetric.apply_clm (z - x) (y - x),
      ← real_inner_smul_right]
  refine ⟨fun ⟨hb, ht, hall⟩ ↦ ⟨hb, ht, fun z ↦ ?_⟩,
    fun ⟨hb, ht, hall⟩ ↦ ⟨hb, ht, fun u ↦ ?_⟩⟩
  · have hz := hall (posDefSqrtEquiv hL z)
    rwa [hpair z, (posDefSqrtEquiv hL).symm_apply_apply] at hz
  · have hu := hall ((posDefSqrtEquiv hL).symm u)
    rwa [← hpair ((posDefSqrtEquiv hL).symm u), (posDefSqrtEquiv hL).apply_symm_apply] at hu

/-- **Existence and uniqueness of the `L`-preconditioned proximal point.** On a complete real
Hilbert space `H`, for any positive definite operator `L`, `f ∈ Γ₀(H)`, `0 < τ`, and `y : H`,
`precondProxSet L f τ y` contains a unique element. -/
theorem existsUnique_mem_precondProxSet {L : H →L[ℝ] H} {f : H → EReal} (hL : IsPosDefOp L)
    (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) (y : H) :
    ∃! x : H, x ∈ precondProxSet L f τ y := by
  have hf' := isClosedProperConvex_comp_symm hL hf
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  obtain ⟨u, hu, huniq⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent hf'.isProper
    hf'.convex_epigraph hf'.lowerSemicontinuous hτ_nn (posDefSqrtEquiv hL y)
  refine ⟨(posDefSqrtEquiv hL).symm u,
    (mem_resolvent_posDefSqrtEquiv_iff hL f hτ y _).1 (by simpa using hu), fun z hz ↦ ?_⟩
  have hez := huniq (posDefSqrtEquiv hL z) ((mem_resolvent_posDefSqrtEquiv_iff hL f hτ y z).2 hz)
  simpa using congrArg (posDefSqrtEquiv hL).symm hez

/-- Under `hL : IsPosDefOp L`, `hf : IsClosedProperConvex f`, and `0 < τ`, `precondProx L f τ y`
attains the minimum in `precondProxSet L f τ y`. -/
theorem precondProx_mem_precondProxSet {L : H →L[ℝ] H} {f : H → EReal} (hL : IsPosDefOp L)
    (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) (y : H) :
    precondProx L f τ y ∈ precondProxSet L f τ y :=
  precondProx_mem_of_nonempty (existsUnique_mem_precondProxSet hL hf hτ y).exists

/-- Uniqueness characterization: `x = precondProx L f τ y` iff `x ∈ precondProxSet L f τ y`. -/
theorem eq_precondProx_iff_mem_precondProxSet {L : H →L[ℝ] H} {f : H → EReal} (hL : IsPosDefOp L)
    (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) {y x : H} :
    x = precondProx L f τ y ↔ x ∈ precondProxSet L f τ y :=
  ⟨fun h ↦ h ▸ precondProx_mem_precondProxSet hL hf hτ y,
    fun hx ↦ (existsUnique_mem_precondProxSet hL hf hτ y).unique hx
      (precondProx_mem_precondProxSet hL hf hτ y)⟩

/-- **First-order subdifferential characterization of `precondProxSet`.** For `hL : IsPosDefOp L`,
`hf : IsClosedProperConvex f`, and `0 < τ`,
`x ∈ precondProxSet L f τ y ↔ τ⁻¹ • L (y - x) ∈ TauCeti.subdifferential (innerₗ H) f x`. -/
theorem mem_precondProxSet_iff_mem_subdifferential {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) {y x : H} :
    x ∈ precondProxSet L f τ y ↔ τ⁻¹ • L (y - x) ∈ TauCeti.subdifferential (innerₗ H) f x := by
  have hf' := isClosedProperConvex_comp_symm hL hf
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  rw [← mem_resolvent_posDefSqrtEquiv_iff hL f hτ y x,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf'.isProper hf'.convex_epigraph
      hτ_nn,
    Real.coe_toNNReal τ hτ.le, mem_subdifferential_posDefSqrtEquiv_iff hL f τ y x]

/-- **First-order subdifferential characterization of `precondProx`.** For `hL : IsPosDefOp L`,
`hf : IsClosedProperConvex f`, and `0 < τ`,
`x = precondProx L f τ y ↔ τ⁻¹ • L (y - x) ∈ TauCeti.subdifferential (innerₗ H) f x`. -/
theorem eq_precondProx_iff_mem_subdifferential {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) {y x : H} :
    x = precondProx L f τ y ↔ τ⁻¹ • L (y - x) ∈ TauCeti.subdifferential (innerₗ H) f x :=
  (eq_precondProx_iff_mem_precondProxSet hL hf hτ).trans
    (mem_precondProxSet_iff_mem_subdifferential hL hf hτ)

/-- The proximal subgradient `τ⁻¹ • L (y - precondProx L f τ y)` belongs to
`TauCeti.subdifferential (innerₗ H) f (precondProx L f τ y)`. -/
theorem subgrad_precondProx_mem_subdifferential {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) (y : H) :
    τ⁻¹ • L (y - precondProx L f τ y) ∈
      TauCeti.subdifferential (innerₗ H) f (precondProx L f τ y) :=
  (eq_precondProx_iff_mem_subdifferential hL hf hτ).1 rfl

/-- The objective `f` is finite (not `⊤`) at `precondProx L f τ y`. -/
theorem apply_precondProx_ne_top {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) (y : H) :
    f (precondProx L f τ y) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (subgrad_precondProx_mem_subdifferential hL hf hτ y)

end PrecondProxHilbert

section ConcreteWitnesses

private def e0Vec2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private def e1Vec2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private lemma inner_e0Vec2_self : ⟪e0Vec2, e0Vec2⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e0Vec2]

private lemma inner_e0Vec2_e1Vec2 : ⟪e0Vec2, e1Vec2⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e0Vec2, e1Vec2]

/-- Non-scalar anisotropic positive definite operator `diag(5, 2) = 2 I + 3 |e₀⟩⟨e₀|` on
`EuclideanSpace ℝ (Fin 2)`. -/
def diagPosDefOp2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (3 : ℝ) • (innerSL ℝ e0Vec2).smulRight e0Vec2

/-- Rank-one positive semidefinite (non-coercive) orthogonal projection `|e₀⟩⟨e₀|` onto the first
coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
def rankOnePosSemidefOp2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ e0Vec2).smulRight e0Vec2

private lemma isSymmetric_rankOnePosSemidefOp2 : rankOnePosSemidefOp2.IsSymmetric := by
  intro x y
  change ⟪rankOnePosSemidefOp2 x, y⟫_ℝ = ⟪x, rankOnePosSemidefOp2 y⟫_ℝ
  simp only [rankOnePosSemidefOp2, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x e0Vec2]
  ring

/-- `diagPosDefOp2` is a non-scalar positive definite operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPosDefOp_diagPosDefOp2_and_nonscalar :
    IsPosDefOp diagPosDefOp2 ∧
      ∀ c : ℝ, diagPosDefOp2 ≠ c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨isPosDefOp_iff.2 ⟨?_, 2, by positivity, fun x ↦ ?_⟩, fun c hc ↦ ?_⟩
  · exact (LinearMap.IsSymmetric.id.smul (c := (2 : ℝ)) (by simp)).add
      (isSymmetric_rankOnePosSemidefOp2.smul (c := (3 : ℝ)) (by simp))
  · simp only [diagPosDefOp2, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ⟪e0Vec2, x⟫_ℝ]
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (DFunLike.congr_fun hc e0Vec2)
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (DFunLike.congr_fun hc e1Vec2)
    simp only [diagPosDefOp2, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_e0Vec2_self,
      inner_e0Vec2_e1Vec2, zero_smul, smul_zero, add_zero, one_smul] at h0 h1
    have h0' : (2 : ℝ) * 1 + 3 * 1 = c * 1 := by simpa [e0Vec2] using h0
    have h1' : (2 : ℝ) * 1 = c * 1 := by simpa [e1Vec2] using h1
    linarith

/-- `rankOnePosSemidefOp2` is nonzero and positive semidefinite (`IsPositive`), yet fails
`IsPosDefOp` because its kernel contains the second basis vector. -/
theorem isPositive_and_not_isPosDefOp_rankOnePosSemidefOp2 :
    rankOnePosSemidefOp2 ≠ 0 ∧ rankOnePosSemidefOp2.IsPositive ∧
      ¬ IsPosDefOp rankOnePosSemidefOp2 := by
  refine ⟨fun h0 ↦ ?_, (ContinuousLinearMap.isPositive_iff _).2 ⟨isSymmetric_rankOnePosSemidefOp2,
    fun x ↦ ?_⟩, fun hpos ↦ ?_⟩
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (DFunLike.congr_fun h0 e0Vec2)
    simp only [rankOnePosSemidefOp2, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_e0Vec2_self, one_smul, zero_apply] at h
    norm_num [e0Vec2] at h
  · simp only [rankOnePosSemidefOp2, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left, ← sq]
    exact sq_nonneg _
  · obtain ⟨_, m, hm, hcoer⟩ := isPosDefOp_iff.1 hpos
    have hm1 := hcoer e1Vec2
    have hne1 : ‖e1Vec2‖ = 1 := by simp [e1Vec2]
    simp only [rankOnePosSemidefOp2, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_e0Vec2_e1Vec2, zero_smul, inner_zero_left, hne1, one_pow, mul_one] at hm1
    linarith

end ConcreteWitnesses

end Papers.arxiv_2412_09077
