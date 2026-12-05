module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Weakly Convex Constraint Sets and Quadratic Outer Approximations

Shared problem definitions, weakly convex extended-real functions, abstract
`Φ_lsc`-subgradients, quadratic tangent minorants, outer approximation sets, and their
geometric interpretation as complements of open balls.

## Main declarations

* `Papers.arxiv_2409_14895.IsProperEReal`, `Papers.arxiv_2409_14895.effDom`,
  `Papers.arxiv_2409_14895.quadTilt`, `Papers.arxiv_2409_14895.IsWeaklyConvexEReal`:
  properness, effective domain, quadratic tilt `f + a ‖·‖^2`, and `ρ`-weak convexity for
  extended-real functions `E → EReal`, bridged to `TauCeti.GeodesicallyConvex` and
  `NonsmoothOptimization.IsWeaklyConvex`.
* `Papers.arxiv_2409_14895.quadMinorantFun`, `Papers.arxiv_2409_14895.PhiLsc`,
  `Papers.arxiv_2409_14895.PhiLscZero`, `Papers.arxiv_2409_14895.abstractSubdiff`:
  quadratic elementary functions and `Φ_lsc`-subdifferentials, with their exact equivalence to
  Moreau convex subdifferentials of `quadTilt`.
* `Papers.arxiv_2409_14895.eq_sSup_phiLsc_of_isWeaklyConvexEReal`: abstract convexity
  representation of proper lsc weakly convex functions as pointwise suprema of `Φ_lsc`
  minorants.
* `Papers.arxiv_2409_14895.quadTangent`,
  `Papers.arxiv_2409_14895.quadTangent_le_of_mem_abstractSubdiff`: quadratic tangent minorant
  `L(φ, x₀)`.
* `Papers.arxiv_2409_14895.quadObj`, `Papers.arxiv_2409_14895.feasibleSet`,
  `Papers.arxiv_2409_14895.violatedSet`, `Papers.arxiv_2409_14895.optVal`,
  `Papers.arxiv_2409_14895.solutionSet`: Problem `(P)` carriers and optimality predicates.
* `Papers.arxiv_2409_14895.outerApproxSet`,
  `Papers.arxiv_2409_14895.outerApproxSet_succ`,
  `Papers.arxiv_2409_14895.quadTangent_self_pos_of_mem_violatedSet`,
  `Papers.arxiv_2409_14895.feasibleSet_subset_outerApproxSet`: outer approximation sets `O_k`,
  recursion, and outer approximation inclusion.
* `Papers.arxiv_2409_14895.cutBallCenter`, `Papers.arxiv_2409_14895.cutBallRadius`,
  `Papers.arxiv_2409_14895.quadTangent_nonpos_iff_not_mem_ball`: geometric sphere-cut
  characterization.
* `Papers.arxiv_2409_14895.isCompact_sublevel_quadObj`,
  `Papers.arxiv_2409_14895.exists_isMinOn_quadObj_of_isClosed`: compactness of sublevel sets
  and attainment of the quadratic objective on nonempty closed subsets of finite-dimensional
  real inner product spaces.

## Source correspondence

Formalizes Section 3 of `CopyWeakConv.tex` (`arXiv:2409.14895v1`):
* Equations , , , ,
  , , .
* Lemma  (`CopyWeakConv.tex:496-514`).
* Definition  (`CopyWeakConv.tex:554-573`).
* Lemma  (`CopyWeakConv.tex:584-593`).
* Lemma  (`CopyWeakConv.tex:601-640`).

## Formalization notes

None. (Minor notational slips in the source—writing `(ρ_i / 2)`-weakly convex in
, `(ℝ^n)^k` for the `(k + 1)`-tuple in ,
and `b_{j,k} ∈ ℝ` for `b_{j,k} ∈ ℝ^n` in —are normalized silently.)
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Effective Domain and Proper Extended-Real Functions -/

section ProperEReal

variable {E : Type*}

/-- Effective domain `{x | f x ≠ ⊤}` of an extended-real function `f : E → EReal`. -/
def effDom (f : E → EReal) : Set E := {x : E | f x ≠ ⊤}

theorem effDom_def (f : E → EReal) : effDom f = {x : E | f x ≠ ⊤} := by rfl

@[simp]
theorem mem_effDom_iff {f : E → EReal} {x : E} : x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

/-- An extended-real function `f : E → EReal` is proper if it never takes the value `⊥` and is
finite at some point. -/
def IsProperEReal (f : E → EReal) : Prop :=
  (∀ x : E, f x ≠ ⊥) ∧ (effDom f).Nonempty

theorem isProperEReal_def (f : E → EReal) :
    IsProperEReal f = ((∀ x : E, f x ≠ ⊥) ∧ (effDom f).Nonempty) := by rfl

@[simp]
theorem isProperEReal_iff {f : E → EReal} :
    IsProperEReal f ↔ (∀ x : E, f x ≠ ⊥) ∧ ∃ x : E, f x ≠ ⊤ := Iff.rfl

theorem IsProperEReal.ne_bot {f : E → EReal} (hf : IsProperEReal f) (x : E) : f x ≠ ⊥ :=
  hf.1 x

theorem IsProperEReal.nonempty_effDom {f : E → EReal} (hf : IsProperEReal f) :
    (effDom f).Nonempty :=
  hf.2

end ProperEReal

/-! ### Quadratic Tilts and Weak Convexity -/

section QuadTilt

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic tilt `x ↦ f x + a * ‖x‖ ^ 2` of an extended-real function `f : E → EReal`. -/
def quadTilt (a : ℝ) (f : E → EReal) (x : E) : EReal :=
  f x + ((a * ‖x‖ ^ 2 : ℝ) : EReal)

theorem quadTilt_def (a : ℝ) (f : E → EReal) :
    quadTilt a f = fun x ↦ f x + ((a * ‖x‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem quadTilt_apply (a : ℝ) (f : E → EReal) (x : E) :
    quadTilt a f x = f x + ((a * ‖x‖ ^ 2 : ℝ) : EReal) := by rfl

theorem quadTilt_zero (f : E → EReal) (x : E) : quadTilt 0 f x = f x := by
  simp [quadTilt_apply]

theorem quadTilt_ne_bot_iff {a : ℝ} {f : E → EReal} {x : E} :
    quadTilt a f x ≠ ⊥ ↔ f x ≠ ⊥ := by
  rw [quadTilt_apply, ne_eq, EReal.add_eq_bot_iff]
  have hc : ((a * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  tauto

theorem quadTilt_ne_top_iff {a : ℝ} {f : E → EReal} {x : E} :
    quadTilt a f x ≠ ⊤ ↔ f x ≠ ⊤ := by
  rw [quadTilt_apply, ne_eq, EReal.add_eq_top_iff]
  have h1 : ((a * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have h2 : ((a * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  tauto

@[simp]
theorem effDom_quadTilt (a : ℝ) (f : E → EReal) : effDom (quadTilt a f) = effDom f := by
  ext x
  exact quadTilt_ne_top_iff

theorem toReal_quadTilt {a : ℝ} {f : E → EReal} {x : E}
    (htop : f x ≠ ⊤) (hbot : f x ≠ ⊥) :
    (quadTilt a f x).toReal = (f x).toReal + a * ‖x‖ ^ 2 := by
  rw [quadTilt_apply, EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

theorem IsProperEReal.quadTilt {a : ℝ} {f : E → EReal} (hf : IsProperEReal f) :
    IsProperEReal (quadTilt a f) := by
  refine ⟨fun x ↦ quadTilt_ne_bot_iff.mpr (hf.1 x), ?_⟩
  rw [effDom_quadTilt]
  exact hf.2

private lemma exists_real_gt_of_lt_top {y : EReal} (hy : y < ⊤) :
    ∃ r : ℝ, y < (r : EReal) := by
  rcases eq_or_ne y ⊥ with rfl | hbot
  · exact ⟨0, EReal.bot_lt_coe 0⟩
  · have htop : y ≠ ⊤ := ne_of_lt hy
    refine ⟨y.toReal + 1, ?_⟩
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_lt_coe_iff]
    linarith

private lemma exists_real_between {y : EReal} {b : ℝ} (hy : y < (b : EReal)) :
    ∃ r : ℝ, y < (r : EReal) ∧ r < b := by
  rcases eq_or_ne y ⊥ with rfl | hbot
  · exact ⟨b - 1, EReal.bot_lt_coe _, by linarith⟩
  · have htop : y ≠ ⊤ := ne_top_of_lt hy
    have hlt : y.toReal < b := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
      exact hy
    refine ⟨(y.toReal + b) / 2, ?_, by linarith⟩
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_lt_coe_iff]
    linarith

/-- Adding a continuous quadratic term preserves lower semicontinuity of an extended-real
function never attaining `⊥`. -/
theorem lowerSemicontinuous_quadTilt {a : ℝ} {f : E → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (quadTilt a f) := by
  intro x y hy
  have hc : Continuous (fun z : E ↦ a * ‖z‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · have hy_top : y < ⊤ := by
      rw [quadTilt_apply, htop, EReal.top_add_coe] at hy
      exact hy
    obtain ⟨r, hry⟩ := exists_real_gt_of_lt_top hy_top
    have hf_ev : ∀ᶠ z in 𝓝 x, (((r - (a * ‖x‖ ^ 2 - 1) : ℝ) : EReal)) < f z := by
      apply hlsc x
      change (((r - (a * ‖x‖ ^ 2 - 1) : ℝ) : EReal)) < f x
      rw [htop]
      exact EReal.coe_lt_top _
    have hq_ev : ∀ᶠ z in 𝓝 x, a * ‖x‖ ^ 2 - 1 < a * ‖z‖ ^ 2 :=
      hc.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf_ev, hq_ev] with z hfz hqz
    have hsum : (((r - (a * ‖x‖ ^ 2 - 1) : ℝ) : EReal) +
        ((a * ‖x‖ ^ 2 - 1 : ℝ) : EReal)) < quadTilt a f z :=
      EReal.add_lt_add hfz (EReal.coe_lt_coe_iff.mpr hqz)
    rw [← EReal.coe_add, sub_add_cancel] at hsum
    exact lt_trans hry hsum
  · have hfx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal htop (hbot x)
    have hy' : y < (((f x).toReal + a * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [quadTilt_apply, ← hfx_coe, ← EReal.coe_add] at hy
      exact hy
    obtain ⟨r, hry, hrb⟩ := exists_real_between hy'
    set δ : ℝ := ((f x).toReal + a * ‖x‖ ^ 2 - r) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    have hf_ev : ∀ᶠ z in 𝓝 x, (((f x).toReal - δ : ℝ) : EReal) < f z := by
      apply hlsc x (((f x).toReal - δ : ℝ) : EReal)
      change (((f x).toReal - δ : ℝ) : EReal) < f x
      conv_rhs => rw [← hfx_coe]
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hq_ev : ∀ᶠ z in 𝓝 x, a * ‖x‖ ^ 2 - δ < a * ‖z‖ ^ 2 :=
      hc.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf_ev, hq_ev] with z hfz hqz
    have hsum : (((f x).toReal - δ : ℝ) : EReal) + ((a * ‖x‖ ^ 2 - δ : ℝ) : EReal) <
        quadTilt a f z :=
      EReal.add_lt_add hfz (EReal.coe_lt_coe_iff.mpr hqz)
    rw [← EReal.coe_add] at hsum
    have heq : (f x).toReal - δ + (a * ‖x‖ ^ 2 - δ) = r := by rw [hδ_def]; linarith
    rw [heq] at hsum
    exact lt_trans hry hsum

end QuadTilt

section WeakConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extended-real function `f : E → EReal` is `ρ`-weakly convex if `f + (ρ / 2) ‖·‖^2` has a
convex epigraph. -/
def IsWeaklyConvexEReal (ρ : ℝ) (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | quadTilt (ρ / 2) f p.1 ≤ p.2}

theorem isWeaklyConvexEReal_def (ρ : ℝ) (f : E → EReal) :
    IsWeaklyConvexEReal ρ f = Convex ℝ {p : E × ℝ | quadTilt (ρ / 2) f p.1 ≤ p.2} := by rfl

@[simp]
theorem isWeaklyConvexEReal_iff {ρ : ℝ} {f : E → EReal} :
    IsWeaklyConvexEReal ρ f ↔ Convex ℝ {p : E × ℝ | quadTilt (ρ / 2) f p.1 ≤ p.2} := Iff.rfl

/-- Equivalence between `IsWeaklyConvexEReal ρ f` and `TauCeti.GeodesicallyConvex (-ρ) f` for
functions never attaining `⊥`. -/
theorem isWeaklyConvexEReal_iff_geodesicallyConvex {ρ : ℝ} {f : E → EReal}
    (hbot : ∀ x : E, f x ≠ ⊥) :
    IsWeaklyConvexEReal ρ f ↔ TauCeti.GeodesicallyConvex (-ρ) f := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot, isWeaklyConvexEReal_iff]
  have hset : {p : E × ℝ | quadTilt (ρ / 2) f p.1 ≤ p.2} =
      {p : E × ℝ | f p.1 - (((-ρ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, quadTilt_apply, neg_div, neg_mul, EReal.coe_neg]
    rw [sub_eq_add_neg, neg_neg]
  rw [hset]

/-- Monotonicity of `IsWeaklyConvexEReal` in the weak-convexity modulus: adding a nonnegative
quadratic preserves convexity of the epigraph. -/
theorem IsWeaklyConvexEReal.convex_epigraph_quadTilt {ρ a : ℝ} {f : E → EReal}
    (hf : IsWeaklyConvexEReal ρ f) (hbot : ∀ x : E, f x ≠ ⊥) (ha : ρ / 2 ≤ a) :
    Convex ℝ {p : E × ℝ | quadTilt a f p.1 ≤ p.2} := by
  have hgc : TauCeti.GeodesicallyConvex (-ρ) f :=
    (isWeaklyConvexEReal_iff_geodesicallyConvex hbot).mp hf
  have hgc' : TauCeti.GeodesicallyConvex (-(2 * a)) f := hgc.mono (by linarith)
  have hwc' : IsWeaklyConvexEReal (2 * a) f :=
    (isWeaklyConvexEReal_iff_geodesicallyConvex hbot).mpr hgc'
  simpa [isWeaklyConvexEReal_iff, mul_div_cancel_left₀ _ (two_ne_zero)] using hwc'

theorem IsWeaklyConvexEReal.mono {ρ₁ ρ₂ : ℝ} {f : E → EReal}
    (hf : IsWeaklyConvexEReal ρ₁ f) (hbot : ∀ x : E, f x ≠ ⊥) (hρ : ρ₁ ≤ ρ₂) :
    IsWeaklyConvexEReal ρ₂ f :=
  hf.convex_epigraph_quadTilt hbot (by linarith)

/-- Exact bridge between `IsWeaklyConvexEReal` for real-valued functions coerced to `EReal` and
`NonsmoothOptimization.IsWeaklyConvex`. -/
theorem isWeaklyConvexEReal_coe_iff {ρ : ℝ} {f : E → ℝ} :
    IsWeaklyConvexEReal ρ (fun x ↦ (f x : EReal)) ↔ NonsmoothOptimization.IsWeaklyConvex ρ f := by
  rw [isWeaklyConvexEReal_iff, NonsmoothOptimization.isWeaklyConvex_iff]
  have hconv :=
    TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set E))
      (u := fun x : E ↦ f x + (ρ / 2) * ‖x‖ ^ 2)
  rw [hconv]
  have hset : {p : E × ℝ | quadTilt (ρ / 2) (fun x ↦ (f x : EReal)) p.1 ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ (Set.univ : Set E) then
        ((f p.1 + (ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) else ⊤) ≤ p.2} := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, quadTilt_apply, Set.mem_univ, ↓reduceIte]
    rw [← EReal.coe_add]
  rw [hset]

end WeakConvexity

/-! ### Abstract `Φ_lsc`-Subgradients and Quadratic Tangent Minorants -/

section AbstractSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elementary quadratic minorant `x ↦ -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c`. -/
def quadMinorantFun (a : ℝ) (b : E) (c : ℝ) (x : E) : ℝ :=
  -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c

theorem quadMinorantFun_def (a : ℝ) (b : E) (c : ℝ) :
    quadMinorantFun a b c = fun x ↦ -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c := by rfl

@[simp]
theorem quadMinorantFun_apply (a : ℝ) (b : E) (c : ℝ) (x : E) :
    quadMinorantFun a b c x = -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c := by rfl

theorem quadMinorantFun_zero (a : ℝ) (b : E) (c : ℝ) :
    quadMinorantFun a b c 0 = c := by
  simp [quadMinorantFun_apply]

theorem continuous_quadMinorantFun (a : ℝ) (b : E) (c : ℝ) :
    Continuous (quadMinorantFun a b c) := by
  have h : quadMinorantFun a b c = fun x : E ↦ -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c :=
    quadMinorantFun_def a b c
  rw [h]
  exact ((continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.inner continuous_id')).add continuous_const

/-- The class `Φ_lsc^i` of quadratic functions `x ↦ -a * ‖x‖^2 + ⟪b, x⟫ + c` with `a ≥ ρ / 2`. -/
def PhiLsc (ρ : ℝ) : Set (E → ℝ) :=
  {φ : E → ℝ | ∃ (a : ℝ) (b : E) (c : ℝ), ρ / 2 ≤ a ∧ φ = quadMinorantFun a b c}

theorem phiLsc_def (ρ : ℝ) :
    PhiLsc (E := E) ρ =
      {φ : E → ℝ | ∃ (a : ℝ) (b : E) (c : ℝ), ρ / 2 ≤ a ∧ φ = quadMinorantFun a b c} := by rfl

@[simp]
theorem mem_phiLsc_iff {ρ : ℝ} {φ : E → ℝ} :
    φ ∈ PhiLsc ρ ↔ ∃ (a : ℝ) (b : E) (c : ℝ), ρ / 2 ≤ a ∧ φ = quadMinorantFun a b c := Iff.rfl

/-- The normalized subclass `Φ_lsc^{i,0} = {φ ∈ Φ_lsc^i | φ 0 = 0}`. -/
def PhiLscZero (ρ : ℝ) : Set (E → ℝ) :=
  {φ ∈ PhiLsc ρ | φ 0 = 0}

theorem phiLscZero_def (ρ : ℝ) : PhiLscZero (E := E) ρ = {φ ∈ PhiLsc ρ | φ 0 = 0} := by rfl

@[simp]
theorem mem_phiLscZero_iff {ρ : ℝ} {φ : E → ℝ} :
    φ ∈ PhiLscZero ρ ↔ ∃ (a : ℝ) (b : E), ρ / 2 ≤ a ∧ φ = quadMinorantFun a b 0 := by
  constructor
  · rintro ⟨⟨a, b, c, ha, rfl⟩, h0⟩
    simp only [quadMinorantFun_zero] at h0
    exact ⟨a, b, ha, h0 ▸ rfl⟩
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨⟨a, b, 0, ha, rfl⟩, quadMinorantFun_zero a b 0⟩

/-- Abstract `Φ_lsc`-convexity representation (equation ): a proper, lower
semicontinuous, `ρ`-weakly convex function on a Hilbert space is the pointwise supremum of its
minorants in `Φ_lsc ρ`. -/
theorem eq_sSup_phiLsc_of_isWeaklyConvexEReal [CompleteSpace E] {ρ : ℝ} {f : E → EReal}
    (hprop : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hwc : IsWeaklyConvexEReal ρ f)
    (x₀ : E) :
    f x₀ = sSup {(φ x₀ : EReal) | (φ : E → ℝ) (_ : φ ∈ PhiLsc ρ)
      (_ : ∀ x : E, (φ x : EReal) ≤ f x)} := by
  apply le_antisymm
  · rw [le_sSup_iff]
    intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨t, hbt, htf⟩ := exists_between hlt
    have ht_ne_top : t ≠ ⊤ := ne_top_of_lt htf
    have ht_ne_bot : t ≠ ⊥ := by
      intro hbot_eq
      rw [hbot_eq] at hbt
      exact not_lt_bot hbt
    have ht_coe : (t.toReal : EReal) = t := EReal.coe_toReal ht_ne_top ht_ne_bot
    have hgt : ((t.toReal + (ρ / 2) * ‖x₀‖ ^ 2 : ℝ) : EReal) < quadTilt (ρ / 2) f x₀ := by
      rw [quadTilt_apply, EReal.coe_add, ht_coe]
      exact EReal.add_lt_add_right_coe htf _
    have hlsc_tilt : LowerSemicontinuous (quadTilt (ρ / 2) f) :=
      lowerSemicontinuous_quadTilt hprop.ne_bot hlsc
    have hbot_tilt : ∀ x, quadTilt (ρ / 2) f x ≠ ⊥ := fun x ↦
      quadTilt_ne_bot_iff.mpr (hprop.ne_bot x)
    obtain ⟨ℓ, c, hle, heq_at⟩ :=
      TauCeti.exists_affine_le_of_lt hwc hlsc_tilt hbot_tilt hgt
    let v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv : ∀ x : E, ℓ x = ⟪v, x⟫ := fun x ↦ by
      simp [v]
    let φ : E → ℝ := quadMinorantFun (ρ / 2) v c
    have hφ_mem : φ ∈ PhiLsc ρ := ⟨ρ / 2, v, c, le_rfl, rfl⟩
    have hφ_le : ∀ x : E, (φ x : EReal) ≤ f x := by
      intro x
      have hx := hle x
      rw [hv x, quadTilt_apply] at hx
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · simp [htop]
      · have hfx := EReal.coe_toReal htop (hprop.ne_bot x)
        rw [← hfx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
        rw [← hfx, EReal.coe_le_coe_iff]
        dsimp only [φ]
        rw [quadMinorantFun_apply]
        linarith
    have hφ_le_b : (φ x₀ : EReal) ≤ b := hb ⟨φ, hφ_mem, hφ_le, rfl⟩
    have hφ_eq_t : (φ x₀ : EReal) = t := by
      rw [← ht_coe, EReal.coe_eq_coe_iff]
      rw [hv x₀] at heq_at
      dsimp only [φ]
      rw [quadMinorantFun_apply]
      linarith
    rw [hφ_eq_t] at hφ_le_b
    exact not_lt_of_ge hφ_le_b hbt
  · refine sSup_le ?_
    rintro _ ⟨φ, _, hle, rfl⟩
    exact hle x₀

/-- Abstract `Φ_lsc`-subdifferential `∂_lsc f(x₀)`: the set of `φ ∈ Φ_lsc^{i,0}` such that
`x₀ ∈ dom f` and `f(x₀) + (φ(x) - φ(x₀)) ≤ f(x)` for all `x`. -/
def abstractSubdiff (ρ : ℝ) (f : E → EReal) (x₀ : E) : Set (E → ℝ) :=
  {φ ∈ PhiLscZero ρ | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
    ∀ x : E, f x₀ + ((φ x - φ x₀ : ℝ) : EReal) ≤ f x}

theorem abstractSubdiff_def (ρ : ℝ) (f : E → EReal) (x₀ : E) :
    abstractSubdiff ρ f x₀ =
      {φ ∈ PhiLscZero ρ | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ x : E, f x₀ + ((φ x - φ x₀ : ℝ) : EReal) ≤ f x} := by rfl

@[simp]
theorem mem_abstractSubdiff_iff {ρ : ℝ} {f : E → EReal} {x₀ : E} {φ : E → ℝ} :
    φ ∈ abstractSubdiff ρ f x₀ ↔
      φ ∈ PhiLscZero ρ ∧ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ x : E, f x₀ + ((φ x - φ x₀ : ℝ) : EReal) ≤ f x := Iff.rfl

/-- Equivalence (equation ): `φ(x) = -a ‖x‖^2 + ⟪b, x⟫` belongs to
`∂_lsc f(x₀)` (with `a ≥ ρ / 2`) if and only if `b` belongs to the Moreau convex subdifferential
`∂(f + a ‖·‖^2)(x₀)`. -/
theorem quadMinorantFun_mem_abstractSubdiff_iff {ρ a : ℝ} {f : E → EReal} {x₀ b : E}
    (ha : ρ / 2 ≤ a) :
    quadMinorantFun a b 0 ∈ abstractSubdiff ρ f x₀ ↔
      b ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) x₀ := by
  rw [mem_abstractSubdiff_iff, TauCeti.mem_subdifferential_iff]
  have hmem : quadMinorantFun a b 0 ∈ PhiLscZero ρ :=
    mem_phiLscZero_iff.mpr ⟨a, b, ha, rfl⟩
  rw [quadTilt_ne_bot_iff, quadTilt_ne_top_iff]
  refine ⟨fun ⟨_, hbot, htop, hineq⟩ ↦ ⟨hbot, htop, ?_⟩,
    fun ⟨hbot, htop, hineq⟩ ↦ ⟨hmem, hbot, htop, ?_⟩⟩
  · intro x
    have hx := hineq x
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [quadTilt_apply, quadTilt_apply, hfx, EReal.top_add_coe]
      exact le_top
    · have hfx_bot : f x ≠ ⊥ := by
        intro h
        rw [h] at hx
        have hne :
            f x₀ + ((quadMinorantFun a b 0 x - quadMinorantFun a b 0 x₀ : ℝ) : EReal) ≠ ⊥ := by
          rw [ne_eq, EReal.add_eq_bot_iff]
          exact not_or.mpr ⟨hbot, EReal.coe_ne_bot _⟩
        exact hne (le_bot_iff.mp hx)
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hfx hfx_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      rw [quadTilt_apply, quadTilt_apply, ← EReal.coe_toReal htop hbot,
        ← EReal.coe_toReal hfx hfx_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      rw [innerₗ_apply_apply, real_inner_comm b (x - x₀), inner_sub_right]
      rw [quadMinorantFun_apply, quadMinorantFun_apply] at hx
      linarith
  · intro x
    have hx := hineq x
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx]
      exact le_top
    · have hfx_bot : f x ≠ ⊥ := by
        intro h
        have hqb : quadTilt a f x = ⊥ := by
          rw [quadTilt_apply, h, EReal.bot_add]
        rw [hqb] at hx
        have hne : quadTilt a f x₀ + ((innerₗ E (x - x₀) b : ℝ) : EReal) ≠ ⊥ := by
          rw [ne_eq, EReal.add_eq_bot_iff]
          exact not_or.mpr ⟨quadTilt_ne_bot_iff.mpr hbot, EReal.coe_ne_bot _⟩
        exact hne (le_bot_iff.mp hx)
      rw [quadTilt_apply, quadTilt_apply, ← EReal.coe_toReal htop hbot,
        ← EReal.coe_toReal hfx hfx_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hfx hfx_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [innerₗ_apply_apply, real_inner_comm b (x - x₀), inner_sub_right] at hx
      rw [quadMinorantFun_apply, quadMinorantFun_apply]
      linarith

end AbstractSubdiff

section QuadTangent

variable {E : Type*}

/-- Quadratic tangent minorant `L(φ, x₀)(x) = φ x + ((f x₀).toReal - φ x₀)`. -/
def quadTangent (φ : E → ℝ) (f : E → EReal) (x₀ : E) (x : E) : ℝ :=
  φ x + ((f x₀).toReal - φ x₀)

theorem quadTangent_def (φ : E → ℝ) (f : E → EReal) (x₀ : E) :
    quadTangent φ f x₀ = fun x ↦ φ x + ((f x₀).toReal - φ x₀) := by rfl

@[simp]
theorem quadTangent_apply (φ : E → ℝ) (f : E → EReal) (x₀ : E) (x : E) :
    quadTangent φ f x₀ x = φ x + ((f x₀).toReal - φ x₀) := by rfl

theorem quadTangent_self (φ : E → ℝ) (f : E → EReal) (x₀ : E) :
    quadTangent φ f x₀ x₀ = (f x₀).toReal := by
  simp [quadTangent_apply]

end QuadTangent

section QuadTangentInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem continuous_quadTangent_of_mem_phiLsc {ρ : ℝ} {φ : E → ℝ} (hφ : φ ∈ PhiLsc ρ)
    (f : E → EReal) (x₀ : E) :
    Continuous (quadTangent φ f x₀) := by
  rcases hφ with ⟨a, b, c, _, rfl⟩
  have h : quadTangent (quadMinorantFun a b c) f x₀ =
      fun x ↦ quadMinorantFun a b c x + ((f x₀).toReal - quadMinorantFun a b c x₀) :=
    quadTangent_def _ _ _
  rw [h]
  exact (continuous_quadMinorantFun a b c).add continuous_const

/-- If `φ ∈ ∂_lsc f(x₀)`, then `quadTangent φ f x₀` is a quadratic tangent minorant of `f`
agreeing with `f` at `x₀`. -/
theorem quadTangent_le_of_mem_abstractSubdiff {ρ : ℝ} {f : E → EReal} {x₀ : E} {φ : E → ℝ}
    (hφ : φ ∈ abstractSubdiff ρ f x₀) (x : E) :
    (quadTangent φ f x₀ x : EReal) ≤ f x := by
  rcases hφ with ⟨_, hbot, htop, hineq⟩
  have hx := hineq x
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add] at hx
  have heq : (f x₀).toReal + (φ x - φ x₀) = quadTangent φ f x₀ x := by
    simp only [quadTangent_apply]
    ring
  rwa [heq] at hx

/-- Explicit quadratic form of `quadTangent (quadMinorantFun a b 0) f x₀`. -/
theorem quadTangent_quadMinorantFun (a : ℝ) (b : E) (f : E → EReal) (x₀ x : E) :
    quadTangent (quadMinorantFun a b 0) f x₀ x =
      -a * ‖x‖ ^ 2 + ⟪b, x⟫ + (a * ‖x₀‖ ^ 2 - ⟪b, x₀⟫ + (f x₀).toReal) := by
  simp only [quadTangent_apply, quadMinorantFun_apply, add_zero]
  ring

end QuadTangentInner

/-! ### Problem `(P)`, Outer Approximation Sets, and Geometric Ball Complement -/

section ProblemSets

variable {E : Type*}

/-- Feasible set `A = {x | ∀ i, f i x ≤ 0}` of Problem `(P)`. -/
def feasibleSet {ι : Type*} (f : ι → E → EReal) : Set E :=
  {x : E | ∀ i : ι, f i x ≤ 0}

theorem feasibleSet_def {ι : Type*} (f : ι → E → EReal) :
    feasibleSet f = {x : E | ∀ i : ι, f i x ≤ 0} := by rfl

@[simp]
theorem mem_feasibleSet_iff {ι : Type*} {f : ι → E → EReal} {x : E} :
    x ∈ feasibleSet f ↔ ∀ i : ι, f i x ≤ 0 := Iff.rfl

theorem isClosed_feasibleSet [TopologicalSpace E] {ι : Type*} {f : ι → E → EReal}
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) :
    IsClosed (feasibleSet f) := by
  have heq : feasibleSet f = ⋂ i : ι, {x : E | f i x ≤ (0 : EReal)} := by
    ext x
    simp [feasibleSet_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ (hlsc i).isClosed_preimage (0 : EReal)

/-- Index set `I(x) = {i | 0 < f i x}` of violated constraints at `x`. -/
def violatedSet {ι : Type*} (f : ι → E → EReal) (x : E) : Set ι :=
  {i : ι | (0 : EReal) < f i x}

theorem violatedSet_def {ι : Type*} (f : ι → E → EReal) (x : E) :
    violatedSet f x = {i : ι | (0 : EReal) < f i x} := by rfl

@[simp]
theorem mem_violatedSet_iff {ι : Type*} {f : ι → E → EReal} {x : E} {i : ι} :
    i ∈ violatedSet f x ↔ (0 : EReal) < f i x := Iff.rfl

theorem violatedSet_eq_empty_iff_mem_feasibleSet {ι : Type*} {f : ι → E → EReal} {x : E} :
    violatedSet f x = ∅ ↔ x ∈ feasibleSet f := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_violatedSet_iff, not_lt, mem_feasibleSet_iff]

/-- Outer approximation set `O_k` built from iterates `x 0, ..., x k` and abstract subgradients
`φ l i` at violated constraints `i ∈ I(x l)`. -/
def outerApproxSet {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (k : ℕ) : Set E :=
  {y : E | ∀ ℓ ≤ k, ∀ i ∈ violatedSet f (x ℓ), quadTangent (φ ℓ i) (f i) (x ℓ) y ≤ 0}

theorem outerApproxSet_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (k : ℕ) :
    outerApproxSet f x φ k =
      {y : E | ∀ ℓ ≤ k, ∀ i ∈ violatedSet f (x ℓ),
        quadTangent (φ ℓ i) (f i) (x ℓ) y ≤ 0} := by rfl

@[simp]
theorem mem_outerApproxSet_iff {ι : Type*} {f : ι → E → EReal} {x : ℕ → E}
    {φ : ℕ → ι → E → ℝ} {k : ℕ} {y : E} :
    y ∈ outerApproxSet f x φ k ↔
      ∀ ℓ ≤ k, ∀ i ∈ violatedSet f (x ℓ), quadTangent (φ ℓ i) (f i) (x ℓ) y ≤ 0 := Iff.rfl

/-- Recursive representation (equation ):
`O_{k+1} = {y | ∀ i ∈ I(x_{k+1}), L_i(φ_{k+1, i}, x_{k+1})(y) ≤ 0} ∩ O_k`. -/
theorem outerApproxSet_succ {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (k : ℕ) :
    outerApproxSet f x φ (k + 1) =
      {y : E | ∀ i ∈ violatedSet f (x (k + 1)),
        quadTangent (φ (k + 1) i) (f i) (x (k + 1)) y ≤ 0} ∩ outerApproxSet f x φ k := by
  ext y
  simp only [mem_outerApproxSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h (k + 1) le_rfl, fun ℓ hℓ ↦ h ℓ (Nat.le_succ_of_le hℓ)⟩
  · rintro ⟨h1, h2⟩ ℓ hℓ
    rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
    · exact h1
    · exact h2 ℓ (Nat.lt_succ_iff.mp hlt)

theorem outerApproxSet_antitone {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) :
    Antitone (outerApproxSet f x φ) := by
  intro k₁ k₂ hk y hy ℓ hℓ
  exact hy ℓ (le_trans hℓ hk)

end ProblemSets

section QuadObjective

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic objective `J(x) = (1 / 2) * ‖x - z‖ ^ 2` of Problem `(P)`. -/
def quadObj (z : E) (x : E) : ℝ := (1 / 2 : ℝ) * ‖x - z‖ ^ 2

theorem quadObj_def (z : E) : quadObj z = fun x ↦ (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by rfl

@[simp]
theorem quadObj_apply (z x : E) : quadObj z x = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by rfl

theorem quadObj_self (z : E) : quadObj z z = 0 := by
  simp [quadObj_apply]

theorem quadObj_nonneg (z x : E) : 0 ≤ quadObj z x := by
  rw [quadObj_apply]
  positivity

theorem continuous_quadObj (z : E) : Continuous (quadObj z) := by
  rw [quadObj_def]
  exact continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)

/-- Lower level set `lev_{≤ α} J = {x | J(x) ≤ α}` of the quadratic objective `quadObj z`. -/
def quadObjSublevel (z : E) (α : ℝ) : Set E := {x : E | quadObj z x ≤ α}

theorem quadObjSublevel_def (z : E) (α : ℝ) :
    quadObjSublevel z α = {x : E | quadObj z x ≤ α} := by rfl

@[simp]
theorem mem_quadObjSublevel_iff {z x : E} {α : ℝ} :
    x ∈ quadObjSublevel z α ↔ quadObj z x ≤ α := Iff.rfl

theorem quadObjSublevel_eq_closedBall {z : E} {α : ℝ} (hα : 0 ≤ α) :
    quadObjSublevel z α = Metric.closedBall z (Real.sqrt (2 * α)) := by
  ext x
  rw [mem_quadObjSublevel_iff, quadObj_apply, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
    linarith
  · intro h
    have hsq := (Real.le_sqrt (norm_nonneg _) (by linarith)).mp h
    linarith

theorem isCompact_sublevel_quadObj [NormedSpace ℝ E] [FiniteDimensional ℝ E] (z : E) (α : ℝ) :
    IsCompact (quadObjSublevel z α) := by
  by_cases hα : 0 ≤ α
  · rw [quadObjSublevel_eq_closedBall hα]
    exact isCompact_closedBall z (Real.sqrt (2 * α))
  · have hempty : quadObjSublevel z α = ∅ := by
      ext x
      simp only [mem_quadObjSublevel_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hα) (quadObj_nonneg z x)
    rw [hempty]
    exact isCompact_empty

/-- Existence of a global minimizer of `quadObj z` on any nonempty closed subset of a
finite-dimensional real normed space. -/
theorem exists_isMinOn_quadObj_of_isClosed [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (z : E) {S : Set E} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ x₀ ∈ S, IsMinOn (quadObj z) S x₀ := by
  obtain ⟨y₀, hy₀⟩ := hne
  let K : Set E := S ∩ quadObjSublevel z (quadObj z y₀)
  have hK_compact : IsCompact K := (isCompact_sublevel_quadObj z (quadObj z y₀)).inter_left hS
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, mem_quadObjSublevel_iff.mpr le_rfl⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_quadObj z).continuousOn
  refine ⟨x₀, hx₀K.1, fun y hy ↦ ?_⟩
  by_cases hyK : quadObj z y ≤ quadObj z y₀
  · exact hx₀min ⟨hy, mem_quadObjSublevel_iff.mpr hyK⟩
  · exact le_trans (mem_quadObjSublevel_iff.mp hx₀K.2) (le_of_not_ge hyK)

/-- Optimal value `J^* = inf_{x ∈ A} J(x)` of Problem `(P)`. -/
def optVal {ι : Type*} (f : ι → E → EReal) (z : E) : ℝ :=
  sInf (quadObj z '' feasibleSet f)

theorem optVal_def {ι : Type*} (f : ι → E → EReal) (z : E) :
    optVal f z = sInf (quadObj z '' feasibleSet f) := by rfl

theorem bddBelow_quadObj_image (z : E) (S : Set E) :
    BddBelow (quadObj z '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact quadObj_nonneg z x⟩

theorem optVal_nonneg {ι : Type*} (f : ι → E → EReal) (z : E) :
    0 ≤ optVal f z := by
  by_cases hne : (feasibleSet f).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨x, _, rfl⟩; exact quadObj_nonneg z x)
  · rw [optVal_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

theorem optVal_le_of_mem_feasibleSet {ι : Type*} {f : ι → E → EReal} {z x : E}
    (hx : x ∈ feasibleSet f) :
    optVal f z ≤ quadObj z x :=
  csInf_le (bddBelow_quadObj_image z (feasibleSet f)) ⟨x, hx, rfl⟩

/-- Global solution set `S_A = Argmin_{x ∈ A} J(x)` of Problem `(P)`. -/
def solutionSet {ι : Type*} (f : ι → E → EReal) (z : E) : Set E :=
  {x ∈ feasibleSet f | IsMinOn (quadObj z) (feasibleSet f) x}

theorem solutionSet_def {ι : Type*} (f : ι → E → EReal) (z : E) :
    solutionSet f z = {x ∈ feasibleSet f | IsMinOn (quadObj z) (feasibleSet f) x} := by rfl

@[simp]
theorem mem_solutionSet_iff {ι : Type*} {f : ι → E → EReal} {z x : E} :
    x ∈ solutionSet f z ↔ x ∈ feasibleSet f ∧ IsMinOn (quadObj z) (feasibleSet f) x := Iff.rfl

theorem mem_solutionSet_iff_optVal {ι : Type*} {f : ι → E → EReal} {z x : E} :
    x ∈ solutionSet f z ↔ x ∈ feasibleSet f ∧ quadObj z x = optVal f z := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ (optVal_le_of_mem_feasibleSet hx)⟩
    exact le_csInf ⟨quadObj z x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
  · rintro ⟨hx, hval⟩
    exact ⟨hx, fun y hy ↦ hval.symm ▸ optVal_le_of_mem_feasibleSet hy⟩

end QuadObjective

section OuterApproxInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isClosed_outerApproxSet {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal}
    {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {k : ℕ}
    (hφ : ∀ ℓ ≤ k, ∀ i ∈ violatedSet f (x ℓ), φ ℓ i ∈ PhiLsc (ρ i)) :
    IsClosed (outerApproxSet f x φ k) := by
  have heq : outerApproxSet f x φ k =
      ⋂ (ℓ : ℕ) (_ : ℓ ≤ k) (i : ι) (_ : i ∈ violatedSet f (x ℓ)),
        {y : E | quadTangent (φ ℓ i) (f i) (x ℓ) y ≤ 0} := by
    ext y
    simp [outerApproxSet_def]
  rw [heq]
  exact isClosed_iInter fun ℓ ↦ isClosed_iInter fun hℓ ↦ isClosed_iInter fun i ↦
    isClosed_iInter fun hi ↦
      isClosed_le (continuous_quadTangent_of_mem_phiLsc (hφ ℓ hℓ i hi) (f i) (x ℓ))
        continuous_const

/-- At a violated constraint `i ∈ I(x_k)` where `φ_k^i ∈ ∂_lsc f_i(x_k)`, the tangent minorant
equals `f_i(x_k) > 0` at `x_k`. -/
theorem quadTangent_self_pos_of_mem_violatedSet {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal}
    {x₀ : E} {i : ι} {φ : E → ℝ}
    (hi : i ∈ violatedSet f x₀) (hφ : φ ∈ abstractSubdiff (ρ i) (f i) x₀) :
    (quadTangent φ (f i) x₀ x₀ : EReal) = f i x₀ ∧ 0 < quadTangent φ (f i) x₀ x₀ := by
  rw [quadTangent_self]
  have hcoe : ((f i x₀).toReal : EReal) = f i x₀ := EReal.coe_toReal hφ.2.2.1 hφ.2.1
  refine ⟨hcoe, ?_⟩
  rw [← EReal.coe_lt_coe_iff, EReal.coe_zero, hcoe]
  exact hi

/-- The feasible set `A` is contained in the outer approximation set `O_k`. -/
theorem feasibleSet_subset_outerApproxSet {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal}
    {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {k : ℕ}
    (hφ : ∀ ℓ ≤ k, ∀ i ∈ violatedSet f (x ℓ), φ ℓ i ∈ abstractSubdiff (ρ i) (f i) (x ℓ)) :
    feasibleSet f ⊆ outerApproxSet f x φ k := by
  intro y hy ℓ hℓ i hi
  have hle := quadTangent_le_of_mem_abstractSubdiff (hφ ℓ hℓ i hi) y
  have hle0 : (quadTangent (φ ℓ i) (f i) (x ℓ) y : EReal) ≤ (0 : EReal) :=
    le_trans hle (hy i)
  exact EReal.coe_le_coe_iff.mp (by simpa using hle0)

/-- Center `b / (2 a)` of the excluded open ball for a quadratic cut with curvature `a > 0`. -/
def cutBallCenter (a : ℝ) (b : E) : E := (2 * a)⁻¹ • b

theorem cutBallCenter_def (a : ℝ) (b : E) : cutBallCenter a b = (2 * a)⁻¹ • b := by rfl

/-- Radius `√(‖x₀ - b / (2 a)‖^2 + (f x₀).toReal / a)` of the excluded open ball. -/
def cutBallRadius (a : ℝ) (b : E) (f : E → EReal) (x₀ : E) : ℝ :=
  Real.sqrt (‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a)

theorem cutBallRadius_def (a : ℝ) (b : E) (f : E → EReal) (x₀ : E) :
    cutBallRadius a b f x₀ = Real.sqrt (‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a) := by
  rfl

private lemma quadTangent_ball_identity {a : ℝ} {b x₀ x : E} {f : E → EReal} (ha : a ≠ 0) :
    quadTangent (quadMinorantFun a b 0) f x₀ x =
      a * (‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a - ‖x - cutBallCenter a b‖ ^ 2) := by
  have hcomplete : ∀ y : E,
      a * ‖y - cutBallCenter a b‖ ^ 2 =
        a * ‖y‖ ^ 2 - ⟪b, y⟫ + a * ‖cutBallCenter a b‖ ^ 2 := by
    intro y
    rw [norm_sub_sq_real, cutBallCenter_def, real_inner_smul_right, real_inner_comm y b]
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    field_simp [h2a]
  rw [quadTangent_quadMinorantFun]
  have hx := hcomplete x
  have hx₀ := hcomplete x₀
  have hmul : a * ((f x₀).toReal / a) = (f x₀).toReal := mul_div_cancel₀ _ ha
  linarith

/-- For `a > 0`, the quadratic cut `L(φ, x₀)(x) ≤ 0` with `φ(x) = -a ‖x‖^2 + ⟪b, x⟫` describes
precisely the complement of the open ball centered at `b / (2 a)` with radius
`√(‖x₀ - b / (2 a)‖^2 + f(x₀) / a)`. -/
theorem quadTangent_nonpos_iff_not_mem_ball {a : ℝ} {b x₀ x : E} {f : E → EReal}
    (ha : 0 < a) :
    quadTangent (quadMinorantFun a b 0) f x₀ x ≤ 0 ↔
      x ∉ Metric.ball (cutBallCenter a b) (cutBallRadius a b f x₀) := by
  rw [quadTangent_ball_identity ha.ne', Metric.mem_ball, not_lt, dist_eq_norm, cutBallRadius_def]
  constructor
  · intro h
    have hsub : ‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a -
        ‖x - cutBallCenter a b‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h ha
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, by linarith⟩
  · intro h
    have hsq : ‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a ≤
        ‖x - cutBallCenter a b‖ ^ 2 :=
      ((Real.sqrt_le_iff).mp h).2
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)

/-- Boundary sphere characterization: `L(φ, x₀)(x) = 0` iff `‖x - b / (2 a)‖ = r_k` (for
`0 ≤ (f x₀).toReal`). -/
theorem quadTangent_eq_zero_iff_norm_eq {a : ℝ} {b x₀ x : E} {f : E → EReal}
    (ha : 0 < a) (hnonneg : 0 ≤ (f x₀).toReal) :
    quadTangent (quadMinorantFun a b 0) f x₀ x = 0 ↔
      ‖x - cutBallCenter a b‖ = cutBallRadius a b f x₀ := by
  have hrad_nonneg : 0 ≤ ‖x₀ - cutBallCenter a b‖ ^ 2 + (f x₀).toReal / a :=
    add_nonneg (sq_nonneg _) (div_nonneg hnonneg ha.le)
  rw [quadTangent_ball_identity ha.ne', mul_eq_zero, or_iff_right ha.ne', sub_eq_zero,
    cutBallRadius_def]
  constructor
  · intro h
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  · intro h
    rw [h, Real.sq_sqrt hrad_nonneg]

end OuterApproxInner

end Papers.arxiv_2409_14895
