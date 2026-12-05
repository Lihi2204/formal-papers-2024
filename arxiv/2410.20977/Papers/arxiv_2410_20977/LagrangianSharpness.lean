module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Papers.arxiv_2410_20977.GapFunction

import TauCeti.Data.EReal.Operations

/-!
# Section 3.1: Modified Duality Gap Function, Sharpness, and Inf-Sharpness

Formalization of Subsection 3.1 (`Sharpness`, excluding Examples 2–5 which reside in
`LagrangianExamples.lean`) of Bednarczuk, Tran, and Syga,
*Primal-dual algorithm for weakly convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.modGapFun`: modified duality gap function
  $\mathcal{H}_{\mathcal{K}}(x, y) := \inf_{(\bar{x}, \bar{y}) \in S}
  \{\mathcal{K}(x, \bar{y}) - \mathcal{K}(\bar{x}, y)\}$.
* `Papers.arxiv_2410_20977.iInf_le_modGapFun_le_iSup_le_gapFun`: sandwich bounds between
  the global infimum, $\mathcal{H}_{\mathcal{K}}$, the supremum over $S$, and
  $\mathcal{G}_{\mathcal{K}}$.
* `Papers.arxiv_2410_20977.IsSharpLagrangian`: sharpness of $\mathcal{K}$.
* `Papers.arxiv_2410_20977.IsInfSharpLagrangian`: inf-sharpness of $\mathcal{K}$, together
  with `IsInfSharpLagrangian.isSharpLagrangian`.
* `Papers.arxiv_2410_20977.scaledModGapFun`: quadratically scaled modified gap $\mathcal{I}$,
  with `modGapFun_le_scaledModGapFun` and `scaledModGapFun_eq_zero_iff_mem_saddlePointSet`.
* `Papers.arxiv_2410_20977.subsingleton_saddlePointSet_of_stronglyConvex` and
  `Papers.arxiv_2410_20977.eq_of_modGapFun_lagrangian_eq_zero`: zero-set characterization of
  `modGapFun (lagrangian f g L)` under strong convexity of `f` and `g⋆`.

## Source correspondence

* Definition 4 (`\label{def: sharpness Lagrangian nonseparable}`, `main.tex:603-614`):
  `IsSharpLagrangian`.
* Equations (12)–(13) (`main.tex:680-688`): `modGapFun`, `iInf_le_modGapFun_le_iSup_le_gapFun`.
* Definition 5 (`\label{def: sharpness inf-Lagrangian}`, `main.tex:697-707`):
  `IsInfSharpLagrangian`, `IsInfSharpLagrangian.isSharpLagrangian`.
* Zero-set and scaled gap discussion (`main.tex:710-721`):
  `subsingleton_saddlePointSet_of_stronglyConvex`, `eq_of_modGapFun_lagrangian_eq_zero`,
  `scaledModGapFun`, `modGapFun_le_scaledModGapFun`,
  `scaledModGapFun_eq_zero_iff_mem_saddlePointSet`.

## Formalization Notes

None in Subsection 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Modified duality gap, sharpness, inf-sharpness, and scaled modified gap -/

section SaddleGeneral

variable {X Y : Type*}

/-- Modified duality gap function
`ℋ_K(x, y) := inf_{(x*, y*) ∈ saddlePointSet K} (K(x, y*) - K(x*, y))`. -/
def modGapFun (K : X → Y → EReal) (z : WithLp 2 (X × Y)) : EReal :=
  ⨅ s : saddlePointSet K, (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2)

/-- Definitional formula for `modGapFun`. -/
theorem modGapFun_def (K : X → Y → EReal) :
    modGapFun K = fun z ↦ ⨅ s : saddlePointSet K, (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2) :=
  rfl

/-- Applied formula for `modGapFun`. -/
@[simp, grind =]
theorem modGapFun_apply (K : X → Y → EReal) (z : WithLp 2 (X × Y)) :
    modGapFun K z = ⨅ s : saddlePointSet K, (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2) :=
  rfl

/-- Upper bound on `modGapFun K z` by evaluating at any saddle point `s`. -/
theorem modGapFun_le {K : X → Y → EReal} (z : WithLp 2 (X × Y)) {s : WithLp 2 (X × Y)}
    (hs : s ∈ saddlePointSet K) :
    modGapFun K z ≤ K z.ofLp.1 s.ofLp.2 - K s.ofLp.1 z.ofLp.2 :=
  iInf_le (fun t : saddlePointSet K ↦ K z.ofLp.1 t.1.ofLp.2 - K t.1.ofLp.1 z.ofLp.2) ⟨s, hs⟩

/-- Lower bound characterization for `modGapFun`. -/
theorem le_modGapFun_iff {K : X → Y → EReal} {z : WithLp 2 (X × Y)} {a : EReal} :
    a ≤ modGapFun K z ↔
      ∀ s ∈ saddlePointSet K, a ≤ K z.ofLp.1 s.ofLp.2 - K s.ofLp.1 z.ofLp.2 :=
  ⟨fun h s hs ↦ h.trans (modGapFun_le z (s := s) hs), fun h ↦ le_iInf fun s ↦ h s.1 s.2⟩

/-- Nonnegativity of `modGapFun` when values along `saddlePointSet K` avoid conflicting
infinities. -/
theorem modGapFun_nonneg {K : X → Y → EReal}
    (hguard : ∀ s ∈ saddlePointSet K, (∀ x : X, K x s.ofLp.2 ≠ ⊥) ∧ (∀ y : Y, K s.ofLp.1 y ≠ ⊤))
    (z : WithLp 2 (X × Y)) :
    0 ≤ modGapFun K z := by
  rw [le_modGapFun_iff]
  intro s hs
  obtain ⟨hnb, hnt⟩ := hguard s hs
  have hle : K s.ofLp.1 z.ofLp.2 ≤ K z.ofLp.1 s.ofLp.2 :=
    (mem_saddlePointSet_iff.1 hs) z.ofLp.1 z.ofLp.2
  have hb := hnb z.ofLp.1
  have ht := hnt z.ofLp.2
  rcases eq_or_ne (K z.ofLp.1 s.ofLp.2) ⊤ with hzt | hzt
  · rw [hzt]
    rcases eq_or_ne (K s.ofLp.1 z.ofLp.2) ⊥ with hsb | hsb
    · rw [hsb, sub_eq_add_neg, EReal.neg_bot, EReal.top_add_top]; exact le_top
    · rw [← EReal.coe_toReal ht hsb, EReal.top_sub_coe]; exact le_top
  rcases eq_or_ne (K s.ofLp.1 z.ofLp.2) ⊥ with hsb | hsb
  · rw [hsb, sub_eq_add_neg, EReal.neg_bot, ← EReal.coe_toReal hzt hb, EReal.coe_add_top]
    exact le_top
  rw [← EReal.coe_toReal hzt hb, ← EReal.coe_toReal ht hsb, ← EReal.coe_sub]
  rw [← EReal.coe_toReal hzt hb, ← EReal.coe_toReal ht hsb, EReal.coe_le_coe_iff] at hle
  exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hle)

/-- At any saddle point avoiding conflicting infinities along `saddlePointSet K`,
`modGapFun K z = 0`. -/
theorem modGapFun_eq_zero_of_mem_saddlePointSet {K : X → Y → EReal}
    (hguard : ∀ s ∈ saddlePointSet K, (∀ x : X, K x s.ofLp.2 ≠ ⊥) ∧ (∀ y : Y, K s.ofLp.1 y ≠ ⊤))
    {z : WithLp 2 (X × Y)} (hz : z ∈ saddlePointSet K) :
    modGapFun K z = 0 := by
  refine le_antisymm ?_ (modGapFun_nonneg hguard z)
  obtain ⟨hnb, hnt⟩ := hguard z hz
  have hval : K z.ofLp.1 z.ofLp.2 - K z.ofLp.1 z.ofLp.2 = 0 := by
    rw [← EReal.coe_toReal (hnt z.ofLp.2) (hnb z.ofLp.1), ← EReal.coe_sub, sub_self, EReal.coe_zero]
  exact (modGapFun_le z hz).trans hval.le

/-- Sandwich inequalities relating the global infimum, `modGapFun`, the supremum over
`saddlePointSet K`, and `gapFun` when `saddlePointSet K` is nonempty. -/
theorem iInf_le_modGapFun_le_iSup_le_gapFun {K : X → Y → EReal}
    (hS : (saddlePointSet K).Nonempty) (z : WithLp 2 (X × Y)) :
    (⨅ p : X × Y, (K z.ofLp.1 p.2 - K p.1 z.ofLp.2)) ≤ modGapFun K z ∧
      modGapFun K z ≤ (⨆ s : saddlePointSet K, (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2)) ∧
      (⨆ s : saddlePointSet K, (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2)) ≤ gapFun K z := by
  obtain ⟨s₀, hs₀⟩ := hS
  have : Nonempty (saddlePointSet K) := ⟨⟨s₀, hs₀⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · exact le_iInf fun s ↦ iInf_le (fun p : X × Y ↦ K z.ofLp.1 p.2 - K p.1 z.ofLp.2) s.1.ofLp
  · exact iInf_le_iSup
  · exact iSup_le fun s ↦ le_iSup (fun p : X × Y ↦ K z.ofLp.1 p.2 - K p.1 z.ofLp.2) s.1.ofLp

end SaddleGeneral

section SaddleMetric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Sharpness of `K : X → Y → EReal`: `saddlePointSet K` is nonempty, `μ > 0`, and
`μ * dist z (saddlePointSet K) ≤ gapFun K z` everywhere on `WithLp 2 (X × Y)`. -/
def IsSharpLagrangian (K : X → Y → EReal) (μ : ℝ) : Prop :=
  (saddlePointSet K).Nonempty ∧ 0 < μ ∧
    ∀ z : WithLp 2 (X × Y), ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ gapFun K z

/-- Definitional characterization of `IsSharpLagrangian`. -/
theorem isSharpLagrangian_def (K : X → Y → EReal) (μ : ℝ) :
    IsSharpLagrangian K μ ↔
      (saddlePointSet K).Nonempty ∧ 0 < μ ∧
        ∀ z : WithLp 2 (X × Y),
          ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ gapFun K z :=
  Iff.rfl

/-- Simplification equivalence for `IsSharpLagrangian`. -/
@[simp, grind =]
theorem isSharpLagrangian_iff {K : X → Y → EReal} {μ : ℝ} :
    IsSharpLagrangian K μ ↔
      (saddlePointSet K).Nonempty ∧ 0 < μ ∧
        ∀ z : WithLp 2 (X × Y),
          ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ gapFun K z :=
  Iff.rfl

/-- Inf-sharpness of `K : X → Y → EReal`: `saddlePointSet K` is nonempty, `μ > 0`, and
`μ * dist z (saddlePointSet K) ≤ modGapFun K z` everywhere on `WithLp 2 (X × Y)`. -/
def IsInfSharpLagrangian (K : X → Y → EReal) (μ : ℝ) : Prop :=
  (saddlePointSet K).Nonempty ∧ 0 < μ ∧
    ∀ z : WithLp 2 (X × Y), ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ modGapFun K z

/-- Definitional characterization of `IsInfSharpLagrangian`. -/
theorem isInfSharpLagrangian_def (K : X → Y → EReal) (μ : ℝ) :
    IsInfSharpLagrangian K μ ↔
      (saddlePointSet K).Nonempty ∧ 0 < μ ∧
        ∀ z : WithLp 2 (X × Y),
          ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ modGapFun K z :=
  Iff.rfl

/-- Simplification equivalence for `IsInfSharpLagrangian`. -/
@[simp, grind =]
theorem isInfSharpLagrangian_iff {K : X → Y → EReal} {μ : ℝ} :
    IsInfSharpLagrangian K μ ↔
      (saddlePointSet K).Nonempty ∧ 0 < μ ∧
        ∀ z : WithLp 2 (X × Y),
          ((μ * Metric.infDist z (saddlePointSet K) : ℝ) : EReal) ≤ modGapFun K z :=
  Iff.rfl

/-- Every `μ`-inf-sharp Lagrangian is `μ`-sharp. -/
theorem IsInfSharpLagrangian.isSharpLagrangian {K : X → Y → EReal} {μ : ℝ}
    (h : IsInfSharpLagrangian K μ) :
    IsSharpLagrangian K μ := by
  refine ⟨h.1, h.2.1, fun z ↦ ?_⟩
  have ⟨_, h2, h3⟩ := iInf_le_modGapFun_le_iSup_le_gapFun h.1 z
  exact (h.2.2 z).trans (h2.trans h3)

/-- Scaled modified duality gap function
`ℐ_K(x, y) := inf_{(x', y') ∈ S} (K(x, y') - K(x', y) + (β / 2) ‖(x, y) - (x', y')‖²)`. -/
def scaledModGapFun (K : X → Y → EReal) (β : ℝ) (z : WithLp 2 (X × Y)) : EReal :=
  ⨅ s : saddlePointSet K,
    (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2 + ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal))

/-- Definitional formula for `scaledModGapFun`. -/
theorem scaledModGapFun_def (K : X → Y → EReal) (β : ℝ) :
    scaledModGapFun K β = fun z ↦
      ⨅ s : saddlePointSet K,
        (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2 + ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal)) :=
  rfl

/-- Applied formula for `scaledModGapFun`. -/
@[simp, grind =]
theorem scaledModGapFun_apply (K : X → Y → EReal) (β : ℝ) (z : WithLp 2 (X × Y)) :
    scaledModGapFun K β z =
      ⨅ s : saddlePointSet K,
        (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2 + ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal)) :=
  rfl

/-- For `β ≥ 0`, `modGapFun K z ≤ scaledModGapFun K β z`. -/
theorem modGapFun_le_scaledModGapFun {K : X → Y → EReal} {β : ℝ} (hβ : 0 ≤ β)
    (z : WithLp 2 (X × Y)) :
    modGapFun K z ≤ scaledModGapFun K β z := by
  refine le_iInf fun s ↦ ?_
  refine le_trans (modGapFun_le z s.2) ?_
  have hnn : (0 : EReal) ≤ ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (mul_nonneg (by linarith) (sq_nonneg _))
  simpa using add_le_add_right hnn (K z.ofLp.1 s.1.ofLp.2 - K s.1.ofLp.1 z.ofLp.2)

end SaddleMetric

/-! ### Modified gap properties and zero sets on the composite Lagrangian -/

section SaddleLagrangian

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Nonnegativity of `modGapFun (lagrangian f g L)`. -/
theorem modGapFun_nonneg_lagrangian [CompleteSpace Y] {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    0 ≤ modGapFun (lagrangian f g L) z := by
  refine modGapFun_nonneg (fun s hs ↦ ?_) z
  obtain ⟨hsx, hsy, _, _⟩ := mem_saddlePointSet_lagrangian_effDom hf hg hg_conv hg_lsc L hs
  exact ⟨fun x ↦ lagrangian_ne_bot_of_ne_top hf.ne_bot L x hsy,
    fun y ↦ lagrangian_ne_top_of_ne_top hg L hsx y⟩

/-- At any saddle point of `lagrangian f g L`, `modGapFun (lagrangian f g L) z = 0`. -/
theorem modGapFun_lagrangian_eq_zero_of_mem_saddlePointSet [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {z : WithLp 2 (X × Y)} (hz : z ∈ saddlePointSet (lagrangian f g L)) :
    modGapFun (lagrangian f g L) z = 0 := by
  refine le_antisymm ?_ (modGapFun_nonneg_lagrangian hf hg hg_conv hg_lsc L z)
  obtain ⟨_, _, hbot, htop⟩ := mem_saddlePointSet_lagrangian_effDom hf hg hg_conv hg_lsc L hz
  have hval : lagrangian f g L z.ofLp.1 z.ofLp.2 - lagrangian f g L z.ofLp.1 z.ofLp.2 = 0 := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  exact (modGapFun_le z hz).trans hval.le

private lemma mem_subdifferential_of_mem_saddlePointSet [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {s : WithLp 2 (X × Y)} (hs : s ∈ saddlePointSet (lagrangian f g L)) :
    -(ContinuousLinearMap.adjoint L s.ofLp.2) ∈ TauCeti.subdifferential (innerₗ X) f s.ofLp.1 ∧
      L s.ofLp.1 ∈
        TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) s.ofLp.2 := by
  obtain ⟨hsx, hsy, _, _⟩ := mem_saddlePointSet_lagrangian_effDom hf hg hg_conv hg_lsc L hs
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦ by
    obtain ⟨w₀, hw₀⟩ := hg.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f s.ofLp.1 = rf :=
    ⟨(f s.ofLp.1).toReal, (EReal.coe_toReal hsx (hf.ne_bot s.ofLp.1)).symm⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2 = rg :=
    ⟨(TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal,
      (EReal.coe_toReal hsy (hgs_bot s.ofLp.2)).symm⟩
  have h12 := mem_saddlePointSet_iff_le.1 hs
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hf.ne_bot _, hsx, fun x ↦ ?_⟩
    have hle := h12.2 x
    rcases eq_or_ne (f x) ⊤ with hxt | hxt
    · rw [hxt]; exact le_top
    obtain ⟨rx, hrx⟩ : ∃ rx : ℝ, f x = rx :=
      ⟨(f x).toReal, (EReal.coe_toReal hxt (hf.ne_bot x)).symm⟩
    rw [lagrangian_of_ne_top g L hsx s.ofLp.2, lagrangian_of_ne_top g L hxt s.ofLp.2,
      hrf, hrg, hrx, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub,
      inner_sub_left, hrf, hrx, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hgs_bot _, hsy, fun y ↦ ?_⟩
    have hle := h12.1 y
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
    · rw [hyt]; exact le_top
    obtain ⟨ry, hry⟩ : ∃ ry : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g y = ry :=
      ⟨(TauCeti.fenchelConjugate (innerₗ Y) g y).toReal,
        (EReal.coe_toReal hyt (hgs_bot y)).symm⟩
    rw [lagrangian_of_ne_top g L hsx y, lagrangian_of_ne_top g L hsx s.ofLp.2,
      hrf, hrg, hry, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm (L s.ofLp.1) y,
      real_inner_comm (L s.ofLp.1) s.ofLp.2, hrg, hry, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private lemma lagrangian_diff_ge_strong_sq [CompleteSpace X] [CompleteSpace Y]
    {ρ_f ρ_gs : ℝ} {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_str : VariationalAnalysis.IsStronglyConvexWith ρ_f f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hgs_str : VariationalAnalysis.IsStronglyConvexWith ρ_gs
      (TauCeti.fenchelConjugate (innerₗ Y) g))
    (L : X →L[ℝ] Y) {s : WithLp 2 (X × Y)} (hs : s ∈ saddlePointSet (lagrangian f g L))
    (z : WithLp 2 (X × Y)) :
    ((ρ_f / 2 * ‖z.ofLp.1 - s.ofLp.1‖ ^ 2 + ρ_gs / 2 * ‖z.ofLp.2 - s.ofLp.2‖ ^ 2 : ℝ) : EReal) ≤
      lagrangian f g L z.ofLp.1 s.ofLp.2 - lagrangian f g L s.ofLp.1 z.ofLp.2 := by
  obtain ⟨hsx, hsy, _, _⟩ :=
    mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs
  obtain ⟨hs_f, hs_gs⟩ :=
    mem_subdifferential_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L hs
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦ by
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  rcases eq_or_ne (f z.ofLp.1) ⊤ with hzt | hzt
  · rw [lagrangian_of_eq_top g L hzt s.ofLp.2]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) ⊤ with hyt | hyt
    · rw [lagrangian_of_ne_top g L hsx z.ofLp.2]
      have hsub : f s.ofLp.1 + (⟪L s.ofLp.1, z.ofLp.2⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 = ⊥ := by
        rw [hyt, EReal.sub_top]
      rw [hsub, EReal.top_sub_bot]
      exact le_top
    · have hnb := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L s.ofLp.1 hyt
      have hnt := lagrangian_ne_top_of_ne_top hg_prop L hsx z.ofLp.2
      rw [← EReal.coe_toReal hnt hnb, EReal.top_sub_coe]
      exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) ⊤ with hyt | hyt
  · have hnt := lagrangian_ne_top_of_ne_top hg_prop L hzt s.ofLp.2
    have hnb := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L z.ofLp.1 hsy
    rw [lagrangian_of_ne_top g L hsx z.ofLp.2]
    have hsub : f s.ofLp.1 + (⟪L s.ofLp.1, z.ofLp.2⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 = ⊥ := by
      rw [hyt, EReal.sub_top]
    rw [hsub, ← EReal.coe_toReal hnt hnb, EReal.coe_sub_bot]
    exact le_top
  have h1 := hf_str.toReal_add_inner_add_sq_le hs_f hzt
  have h2 := hgs_str.toReal_add_inner_add_sq_le hs_gs hyt
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left] at h1
  rw [inner_sub_left, real_inner_comm (L s.ofLp.1) z.ofLp.2,
    real_inner_comm (L s.ofLp.1) s.ofLp.2] at h2
  rw [lagrangian_of_ne_top g L hzt s.ofLp.2, lagrangian_of_ne_top g L hsx z.ofLp.2,
    ← EReal.coe_toReal hzt (hf_prop.ne_bot z.ofLp.1),
    ← EReal.coe_toReal hsx (hf_prop.ne_bot s.ofLp.1),
    ← EReal.coe_toReal hsy (hgs_bot s.ofLp.2),
    ← EReal.coe_toReal hyt (hgs_bot z.ofLp.2)]
  norm_cast
  linarith

/-- When `f` and `g⋆` are strongly convex (`ρ_f > 0, ρ_gs > 0`), `saddlePointSet (lagrangian f g L)`
is a subsingleton. -/
theorem subsingleton_saddlePointSet_of_stronglyConvex [CompleteSpace X] [CompleteSpace Y]
    {ρ_f ρ_gs : ℝ} (hρ_f : 0 < ρ_f) (hρ_gs : 0 < ρ_gs)
    {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_str : VariationalAnalysis.IsStronglyConvexWith ρ_f f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hgs_str : VariationalAnalysis.IsStronglyConvexWith ρ_gs
      (TauCeti.fenchelConjugate (innerₗ Y) g))
    (L : X →L[ℝ] Y) :
    (saddlePointSet (lagrangian f g L)).Subsingleton := by
  intro s hs t ht
  have hdiff := lagrangian_diff_ge_strong_sq hf_prop hf_str hg_prop hg_conv hg_lsc hgs_str L hs t
  have hle : lagrangian f g L t.ofLp.1 s.ofLp.2 ≤ lagrangian f g L s.ofLp.1 t.ofLp.2 :=
    (mem_saddlePointSet_iff.1 ht) s.ofLp.1 s.ofLp.2
  have hnb1 : lagrangian f g L t.ofLp.1 s.ofLp.2 ≠ ⊥ :=
    lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L t.ofLp.1
      (mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs).2.1
  have hnt1 : lagrangian f g L t.ofLp.1 s.ofLp.2 ≠ ⊤ :=
    lagrangian_ne_top_of_ne_top hg_prop L
      (mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L ht).1 s.ofLp.2
  have hnb2 : lagrangian f g L s.ofLp.1 t.ofLp.2 ≠ ⊥ :=
    lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L s.ofLp.1
      (mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L ht).2.1
  have hnt2 : lagrangian f g L s.ofLp.1 t.ofLp.2 ≠ ⊤ :=
    lagrangian_ne_top_of_ne_top hg_prop L
      (mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs).1 t.ofLp.2
  rw [← EReal.coe_toReal hnt1 hnb1, ← EReal.coe_toReal hnt2 hnb2, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hdiff
  rw [← EReal.coe_toReal hnt1 hnb1, ← EReal.coe_toReal hnt2 hnb2, EReal.coe_le_coe_iff] at hle
  have hsq1 : 0 ≤ ‖t.ofLp.1 - s.ofLp.1‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖t.ofLp.2 - s.ofLp.2‖ ^ 2 := sq_nonneg _
  have hx_sq : ‖t.ofLp.1 - s.ofLp.1‖ ^ 2 = 0 := by nlinarith
  have hy_sq : ‖t.ofLp.2 - s.ofLp.2‖ ^ 2 = 0 := by nlinarith
  have hx : t.ofLp.1 = s.ofLp.1 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx_sq))
  have hy : t.ofLp.2 = s.ofLp.2 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hy_sq))
  exact congrArg (WithLp.toLp 2) (Prod.ext hx.symm hy.symm)

/-- Minimizers of `modGapFun (lagrangian f g L)` coincide with `saddlePointSet (lagrangian f g L)`
when `f` and `g⋆` are strongly convex. -/
theorem eq_of_modGapFun_lagrangian_eq_zero [CompleteSpace X] [CompleteSpace Y]
    {ρ_f ρ_gs : ℝ} (hρ_f : 0 < ρ_f) (hρ_gs : 0 < ρ_gs)
    {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_str : VariationalAnalysis.IsStronglyConvexWith ρ_f f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hgs_str : VariationalAnalysis.IsStronglyConvexWith ρ_gs
      (TauCeti.fenchelConjugate (innerₗ Y) g))
    (L : X →L[ℝ] Y) (hS : (saddlePointSet (lagrangian f g L)).Nonempty)
    (z : WithLp 2 (X × Y)) :
    modGapFun (lagrangian f g L) z = 0 ↔ z ∈ saddlePointSet (lagrangian f g L) := by
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := hS
    have hsub := subsingleton_saddlePointSet_of_stronglyConvex hρ_f hρ_gs hf_prop hf_str hg_prop
      hg_conv hg_lsc hgs_str L
    have hmod_eq : modGapFun (lagrangian f g L) z =
        lagrangian f g L z.ofLp.1 s.ofLp.2 - lagrangian f g L s.ofLp.1 z.ofLp.2 := by
      refine le_antisymm (modGapFun_le z hs) (le_iInf fun t ↦ ?_)
      rw [hsub t.2 hs]
    have hdiff := lagrangian_diff_ge_strong_sq hf_prop hf_str hg_prop hg_conv hg_lsc hgs_str L hs z
    rw [← hmod_eq, hz, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hdiff
    have hsq1 : 0 ≤ ‖z.ofLp.1 - s.ofLp.1‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖z.ofLp.2 - s.ofLp.2‖ ^ 2 := sq_nonneg _
    have hx_sq : ‖z.ofLp.1 - s.ofLp.1‖ ^ 2 = 0 := by nlinarith
    have hy_sq : ‖z.ofLp.2 - s.ofLp.2‖ ^ 2 = 0 := by nlinarith
    have hx : z.ofLp.1 = s.ofLp.1 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx_sq))
    have hy : z.ofLp.2 = s.ofLp.2 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hy_sq))
    have hzeq : z = s := congrArg (WithLp.toLp 2) (Prod.ext hx hy)
    rwa [hzeq]
  · exact modGapFun_lagrangian_eq_zero_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L

/-- For `β > 0` and `lagrangian f g L` with proper lsc `f` and proper lsc convex `g`,
`scaledModGapFun (lagrangian f g L) β z = 0 ↔ z ∈ saddlePointSet (lagrangian f g L)`. -/
theorem scaledModGapFun_eq_zero_iff_mem_saddlePointSet [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (L : X →L[ℝ] Y) {β : ℝ} (hβ : 0 < β)
    (z : WithLp 2 (X × Y)) :
    scaledModGapFun (lagrangian f g L) β z = 0 ↔ z ∈ saddlePointSet (lagrangian f g L) := by
  constructor
  · intro hz
    have hcl := isClosed_saddlePointSet_lagrangian hf_prop hf_lsc hg_prop hg_conv hg_lsc L
    by_contra hz_not
    have hpos_dist : 0 < Metric.infDist z (saddlePointSet (lagrangian f g L)) := by
      rcases eq_empty_or_nonempty (saddlePointSet (lagrangian f g L)) with hS | hS
      · rw [scaledModGapFun_apply] at hz
        have hem : IsEmpty (saddlePointSet (lagrangian f g L)) := by
          rw [Set.isEmpty_coe_sort]; exact hS
        simp at hz
      · rwa [hcl.notMem_iff_infDist_pos hS] at hz_not
    have hle : ((β / 2 * Metric.infDist z (saddlePointSet (lagrangian f g L)) ^ 2 : ℝ) : EReal) ≤
        scaledModGapFun (lagrangian f g L) β z := by
      refine le_iInf fun s ↦ ?_
      have hs_nonneg :
          0 ≤ lagrangian f g L z.ofLp.1 s.1.ofLp.2 - lagrangian f g L s.1.ofLp.1 z.ofLp.2 := by
        obtain ⟨hsx, hsy, _, _⟩ :=
          mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L s.2
        have hb := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L z.ofLp.1 hsy
        have ht := lagrangian_ne_top_of_ne_top hg_prop L hsx z.ofLp.2
        have hle' := (mem_saddlePointSet_iff.1 s.2) z.ofLp.1 z.ofLp.2
        rcases eq_or_ne (lagrangian f g L z.ofLp.1 s.1.ofLp.2) ⊤ with hzt | hzt
        · rw [hzt]
          rcases eq_or_ne (lagrangian f g L s.1.ofLp.1 z.ofLp.2) ⊥ with hsb | hsb
          · rw [hsb, sub_eq_add_neg, EReal.neg_bot, EReal.top_add_top]; exact le_top
          · rw [← EReal.coe_toReal ht hsb, EReal.top_sub_coe]; exact le_top
        rcases eq_or_ne (lagrangian f g L s.1.ofLp.1 z.ofLp.2) ⊥ with hsb | hsb
        · rw [hsb, sub_eq_add_neg, EReal.neg_bot, ← EReal.coe_toReal hzt hb, EReal.coe_add_top]
          exact le_top
        rw [← EReal.coe_toReal hzt hb, ← EReal.coe_toReal ht hsb, ← EReal.coe_sub]
        rw [← EReal.coe_toReal hzt hb, ← EReal.coe_toReal ht hsb, EReal.coe_le_coe_iff] at hle'
        exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hle')
      have hdist_le : Metric.infDist z (saddlePointSet (lagrangian f g L)) ≤ ‖z - s.1‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem s.2
      have hsq : ((β / 2 * Metric.infDist z (saddlePointSet (lagrangian f g L)) ^ 2 : ℝ) : EReal) ≤
          ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2) (by linarith)
      exact le_trans hsq (by
        simpa only [zero_add] using
          add_le_add_left hs_nonneg ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal))
    rw [hz, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    have hpos : 0 < β / 2 * Metric.infDist z (saddlePointSet (lagrangian f g L)) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos hpos_dist)
    linarith
  · intro hz
    have hle := iInf_le (fun s : saddlePointSet (lagrangian f g L) ↦
      lagrangian f g L z.ofLp.1 s.1.ofLp.2 - lagrangian f g L s.1.ofLp.1 z.ofLp.2 +
        ((β / 2 * ‖z - s.1‖ ^ 2 : ℝ) : EReal)) ⟨z, hz⟩
    obtain ⟨_, _, hbot, htop⟩ :=
      mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hz
    have hval : lagrangian f g L z.ofLp.1 z.ofLp.2 - lagrangian f g L z.ofLp.1 z.ofLp.2 +
        ((β / 2 * ‖z - z‖ ^ 2 : ℝ) : EReal) = 0 := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, sub_self, sub_self, norm_zero]
      simp
    have hnn := (modGapFun_nonneg_lagrangian hf_prop hg_prop hg_conv hg_lsc L z).trans
      (modGapFun_le_scaledModGapFun hβ.le z)
    exact le_antisymm (hle.trans hval.le) hnn

end SaddleLagrangian

end

end Papers.arxiv_2410_20977

end
