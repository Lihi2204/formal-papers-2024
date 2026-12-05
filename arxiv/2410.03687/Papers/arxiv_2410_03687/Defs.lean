module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces",
   arXiv:2410.03687 (v1), https://arxiv.org/abs/2410.03687. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_03687/README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Error Bounds, Directional Derivatives, and Perturbations on Normed Spaces

Foundational definitions and preliminary calculus for the perturbation analysis of local and
global error bounds of proper lower semicontinuous convex extended-real functions on Banach
spaces (`arXiv:2410.03687v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03687.effDom`, `Papers.arxiv_2410_03687.sublevelZero`,
  `Papers.arxiv_2410_03687.posPart`: effective domain, zero lower level set `S_f`, and
  positive part `[f(x)]_+` for `f : X → EReal`.
* `Papers.arxiv_2410_03687.HasGlobalErrorBound`,
  `Papers.arxiv_2410_03687.globalErrorModulus`,
  `Papers.arxiv_2410_03687.HasLocalErrorBound`,
  `Papers.arxiv_2410_03687.localErrorModulus`: global and local error bound predicates and
  exact moduli `Er(f)` and `Er(f, x̄)` in `ℝ≥0∞`, together with the equivalences
  `hasGlobalErrorBound_iff_pos_globalErrorModulus` and
  `hasLocalErrorBound_iff_pos_localErrorModulus`.
* `Papers.arxiv_2410_03687.erealDirDeriv`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv`: extended-real right directional derivative
  `d^+ f(x, h)` and its unit-sphere infimum `inf_{‖h‖ = 1} d^+ f(x, h)`.
* `Papers.arxiv_2410_03687.erealDiff`,
  `Papers.arxiv_2410_03687.IsEpsPerturbationAt`,
  `Papers.arxiv_2410_03687.HasDiffLipschitzLT`,
  `Papers.arxiv_2410_03687.linearPerturb`: extended-real value difference (sending identical
  infinite values to `0`), local `ε`-perturbations `Ptb(f, x̄, ε)`, global strict
  difference-Lipschitz perturbations `Lip(f - g) < ε`, and rank-one linear perturbations
  `x ↦ f x + ε ⟨u*, x - x̄⟩`.
* `Papers.arxiv_2410_03687.secant_ereal_mono`,
  `Papers.arxiv_2410_03687.tendsto_secant_erealDirDeriv`,
  `Papers.arxiv_2410_03687.subdifferential_and_erealDirDeriv_of_continuousAt`: difference-quotient
  monotonicity, right-hand limit characterization, and extended-real
  subdifferential / Moreau–Rockafellar max-formula on `Γ₀(X)`.
* `Papers.arxiv_2410_03687.hasDiffLipschitzLT_coe_iff`,
  `Papers.arxiv_2410_03687.nonvacuity_errorBound_and_perturbation_defs`: finite-difference
  Lipschitz equivalence and concrete joint-hypothesis non-vacuity witness.
* `Papers.arxiv_2410_03687.exists_mem_frontier_and_openSegment_disjoint`: ray-boundary
  intersection between a closed set `S` and `X \ S` along segments.

## Source correspondence

Read against `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`):
* Preliminaries (lines 370–413): `effDom`, `sublevelZero`, `posPart`, `erealDirDeriv`,
  `secant_ereal_mono`,
  `tendsto_secant_erealDirDeriv`, `subdifferential_and_erealDirDeriv_of_continuousAt`,
  `subdifferential_and_dirDeriv_of_continuousAt`, `HasDiffLipschitzLT`,
  `hasDiffLipschitzLT_coe_iff`.
* Section 3 definitions (lines 511–535, 655–663): `HasGlobalErrorBound`, `globalErrorModulus`,
  `HasLocalErrorBound`,
  `localErrorModulus`, `IsEpsPerturbationAt`, `linearPerturb`, `isEpsPerturbationAt_symm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03687

open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal

/-! ### Private `EReal` infimum helper -/

private lemma iInf_add_coe {ι : Type*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, (g i + (c : EReal))) = (⨅ i, g i) + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
    refine le_iInf fun i ↦ ?_
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
    exact iInf_le (fun j ↦ g j + (c : EReal)) i
  · refine le_iInf fun i ↦ add_le_add_left (iInf_le g i) (c : EReal)

private lemma iInf_le_add_coe_of_forall_le {ι : Type*} (g₁ g₂ : ι → EReal) (c : ℝ)
    (h : ∀ i, g₁ i ≤ g₂ i + (c : EReal)) :
    (⨅ i, g₁ i) ≤ (⨅ i, g₂ i) + (c : EReal) :=
  (iInf_mono h).trans_eq (iInf_add_coe g₂ c)

/-! ### Effective domain, zero lower level set, and positive part -/

section LevelSetDefs

variable {X : Type*}

/-- Effective domain `{x ∈ X | f x < ⊤}` of an extended-real function `f : X → EReal`. -/
def effDom (f : X → EReal) : Set X := {x : X | f x < ⊤}

theorem effDom_def (f : X → EReal) : effDom f = {x : X | f x < ⊤} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {f : X → EReal} {x : X} : x ∈ effDom f ↔ f x < ⊤ := by rfl

theorem mem_effDom_iff_ne_top {f : X → EReal} {x : X} : x ∈ effDom f ↔ f x ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

/-- Zero lower level set `S_f := {x ∈ X | f x ≤ 0}` of `f : X → EReal`. -/
def sublevelZero (f : X → EReal) : Set X := {x : X | f x ≤ 0}

theorem sublevelZero_def (f : X → EReal) : sublevelZero f = {x : X | f x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_sublevelZero_iff {f : X → EReal} {x : X} : x ∈ sublevelZero f ↔ f x ≤ 0 := by rfl

theorem notMem_sublevelZero_iff {f : X → EReal} {x : X} : x ∉ sublevelZero f ↔ 0 < f x := by
  simp [mem_sublevelZero_iff]

/-- Extended-real positive part `[f(x)]_+ := max (f x) 0` valued in `ℝ≥0∞` via `EReal.toENNReal`. -/
def posPart (f : X → EReal) (x : X) : ℝ≥0∞ := (f x).toENNReal

theorem posPart_def (f : X → EReal) : posPart f = fun x ↦ (f x).toENNReal := by rfl

@[simp, grind =]
theorem posPart_apply (f : X → EReal) (x : X) : posPart f x = (f x).toENNReal := by rfl

theorem posPart_eq_zero_iff {f : X → EReal} {x : X} : posPart f x = 0 ↔ x ∈ sublevelZero f := by
  rw [posPart_apply, mem_sublevelZero_iff, EReal.toENNReal_eq_zero_iff]

theorem posPart_pos_iff {f : X → EReal} {x : X} : 0 < posPart f x ↔ 0 < f x := by
  rw [posPart_apply, EReal.toENNReal_pos_iff]

theorem coe_posPart_eq_max (f : X → EReal) (x : X) :
    (posPart f x : EReal) = max (f x) 0 := by
  rw [posPart_apply, EReal.coe_toENNReal_eq_max, max_comm]

theorem posPart_eq_ofReal_toReal {f : X → EReal} {x : X} (hx : f x ≠ ⊤) :
    posPart f x = ENNReal.ofReal (f x).toReal := by
  rw [posPart_apply, EReal.toENNReal_of_ne_top hx]

end LevelSetDefs

/-! ### Lower semicontinuity and convexity of `sublevelZero` and `posPart` -/

section Gamma0Sublevel

variable {X : Type*}

/-- For any lower semicontinuous `f : X → EReal`, the zero lower level set `S_f` is closed. -/
theorem isClosed_sublevelZero [TopologicalSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) :
    IsClosed (sublevelZero f) := by
  rw [sublevelZero_def]
  exact hf.isClosed_preimage 0

/-- For any lower semicontinuous `f : X → EReal`, `posPart f` is lower semicontinuous in `ℝ≥0∞`. -/
theorem lowerSemicontinuous_posPart [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (posPart f) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · convert isOpen_empty using 1
    ext x
    simp
  · have hopen := (lowerSemicontinuous_iff_isOpen_preimage.mp hf) (y : EReal)
    convert hopen using 1
    ext x
    simp only [mem_preimage, mem_Ioi, posPart_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpos : (0 : ℝ≥0∞) < (f x).toENNReal := lt_of_le_of_lt bot_le h
      have hfx_pos : 0 < f x := EReal.toENNReal_pos_iff.mp hpos
      rw [← EReal.coe_toENNReal hfx_pos.le]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h
    · have hlt := EReal.toENNReal_lt_toENNReal (EReal.coe_ennreal_nonneg y) h
      rwa [EReal.toENNReal_coe] at hlt

/-- Convexity of the real epigraph of `f` implies convexity of `S_f`. -/
theorem convex_sublevelZero [AddCommMonoid X] [SMul ℝ X] {f : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (sublevelZero f) := by
  intro x hx y hy a b ha hb hab
  have h := hconv (x := (x, 0)) (y := (y, 0)) hx hy ha hb hab
  simpa [sublevelZero_def] using h

end Gamma0Sublevel

/-! ### Error bound predicates and moduli on metric spaces -/

section ErrorBoundModuli

variable {X : Type*} [PseudoMetricSpace X]

/-- Global error bound property for `f : X → EReal`: there exists `c > 0` such that
`ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x` for all `x : X`. Using
`Metric.infEDist` implements the convention `d(x, ∅) = +∞`. -/
def HasGlobalErrorBound (f : X → EReal) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : X, ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x

theorem hasGlobalErrorBound_def (f : X → EReal) :
    HasGlobalErrorBound f =
      (∃ c : ℝ, 0 < c ∧
        ∀ x : X, ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x) := by rfl

@[simp, grind =]
theorem hasGlobalErrorBound_iff {f : X → EReal} :
    HasGlobalErrorBound f ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ x : X, ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x := by rfl

/-- Explicit global error bound constructor from a positive constant `c > 0`. -/
theorem HasGlobalErrorBound.of_le {f : X → EReal} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : X, ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x) :
    HasGlobalErrorBound f :=
  ⟨c, hc, hbound⟩

/-- Global error bound modulus `Er(f) := ⨅_{f(x) > 0} [f(x)]_+ / d(x, S_f)` in `ℝ≥0∞`. -/
def globalErrorModulus (f : X → EReal) : ℝ≥0∞ :=
  ⨅ x : {x : X // 0 < f x}, posPart f x.1 / Metric.infEDist x.1 (sublevelZero f)

theorem globalErrorModulus_def (f : X → EReal) :
    globalErrorModulus f =
      ⨅ x : {x : X // 0 < f x}, posPart f x.1 / Metric.infEDist x.1 (sublevelZero f) := by rfl

theorem globalErrorModulus_eq_biInf (f : X → EReal) :
    globalErrorModulus f =
      ⨅ (x : X) (_ : 0 < f x), posPart f x / Metric.infEDist x (sublevelZero f) := by
  rw [globalErrorModulus_def, iInf_subtype]

/-- Local error bound property for `f : X → EReal` at `x̄ : X`: there exist `c, δ > 0` such that
`ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x` for all `x ∈ ball x̄ δ`. -/
def HasLocalErrorBound (f : X → EReal) (xBar : X) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xBar δ,
    ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x

theorem hasLocalErrorBound_def (f : X → EReal) (xBar : X) :
    HasLocalErrorBound f xBar =
      (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xBar δ,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x) := by rfl

@[simp, grind =]
theorem hasLocalErrorBound_iff {f : X → EReal} {xBar : X} :
    HasLocalErrorBound f xBar ↔
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xBar δ,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x := by rfl

/-- Explicit local error bound constructor from positive constants `c, δ > 0`. -/
theorem HasLocalErrorBound.of_le {f : X → EReal} {xBar : X} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hbound : ∀ x ∈ Metric.ball xBar δ,
      ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ posPart f x) :
    HasLocalErrorBound f xBar :=
  ⟨c, δ, hc, hδ, hbound⟩

/-- Local error bound modulus `Er(f, x̄) := liminf_{x → x̄, f(x) > 0} [f(x)]_+ / d(x, S_f)`
in `ℝ≥0∞`. When `{x | f x > 0}` does not cluster at `x̄`, the restricted filter is `⊥` and
`Filter.liminf` evaluates to `⊤` (`+∞`). -/
def localErrorModulus (f : X → EReal) (xBar : X) : ℝ≥0∞ :=
  Filter.liminf (fun x : X ↦ posPart f x / Metric.infEDist x (sublevelZero f))
    (𝓝[{x : X | 0 < f x}] xBar)

theorem localErrorModulus_def (f : X → EReal) (xBar : X) :
    localErrorModulus f xBar =
      Filter.liminf (fun x : X ↦ posPart f x / Metric.infEDist x (sublevelZero f))
        (𝓝[{x : X | 0 < f x}] xBar) := by rfl

/-- When `S_f` is empty and there exists `x₀` with `f x₀ < ⊤` (e.g. `f ∈ Γ₀(X)`), `Er(f) = 0`. -/
theorem globalErrorModulus_eq_zero_of_sublevelZero_eq_empty {f : X → EReal}
    (hempty : sublevelZero f = ∅) (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    globalErrorModulus f = 0 := by
  obtain ⟨x₀, hx₀_top⟩ := hdom
  have hx₀_pos : 0 < f x₀ := by
    by_contra hle
    push Not at hle
    have hmem : x₀ ∈ sublevelZero f := hle
    rw [hempty] at hmem
    exact hmem
  refine le_antisymm ?_ bot_le
  rw [globalErrorModulus_eq_biInf]
  refine iInf₂_le_of_le x₀ hx₀_pos ?_
  rw [hempty, Metric.infEDist_empty, ENNReal.div_top]

/-- For a proper function (`∃ x₀, f x₀ ≠ ⊤`), `f` has a global error bound if and only if
`0 < globalErrorModulus f`. -/
theorem hasGlobalErrorBound_iff_pos_globalErrorModulus {f : X → EReal}
    (hdom : ∃ x₀ : X, f x₀ ≠ ⊤) :
    HasGlobalErrorBound f ↔ 0 < globalErrorModulus f := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    have hc_enn : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    have hne : (sublevelZero f).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨x₀, hx₀_top⟩ := hdom
      have hb := hbound x₀
      rw [hempty, Metric.infEDist_empty, ENNReal.mul_top hc_enn.ne', top_le_iff,
        posPart_apply, EReal.toENNReal_eq_top_iff] at hb
      exact hx₀_top hb
    refine lt_of_lt_of_le hc_enn ?_
    rw [globalErrorModulus_eq_biInf]
    refine le_iInf₂ fun x hx ↦ ?_
    have hd_top : Metric.infEDist x (sublevelZero f) ≠ ⊤ := Metric.infEDist_ne_top hne
    by_cases hd_zero : Metric.infEDist x (sublevelZero f) = 0
    · rw [hd_zero, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top (posPart_pos_iff.mpr hx).ne']
      exact le_top
    · rw [ENNReal.le_div_iff_mul_le (.inl hd_zero) (.inl hd_top)]
      exact hbound x
  · intro hpos
    obtain ⟨c_enn, hc_pos, hc_lt⟩ := exists_between hpos
    have hc_ne_top : c_enn ≠ ⊤ := ne_top_of_lt hc_lt
    refine ⟨c_enn.toReal, ENNReal.toReal_pos hc_pos.ne' hc_ne_top, fun x ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hc_ne_top]
    by_cases hx : x ∈ sublevelZero f
    · rw [Metric.infEDist_zero_of_mem hx, mul_zero]
      exact bot_le
    · have hx_pos : 0 < f x := notMem_sublevelZero_iff.mp hx
      have hle : globalErrorModulus f ≤ posPart f x / Metric.infEDist x (sublevelZero f) := by
        rw [globalErrorModulus_eq_biInf]
        exact iInf₂_le x hx_pos
      have hlt : c_enn ≤ posPart f x / Metric.infEDist x (sublevelZero f) := hc_lt.le.trans hle
      by_cases hd_top : Metric.infEDist x (sublevelZero f) = ⊤
      · rw [hd_top, ENNReal.div_top] at hlt
        exact absurd (lt_of_lt_of_le hc_pos hlt) (lt_irrefl 0)
      · by_cases hd_zero : Metric.infEDist x (sublevelZero f) = 0
        · rw [hd_zero, mul_zero]
          exact bot_le
        · exact (ENNReal.le_div_iff_mul_le (.inl hd_zero) (.inl hd_top)).mp hlt

/-- At any point `x̄ ∈ closure S_f` (in particular `x̄ ∈ bdry(S_f)`), `f` has a local error bound
at `x̄` if and only if `0 < localErrorModulus f x̄`. -/
theorem hasLocalErrorBound_iff_pos_localErrorModulus {f : X → EReal} {xBar : X}
    (hxBar : xBar ∈ closure (sublevelZero f)) :
    HasLocalErrorBound f xBar ↔ 0 < localErrorModulus f xBar := by
  have hne : (sublevelZero f).Nonempty := closure_nonempty_iff.mp ⟨xBar, hxBar⟩
  constructor
  · rintro ⟨c, δ, hc, hδ, hbound⟩
    have hc_enn : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    refine lt_of_lt_of_le hc_enn ?_
    rw [localErrorModulus_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds xBar hδ] with x hx_ball hx_pos
    have hd_top : Metric.infEDist x (sublevelZero f) ≠ ⊤ := Metric.infEDist_ne_top hne
    by_cases hd_zero : Metric.infEDist x (sublevelZero f) = 0
    · rw [hd_zero, div_eq_mul_inv, ENNReal.inv_zero,
        ENNReal.mul_top (posPart_pos_iff.mpr hx_pos).ne']
      exact le_top
    · rw [ENNReal.le_div_iff_mul_le (.inl hd_zero) (.inl hd_top)]
      exact hbound x hx_ball
  · intro hpos
    obtain ⟨c_enn, hc_pos, hc_lt⟩ := exists_between hpos
    have hc_ne_top : c_enn ≠ ⊤ := ne_top_of_lt hc_lt
    have hev : ∀ᶠ x in 𝓝[{x : X | 0 < f x}] xBar,
        c_enn < posPart f x / Metric.infEDist x (sublevelZero f) :=
      Filter.eventually_lt_of_lt_liminf hc_lt (by isBoundedDefault)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨c_enn.toReal, δ, ENNReal.toReal_pos hc_pos.ne' hc_ne_top, hδ, fun x hx_ball ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hc_ne_top]
    by_cases hx_sub : x ∈ sublevelZero f
    · rw [Metric.infEDist_zero_of_mem hx_sub, mul_zero]
      exact bot_le
    · have hx_pos : 0 < f x := notMem_sublevelZero_iff.mp hx_sub
      have hlt := (hball x hx_ball hx_pos).le
      have hd_top : Metric.infEDist x (sublevelZero f) ≠ ⊤ := Metric.infEDist_ne_top hne
      by_cases hd_zero : Metric.infEDist x (sublevelZero f) = 0
      · rw [hd_zero, mul_zero]
        exact bot_le
      · exact (ENNReal.le_div_iff_mul_le (.inl hd_zero) (.inl hd_top)).mp hlt

end ErrorBoundModuli

/-! ### Extended-real directional derivatives and difference-quotient monotonicity -/

section DirectionalDeriv

variable {X : Type*}

/-- Extended-real right directional derivative `d^+ f(x̄, h) := ⨅_{t > 0} (f(x̄ + t•h) - f(x̄)) / t`
valued in `EReal`. By difference-quotient monotonicity (`secant_ereal_mono`), this equals the
right-hand limit `lim_{t → 0^+} (f(x̄ + t•h) - f(x̄)) / t` for every `f ∈ Γ₀(X)` and
`x̄ ∈ dom(f)` (`tendsto_secant_erealDirDeriv`). -/
def erealDirDeriv [Add X] [SMul ℝ X] (f : X → EReal) (xBar h : X) : EReal :=
  ⨅ t : {t : ℝ // 0 < t}, (f (xBar + t.1 • h) - f xBar) / (t.1 : EReal)

theorem erealDirDeriv_def [Add X] [SMul ℝ X] (f : X → EReal) (xBar h : X) :
    erealDirDeriv f xBar h =
      ⨅ t : {t : ℝ // 0 < t}, (f (xBar + t.1 • h) - f xBar) / (t.1 : EReal) := by rfl

theorem erealDirDeriv_eq_biInf [Add X] [SMul ℝ X] (f : X → EReal) (xBar h : X) :
    erealDirDeriv f xBar h =
      ⨅ (t : ℝ) (_ : 0 < t), (f (xBar + t • h) - f xBar) / (t : EReal) := by
  rw [erealDirDeriv_def, iInf_subtype]

theorem erealDirDeriv_le_secant [Add X] [SMul ℝ X] (f : X → EReal) (xBar h : X) {t : ℝ}
    (ht : 0 < t) :
    erealDirDeriv f xBar h ≤ (f (xBar + t • h) - f xBar) / (t : EReal) := by
  rw [erealDirDeriv_eq_biInf]
  exact iInf₂_le t ht

@[simp]
theorem erealDirDeriv_zero_right [AddCommMonoid X] [Module ℝ X] {f : X → EReal} {xBar : X}
    (hx_bot : f xBar ≠ ⊥) (hx_top : f xBar ≠ ⊤) :
    erealDirDeriv f xBar 0 = 0 := by
  rw [erealDirDeriv_def]
  have hconst : ∀ t : {t : ℝ // 0 < t},
      (f (xBar + t.1 • (0 : X)) - f xBar) / (t.1 : EReal) = 0 := by
    intro t
    have hfx : f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    rw [smul_zero, add_zero, hfx, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.zero_div]
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  simp_rw [hconst]
  exact iInf_const

private lemma erealDirDeriv_smul_pos_le [AddCommMonoid X] [Module ℝ X] (f : X → EReal)
    (xBar h : X) {c : ℝ} (hc : 0 < c) :
    erealDirDeriv f xBar (c • h) ≤ (c : EReal) * erealDirDeriv f xBar h := by
  rw [← EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hc) (EReal.coe_ne_top c)]
  rw [erealDirDeriv_def]
  refine le_iInf fun ⟨s, hs⟩ ↦ ?_
  have hle := erealDirDeriv_le_secant f xBar (c • h) (div_pos hs hc)
  have hsmul : (s / c) • (c • h) = s • h := by
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']
  have hdiv : ((f (xBar + (s / c) • (c • h)) - f xBar) / ((s / c : ℝ) : EReal)) / (c : EReal) =
      (f (xBar + s • h) - f xBar) / (s : EReal) := by
    rw [hsmul, EReal.div_div, ← EReal.coe_mul, div_mul_cancel₀ _ hc.ne']
  exact (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hc.le) hle).trans_eq hdiv

/-- Positive homogeneity `d^+ f(x̄, c • h) = c * d^+ f(x̄, h)` for `c > 0`. -/
theorem erealDirDeriv_smul_pos [AddCommMonoid X] [Module ℝ X] (f : X → EReal) (xBar h : X)
    {c : ℝ} (hc : 0 < c) :
    erealDirDeriv f xBar (c • h) = (c : EReal) * erealDirDeriv f xBar h := by
  refine le_antisymm (erealDirDeriv_smul_pos_le f xBar h hc) ?_
  have hinv := erealDirDeriv_smul_pos_le f xBar (c • h) (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul

/-- Convexity of the real epigraph of `f` implies Jensen's inequality in `EReal` whenever `f`
never takes `⊥`. -/
theorem apply_combo_le_of_convex_epigraph [AddCommMonoid X] [Module ℝ X] {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x y : X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simp
  by_cases hx_top : f x = ⊤
  · rw [hx_top, EReal.coe_mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (by
        rcases eq_or_ne (f y) ⊤ with hy_t | hy_t
        · rw [hy_t, EReal.coe_mul_top_of_pos hb_pos]; exact top_ne_bot
        · rw [← EReal.coe_toReal hy_t (hbot y), ← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
    exact le_top
  by_cases hy_top : f y = ⊤
  · rw [hy_top, EReal.coe_mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot (by
        rw [← EReal.coe_toReal hx_top (hbot x), ← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
    exact le_top
  have h := TauCeti.le_coe_of_convex_epigraph hconv hx_top hy_top ha hb hab
  have hx_eq : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_top (hbot x)
  have hy_eq : ((f y).toReal : EReal) = f y := EReal.coe_toReal hy_top (hbot y)
  rwa [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hx_eq, hy_eq] at h

/-- Monotonicity of forward difference quotients for extended-real convex functions
at `x̄ ∈ dom(f)`. -/
theorem secant_ereal_mono [AddCommGroup X] [Module ℝ X] {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {xBar : X} (hx_top : f xBar ≠ ⊤) (h : X) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    (f (xBar + t₁ • h) - f xBar) / (t₁ : EReal) ≤
      (f (xBar + t₂ • h) - f xBar) / (t₂ : EReal) := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
  set lam : ℝ := t₁ / t₂
  have hlam0 : 0 < lam := div_pos ht₁ ht₂
  have hlam1 : lam ≤ 1 := (div_le_one ht₂).mpr ht₁₂
  have hpt : (1 - lam) • xBar + lam • (xBar + t₂ • h) = xBar + t₁ • h := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ ht₂.ne']
  have hjensen := apply_combo_le_of_convex_epigraph hbot hconv (sub_nonneg.mpr hlam1) hlam0.le
    (sub_add_cancel 1 lam) (x := xBar) (y := xBar + t₂ • h)
  rw [hpt] at hjensen
  set r₀ : ℝ := (f xBar).toReal
  have hr₀ : f xBar = (r₀ : EReal) := (EReal.coe_toReal hx_top (hbot xBar)).symm
  by_cases h2_top : f (xBar + t₂ • h) = ⊤
  · rw [h2_top, hr₀, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht₂) (EReal.coe_ne_top t₂)]
    exact le_top
  · set r₂ : ℝ := (f (xBar + t₂ • h)).toReal
    have hr₂ : f (xBar + t₂ • h) = (r₂ : EReal) :=
      (EReal.coe_toReal h2_top (hbot (xBar + t₂ • h))).symm
    rw [hr₀, hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hjensen
    have h1_top : f (xBar + t₁ • h) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hjensen
    set r₁ : ℝ := (f (xBar + t₁ • h)).toReal
    have hr₁ : f (xBar + t₁ • h) = (r₁ : EReal) :=
      (EReal.coe_toReal h1_top (hbot (xBar + t₁ • h))).symm
    rw [hr₁] at hjensen ⊢
    rw [hr₀, hr₂, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_div,
      EReal.coe_le_coe_iff]
    have hj_real : r₁ ≤ (1 - lam) * r₀ + lam * r₂ := EReal.coe_le_coe_iff.mp hjensen
    rw [div_le_div_iff₀ ht₁ ht₂]
    have hmul := mul_le_mul_of_nonneg_right hj_real ht₂.le
    have hlam_eq : lam * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂.ne'
    calc (r₁ - r₀) * t₂
        = r₁ * t₂ - r₀ * t₂ := by ring
      _ ≤ ((1 - lam) * r₀ + lam * r₂) * t₂ - r₀ * t₂ := by linarith
      _ = (r₂ - r₀) * (lam * t₂) := by ring
      _ = (r₂ - r₀) * t₁ := by rw [hlam_eq]

/-- Right-hand limit `lim_{t → 0^+} (f(x̄ + t•h) - f(x̄)) / t = d^+ f(x̄, h)` for any proper
convex extended-real function at `x̄ ∈ dom(f)`. -/
theorem tendsto_secant_erealDirDeriv [AddCommGroup X] [Module ℝ X] {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {xBar : X} (hx_top : f xBar ≠ ⊤) (h : X) :
    Tendsto (fun t : ℝ ↦ (f (xBar + t • h) - f xBar) / (t : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (erealDirDeriv f xBar h)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact eventually_nhdsWithin_of_forall fun t ht ↦
      hb.trans_le (erealDirDeriv_le_secant f xBar h ht)
  · have hb' : (⨅ t : {t : ℝ // 0 < t}, (f (xBar + t.1 • h) - f xBar) / (t.1 : EReal)) < b := by
      rwa [← erealDirDeriv_def]
    obtain ⟨⟨t₀, ht₀⟩, ht₀_lt⟩ := iInf_lt_iff.mp hb'
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds ht₀] with t ht_lt ht_pos
    exact (secant_ereal_mono hbot hconv hx_top h ht_pos ht_lt.le).trans_lt ht₀_lt

/-- Agreement of `erealDirDeriv` with `TauCeti.rightDirDeriv` for finite real-valued functions. -/
theorem erealDirDeriv_coe [AddCommGroup X] [Module ℝ X] (φ : X → ℝ) (xBar h : X)
    (hbdd : BddBelow ((fun t : ℝ ↦ (φ (xBar + t • h) - φ xBar) / t) '' Ioi (0 : ℝ))) :
    erealDirDeriv (fun x ↦ (φ x : EReal)) xBar h = (TauCeti.rightDirDeriv φ xBar h : EReal) := by
  rw [erealDirDeriv_def, TauCeti.rightDirDeriv_def]
  simp only [← EReal.coe_sub, ← EReal.coe_div]
  set q : {t : ℝ // 0 < t} → EReal :=
    fun t ↦ (((φ (xBar + t.1 • h) - φ xBar) / t.1 : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := hbdd
    have hle : ∀ r ∈ (fun t : ℝ ↦ (φ (xBar + t • h) - φ xBar) / t) '' Ioi (0 : ℝ),
        ⨅ t, q t ≤ (r : EReal) := by
      rintro _ ⟨t, ht, rfl⟩
      exact iInf_le q ⟨t, ht⟩
    have hbot_lt : (⊥ : EReal) < ⨅ t, q t := by
      refine lt_of_lt_of_le (EReal.bot_lt_coe m) (le_iInf fun t ↦ ?_)
      exact EReal.coe_le_coe_iff.mpr (hm ⟨t.1, t.2, rfl⟩)
    have htop_ne : (⨅ t, q t) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le q ⟨1, zero_lt_one⟩)
    set L := (⨅ t, q t).toReal
    have hL : (⨅ t, q t) = (L : EReal) := (EReal.coe_toReal htop_ne hbot_lt.ne').symm
    rw [hL, EReal.coe_le_coe_iff]
    refine le_csInf ⟨(φ (xBar + (1 : ℝ) • h) - φ xBar) / 1, 1, zero_lt_one, rfl⟩ fun r hr ↦ ?_
    exact EReal.coe_le_coe_iff.mp (hL ▸ hle r hr)
  · refine le_iInf fun t ↦ EReal.coe_le_coe_iff.mpr ?_
    exact csInf_le hbdd ⟨t.1, t.2, rfl⟩

/-- Unit-sphere infimum `inf_{‖h‖ = 1} d^+ f(x, h)` in `EReal`. -/
def minSphereDirDeriv [SeminormedAddCommGroup X] [NormedSpace ℝ X] (f : X → EReal) (x : X) :
    EReal :=
  ⨅ h : Metric.sphere (0 : X) 1, erealDirDeriv f x h.1

theorem minSphereDirDeriv_def [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (x : X) :
    minSphereDirDeriv f x = ⨅ h : Metric.sphere (0 : X) 1, erealDirDeriv f x h.1 := by rfl

theorem minSphereDirDeriv_eq_biInf [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (x : X) :
    minSphereDirDeriv f x =
      ⨅ (h : X) (_ : ‖h‖ = 1), erealDirDeriv f x h := by
  rw [minSphereDirDeriv_def, iInf_subtype]
  congr with h
  simp

theorem minSphereDirDeriv_le [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (x : X) {h : X} (hh : ‖h‖ = 1) :
    minSphereDirDeriv f x ≤ erealDirDeriv f x h := by
  rw [minSphereDirDeriv_eq_biInf]
  exact iInf₂_le h hh

/-- Difference quotient lower bound along arbitrary nonzero displacements `y - x`:
`minSphereDirDeriv f x ≤ (f y - f x) / ‖y - x‖` for `y ≠ x`. -/
theorem minSphereDirDeriv_le_secant_norm [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (x : X) {y : X} (hy : y ≠ x) :
    minSphereDirDeriv f x ≤
      (f y - f x) / (‖y - x‖ : EReal) := by
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  set h : X := ‖y - x‖⁻¹ • (y - x)
  have hh : ‖h‖ = 1 := by
    simp [h, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hstep : x + ‖y - x‖ • h = y := by
    simp [h, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
  calc minSphereDirDeriv f x
      ≤ erealDirDeriv f x h := minSphereDirDeriv_le f x hh
    _ ≤ (f (x + ‖y - x‖ • h) - f x) / (‖y - x‖ : EReal) :=
        erealDirDeriv_le_secant f x h hnorm_pos
    _ = (f y - f x) / (‖y - x‖ : EReal) := by rw [hstep]

/-- Subdifferential representation `\label{2.3}` and Moreau–Rockafellar max-formula `\label{2.4}`
for continuous finite convex functions via `TauCeti.subdifferential` and `StrongDual ℝ X`. -/
theorem subdifferential_and_dirDeriv_of_continuousAt [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {xBar : X} (hcont : ContinuousAt φ xBar) :
    (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (φ z : EReal)) xBar).Nonempty ∧
    (∀ xStar : StrongDual ℝ X,
      xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (φ z : EReal)) xBar ↔
        ∀ h : X, (xStar h : EReal) ≤ erealDirDeriv (fun z ↦ (φ z : EReal)) xBar h) ∧
    (∀ h : X,
      IsGreatest ((fun xStar : StrongDual ℝ X ↦ xStar h) ''
        TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (φ z : EReal)) xBar)
        (TauCeti.rightDirDeriv φ xBar h)) := by
  have hne : (TauCeti.subdifferential (topDualPairing ℝ X).flip
      (fun z ↦ (φ z : EReal)) xBar).Nonempty := by
    simpa using TauCeti.nonempty_subdifferential_ite (S := Set.univ) hconv (by simp) hcont
  have hbdd : ∀ h : X, BddBelow ((fun t : ℝ ↦ (φ (xBar + t • h) - φ xBar) / t) '' Ioi (0 : ℝ)) := by
    intro h
    have h1 := TauCeti.bddBelow_forward_secants (S := Set.univ) hconv (x := xBar) (u := h)
      ⟨1, zero_lt_one, trivial⟩
    have hset : {t : ℝ | 0 < t ∧ xBar + t • h ∈ (Set.univ : Set X)} = Ioi (0 : ℝ) := by
      ext t; simp
    rwa [hset] at h1
  refine ⟨hne, fun xStar ↦ ?_, fun h ↦ TauCeti.isGreatest_eval_subdifferential_coe hconv hcont h⟩
  rw [TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hconv]
  refine ⟨fun H h ↦ ?_, fun H h ↦ ?_⟩
  · rw [erealDirDeriv_coe φ xBar h (hbdd h), EReal.coe_le_coe_iff]
    exact H h
  · have Hh := H h
    rwa [erealDirDeriv_coe φ xBar h (hbdd h), EReal.coe_le_coe_iff] at Hh

/-- Extended-real subdifferential representation and Moreau–Rockafellar max-formula
(`\label{2.4}`, `[P, Proposition 2.24]`) for any `φ ∈ Γ₀(X)` continuous at `x̄ ∈ dom(φ)`. -/
theorem subdifferential_and_erealDirDeriv_of_continuousAt [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → EReal} (hφ : InGamma0 φ) {xBar : X} (hxBar : xBar ∈ effDom φ)
    (hcont : ContinuousAt φ xBar) :
    (TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar).Nonempty ∧
    (∀ xStar : StrongDual ℝ X,
      xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar ↔
        ∀ h : X, (xStar h : EReal) ≤ erealDirDeriv φ xBar h) ∧
    (∀ h : X,
      erealDirDeriv φ xBar h =
        (⨆ xStar : TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar,
          (xStar.1 h : EReal)) ∧
      ∃ d : ℝ, erealDirDeriv φ xBar h = (d : EReal) ∧
        IsGreatest ((fun xStar : StrongDual ℝ X ↦ xStar h) ''
          TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar) d) := by
  classical
  have hx_top : φ xBar ≠ ⊤ := mem_effDom_iff_ne_top.mp hxBar
  set S : Set X := {z : X | φ z ≠ ⊤}
  set u : X → ℝ := fun z ↦ (φ z).toReal
  have hconv_u : ConvexOn ℝ S u := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  have hφ_ite : φ = fun z ↦ if z ∈ S then (u z : EReal) else ⊤ := by
    ext z
    by_cases hz : z ∈ S
    · simp [hz, u, EReal.coe_toReal hz (hφ.ne_bot z)]
    · simp only [hz, ↓reduceIte]
      exact not_ne_iff.mp hz
  have hS_nhds : S ∈ 𝓝 xBar := by
    filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds hxBar)] with z hz using hz.ne
  have hx_int : xBar ∈ interior S := mem_interior_iff_mem_nhds.mpr hS_nhds
  have hu_cont : ContinuousAt u xBar := by
    rw [ContinuousAt, tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · have hb' : (b : EReal) < φ xBar := by
        rw [← EReal.coe_toReal hx_top (hφ.ne_bot xBar), EReal.coe_lt_coe_iff]
        exact hb
      filter_upwards [hS_nhds, hcont.eventually (isOpen_Ioi.mem_nhds hb')] with z hz hlt
      exact EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_toReal hz (hφ.ne_bot z)])
    · have hb' : φ xBar < (b : EReal) := by
        rw [← EReal.coe_toReal hx_top (hφ.ne_bot xBar), EReal.coe_lt_coe_iff]
        exact hb
      filter_upwards [hS_nhds, hcont.eventually (isOpen_Iio.mem_nhds hb')] with z hz hlt
      exact EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_toReal hz (hφ.ne_bot z)])
  have hdd : ∀ h : X, erealDirDeriv φ xBar h = (TauCeti.rightDirDerivOn u S xBar h : EReal) := by
    intro h
    obtain ⟨δ, hδ, hrad⟩ := TauCeti.radially_internal_of_mem_interior hx_int h
    have hseg : ∃ δ' : ℝ, 0 < δ' ∧ xBar - δ' • h ∈ S ∧ xBar + δ' • h ∈ S := by
      refine ⟨δ, hδ, ?_, hrad δ (by rw [abs_of_pos hδ])⟩
      simpa [sub_eq_add_neg, neg_smul] using hrad (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have ht_real := (continuous_coe_real_ereal.tendsto _).comp
      (TauCeti.tendsto_rightDirDerivOn hconv_u (interior_subset hx_int) hseg)
    refine tendsto_nhds_unique (tendsto_secant_erealDirDeriv hφ.ne_bot hφ.convex_epigraph
      hx_top h) (ht_real.congr' ?_)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_pos
    have hmem : xBar + t • h ∈ S := hrad t (by rw [abs_of_pos ht_pos]; exact ht_lt.le)
    simp only [Function.comp_apply, u, EReal.coe_div, EReal.coe_sub,
      EReal.coe_toReal hmem (hφ.ne_bot _), EReal.coe_toReal hx_top (hφ.ne_bot xBar)]
  have hne : (TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar).Nonempty := by
    rw [hφ_ite]
    exact TauCeti.nonempty_subdifferential_ite hconv_u hx_int hu_cont
  refine ⟨hne, fun xStar ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [hφ_ite]
    rw [TauCeti.mem_subdifferential_ite_iff_forall_le_rightDirDerivOn hconv_u hx_int]
    refine ⟨fun H h ↦ ?_, fun H h ↦ ?_⟩
    · rw [hdd h, EReal.coe_le_coe_iff]
      exact H h
    · exact EReal.coe_le_coe_iff.mp (hdd h ▸ H h)
  · have hgreat : IsGreatest ((fun xStar : StrongDual ℝ X ↦ xStar h) ''
        TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar)
        (TauCeti.rightDirDerivOn u S xBar h) := by
      rw [hφ_ite]
      exact TauCeti.isGreatest_eval_subdifferential_ite hconv_u hx_int hu_cont h
    refine ⟨?_, TauCeti.rightDirDerivOn u S xBar h, hdd h, hgreat⟩
    rw [hdd h]
    rcases hgreat with ⟨⟨xStar₀, hxStar₀, hx₀_eq⟩, hupper⟩
    refine le_antisymm ?_ (iSup_le fun ⟨xStar, hxStar⟩ ↦
      EReal.coe_le_coe_iff.mpr (hupper ⟨xStar, hxStar, rfl⟩))
    rw [← hx₀_eq]
    exact le_iSup (fun xStar : TauCeti.subdifferential (topDualPairing ℝ X).flip φ xBar ↦
      (xStar.1 h : EReal)) ⟨xStar₀, hxStar₀⟩

end DirectionalDeriv

/-! ### Local `ε`-perturbations, global Lipschitz difference perturbations, and linear tilts -/

section Perturbations

/-- Extended-real difference `erealDiff a b`: equals `0` when `a = b` (so identical `+∞` values
outside the effective domain cancel under finite perturbations, matching Kruger–Ngai–Théra
`[38, Definition 5]`) and `a - b` otherwise. -/
def erealDiff (a b : EReal) : EReal :=
  if a = b then 0 else a - b

theorem erealDiff_def (a b : EReal) : erealDiff a b = if a = b then 0 else a - b := by rfl

@[simp]
theorem erealDiff_self (a : EReal) : erealDiff a a = 0 := by
  simp [erealDiff_def]

@[simp]
theorem erealDiff_coe (r s : ℝ) : erealDiff (r : EReal) (s : EReal) = ((r - s : ℝ) : EReal) := by
  rw [erealDiff_def]
  split_ifs with h
  · have hrs : r = s := EReal.coe_eq_coe_iff.mp h
    simp [hrs]
  · rw [← EReal.coe_sub]

private lemma erealDiff_swap (a b : EReal) : erealDiff b a = -erealDiff a b := by
  cases a <;> cases b
  · simp
  · simp [erealDiff_def]
  · simp [erealDiff_def]
  · simp [erealDiff_def]
  · rw [erealDiff_coe, erealDiff_coe, ← EReal.coe_neg, neg_sub]
  · simp [erealDiff_def]
  · simp [erealDiff_def]
  · simp [erealDiff_def]
  · simp

theorem abs_erealDiff_symm (a b : EReal) : (erealDiff a b).abs = (erealDiff b a).abs := by
  rw [erealDiff_swap, EReal.abs_neg]

section NormedGroupPerturbations

variable {X : Type*} [NormedAddCommGroup X]

/-- Local `ε`-perturbation `g ∈ Ptb(f, x̄, ε)` near `x̄ ∈ dom(f)`:
`limsup_{x → x̄, x ≠ x̄} |(f x - g x) - (f x̄ - g x̄)| / ‖x - x̄‖ ≤ ε`, together with finiteness of
`f x̄` and `g x̄` so that the reference shift `f x̄ - g x̄` is finite. -/
def IsEpsPerturbationAt (f g : X → EReal) (xBar : X) (ε : ℝ) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
  Filter.limsup (fun x : X ↦
    (erealDiff (f x) (g x) - (f xBar - g xBar)).abs / ENNReal.ofReal ‖x - xBar‖)
    (𝓝[≠] xBar) ≤ ENNReal.ofReal ε

theorem isEpsPerturbationAt_def (f g : X → EReal) (xBar : X) (ε : ℝ) :
    IsEpsPerturbationAt f g xBar ε =
      (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
        Filter.limsup (fun x : X ↦
          (erealDiff (f x) (g x) - (f xBar - g xBar)).abs / ENNReal.ofReal ‖x - xBar‖)
          (𝓝[≠] xBar) ≤ ENNReal.ofReal ε) := by rfl

@[simp, grind =]
theorem isEpsPerturbationAt_iff {f g : X → EReal} {xBar : X} {ε : ℝ} :
    IsEpsPerturbationAt f g xBar ε ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
        Filter.limsup (fun x : X ↦
          (erealDiff (f x) (g x) - (f xBar - g xBar)).abs / ENNReal.ofReal ‖x - xBar‖)
          (𝓝[≠] xBar) ≤ ENNReal.ofReal ε := by rfl

/-- Exact symmetry `g ∈ Ptb(f, x̄, ε) → f ∈ Ptb(g, x̄, ε)` (`Perturbation_Version1-1.tex`
line 662). -/
theorem isEpsPerturbationAt_symm {f g : X → EReal} {xBar : X} {ε : ℝ}
    (hptb : IsEpsPerturbationAt f g xBar ε) :
    IsEpsPerturbationAt g f xBar ε := by
  rcases hptb with ⟨hf_bot, hf_top, hg_bot, hg_top, hlim⟩
  refine ⟨hg_bot, hg_top, hf_bot, hf_top, ?_⟩
  have heq : ∀ x : X,
      (erealDiff (g x) (f x) - (g xBar - f xBar)).abs =
        (erealDiff (f x) (g x) - (f xBar - g xBar)).abs := by
    intro x
    set rf : ℝ := (f xBar).toReal
    set rg : ℝ := (g xBar).toReal
    have hrf : f xBar = (rf : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
    have hrg : g xBar = (rg : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
    have hneg : erealDiff (g x) (f x) - (g xBar - f xBar) =
        -(erealDiff (f x) (g x) - (f xBar - g xBar)) := by
      rw [hrf, hrg, ← EReal.coe_sub, ← EReal.coe_sub, erealDiff_swap]
      set d : EReal := erealDiff (f x) (g x)
      cases d with
      | bot =>
          rw [EReal.neg_bot, EReal.top_sub_coe, EReal.bot_sub, EReal.neg_bot]
      | top =>
          rw [EReal.neg_top, EReal.bot_sub, EReal.top_sub_coe, EReal.neg_top]
      | coe r =>
          rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg,
            EReal.coe_eq_coe_iff]
          ring
    rw [hneg, EReal.abs_neg]
  simp_rw [heq]
  exact hlim

/-- Global difference-Lipschitz condition `Lip(f - g) < ε` for extended-real functions `f, g`:
there exist a real function `Δ : X → ℝ` and `L < ε` (`0 ≤ L`) such that `Δ` is `L`-Lipschitz on `X`
and `f x = g x + Δ x` for all `x : X`. -/
def HasDiffLipschitzLT (f g : X → EReal) (ε : ℝ) : Prop :=
  ∃ (Δ : X → ℝ) (L : ℝ≥0), (L : ℝ) < ε ∧ LipschitzWith L Δ ∧ ∀ x : X, f x = g x + (Δ x : EReal)

theorem hasDiffLipschitzLT_def (f g : X → EReal) (ε : ℝ) :
    HasDiffLipschitzLT f g ε =
      (∃ (Δ : X → ℝ) (L : ℝ≥0), (L : ℝ) < ε ∧ LipschitzWith L Δ ∧
        ∀ x : X, f x = g x + (Δ x : EReal)) := by rfl

@[simp, grind =]
theorem hasDiffLipschitzLT_iff {f g : X → EReal} {ε : ℝ} :
    HasDiffLipschitzLT f g ε ↔
      ∃ (Δ : X → ℝ) (L : ℝ≥0), (L : ℝ) < ε ∧ LipschitzWith L Δ ∧
        ∀ x : X, f x = g x + (Δ x : EReal) := by rfl

theorem HasDiffLipschitzLT.symm {f g : X → EReal} {ε : ℝ} (h : HasDiffLipschitzLT f g ε) :
    HasDiffLipschitzLT g f ε := by
  obtain ⟨Δ, L, hLε, hlip, hfg⟩ := h
  refine ⟨-Δ, L, hLε, hlip.neg, fun x ↦ ?_⟩
  rw [hfg x, Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]

/-- For finite real-valued functions `φ, ψ : X → ℝ`, `HasDiffLipschitzLT` is equivalent to
`φ - ψ` admitting a Lipschitz constant strictly below `ε`. -/
theorem hasDiffLipschitzLT_coe_iff {φ ψ : X → ℝ} {ε : ℝ} :
    HasDiffLipschitzLT (fun x ↦ (φ x : EReal)) (fun x ↦ (ψ x : EReal)) ε ↔
      ∃ L : ℝ≥0, (L : ℝ) < ε ∧ LipschitzWith L (φ - ψ) := by
  constructor
  · rintro ⟨Δ, L, hLε, hlip, hfg⟩
    have hΔ : φ - ψ = Δ := by
      ext x
      have hx := hfg x
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hx
      simp [Pi.sub_apply, hx]
    exact ⟨L, hLε, hΔ ▸ hlip⟩
  · rintro ⟨L, hLε, hlip⟩
    refine ⟨φ - ψ, L, hLε, hlip, fun x ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp [Pi.sub_apply]

end NormedGroupPerturbations

section NormedSpacePerturbations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma erealDirDeriv_le_add_of_isEpsPerturbationAt {f₁ f₂ : X → EReal}
    (hb₁ : ∀ x, f₁ x ≠ ⊥) (hb₂ : ∀ x, f₂ x ≠ ⊥)
    (hc₁ : Convex ℝ {p : X × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    {xBar : X} {ε : ℝ} (hε : 0 ≤ ε) (hp : IsEpsPerturbationAt f₁ f₂ xBar ε)
    {h : X} (hh : ‖h‖ = 1) :
    erealDirDeriv f₂ xBar h ≤ erealDirDeriv f₁ xBar h + (ε : EReal) := by
  rcases hp with ⟨h1_bot, h1_top, h2_bot, h2_top, hlim⟩
  have hfor_η : ∀ η : ℝ, 0 < η →
      erealDirDeriv f₂ xBar h ≤ (erealDirDeriv f₁ xBar h + (ε : EReal)) + (η : EReal) := by
    intro η hη
    set δ : ℝ := ε + η
    have hδ_gt : ε < δ := by linarith
    have hδ_pos : 0 < δ := by linarith
    have hlt : Filter.limsup (fun x : X ↦
        (erealDiff (f₁ x) (f₂ x) - (f₁ xBar - f₂ xBar)).abs / ENNReal.ofReal ‖x - xBar‖)
        (𝓝[≠] xBar) < ENNReal.ofReal δ :=
      lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hδ_gt)
    have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨r, hr_pos, hball⟩ := hev
    have hadd_eq : (erealDirDeriv f₁ xBar h + (ε : EReal)) + (η : EReal) =
        erealDirDeriv f₁ xBar h + (δ : EReal) := by
      simp only [δ]
      rw [EReal.coe_add, ← add_assoc]
    rw [hadd_eq]
    have hbound : ∀ t : {t : ℝ // 0 < t},
        erealDirDeriv f₂ xBar h ≤
          (f₁ (xBar + t.1 • h) - f₁ xBar) / (t.1 : EReal) + (δ : EReal) := by
      intro ⟨t, ht⟩
      set s : ℝ := min t (r / 2)
      have hs_pos : 0 < s := lt_min ht (half_pos hr_pos)
      have hs_le_t : s ≤ t := min_le_left t (r / 2)
      have hs_lt_r : s < r := lt_of_le_of_lt (min_le_right t (r / 2)) (half_lt_self hr_pos)
      set x : X := xBar + s • h
      have hsub : x - xBar = s • h := add_sub_cancel_left xBar (s • h)
      have hnorm : ‖x - xBar‖ = s := by
        rw [hsub, norm_smul, hh, mul_one, Real.norm_of_nonneg hs_pos.le]
      have hx_ball : x ∈ Metric.ball xBar r := by
        rw [Metric.mem_ball, dist_eq_norm, hnorm]
        exact hs_lt_r
      have hx_ne : x ≠ xBar := fun heq ↦ hs_pos.ne' (by simpa [heq] using hnorm.symm)
      have hq := hball x hx_ball hx_ne
      rw [hnorm] at hq
      set rf₀ : ℝ := (f₁ xBar).toReal
      set rg₀ : ℝ := (f₂ xBar).toReal
      have hrf₀ : f₁ xBar = (rf₀ : EReal) := (EReal.coe_toReal h1_top h1_bot).symm
      have hrg₀ : f₂ xBar = (rg₀ : EReal) := (EReal.coe_toReal h2_top h2_bot).symm
      have hsec_s :
          (f₂ x - f₂ xBar) / (s : EReal) ≤
            (f₁ x - f₁ xBar) / (s : EReal) + (δ : EReal) := by
        by_cases hf₁x : f₁ x = ⊤
        · rw [hf₁x, hrf₀, EReal.top_sub_coe,
            EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hs_pos) (EReal.coe_ne_top s),
            EReal.top_add_coe]
          exact le_top
        · set rf : ℝ := (f₁ x).toReal
          have hrf : f₁ x = (rf : EReal) := (EReal.coe_toReal hf₁x (hb₁ x)).symm
          have hf₂x : f₂ x ≠ ⊤ := by
            intro htop
            rw [hrf, htop, hrf₀, hrg₀, ← EReal.coe_sub] at hq
            have hdiff_bot : erealDiff (rf : EReal) ⊤ = ⊥ := by
              rw [erealDiff_def]
              split_ifs with hrt
              · exact absurd hrt (EReal.coe_ne_top rf)
              · exact EReal.sub_top (rf : EReal)
            rw [hdiff_bot, EReal.bot_sub, EReal.abs_bot,
              ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hq
            exact not_top_lt hq
          set rg : ℝ := (f₂ x).toReal
          have hrg : f₂ x = (rg : EReal) := (EReal.coe_toReal hf₂x (hb₂ x)).symm
          rw [hrf, hrg, hrf₀, hrg₀, erealDiff_coe, ← EReal.coe_sub, ← EReal.coe_sub,
            EReal.abs_def] at hq
          have hs_enn_pos : 0 < ENNReal.ofReal s := ENNReal.ofReal_pos.mpr hs_pos
          rw [ENNReal.div_lt_iff (.inl hs_enn_pos.ne') (.inl ENNReal.ofReal_ne_top),
            ← ENNReal.ofReal_mul hδ_pos.le,
            ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ_pos hs_pos)] at hq
          have habs := (abs_lt.mp hq).1
          rw [hrf, hrg, hrf₀, hrg₀, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div,
            ← EReal.coe_div, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hrg_le : rg - rg₀ ≤ (rf - rf₀) + δ * s := by linarith
          calc (rg - rg₀) / s
              ≤ ((rf - rf₀) + δ * s) / s := div_le_div_of_nonneg_right hrg_le hs_pos.le
            _ = (rf - rf₀) / s + δ := by
                rw [add_div, mul_div_cancel_right₀ δ hs_pos.ne']
      calc erealDirDeriv f₂ xBar h
          ≤ (f₂ x - f₂ xBar) / (s : EReal) := erealDirDeriv_le_secant f₂ xBar h hs_pos
        _ ≤ (f₁ x - f₁ xBar) / (s : EReal) + (δ : EReal) := hsec_s
        _ ≤ (f₁ (xBar + t • h) - f₁ xBar) / (t : EReal) + (δ : EReal) :=
            add_le_add_left (secant_ereal_mono hb₁ hc₁ h1_top h hs_pos hs_le_t) (δ : EReal)
    rw [erealDirDeriv_def (f := f₁), ← iInf_add_coe]
    exact le_iInf hbound
  set A : EReal := erealDirDeriv f₂ xBar h
  set B : EReal := erealDirDeriv f₁ xBar h + (ε : EReal)
  rcases eq_top_or_lt_top B with hB_top | hB_lt
  · rw [hB_top]; exact le_top
  rcases eq_bot_or_bot_lt A with hA_bot | hA_gt
  · rw [hA_bot]; exact bot_le
  by_cases hA_top : A = ⊤
  · exfalso
    have h1 := hfor_η 1 zero_lt_one
    rw [hA_top, top_le_iff] at h1
    rcases eq_bot_or_bot_lt B with hB_bot | hB_gt
    · rw [hB_bot, EReal.bot_add] at h1
      exact bot_ne_top h1
    · rw [← EReal.coe_toReal hB_lt.ne hB_gt.ne', ← EReal.coe_add] at h1
      exact EReal.coe_ne_top _ h1
  rcases eq_bot_or_bot_lt B with hB_bot | hB_gt
  · exfalso
    have h1 := hfor_η 1 zero_lt_one
    rw [hB_bot, EReal.bot_add, le_bot_iff] at h1
    exact hA_gt.ne' h1
  rw [← EReal.coe_toReal hA_top hA_gt.ne', ← EReal.coe_toReal hB_lt.ne hB_gt.ne',
    EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hη_le := hfor_η η hη
  rwa [← EReal.coe_toReal hA_top hA_gt.ne', ← EReal.coe_toReal hB_lt.ne hB_gt.ne',
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hη_le

/-- Directional derivative stability under `g ∈ Ptb(f, x̄, ε)`:
`d^+ f(x̄, h) - ε ≤ d^+ g(x̄, h) ≤ d^+ f(x̄, h) + ε` for every unit direction `‖h‖ = 1`. -/
theorem erealDirDeriv_bounds_of_isEpsPerturbationAt {f g : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)})
    {xBar : X} {ε : ℝ} (hε : 0 ≤ ε) (hptb : IsEpsPerturbationAt f g xBar ε)
    {h : X} (hh : ‖h‖ = 1) :
    erealDirDeriv f xBar h - (ε : EReal) ≤ erealDirDeriv g xBar h ∧
      erealDirDeriv g xBar h ≤ erealDirDeriv f xBar h + (ε : EReal) := by
  refine ⟨?_, erealDirDeriv_le_add_of_isEpsPerturbationAt hf_bot hg_bot hf_conv hε hptb hh⟩
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε))]
  exact erealDirDeriv_le_add_of_isEpsPerturbationAt hg_bot hf_bot hg_conv hε
    (isEpsPerturbationAt_symm hptb) hh

private lemma minSphereDirDeriv_le_add_of_hasDiffLipschitzLT_aux {f g : X → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) {ε : ℝ} (hlip : HasDiffLipschitzLT f g ε)
    {z : X} (hz_top : g z ≠ ⊤) :
    minSphereDirDeriv f z ≤ minSphereDirDeriv g z + (ε : EReal) := by
  obtain ⟨Δ, L, hLε, hΔ_lip, hfg⟩ := hlip
  rw [minSphereDirDeriv_def, minSphereDirDeriv_def]
  refine iInf_le_add_coe_of_forall_le _ _ ε fun ⟨h, hh⟩ ↦ ?_
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  rw [erealDirDeriv_def, erealDirDeriv_def]
  refine iInf_le_add_coe_of_forall_le _ _ ε fun ⟨t, ht⟩ ↦ ?_
  set r₀ : ℝ := (g z).toReal
  have hr₀ : g z = (r₀ : EReal) := (EReal.coe_toReal hz_top (hg_bot z)).symm
  by_cases hgt_top : g (z + t • h) = ⊤
  · rw [hfg (z + t • h), hfg z, hgt_top, hr₀, EReal.top_add_coe, ← EReal.coe_add,
      EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
      EReal.top_add_coe]
  · set rt : ℝ := (g (z + t • h)).toReal
    have hrt : g (z + t • h) = (rt : EReal) :=
      (EReal.coe_toReal hgt_top (hg_bot (z + t • h))).symm
    rw [hfg (z + t • h), hfg z, hrt, hr₀, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_div,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hΔ_bound : Δ (z + t • h) - Δ z ≤ ε * t := by
      have h1 : |Δ (z + t • h) - Δ z| ≤ (L : ℝ) * ‖(z + t • h) - z‖ := by
        simpa [Real.norm_eq_abs] using hΔ_lip.norm_sub_le (z + t • h) z
      have hnorm : ‖(z + t • h) - z‖ = t := by
        rw [add_sub_cancel_left, norm_smul, hh_norm, mul_one, Real.norm_of_nonneg ht.le]
      rw [hnorm] at h1
      linarith [le_abs_self (Δ (z + t • h) - Δ z), mul_lt_mul_of_pos_right hLε ht]
    have hsplit : ((rt + Δ (z + t • h)) - (r₀ + Δ z)) / t =
        (rt - r₀) / t + (Δ (z + t • h) - Δ z) / t := by ring
    rw [hsplit]
    have hdiv : (Δ (z + t • h) - Δ z) / t ≤ ε := by
      calc (Δ (z + t • h) - Δ z) / t
          ≤ (ε * t) / t := div_le_div_of_nonneg_right hΔ_bound ht.le
        _ = ε := mul_div_cancel_right₀ ε ht.ne'
    linarith

/-- Directional derivative stability under `HasDiffLipschitzLT f g ε`:
`inf_{‖h‖ = 1} d^+ g(z, h) ≤ inf_{‖h‖ = 1} d^+ f(z, h) + ε` (and symmetrically) at any
`z ∈ dom(g)`. -/
theorem minSphereDirDeriv_le_add_of_hasDiffLipschitzLT {f g : X → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) {ε : ℝ} (hlip : HasDiffLipschitzLT f g ε)
    {z : X} (hz_top : g z ≠ ⊤) :
    minSphereDirDeriv g z ≤ minSphereDirDeriv f z + (ε : EReal) ∧
      minSphereDirDeriv f z ≤ minSphereDirDeriv g z + (ε : EReal) := by
  rcases hlip with ⟨Δ, L, hLε, hΔ_lip, hfg⟩
  have hlip' : HasDiffLipschitzLT f g ε := ⟨Δ, L, hLε, hΔ_lip, hfg⟩
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    rw [hfg x]
    exact EReal.add_ne_bot_iff.mpr ⟨hg_bot x, EReal.coe_ne_bot _⟩
  have hfz_top : f z ≠ ⊤ := by
    rw [hfg z]
    exact EReal.add_ne_top hz_top (EReal.coe_ne_top _)
  exact ⟨minSphereDirDeriv_le_add_of_hasDiffLipschitzLT_aux hf_bot hlip'.symm hfz_top,
    minSphereDirDeriv_le_add_of_hasDiffLipschitzLT_aux hg_bot hlip' hz_top⟩

/-- Rank-one linear perturbation `g(x) := f(x) + ε ⟨u*, x - x̄⟩` of `f : X → EReal` centered at
`x̄ : X` along `u* : StrongDual ℝ X`. -/
def linearPerturb (f : X → EReal) (xBar : X) (ε : ℝ) (uStar : StrongDual ℝ X) (x : X) : EReal :=
  f x + ((ε * uStar (x - xBar) : ℝ) : EReal)

theorem linearPerturb_def (f : X → EReal) (xBar : X) (ε : ℝ) (uStar : StrongDual ℝ X) :
    linearPerturb f xBar ε uStar = fun x ↦ f x + ((ε * uStar (x - xBar) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem linearPerturb_apply (f : X → EReal) (xBar : X) (ε : ℝ) (uStar : StrongDual ℝ X) (x : X) :
    linearPerturb f xBar ε uStar x = f x + ((ε * uStar (x - xBar) : ℝ) : EReal) := by rfl

theorem linearPerturb_self (f : X → EReal) (xBar : X) (ε : ℝ) (uStar : StrongDual ℝ X) :
    linearPerturb f xBar ε uStar xBar = f xBar := by
  simp [linearPerturb_apply]

/-- Rank-one linear perturbations preserve `Γ₀(X)`. -/
theorem inGamma0_linearPerturb {f : X → EReal} (hf : InGamma0 f) (xBar : X) (ε : ℝ)
    (uStar : StrongDual ℝ X) :
    InGamma0 (linearPerturb f xBar ε uStar) := by
  have hcont : Continuous (fun x : X ↦ ((ε * uStar (x - xBar) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (uStar.continuous.comp
      (continuous_id.sub continuous_const)))
  have hg_gamma : InGamma0 (fun x : X ↦ ((ε * uStar (x - xBar) : ℝ) : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨xBar, EReal.coe_ne_top _⟩⟩, hcont.lowerSemicontinuous, ?_⟩
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at h₁ h₂ ⊢
    have hsub : (a • x₁ + b • x₂) - xBar = a • (x₁ - xBar) + b • (x₂ - xBar) := by
      calc (a • x₁ + b • x₂) - xBar
          = (a • x₁ + b • x₂) - (a + b) • xBar := by rw [hab, one_smul]
        _ = a • (x₁ - xBar) + b • (x₂ - xBar) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    have hlin : ε * uStar ((a • x₁ + b • x₂) - xBar) =
        a * (ε * uStar (x₁ - xBar)) + b * (ε * uStar (x₂ - xBar)) := by
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hlin]
    nlinarith
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  simpa [linearPerturb_def] using
    hf.add_of_exists_ne_top hg_gamma ⟨x₀, hx₀, EReal.coe_ne_top _⟩

/-- For `u* ∈ B_{X*}` (`‖u*‖ ≤ 1`) and `ε ≥ 0`, `linearPerturb f x̄ ε u* ∈ Ptb(f, x̄, ε)` whenever
`x̄ ∈ dom(f)` and `f` never takes `⊥`. -/
theorem isEpsPerturbationAt_linearPerturb {f : X → EReal} (hfin_bot : ∀ x : X, f x ≠ ⊥)
    {xBar : X} (hf_top : f xBar ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε)
    {uStar : StrongDual ℝ X} (hu : ‖uStar‖ ≤ 1) :
    IsEpsPerturbationAt f (linearPerturb f xBar ε uStar) xBar ε := by
  have hf_bot : f xBar ≠ ⊥ := hfin_bot xBar
  have hself : linearPerturb f xBar ε uStar xBar = f xBar := linearPerturb_self f xBar ε uStar
  refine ⟨hf_bot, hf_top, by rwa [hself], by rwa [hself], ?_⟩
  have hself_sub : f xBar - linearPerturb f xBar ε uStar xBar = 0 := by
    rw [hself, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  rw [eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun x hne ↦ ?_
  have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_enn_pos : 0 < ENNReal.ofReal ‖x - xBar‖ := ENNReal.ofReal_pos.mpr hnorm_pos
  rw [hself_sub, sub_zero]
  by_cases hfx_top : f x = ⊤
  · rw [linearPerturb_apply, hfx_top, EReal.top_add_coe, erealDiff_self, EReal.abs_zero,
      ENNReal.zero_div]
    exact bot_le
  · set rx : ℝ := (f x).toReal
    have hrx : f x = (rx : EReal) := (EReal.coe_toReal hfx_top (hfin_bot x)).symm
    rw [linearPerturb_apply, hrx, ← EReal.coe_add, erealDiff_coe]
    have hcancel : rx - (rx + ε * uStar (x - xBar)) = -(ε * uStar (x - xBar)) := by ring
    rw [hcancel, EReal.abs_def, abs_neg, abs_mul, abs_of_nonneg hε]
    rw [ENNReal.div_le_iff hnorm_enn_pos.ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hε]
    refine ENNReal.ofReal_le_ofReal ?_
    have hop : |uStar (x - xBar)| ≤ ‖uStar‖ * ‖x - xBar‖ := by
      simpa [Real.norm_eq_abs] using uStar.le_opNorm (x - xBar)
    have hle1 : |uStar (x - xBar)| ≤ ‖x - xBar‖ :=
      hop.trans (mul_le_of_le_one_left hnorm_pos.le hu)
    exact mul_le_mul_of_nonneg_left hle1 hε

/-- For `u* ∈ B_{X*}` (`‖u*‖ ≤ 1`) and `0 < ε' < ε` (or `‖u*‖ < 1`), `linearPerturb f x̄ ε' u*`
satisfies `HasDiffLipschitzLT f (linearPerturb f x̄ ε' u*) ε`. -/
theorem hasDiffLipschitzLT_linearPerturb (f : X → EReal) (xBar : X) {ε' ε : ℝ}
    (hε'_nonneg : 0 ≤ ε') (hε' : ε' < ε) {uStar : StrongDual ℝ X} (hu : ‖uStar‖ ≤ 1) :
    HasDiffLipschitzLT f (linearPerturb f xBar ε' uStar) ε := by
  let Δ : X → ℝ := fun x ↦ -(ε' * uStar (x - xBar))
  let L : ℝ≥0 := ⟨ε', hε'_nonneg⟩
  have hL : LipschitzWith L Δ := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    simp only [Δ, L, Real.norm_eq_abs]
    have hdiff : -(ε' * uStar (x - xBar)) - -(ε' * uStar (y - xBar)) =
        -(ε' * uStar (x - y)) := by
      have hxy : (x - xBar) - (y - xBar) = x - y := by abel
      calc -(ε' * uStar (x - xBar)) - -(ε' * uStar (y - xBar))
          = -(ε' * (uStar (x - xBar) - uStar (y - xBar))) := by ring
        _ = -(ε' * uStar (x - y)) := by rw [← map_sub, hxy]
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hε'_nonneg]
    have hop : |uStar (x - y)| ≤ ‖uStar‖ * ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using uStar.le_opNorm (x - y)
    exact mul_le_mul_of_nonneg_left
      (hop.trans (mul_le_of_le_one_left (norm_nonneg _) hu)) hε'_nonneg
  refine ⟨Δ, L, hε', hL, fun x ↦ ?_⟩
  simp only [linearPerturb_apply, Δ, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]

/-- Exact directional derivative shift for `linearPerturb`:
`d^+ (linearPerturb f x̄ ε u*)(z, h) = d^+ f(z, h) + ε ⟨u*, h⟩` at any `z ∈ dom(f)` (`f z ≠ ⊥`). -/
theorem erealDirDeriv_linearPerturb {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) (xBar : X) (ε : ℝ)
    (uStar : StrongDual ℝ X) {z : X} (hz_top : f z ≠ ⊤) (h : X) :
    erealDirDeriv (linearPerturb f xBar ε uStar) z h =
      erealDirDeriv f z h + ((ε * uStar h : ℝ) : EReal) := by
  rw [erealDirDeriv_def, erealDirDeriv_def]
  have hsec : ∀ t : {t : ℝ // 0 < t},
      (linearPerturb f xBar ε uStar (z + t.1 • h) - linearPerturb f xBar ε uStar z) /
        (t.1 : EReal) =
        (f (z + t.1 • h) - f z) / (t.1 : EReal) + ((ε * uStar h : ℝ) : EReal) := by
    intro ⟨t, ht⟩
    set rz : ℝ := (f z).toReal
    have hrz : f z = (rz : EReal) := (EReal.coe_toReal hz_top (hbot z)).symm
    by_cases hzt_top : f (z + t • h) = ⊤
    · simp only [linearPerturb_apply, hzt_top, hrz, EReal.top_add_coe, ← EReal.coe_add,
        EReal.top_sub_coe,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)]
    · set rzt : ℝ := (f (z + t • h)).toReal
      have hrzt : f (z + t • h) = (rzt : EReal) :=
        (EReal.coe_toReal hzt_top (hbot (z + t • h))).symm
      simp only [linearPerturb_apply, hrzt, hrz, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_div, EReal.coe_eq_coe_iff]
      have hlin : z + t • h - xBar = (z - xBar) + t • h := by abel
      rw [hlin, map_add, map_smul, smul_eq_mul]
      field_simp [ht.ne']
      ring
  simp_rw [hsec]
  exact iInf_add_coe _ _

end NormedSpacePerturbations

end Perturbations

/-! ### Segment-boundary intersection lemma -/

section SegmentBoundary

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `S ⊆ X` is closed, `y ∈ S`, and `x ∉ S`, then there exists a boundary point
`z ∈ frontier S ∩ segment ℝ y x` such that the open segment `openSegment ℝ z x` is disjoint
from `S` and `‖x - z‖ ≤ ‖x - y‖`. -/
theorem exists_mem_frontier_and_openSegment_disjoint {S : Set X} (hS : IsClosed S)
    {y x : X} (hy : y ∈ S) (hx : x ∉ S) :
    ∃ z ∈ frontier S, z ∈ segment ℝ y x ∧ Disjoint (openSegment ℝ z x) S ∧
      ‖x - z‖ ≤ ‖x - y‖ := by
  let γ : ℝ → X := fun t ↦ (1 - t) • y + t • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ S}
  have h0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hy⟩
  have h1 : (1 : ℝ) ∉ T := fun h ↦ hx (by simpa [γ] using h.2)
  have hT_closed : IsClosed T := isClosed_Icc.inter (hS.preimage hγ_cont)
  have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0⟩ hT_bdd
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 (fun heq ↦ h1 (heq ▸ ht₀_mem))
  set z : X := γ t₀
  have hz_S : z ∈ S := ht₀_mem.2
  have hz_seg : z ∈ segment ℝ y x := by
    rw [segment_eq_image]
    exact ⟨t₀, ht₀_mem.1, rfl⟩
  have hcombo : ∀ θ : ℝ, (1 - θ) • z + θ • x = γ (t₀ + θ * (1 - t₀)) := by
    intro θ
    simp only [z, γ, smul_add, smul_smul]
    have hc1 : (1 - θ) * (1 - t₀) = 1 - (t₀ + θ * (1 - t₀)) := by ring
    have hc2 : (1 - θ) * t₀ + θ = t₀ + θ * (1 - t₀) := by ring
    rw [hc1, add_assoc, ← add_smul, hc2]
  have hdisj : Disjoint (openSegment ℝ z x) S := by
    rw [disjoint_left]
    intro w hw hS_w
    rw [openSegment_eq_image] at hw
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
    set t₁ : ℝ := t₀ + θ * (1 - t₀)
    have ht₁_gt : t₀ < t₁ := by
      have : 0 < θ * (1 - t₀) := mul_pos hθ0 (sub_pos.mpr ht₀_lt_one)
      linarith
    have ht₁_le_one : t₁ ≤ 1 := by nlinarith
    have ht₁_nonneg : 0 ≤ t₁ := le_trans ht₀_mem.1.1 ht₁_gt.le
    dsimp only at hS_w
    rw [hcombo θ] at hS_w
    have ht₁_mem : t₁ ∈ T := ⟨⟨ht₁_nonneg, ht₁_le_one⟩, hS_w⟩
    exact absurd (le_csSup hT_bdd ht₁_mem) (not_le_of_gt ht₁_gt)
  have hz_front : z ∈ frontier S := by
    rw [hS.frontier_eq]
    refine ⟨hz_S, fun hz_int ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz_int
    obtain ⟨r, hr_pos, hball⟩ := hz_int
    have hlim : Tendsto (fun θ : ℝ ↦ (1 - θ) • z + θ • x) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have hc : Continuous (fun θ : ℝ ↦ (1 - θ) • z + θ • x) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have htend := (hc.continuousAt (x := (0 : ℝ))).tendsto
      simp only [sub_zero, one_smul, zero_smul, add_zero] at htend
      exact htend.mono_left inf_le_left
    have hev : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ),
        θ ∈ Ioo (0 : ℝ) 1 ∧ (1 - θ) • z + θ • x ∈ Metric.ball z r := by
      refine (eventually_nhdsWithin_iff.mpr ?_).and (hlim (Metric.ball_mem_nhds z hr_pos))
      filter_upwards [Iio_mem_nhds zero_lt_one] with θ hθ1 hθ0 using ⟨hθ0, hθ1⟩
    obtain ⟨θ, hθ_Ioo, hθ_ball⟩ := hev.exists
    have hmem_open : (1 - θ) • z + θ • x ∈ openSegment ℝ z x := by
      rw [openSegment_eq_image]
      exact ⟨θ, hθ_Ioo, rfl⟩
    exact hdisj.le_bot ⟨hmem_open, hball hθ_ball⟩
  have hnorm_le : ‖x - z‖ ≤ ‖x - y‖ := by
    have hsub : x - z = (1 - t₀) • (x - y) := by
      simp only [z, γ]
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_lt_one.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht₀_mem.1.1])
  exact ⟨z, hz_front, hz_seg, hdisj, hnorm_le⟩

end SegmentBoundary

/-! ### Concrete joint non-vacuity witness for foundational error-bound and perturbation carriers -/

section NonvacuityDefs

/-- Concrete joint non-vacuity witness on `X = ℝ`: for `f(x) = x` and `g(x) = (3/2) x`, `f ∈ Γ₀(ℝ)`
satisfies both `HasGlobalErrorBound f` (`Er(f) = 1`) and `HasLocalErrorBound f 0`
(`Er(f, 0) = 1`), while `g` satisfies `IsEpsPerturbationAt f g 0 (1 / 2)` and
`HasDiffLipschitzLT f g 1`. -/
theorem nonvacuity_errorBound_and_perturbation_defs :
    let f : ℝ → EReal := fun x ↦ (x : EReal)
    let g : ℝ → EReal := linearPerturb f 0 (1 / 2) (ContinuousLinearMap.id ℝ ℝ)
    InGamma0 f ∧ InGamma0 g ∧
      HasGlobalErrorBound f ∧ globalErrorModulus f = 1 ∧
      HasLocalErrorBound f 0 ∧
      IsEpsPerturbationAt f g 0 (1 / 2) ∧
      HasDiffLipschitzLT f g 1 := by
  intro f g
  have hf : InGamma0 f := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top 0⟩⟩,
      continuous_coe_real_ereal.lowerSemicontinuous, ?_⟩
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb _
    simp only [f, mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at h₁ h₂ ⊢
    nlinarith
  have hg : InGamma0 g := inGamma0_linearPerturb hf 0 (1 / 2) (ContinuousLinearMap.id ℝ ℝ)
  have hsub : sublevelZero f = Iic (0 : ℝ) := by
    ext x
    simp [f, mem_sublevelZero_iff]
  have hbound : ∀ x : ℝ, ENNReal.ofReal 1 * Metric.infEDist x (sublevelZero f) ≤ posPart f x := by
    intro x
    rw [ENNReal.ofReal_one, one_mul]
    rcases le_or_gt x 0 with hx | hx
    · have hmem : x ∈ sublevelZero f := by rw [hsub]; exact hx
      rw [Metric.infEDist_zero_of_mem hmem]
      exact bot_le
    · have h0 : (0 : ℝ) ∈ sublevelZero f := by rw [hsub]; exact le_rfl
      refine (Metric.infEDist_le_edist_of_mem h0).trans ?_
      rw [edist_dist, Real.dist_0_eq_abs, abs_of_pos hx,
        posPart_eq_ofReal_toReal (EReal.coe_ne_top x), EReal.toReal_coe]
  have hglob : HasGlobalErrorBound f := HasGlobalErrorBound.of_le zero_lt_one hbound
  have hloc : HasLocalErrorBound f 0 :=
    HasLocalErrorBound.of_le zero_lt_one zero_lt_one fun x _ ↦ hbound x
  have hmod : globalErrorModulus f = 1 := by
    refine le_antisymm ?_ ?_
    · rw [globalErrorModulus_eq_biInf]
      refine (iInf₂_le (1 : ℝ) (by simp [f])).trans ?_
      have hed : Metric.infEDist (1 : ℝ) (sublevelZero f) = 1 := by
        refine le_antisymm ?_ ?_
        · refine (Metric.infEDist_le_edist_of_mem (x := (1 : ℝ)) (y := (0 : ℝ))
            (by rw [hsub]; exact le_rfl)).trans ?_
          simp [edist_dist]
        · refine le_iInf₂ fun y hy ↦ ?_
          rw [hsub, mem_Iic] at hy
          rw [edist_dist, Real.dist_eq, abs_of_pos (by linarith)]
          exact ENNReal.one_le_ofReal.mpr (by linarith)
      rw [hed, div_one, posPart_eq_ofReal_toReal (EReal.coe_ne_top 1), EReal.toReal_coe,
        ENNReal.ofReal_one]
    · rw [globalErrorModulus_eq_biInf]
      refine le_iInf₂ fun x hx ↦ ?_
      have hx_real : 0 < x := by simpa [f] using hx
      have hd_ne_top : Metric.infEDist x (sublevelZero f) ≠ ⊤ :=
        Metric.infEDist_ne_top ⟨0, by rw [hsub]; exact le_rfl⟩
      have hd_ne_zero : Metric.infEDist x (sublevelZero f) ≠ 0 := by
        rw [ne_eq, ← Metric.mem_closure_iff_infEDist_zero, hsub, isClosed_Iic.closure_eq]
        exact not_le.mpr hx_real
      rw [ENNReal.le_div_iff_mul_le (.inl hd_ne_zero) (.inl hd_ne_top), ← ENNReal.ofReal_one]
      exact hbound x
  have hid_norm : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hptb : IsEpsPerturbationAt f g 0 (1 / 2) :=
    isEpsPerturbationAt_linearPerturb hf.ne_bot (EReal.coe_ne_top 0) (by norm_num) hid_norm
  have hlip : HasDiffLipschitzLT f g 1 :=
    hasDiffLipschitzLT_linearPerturb f 0 (by norm_num) (by norm_num) hid_norm
  exact ⟨hf, hg, hglob, hmod, hloc, hptb, hlip⟩

end NonvacuityDefs

end Papers.arxiv_2410_03687
