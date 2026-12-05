module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, Bryan Dawson,
   "Hyperreal differentiation with an idempotent ultrafilter", arXiv:2411.14689,
   https://arxiv.org/abs/2411.14689v1, DOI: https://doi.org/10.4115/jla.2024.16.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Nonstandard.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.Hindman

import PaperLib.Analysis.Calculus.Nonstandard.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hyperreal Differentiation with an Idempotent Ultrafilter

Formalization of Section 3 (including Subsections 3.1, 3.2, and 3.3) of Samuel Allen Alexander and
Bryan Dawson, *"Hyperreal differentiation with an idempotent ultrafilter"* (`arXiv:2411.14689`).

## Main declarations

- `Papers.arxiv_2411_14689.setSubReal`, `Papers.arxiv_2411_14689.IsIdempotentReal`,
  `Papers.arxiv_2411_14689.isIdempotentReal_iff_add_eq`: additive translates and idempotent
  ultrafilters on `(ℝ, +)`.
- `Papers.arxiv_2411_14689.IsRightZeroUltrafilter`,
  `Papers.arxiv_2411_14689.exists_idempotent_rightZeroUltrafilter`,
  `Papers.arxiv_2411_14689.isFree_of_rightZeroUltrafilter`,
  `Papers.arxiv_2411_14689.stdPart_of_continuousAt_zero`: right-zero-limit ultrafilters `0^+`
  and standard part evaluation for functions continuous at `0`.
- `Papers.arxiv_2411_14689.deriv_germ_eq_of_germ_eq`,
  `Papers.arxiv_2411_14689.DerivDomain`, `Papers.arxiv_2411_14689.hyperDeriv`,
  `Papers.arxiv_2411_14689.hyperDeriv_ofFun`,
  `Papers.arxiv_2411_14689.hyperDeriv_nonstandardMap_omega`: well-definedness of `[f]' = [f']`
  and `*f(Ω) ↦ *f'(Ω)` for an idempotent ultrafilter `p ∈ 0^+`, together with algebraic calculus
  laws (`hyperDeriv_add`, `hyperDeriv_smul`, `hyperDeriv_neg`, `hyperDeriv_sub`, `hyperDeriv_mul`,
  `hyperDeriv_pow`) and elementary function examples (`sin`, `cos`, `exp`, `hyperDeriv_example`).
- `Papers.arxiv_2411_14689.exists_hyperDeriv_eq_zero_not_ae_const`,
  `Papers.arxiv_2411_14689.exists_deriv_germ_eq_zero_not_ae_const`: existence of a function
  with `[f]' = 0` that is not `p`-almost everywhere equal to any real constant.
- `Papers.arxiv_2411_14689.secant_method_ode_example`: one-step secant-method solution of
  `y' - 2x = 0` in the hyperreals.
- `Papers.arxiv_2411_14689.IsEntireHyperreal`,
  `Papers.arxiv_2411_14689.eq_of_ofFun_eq_of_isEntire`,
  `Papers.arxiv_2411_14689.hyperComp`, `Papers.arxiv_2411_14689.hyperDeriv_hyperComp`,
  `Papers.arxiv_2411_14689.entireHyperreal_nonvacuity_witness`: entire hyperreals, injectivity
  of `[f]` on entire real functions, well-defined composition, the hyperreal chain rule, and a
  non-vacuity witness.
- `Papers.arxiv_2411_14689.IsApproxSpaceFilling`,
  `Papers.arxiv_2411_14689.hyperDerivGraph`,
  `Papers.arxiv_2411_14689.isApproxSpaceFilling_hyperDerivGraph`,
  `Papers.arxiv_2411_14689.finiteShadow`,
  `Papers.arxiv_2411_14689.exists_subset_finiteShadow_eq_of_singleValued`,
  `Papers.arxiv_2411_14689.exists_subset_hyperDeriv_shadow_eq`,
  `Papers.arxiv_2411_14689.exists_subset_shadow_eq_and_hasSameSlope`,
  `Papers.arxiv_2411_14689.forall_subset_shadow_eq_hasSameSlope_of_injOn`,
  `Papers.arxiv_2411_14689.forall_subset_shadow_eq_hasSameSlope_noninfinitesimal`:
  approximate space-filling of the hyperreal derivative graph, finite shadows, and repaired
  slope-matching theorems.

## Source correspondence

- `main.tex` (`arXiv:2411.14689`):
  - Section 3:
    - `\label{idempotentultrafiltersonRdefn}`: `setSubReal`, `IsIdempotentReal`,
      `isIdempotentReal_iff_add_eq`.
    - `\label{zeroplushasidempotentultrafilterlemma}`: `IsRightZeroUltrafilter`,
      `exists_idempotent_rightZeroUltrafilter`, `isFree_of_rightZeroUltrafilter`.
    - `\label{neatlemma}`: `stdPart_of_continuousAt_zero`.
    - `\label{firsttheorem}`: `deriv_germ_eq_of_germ_eq`.
    - `\label{primewelldefdcorollary}`: `DerivDomain`, `hyperDeriv`, `hyperDeriv_ofFun`,
      `hyperDeriv_nonstandardMap_omega` (lines 377–379), algebraic/elementary calculus rules, and
      `hyperDeriv_example` (lines 380–381).
    - Proposition (lines 386–401): `exists_hyperDeriv_eq_zero_not_ae_const` (and
      `exists_deriv_germ_eq_zero_not_ae_const`).
  - Subsection 3.1 (lines 410–458): `secant_method_ode_example`.
  - Subsection 3.2:
    - Definition of entire numbers (lines 472–483): `IsEntireHyperreal`.
    - `\label{injectivityonentires}`: `eq_of_ofFun_eq_of_isEntire`.
    - `\label{compositioncorollary}`: `hyperComp`, `hyperComp_ofFun`,
      `IsEntireHyperreal.mem_derivDomain`, `IsEntireHyperreal.hyperDeriv_mem`,
      `IsEntireHyperreal.hyperComp_mem`, `hyperDeriv_hyperComp`,
      `entireHyperreal_nonvacuity_witness`.
  - Subsection 3.3 (lines 529–607):
    - Definition (lines 539–544): `IsApproxSpaceFilling`.
    - `\label{approximatelyspacefillingprop}`: `hyperDerivGraph`,
      `isApproxSpaceFilling_hyperDerivGraph`.
    - `\label{shadowprop}`: `finiteShadow`,
      `exists_subset_finiteShadow_eq_of_singleValued`, `exists_subset_hyperDeriv_shadow_eq`.
    - Proposition (lines 591–607): `HasSameSlope`, `HasSameSlopeNoninfinitesimal`,
      `exists_subset_shadow_eq_and_hasSameSlope`,
      `forall_subset_shadow_eq_hasSameSlope_of_injOn`,
      `forall_subset_shadow_eq_hasSameSlope_noninfinitesimal`, and `hyperDeriv` specializations.

## Formalization notes

- In Subsection 3.3, the first part of `\label{shadowprop}` requires `C` to be single-valued up
  to infinitesimals (`C = (^*ℝ)^2` is approximately space-filling, yet `finiteShadow p C S`
  cannot equal `{(0, 0)}` for any `S`).
- In Subsection 3.3, the final proposition (lines 591–607) requires either selecting `S` (or
  requiring `stdPart` to be injective on `S`) or restricting `h` to non-infinitesimals; without
  this, `S` may contain two points with the same standard part (e.g. `x = Ω^2` and
  `x + h = 2 * Ω^2` for `f = 0` and `F = hyperDeriv p`, yielding an infinite difference quotient
  `2 / Ω` for infinitesimal `h = Ω^2`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2411_14689

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-! ### Idempotent and right-zero-limit ultrafilters on `ℝ` -/

/-- The left translate `S - y = {x - y | x ∈ S}` of a subset `S ⊆ ℝ` by `y : ℝ`. -/
@[expose]
def setSubReal (S : Set ℝ) (y : ℝ) : Set ℝ :=
  {z : ℝ | ∃ x ∈ S, x - y = z}

/-- Definitional unfolding of `setSubReal`. -/
theorem setSubReal_def (S : Set ℝ) (y : ℝ) :
    setSubReal S y = {z : ℝ | ∃ x ∈ S, x - y = z} :=
  rfl

/-- Membership characterization for `setSubReal`. -/
@[simp, grind =]
theorem mem_setSubReal {S : Set ℝ} {y z : ℝ} :
    z ∈ setSubReal S y ↔ ∃ x ∈ S, x - y = z :=
  Iff.rfl

/-- Membership in `setSubReal S y` expressed via addition `y + z ∈ S`. -/
theorem mem_setSubReal_iff_add {S : Set ℝ} {y z : ℝ} :
    z ∈ setSubReal S y ↔ y + z ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [add_sub_cancel] using hx
  · intro hyz
    exact ⟨y + z, hyz, add_sub_cancel_left y z⟩

/-- An ultrafilter `p` on `ℝ` is idempotent if `S ∈ p ↔ {y | S - y ∈ p} ∈ p` for all `S ⊆ ℝ`. -/
@[expose]
def IsIdempotentReal (p : Ultrafilter ℝ) : Prop :=
  ∀ S : Set ℝ, S ∈ p ↔ {y : ℝ | setSubReal S y ∈ p} ∈ p

/-- Definitional unfolding of `IsIdempotentReal`. -/
theorem isIdempotentReal_def (p : Ultrafilter ℝ) :
    IsIdempotentReal p ↔ ∀ S : Set ℝ, S ∈ p ↔ {y : ℝ | setSubReal S y ∈ p} ∈ p :=
  Iff.rfl

/-- An ultrafilter on `ℝ` is idempotent in the sense of `IsIdempotentReal` if and only if
`p + p = p` in the Stone–Čech semigroup `(Ultrafilter ℝ, +)`. -/
theorem isIdempotentReal_iff_add_eq (p : Ultrafilter ℝ) :
    IsIdempotentReal p ↔ p + p = p := by
  rw [isIdempotentReal_def, Ultrafilter.ext_iff]
  refine forall_congr' fun S ↦ ?_
  have hmem : S ∈ p + p ↔ {y : ℝ | setSubReal S y ∈ p} ∈ p := by
    change (∀ᶠ m : ℝ in ↑(p + p), m ∈ S) ↔ ∀ᶠ y : ℝ in ↑p, setSubReal S y ∈ p
    rw [Ultrafilter.eventually_add]
    refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
    have hset : {z : ℝ | y + z ∈ S} = setSubReal S y := by
      ext z
      exact (mem_setSubReal_iff_add (S := S) (y := y) (z := z)).symm
    change (∀ᶠ z : ℝ in ↑p, y + z ∈ S) ↔ setSubReal S y ∈ p
    rw [← Ultrafilter.mem_coe, ← hset]
    rfl
  rw [hmem]
  exact iff_comm

/-- Right-zero-limit ultrafilters `0^+` on `ℝ`, containing `(0, ε)` for every real `ε > 0`. -/
abbrev IsRightZeroUltrafilter (p : Ultrafilter ℝ) : Prop :=
  Ultrafilter.IsRightZeroLimit p

/-- There exists an idempotent ultrafilter on `ℝ` belonging to `0^+`. -/
theorem exists_idempotent_rightZeroUltrafilter :
    ∃ p : Ultrafilter ℝ, IsRightZeroUltrafilter p ∧ IsIdempotentReal p := by
  obtain ⟨p, hp0, hpAdd⟩ := Ultrafilter.exists_idempotent_isRightZeroLimit
  exact ⟨p, hp0, (isIdempotentReal_iff_add_eq p).mpr hpAdd⟩

/-- Every ultrafilter in `0^+` is free. -/
theorem isFree_of_rightZeroUltrafilter {p : Ultrafilter ℝ} (hp : IsRightZeroUltrafilter p) :
    Ultrafilter.IsFree p :=
  Ultrafilter.isFree_of_isRightZeroLimit hp

/-- For `p ∈ 0^+` and `f : ℝ → ℝ` continuous at `0`, the germ `[f]_p` is finite and has standard
part `f 0`. -/
theorem stdPart_of_continuousAt_zero {p : Ultrafilter ℝ} (hp : IsRightZeroUltrafilter p)
    {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    Filter.Germ.IsFinite (Filter.Germ.HyperrealOn.ofFun p f) ∧
      Filter.Germ.stdPart (Filter.Germ.HyperrealOn.ofFun p f) = f 0 := by
  have htend : (Filter.Germ.HyperrealOn.ofFun p f).Tendsto (𝓝 (f 0)) :=
    (hf.mono_left nhdsWithin_le_nhds).mono_left ((Ultrafilter.isRightZeroLimit_iff p).mp hp)
  exact ⟨Filter.Germ.isFinite_of_tendsto htend, Filter.Germ.stdPart_of_tendsto htend⟩

/-! ### Well-definedness of hyperreal differentiation and calculus rules -/

/-- If `p ∈ 0^+` is idempotent and `[f]_p = [g]_p` for functions differentiable `p`-almost
everywhere, then `[f']_p = [g']_p`. -/
theorem deriv_germ_eq_of_germ_eq {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {f g : ℝ → ℝ}
    (hf : {x : ℝ | DifferentiableAt ℝ f x} ∈ p)
    (hg : {x : ℝ | DifferentiableAt ℝ g x} ∈ p)
    (hfg : Filter.Germ.HyperrealOn.ofFun p f = Filter.Germ.HyperrealOn.ofFun p g) :
    Filter.Germ.HyperrealOn.ofFun p (deriv f) = Filter.Germ.HyperrealOn.ofFun p (deriv g) := by
  have hfg' : {x : ℝ | f x = g x} ∈ p := (Filter.Germ.ofFun_eq_iff p f g).mp hfg
  let S : Set ℝ :=
    {x : ℝ | f x = g x} ∩ ({x : ℝ | DifferentiableAt ℝ f x} ∩ {x : ℝ | DifferentiableAt ℝ g x})
  have hS : S ∈ p := Filter.inter_mem hfg' (Filter.inter_mem hf hg)
  have hSsub : {x : ℝ | setSubReal S x ∈ p} ∈ p := (hpId S).mp hS
  have hT : S ∩ {x : ℝ | setSubReal S x ∈ p} ∈ p := Filter.inter_mem hS hSsub
  rw [Filter.Germ.ofFun_eq_iff]
  refine Filter.mem_of_superset hT fun x hx ↦ ?_
  rcases hx with ⟨⟨hfx_gx, hfx_diff, hgx_diff⟩, hxSub⟩
  by_contra hne
  have hε : 0 < |deriv f x - deriv g x| / 2 := half_pos (abs_sub_pos.mpr hne)
  have hf_lim :
      Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x + h) - f x)) (𝓝[≠] 0) (𝓝 (deriv f x)) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hfx_diff.hasDerivAt
  have hg_lim :
      Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (g (x + h) - g x)) (𝓝[≠] 0) (𝓝 (deriv g x)) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hgx_diff.hasDerivAt
  obtain ⟨δ₁, hδ₁, hbound₁⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hf_lim (|deriv f x - deriv g x| / 2) hε
  obtain ⟨δ₂, hδ₂, hbound₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hg_lim (|deriv f x - deriv g x| / 2) hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨h, hhSub, hhIoo⟩ := Filter.nonempty_of_mem (Filter.inter_mem hxSub (hp0 δ hδ))
  rcases hhSub with ⟨y, ⟨hy_eq, _, _⟩, hyx⟩
  have hxh_eq : x + h = y := by linarith
  have hslope_eq : h⁻¹ * (f (x + h) - f x) = h⁻¹ * (g (x + h) - g x) := by
    rw [hxh_eq, hy_eq, hfx_gx]
  have hh_ne : h ≠ 0 := hhIoo.1.ne'
  have hh_abs₁ : dist h 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhIoo.1]
    exact hhIoo.2.trans_le (min_le_left _ _)
  have hh_abs₂ : dist h 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhIoo.1]
    exact hhIoo.2.trans_le (min_le_right _ _)
  have h1 := hbound₁ hh_ne hh_abs₁
  have h2 := hbound₂ hh_ne hh_abs₂
  rw [Real.dist_eq] at h1 h2
  rw [hslope_eq] at h1
  have htri : |deriv f x - deriv g x| ≤
      |deriv f x - h⁻¹ * (g (x + h) - g x)| + |h⁻¹ * (g (x + h) - g x) - deriv g x| :=
    abs_sub_le (deriv f x) (h⁻¹ * (g (x + h) - g x)) (deriv g x)
  rw [abs_sub_comm (deriv f x) (h⁻¹ * (g (x + h) - g x))] at htri
  linarith

/-- The domain `𝒟` of hyperreal differentiation, consisting of germs `[f]_p` for which `f` is
differentiable `p`-almost everywhere. -/
@[expose]
def DerivDomain (p : Ultrafilter ℝ) : Set (Filter.Germ.HyperrealOn p) :=
  {x | ∃ f : ℝ → ℝ, {t : ℝ | DifferentiableAt ℝ f t} ∈ p ∧ Filter.Germ.HyperrealOn.ofFun p f = x}

/-- Definitional unfolding of `DerivDomain`. -/
theorem derivDomain_def (p : Ultrafilter ℝ) :
    DerivDomain p =
      {x | ∃ f : ℝ → ℝ,
        {t : ℝ | DifferentiableAt ℝ f t} ∈ p ∧ Filter.Germ.HyperrealOn.ofFun p f = x} :=
  rfl

/-- Membership characterization for `DerivDomain`. -/
@[simp, grind =]
theorem mem_derivDomain_iff {p : Ultrafilter ℝ} {x : Filter.Germ.HyperrealOn p} :
    x ∈ DerivDomain p ↔
      ∃ f : ℝ → ℝ, {t : ℝ | DifferentiableAt ℝ f t} ∈ p ∧ Filter.Germ.HyperrealOn.ofFun p f = x :=
  Iff.rfl

/-- The hyperreal derivative `x'` on `DerivDomain p` (defaulting to `0` outside `DerivDomain p`). -/
noncomputable def hyperDeriv (p : Ultrafilter ℝ) (x : Filter.Germ.HyperrealOn p) :
    Filter.Germ.HyperrealOn p := by
  classical
  exact if h : x ∈ DerivDomain p then
    Filter.Germ.HyperrealOn.ofFun p (deriv h.choose)
  else 0

/-- Evaluation of `hyperDeriv` on `[f]_p` when `f` is differentiable `p`-almost everywhere. -/
theorem hyperDeriv_ofFun {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {f : ℝ → ℝ} (hf : {t : ℝ | DifferentiableAt ℝ f t} ∈ p) :
    hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p f) =
      Filter.Germ.HyperrealOn.ofFun p (deriv f) := by
  classical
  change (if h : Filter.Germ.HyperrealOn.ofFun p f ∈ DerivDomain p then
    Filter.Germ.HyperrealOn.ofFun p (deriv h.choose) else 0) =
    Filter.Germ.HyperrealOn.ofFun p (deriv f)
  split_ifs with h
  · exact deriv_germ_eq_of_germ_eq hp0 hpId h.choose_spec.1 hf h.choose_spec.2
  · exact False.elim (h ⟨f, hf, rfl⟩)

/-- Action of `hyperDeriv p` on `*f(Ω)` when `f` is differentiable `p`-almost everywhere. -/
theorem hyperDeriv_nonstandardMap_omega {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {f : ℝ → ℝ} (hf : {t : ℝ | DifferentiableAt ℝ f t} ∈ p) :
    hyperDeriv p (Filter.Germ.nonstandardMap p f (Filter.Germ.HyperrealOn.ofFun p id)) =
      Filter.Germ.nonstandardMap p (deriv f) (Filter.Germ.HyperrealOn.ofFun p id) :=
  hyperDeriv_ofFun hp0 hpId hf

/-- Outside `DerivDomain p`, `hyperDeriv p` evaluates to `0`. -/
theorem hyperDeriv_of_notMem {p : Ultrafilter ℝ} {x : Filter.Germ.HyperrealOn p}
    (hx : x ∉ DerivDomain p) : hyperDeriv p x = 0 := by
  classical
  change (if h : x ∈ DerivDomain p then
    Filter.Germ.HyperrealOn.ofFun p (deriv h.choose) else 0) = 0
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- Every embedded real number belongs to `DerivDomain p`. -/
theorem ofReal_mem_derivDomain (p : Ultrafilter ℝ) (r : ℝ) :
    Filter.Germ.ofReal p r ∈ DerivDomain p :=
  ⟨fun _ ↦ r, Filter.univ_mem' fun _ ↦ differentiableAt_const r, rfl⟩

/-- The hyperreal derivative of any embedded real number is `0`. -/
theorem hyperDeriv_ofReal {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) (r : ℝ) :
    hyperDeriv p (Filter.Germ.ofReal p r) = 0 := by
  have hf : {t : ℝ | DifferentiableAt ℝ (fun _ : ℝ ↦ r) t} ∈ p :=
    Filter.univ_mem' fun _ ↦ differentiableAt_const r
  change hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p (fun _ : ℝ ↦ r)) = 0
  rw [hyperDeriv_ofFun hp0 hpId hf]
  have hderiv : deriv (fun _ : ℝ ↦ r) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext t
    exact deriv_const t r
  rw [hderiv]
  rfl

/-- The canonical infinite hyperreal `Ω = [x ↦ x]` belongs to `DerivDomain p`. -/
theorem omega_mem_derivDomain (p : Ultrafilter ℝ) :
    Filter.Germ.HyperrealOn.ofFun p id ∈ DerivDomain p :=
  ⟨id, Filter.univ_mem' fun _ ↦ differentiableAt_id, rfl⟩

/-- The hyperreal derivative of `Ω = [x ↦ x]` is `1`. -/
theorem hyperDeriv_omega {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p id) = 1 := by
  have hf : {t : ℝ | DifferentiableAt ℝ id t} ∈ p :=
    Filter.univ_mem' fun _ ↦ differentiableAt_id
  rw [hyperDeriv_ofFun hp0 hpId hf]
  have hderiv : deriv (id : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext t
    exact deriv_id t
  rw [hderiv]
  rfl

/-- Nontriviality of hyperreal differentiation: there exists `x ∈ DerivDomain p` with `x' ≠ 0`. -/
theorem exists_hyperDeriv_ne_zero {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    ∃ x : Filter.Germ.HyperrealOn p, x ∈ DerivDomain p ∧ hyperDeriv p x ≠ 0 := by
  refine ⟨Filter.Germ.HyperrealOn.ofFun p id, omega_mem_derivDomain p, ?_⟩
  rw [hyperDeriv_omega hp0 hpId]
  exact one_ne_zero

/-- `DerivDomain p` is closed under addition. -/
theorem DerivDomain.add_mem {p : Ultrafilter ℝ} {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) : x + y ∈ DerivDomain p := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  refine ⟨f + g, Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ht.1.add ht.2, ?_⟩
  rfl

/-- Linearity of `hyperDeriv`: `(x + y)' = x' + y'` on `DerivDomain p`. -/
theorem hyperDeriv_add {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) :
    hyperDeriv p (x + y) = hyperDeriv p x + hyperDeriv p y := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  have hfg : {t : ℝ | DifferentiableAt ℝ (f + g) t} ∈ p :=
    Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ht.1.add ht.2
  rw [← Filter.Germ.ofFun_add, hyperDeriv_ofFun hp0 hpId hfg, hyperDeriv_ofFun hp0 hpId hf,
    hyperDeriv_ofFun hp0 hpId hg, ← Filter.Germ.ofFun_add, Filter.Germ.ofFun_eq_iff]
  refine Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ?_
  exact deriv_add ht.1 ht.2

/-- `DerivDomain p` is closed under real scalar multiplication. -/
theorem DerivDomain.smul_mem {p : Ultrafilter ℝ} (c : ℝ) {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) : c • x ∈ DerivDomain p := by
  rcases hx with ⟨f, hf, rfl⟩
  refine ⟨c • f, Filter.mem_of_superset hf fun t ht ↦ ht.const_smul c, ?_⟩
  rfl

/-- Real homogeneity of `hyperDeriv`: `(c • x)' = c • x'` on `DerivDomain p`. -/
theorem hyperDeriv_smul {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) (c : ℝ) {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) :
    hyperDeriv p (c • x) = c • hyperDeriv p x := by
  rcases hx with ⟨f, hf, rfl⟩
  have hcf : {t : ℝ | DifferentiableAt ℝ (c • f) t} ∈ p :=
    Filter.mem_of_superset hf fun t ht ↦ ht.const_smul c
  have hsmul : c • Filter.Germ.HyperrealOn.ofFun p f = Filter.Germ.HyperrealOn.ofFun p (c • f) :=
    rfl
  rw [hsmul, hyperDeriv_ofFun hp0 hpId hcf, hyperDeriv_ofFun hp0 hpId hf]
  have hsmul' : c • Filter.Germ.HyperrealOn.ofFun p (deriv f) =
      Filter.Germ.HyperrealOn.ofFun p (c • deriv f) := rfl
  rw [hsmul', Filter.Germ.ofFun_eq_iff]
  refine Filter.mem_of_superset hf fun t ht ↦ ?_
  exact deriv_const_smul c ht

/-- `DerivDomain p` is closed under multiplication by embedded real constants. -/
theorem DerivDomain.const_mul_mem {p : Ultrafilter ℝ} (c : ℝ) {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) : Filter.Germ.ofReal p c * x ∈ DerivDomain p := by
  have heq : Filter.Germ.ofReal p c * x = c • x := rfl
  rw [heq]
  exact DerivDomain.smul_mem c hx

/-- Multiplication by embedded real constants commutes with `hyperDeriv` on `DerivDomain p`. -/
theorem hyperDeriv_const_mul {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) (c : ℝ) {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) :
    hyperDeriv p (Filter.Germ.ofReal p c * x) = Filter.Germ.ofReal p c * hyperDeriv p x := by
  have heq₁ : Filter.Germ.ofReal p c * x = c • x := rfl
  have heq₂ : Filter.Germ.ofReal p c * hyperDeriv p x = c • hyperDeriv p x := rfl
  rw [heq₁, heq₂]
  exact hyperDeriv_smul hp0 hpId c hx

/-- `DerivDomain p` is closed under negation. -/
theorem DerivDomain.neg_mem {p : Ultrafilter ℝ} {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) : -x ∈ DerivDomain p := by
  rcases hx with ⟨f, hf, rfl⟩
  refine ⟨-f, Filter.mem_of_superset hf fun t ht ↦ ht.neg, ?_⟩
  rfl

/-- Negation rule for `hyperDeriv`: `(-x)' = -x'` on `DerivDomain p`. -/
theorem hyperDeriv_neg {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x : Filter.Germ.HyperrealOn p} (hx : x ∈ DerivDomain p) :
    hyperDeriv p (-x) = -hyperDeriv p x := by
  rcases hx with ⟨f, hf, rfl⟩
  have hnf : {t : ℝ | DifferentiableAt ℝ (-f) t} ∈ p :=
    Filter.mem_of_superset hf fun t ht ↦ ht.neg
  rw [← Filter.Germ.ofFun_neg, hyperDeriv_ofFun hp0 hpId hnf, hyperDeriv_ofFun hp0 hpId hf,
    ← Filter.Germ.ofFun_neg, Filter.Germ.ofFun_eq_iff]
  refine Filter.mem_of_superset hf fun t _ ↦ ?_
  exact deriv.neg

/-- `DerivDomain p` is closed under subtraction. -/
theorem DerivDomain.sub_mem {p : Ultrafilter ℝ} {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) : x - y ∈ DerivDomain p := by
  rw [sub_eq_add_neg]
  exact DerivDomain.add_mem hx (DerivDomain.neg_mem hy)

/-- Subtraction rule for `hyperDeriv`: `(x - y)' = x' - y'` on `DerivDomain p`. -/
theorem hyperDeriv_sub {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) :
    hyperDeriv p (x - y) = hyperDeriv p x - hyperDeriv p y := by
  rw [sub_eq_add_neg, hyperDeriv_add hp0 hpId hx (DerivDomain.neg_mem hy),
    hyperDeriv_neg hp0 hpId hy, ← sub_eq_add_neg]

/-- `DerivDomain p` is closed under multiplication. -/
theorem DerivDomain.mul_mem {p : Ultrafilter ℝ} {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) : x * y ∈ DerivDomain p := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  refine ⟨f * g, Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ht.1.mul ht.2, ?_⟩
  rfl

/-- Leibniz rule for `hyperDeriv`: `(x * y)' = x' * y + x * y'` on `DerivDomain p`. -/
theorem hyperDeriv_mul {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x y : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (hy : y ∈ DerivDomain p) :
    hyperDeriv p (x * y) = hyperDeriv p x * y + x * hyperDeriv p y := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  have hfg : {t : ℝ | DifferentiableAt ℝ (f * g) t} ∈ p :=
    Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ht.1.mul ht.2
  rw [← Filter.Germ.ofFun_mul, hyperDeriv_ofFun hp0 hpId hfg, hyperDeriv_ofFun hp0 hpId hf,
    hyperDeriv_ofFun hp0 hpId hg, ← Filter.Germ.ofFun_mul, ← Filter.Germ.ofFun_mul,
    ← Filter.Germ.ofFun_add, Filter.Germ.ofFun_eq_iff]
  refine Filter.mem_of_superset (Filter.inter_mem hf hg) fun t ht ↦ ?_
  exact deriv_mul ht.1 ht.2

/-- `DerivDomain p` is closed under natural-number powers. -/
theorem DerivDomain.pow_mem {p : Ultrafilter ℝ} {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (n : ℕ) : x ^ n ∈ DerivDomain p := by
  induction n with
  | zero =>
    simpa using ofReal_mem_derivDomain p 1
  | succ n ih =>
    rw [pow_succ]
    exact DerivDomain.mul_mem ih hx

/-- Power rule for `hyperDeriv`: `(x ^ n)' = n * x ^ (n - 1) * x'` on `DerivDomain p`. -/
theorem hyperDeriv_pow {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x : Filter.Germ.HyperrealOn p}
    (hx : x ∈ DerivDomain p) (n : ℕ) :
    hyperDeriv p (x ^ n) = (n : Filter.Germ.HyperrealOn p) * x ^ (n - 1) * hyperDeriv p x := by
  induction n with
  | zero =>
    have hone : x ^ 0 = Filter.Germ.ofReal p 1 := by simp
    rw [hone, hyperDeriv_ofReal hp0 hpId 1]
    simp
  | succ n ih =>
    have hpow : x ^ (n + 1) = x ^ n * x := pow_succ x n
    rw [hpow, hyperDeriv_mul hp0 hpId (DerivDomain.pow_mem hx n) hx, ih]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_one_sub_one]
      push_cast
      have hpow' : x ^ (m + 1) = x ^ m * x := pow_succ x m
      rw [hpow']
      ring

/-- `[sin]_p` belongs to `DerivDomain p`. -/
theorem sin_omega_mem_derivDomain (p : Ultrafilter ℝ) :
    Filter.Germ.HyperrealOn.ofFun p Real.sin ∈ DerivDomain p :=
  ⟨Real.sin, Filter.univ_mem' fun _ ↦ Real.differentiableAt_sin, rfl⟩

/-- The hyperreal derivative of `[sin]_p` is `[cos]_p`. -/
theorem hyperDeriv_sin_omega {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p Real.sin) =
      Filter.Germ.HyperrealOn.ofFun p Real.cos := by
  have hf : {t : ℝ | DifferentiableAt ℝ Real.sin t} ∈ p :=
    Filter.univ_mem' fun _ ↦ Real.differentiableAt_sin
  rw [hyperDeriv_ofFun hp0 hpId hf, Real.deriv_sin]

/-- `[cos]_p` belongs to `DerivDomain p`. -/
theorem cos_omega_mem_derivDomain (p : Ultrafilter ℝ) :
    Filter.Germ.HyperrealOn.ofFun p Real.cos ∈ DerivDomain p :=
  ⟨Real.cos, Filter.univ_mem' fun _ ↦ Real.differentiableAt_cos, rfl⟩

/-- The hyperreal derivative of `[cos]_p` is `-[sin]_p`. -/
theorem hyperDeriv_cos_omega {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p Real.cos) =
      -Filter.Germ.HyperrealOn.ofFun p Real.sin := by
  have hf : {t : ℝ | DifferentiableAt ℝ Real.cos t} ∈ p :=
    Filter.univ_mem' fun _ ↦ Real.differentiableAt_cos
  have hderiv : deriv Real.cos = -Real.sin := by
    ext _
    exact Real.deriv_cos
  rw [hyperDeriv_ofFun hp0 hpId hf, hderiv, Filter.Germ.ofFun_neg]

/-- `[exp]_p` belongs to `DerivDomain p`. -/
theorem exp_omega_mem_derivDomain (p : Ultrafilter ℝ) :
    Filter.Germ.HyperrealOn.ofFun p Real.exp ∈ DerivDomain p :=
  ⟨Real.exp, Filter.univ_mem' fun _ ↦ Real.differentiableAt_exp, rfl⟩

/-- The hyperreal derivative of `[exp]_p` is `[exp]_p`. -/
theorem hyperDeriv_exp_omega {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p Real.exp) =
      Filter.Germ.HyperrealOn.ofFun p Real.exp := by
  have hf : {t : ℝ | DifferentiableAt ℝ Real.exp t} ∈ p :=
    Filter.univ_mem' fun _ ↦ Real.differentiableAt_exp
  rw [hyperDeriv_ofFun hp0 hpId hf, Real.deriv_exp]

/-- Combined symbolic example (`main.tex:380–381`):
`(exp Ω + Ω^3 + cos (2 * Ω))' = exp Ω + 3 * Ω^2 - 2 * sin (2 * Ω)`. -/
theorem hyperDeriv_example {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    let Ω := Filter.Germ.HyperrealOn.ofFun p id
    let x := Filter.Germ.nonstandardMap p Real.exp Ω + Ω ^ 3 +
      Filter.Germ.nonstandardMap p Real.cos (2 * Ω)
    x ∈ DerivDomain p ∧
      hyperDeriv p x =
        Filter.Germ.nonstandardMap p Real.exp Ω + 3 * Ω ^ 2 -
          2 * Filter.Germ.nonstandardMap p Real.sin (2 * Ω) := by
  intro Ω x
  let f : ℝ → ℝ := fun t ↦ Real.exp t + t ^ 3 + Real.cos (2 * t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t + 3 * t ^ 2 - 2 * Real.sin (2 * t)) t := by
    intro t
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)
    convert (h1.add h2).add h3 using 1
    ring
  have hf : {t : ℝ | DifferentiableAt ℝ f t} ∈ p :=
    Filter.univ_mem' fun t ↦ (hderiv t).differentiableAt
  have hx_eq : x = Filter.Germ.HyperrealOn.ofFun p f := by
    have h2 : (2 : Filter.Germ.HyperrealOn p) =
        Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 2) :=
      rfl
    have hpow : Ω ^ 3 = Filter.Germ.HyperrealOn.ofFun p (fun t : ℝ ↦ t ^ 3) := by
      dsimp only [Ω]
      rw [pow_succ, pow_two, ← Filter.Germ.ofFun_mul, ← Filter.Germ.ofFun_mul]
      congr 1
      ext t
      dsimp
      ring
    dsimp only [x, Ω]
    rw [Filter.Germ.nonstandardMap_ofFun, hpow, h2, ← Filter.Germ.ofFun_mul,
      Filter.Germ.nonstandardMap_ofFun, ← Filter.Germ.ofFun_add, ← Filter.Germ.ofFun_add]
    rfl
  have hrhs_eq :
      Filter.Germ.nonstandardMap p Real.exp Ω + 3 * Ω ^ 2 -
          2 * Filter.Germ.nonstandardMap p Real.sin (2 * Ω) =
        Filter.Germ.HyperrealOn.ofFun p (deriv f) := by
    have h2 : (2 : Filter.Germ.HyperrealOn p) =
        Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 2) :=
      rfl
    have h3 : (3 : Filter.Germ.HyperrealOn p) =
        Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 3) :=
      rfl
    have hpow : Ω ^ 2 = Filter.Germ.HyperrealOn.ofFun p (fun t : ℝ ↦ t ^ 2) := by
      dsimp only [Ω]
      rw [pow_two, ← Filter.Germ.ofFun_mul]
      congr 1
      ext t
      dsimp
      ring
    dsimp only [Ω]
    rw [Filter.Germ.nonstandardMap_ofFun, hpow, h3, ← Filter.Germ.ofFun_mul, h2,
      ← Filter.Germ.ofFun_mul, Filter.Germ.nonstandardMap_ofFun, ← Filter.Germ.ofFun_mul,
      ← Filter.Germ.ofFun_add, ← Filter.Germ.ofFun_sub]
    congr 1
    ext t
    exact (hderiv t).deriv.symm
  rw [hx_eq, hrhs_eq]
  exact ⟨⟨f, hf, rfl⟩, hyperDeriv_ofFun hp0 hpId hf⟩

/-! ### Functions with zero hyperreal derivative that are not `p`-a.e. constant -/

private noncomputable def jumpSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, if a k ≤ x then (2 : ℝ)⁻¹ ^ k else 0

private lemma summable_jumpSeries (a : ℕ → ℝ) (x : ℝ) :
    Summable fun k : ℕ ↦ if a k ≤ x then (2 : ℝ)⁻¹ ^ k else 0 :=
  Summable.of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by
      split_ifs
      · exact le_rfl
      · positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma jumpSeries_deriv_zero_of_notMem {a : ℕ → ℝ}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) {x : ℝ} (hx0 : x ≠ 0) (hxa : ∀ k : ℕ, x ≠ a k) :
    DifferentiableAt ℝ (jumpSeries a) x ∧ deriv (jumpSeries a) x = 0 := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha (|x| / 2) (by positivity)
  let U : Set ℝ :=
    Metric.ball x (|x| / 2) ∩ ⋂ k ∈ Finset.range K, Metric.ball x |x - a k|
  have hU_mem : U ∈ 𝓝 x := by
    refine Filter.inter_mem (Metric.ball_mem_nhds x (by positivity)) ?_
    exact (Filter.biInter_finset_mem (Finset.range K)).mpr fun k _ ↦
      Metric.ball_mem_nhds x (abs_sub_pos.mpr (hxa k))
  have hev : jumpSeries a =ᶠ[𝓝 x] fun _ : ℝ ↦ jumpSeries a x := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_mem, fun y hy ↦ ?_⟩
    rcases hy with ⟨hy0, hyK⟩
    simp only [Set.mem_iInter, Finset.mem_range] at hyK
    simp only [jumpSeries]
    congr 1
    ext k
    have hiff : a k ≤ y ↔ a k ≤ x := by
      by_cases hk : k < K
      · have hyk : |y - x| < |x - a k| := by
          simpa [Real.dist_eq] using hyK k hk
        constructor
        · intro hay
          by_contra hax
          have hlt : x < a k := lt_of_not_ge hax
          rw [abs_of_neg (sub_neg.mpr hlt)] at hyk
          have hsub : y - x ≤ |y - x| := le_abs_self (y - x)
          linarith
        · intro hax
          have hlt : a k < x := lt_of_le_of_ne hax (hxa k).symm
          rw [abs_of_pos (sub_pos.mpr hlt)] at hyk
          have hsub : x - y ≤ |y - x| := by
            rw [abs_sub_comm]
            exact le_abs_self (x - y)
          linarith
      · have hk' : K ≤ k := le_of_not_gt hk
        have hak_abs : |a k| < |x| / 2 := by simpa [Real.dist_eq] using hK k hk'
        have hyx_abs : |y - x| < |x| / 2 := by simpa [Real.dist_eq] using hy0
        rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
        · have habs_x : |x| = -x := abs_of_neg hx_neg
          rw [habs_x] at hak_abs hyx_abs
          have hak_low : x / 2 < a k := by have := neg_le_abs (a k); linarith
          have hy_high : y < x / 2 := by have := le_abs_self (y - x); linarith
          have hx_high : x < x / 2 := by linarith
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        · have habs_x : |x| = x := abs_of_pos hx_pos
          rw [habs_x] at hak_abs hyx_abs
          have hak_high : a k < x / 2 := (le_abs_self (a k)).trans_lt hak_abs
          have hy_low : x / 2 < y := by
            have hneg : x - y ≤ |y - x| := (le_abs_self (x - y)).trans_eq (abs_sub_comm x y)
            linarith
          have hx_low : x / 2 < x := by linarith
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    simp [hiff]
  exact ⟨(differentiableAt_const (jumpSeries a x)).congr_of_eventuallyEq hev,
    hev.deriv_eq.trans (deriv_const x (jumpSeries a x))⟩

private lemma jumpSeries_level_notMem {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    {a : ℕ → ℝ} (ha_pos : ∀ k : ℕ, 0 < a k) (ha_anti : Antitone a)
    (ha_tend : Filter.Tendsto a Filter.atTop (𝓝 0)) (r : ℝ) :
    {x : ℝ | jumpSeries a x = r} ∉ p := by
  rcases le_or_gt r 0 with hr | hr
  · intro hmem
    obtain ⟨x, hfx, hxIoo⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem (hp0 (a 0) (ha_pos 0)))
    change jumpSeries a x = r at hfx
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ha_tend x hxIoo.1
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at hk'
    have hak_le : a k ≤ x := (le_abs_self (a k)).trans hk'.le
    have hsum : (2 : ℝ)⁻¹ ^ k ≤ jumpSeries a x := by
      have hle := (summable_jumpSeries a x).le_tsum k fun j _ ↦ by split_ifs <;> positivity
      simpa [jumpSeries, hak_le] using hle
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    linarith
  · have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hpow_tend r hr
    have hm' := hm m le_rfl
    rw [Real.dist_eq, sub_zero] at hm'
    have hm_lt : (2 : ℝ)⁻¹ ^ m < r := (le_abs_self ((2 : ℝ)⁻¹ ^ m)).trans_lt hm'
    intro hmem
    obtain ⟨x, hfx, hxIoo⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem hmem (hp0 (a (m + 1)) (ha_pos (m + 1))))
    change jumpSeries a x = r at hfx
    have hsplit := (summable_jumpSeries a x).sum_add_tsum_nat_add (m + 1)
    have hhead :
        (∑ k ∈ Finset.range (m + 1), if a k ≤ x then (2 : ℝ)⁻¹ ^ k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≤ m + 1 := (Finset.mem_range.mp hk).le
      have hnot : ¬ a k ≤ x := not_le_of_gt (hxIoo.2.trans_le (ha_anti hkm))
      simp [hnot]
    have htail_sum : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + (m + 1)) := by
      have hgeom : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_add] using hgeom.mul_right ((2 : ℝ)⁻¹ ^ (m + 1))
    have htail_le :
        (∑' k : ℕ, if a (k + (m + 1)) ≤ x then (2 : ℝ)⁻¹ ^ (k + (m + 1)) else 0) ≤
          ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_jumpSeries a x).comp_injective (add_left_injective (m + 1))) htail_sum
      split_ifs
      · exact le_rfl
      · positivity
    have htail_eq : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1))) = (2 : ℝ)⁻¹ ^ m := by
      have hpow_rw :
          (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + (m + 1))) =
            fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ (m + 1) := by
        ext k
        exact pow_add (2 : ℝ)⁻¹ k (m + 1)
      rw [hpow_rw, tsum_mul_right, tsum_geometric_inv_two, pow_succ]
      ring
    have hfx_eq : jumpSeries a x =
        (∑ k ∈ Finset.range (m + 1), if a k ≤ x then (2 : ℝ)⁻¹ ^ k else 0) +
          ∑' k : ℕ, if a (k + (m + 1)) ≤ x then (2 : ℝ)⁻¹ ^ (k + (m + 1)) else 0 :=
      hsplit.symm
    linarith

private lemma jumpSeries_ae_deriv_zero {p : Ultrafilter ℝ} {a : ℕ → ℝ}
    (ha_tend : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hJc : ({0} ∪ Set.range a)ᶜ ∈ p) :
    {t : ℝ | DifferentiableAt ℝ (jumpSeries a) t} ∈ p ∧
      Filter.Germ.HyperrealOn.ofFun p (deriv (jumpSeries a)) = 0 := by
  refine ⟨?_, ?_⟩
  · refine Filter.mem_of_superset hJc fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
    have hxa : ∀ k, x ≠ a k := fun k h ↦ hx (Or.inr ⟨k, h.symm⟩)
    exact (jumpSeries_deriv_zero_of_notMem ha_tend hx0 hxa).1
  · change Filter.Germ.HyperrealOn.ofFun p (deriv (jumpSeries a)) =
      Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 0)
    rw [Filter.Germ.ofFun_eq_iff]
    refine Filter.mem_of_superset hJc fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
    have hxa : ∀ k, x ≠ a k := fun k h ↦ hx (Or.inr ⟨k, h.symm⟩)
    exact (jumpSeries_deriv_zero_of_notMem ha_tend hx0 hxa).2

/-- For every `p ∈ 0^+`, there exists `f : ℝ → ℝ` differentiable `p`-almost everywhere with
`[f']_p = 0` yet `f` is not `p`-almost everywhere equal to any real constant. -/
theorem exists_deriv_germ_eq_zero_not_ae_const {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) :
    ∃ f : ℝ → ℝ,
      {t : ℝ | DifferentiableAt ℝ f t} ∈ p ∧
        Filter.Germ.HyperrealOn.ofFun p (deriv f) = 0 ∧
        ∀ r : ℝ, {x : ℝ | f x = r} ∉ p := by
  let a₁ : ℕ → ℝ := fun k ↦ (3 : ℝ)⁻¹ ^ (k + 1)
  let a₂ : ℕ → ℝ := fun k ↦ 2 * (3 : ℝ)⁻¹ ^ (k + 1)
  have ha₁_pos : ∀ k : ℕ, 0 < a₁ k := fun k ↦ by positivity
  have ha₂_pos : ∀ k : ℕ, 0 < a₂ k := fun k ↦ by positivity
  have ha₁_anti : Antitone a₁ := fun m n hmn ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmn 1)
  have ha₂_anti : Antitone a₂ := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (ha₁_anti hmn) (by norm_num)
  have ha₁_tend : Filter.Tendsto a₁ Filter.atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have ha₂_tend : Filter.Tendsto a₂ Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto a₂ Filter.atTop (𝓝 (2 * 0)) := ha₁_tend.const_mul 2
    rwa [mul_zero] at hmul
  let J₁ : Set ℝ := {0} ∪ Set.range a₁
  let J₂ : Set ℝ := {0} ∪ Set.range a₂
  have hJ_inter : J₁ ∩ J₂ ⊆ {0} := by
    rintro x ⟨hx1, hx2⟩
    by_contra hx0
    have hx0' : x ≠ 0 := hx0
    rcases hx1 with rfl | ⟨k, rfl⟩
    · exact hx0' rfl
    · rcases hx2 with hx0'' | ⟨m, hm⟩
      · exact hx0' hx0''
      · dsimp only [a₁, a₂] at hm
        have heqR : (3 : ℝ) ^ (m + 1) = 2 * (3 : ℝ) ^ (k + 1) := by
          have hmul : (3 : ℝ)⁻¹ ^ (k + 1) * ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (m + 1)) =
              2 * (3 : ℝ)⁻¹ ^ (m + 1) * ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (m + 1)) := by
            rw [hm]
          have hpow1 : (3 : ℝ)⁻¹ ^ (k + 1) * (3 : ℝ) ^ (k + 1) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          have hpow2 : (3 : ℝ)⁻¹ ^ (m + 1) * (3 : ℝ) ^ (m + 1) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc
            (3 : ℝ) ^ (m + 1) =
                ((3 : ℝ)⁻¹ ^ (k + 1) * (3 : ℝ) ^ (k + 1)) * (3 : ℝ) ^ (m + 1) := by
              rw [hpow1, one_mul]
            _ = (3 : ℝ)⁻¹ ^ (k + 1) * ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (m + 1)) := by ring
            _ = 2 * (3 : ℝ)⁻¹ ^ (m + 1) * ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (m + 1)) := hmul
            _ = 2 * (3 : ℝ) ^ (k + 1) * ((3 : ℝ)⁻¹ ^ (m + 1) * (3 : ℝ) ^ (m + 1)) := by ring
            _ = 2 * (3 : ℝ) ^ (k + 1) := by rw [hpow2, mul_one]
        have heqN : (3 : ℕ) ^ (m + 1) = 2 * (3 : ℕ) ^ (k + 1) := by exact_mod_cast heqR
        have hdvd : 2 ∣ 3 :=
          Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨(3 : ℕ) ^ (k + 1), heqN⟩
        omega
  have h0_notMem : ({0} : Set ℝ) ∉ p :=
    (Ultrafilter.isFree_iff_singleton_notMem p).mp (isFree_of_rightZeroUltrafilter hp0) 0
  have hJ_notMem : J₁ ∩ J₂ ∉ p := fun h ↦ h0_notMem (Filter.mem_of_superset h hJ_inter)
  have hdisj : J₁ᶜ ∈ p ∨ J₂ᶜ ∈ p := by
    by_contra h
    push Not at h
    rw [← p.compl_mem_iff_notMem, compl_compl, ← p.compl_mem_iff_notMem, compl_compl] at h
    exact hJ_notMem (Filter.inter_mem h.1 h.2)
  rcases hdisj with hJ1c | hJ2c
  · obtain ⟨hdiff, hder⟩ := jumpSeries_ae_deriv_zero ha₁_tend hJ1c
    exact ⟨jumpSeries a₁, hdiff, hder, jumpSeries_level_notMem hp0 ha₁_pos ha₁_anti ha₁_tend⟩
  · obtain ⟨hdiff, hder⟩ := jumpSeries_ae_deriv_zero ha₂_tend hJ2c
    exact ⟨jumpSeries a₂, hdiff, hder, jumpSeries_level_notMem hp0 ha₂_pos ha₂_anti ha₂_tend⟩

/-- For every idempotent `p ∈ 0^+`, there exists `f : ℝ → ℝ` such that `[f]' = 0` yet `f` is
not `p`-almost everywhere equal to any real constant. -/
theorem exists_hyperDeriv_eq_zero_not_ae_const {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) (hpId : IsIdempotentReal p) :
    ∃ f : ℝ → ℝ,
      Filter.Germ.HyperrealOn.ofFun p f ∈ DerivDomain p ∧
        hyperDeriv p (Filter.Germ.HyperrealOn.ofFun p f) = 0 ∧
        ∀ r : ℝ, {x : ℝ | f x = r} ∉ p := by
  obtain ⟨f, hdiff, hder, hnot⟩ := exists_deriv_germ_eq_zero_not_ae_const hp0
  exact ⟨f, ⟨f, hdiff, rfl⟩, (hyperDeriv_ofFun hp0 hpId hdiff).trans hder, hnot⟩

/-! ### Subsection 3.1: Differential equations and the secant method -/

/-- One-step secant method solving `y' - 2x = 0` in `Filter.Germ.HyperrealOn p` from the initial
guesses `y₀ = Ω^2 + Ω^3` and `y₁ = Ω^2 - Ω^3` to the exact solution `y₂ = Ω^2`. -/
theorem secant_method_ode_example {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) :
    let Ω := Filter.Germ.HyperrealOn.ofFun p id
    let α : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p :=
      fun y ↦ hyperDeriv p y - 2 * Ω
    let y₀ := Ω ^ 2 + Ω ^ 3
    let y₁ := Ω ^ 2 - Ω ^ 3
    let y₂ := y₁ - α y₁ * ((y₁ - y₀) / (α y₁ - α y₀))
    y₀ ∈ DerivDomain p ∧ y₁ ∈ DerivDomain p ∧ α y₁ - α y₀ ≠ 0 ∧
      y₂ = Ω ^ 2 ∧ y₂ ∈ DerivDomain p ∧ α y₂ = 0 := by
  intro Ω α y₀ y₁ y₂
  have hΩ_mem : Ω ∈ DerivDomain p := omega_mem_derivDomain p
  have hΩ_deriv : hyperDeriv p Ω = 1 := hyperDeriv_omega hp0 hpId
  have hΩ2_mem : Ω ^ 2 ∈ DerivDomain p := DerivDomain.pow_mem hΩ_mem 2
  have hΩ3_mem : Ω ^ 3 ∈ DerivDomain p := DerivDomain.pow_mem hΩ_mem 3
  have hy₀_mem : y₀ ∈ DerivDomain p := DerivDomain.add_mem hΩ2_mem hΩ3_mem
  have hy₁_mem : y₁ ∈ DerivDomain p := DerivDomain.sub_mem hΩ2_mem hΩ3_mem
  have hΩ2_deriv : hyperDeriv p (Ω ^ 2) = 2 * Ω := by
    rw [hyperDeriv_pow hp0 hpId hΩ_mem 2, hΩ_deriv]
    norm_num
  have hΩ3_deriv : hyperDeriv p (Ω ^ 3) = 3 * Ω ^ 2 := by
    rw [hyperDeriv_pow hp0 hpId hΩ_mem 3, hΩ_deriv]
    norm_num
  have hα₀ : α y₀ = 3 * Ω ^ 2 := by
    simp only [α, y₀]
    rw [hyperDeriv_add hp0 hpId hΩ2_mem hΩ3_mem, hΩ2_deriv, hΩ3_deriv]
    ring
  have hα₁ : α y₁ = -(3 * Ω ^ 2) := by
    simp only [α, y₁]
    rw [hyperDeriv_sub hp0 hpId hΩ2_mem hΩ3_mem, hΩ2_deriv, hΩ3_deriv]
    ring
  have hΩ_ne : Ω ≠ 0 := by
    intro h0
    have hmem : ({0} : Set ℝ) ∈ p := by
      have h0' : Filter.Germ.HyperrealOn.ofFun p id = Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 0) :=
        h0
      rw [Filter.Germ.ofFun_eq_iff] at h0'
      exact h0'
    exact (Ultrafilter.isFree_iff_singleton_notMem p).mp (isFree_of_rightZeroUltrafilter hp0) 0 hmem
  have hdenom_ne : α y₁ - α y₀ ≠ 0 := by
    rw [hα₁, hα₀]
    have h6 : -(3 * Ω ^ 2) - 3 * Ω ^ 2 = -6 * Ω ^ 2 := by ring
    rw [h6]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hy₂_eq : y₂ = Ω ^ 2 := by
    simp only [y₂]
    rw [hα₁, hα₀]
    have hdiff : y₁ - y₀ = -2 * Ω ^ 3 := by
      simp only [y₁, y₀]
      ring
    have hden : -(3 * Ω ^ 2) - 3 * Ω ^ 2 = -6 * Ω ^ 2 := by ring
    rw [hdiff, hden]
    have hΩ2_ne : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ_ne
    have h6_ne : (-6 : Filter.Germ.HyperrealOn p) ≠ 0 := by norm_num
    field_simp
    simp only [y₁]
    ring
  have hα₂ : α y₂ = 0 := by
    rw [hy₂_eq]
    simp only [α]
    rw [hΩ2_deriv, sub_self]
  exact ⟨hy₀_mem, hy₁_mem, hdenom_ne, hy₂_eq, hy₂_eq ▸ hΩ2_mem, hα₂⟩

/-! ### Subsection 3.2: Entire hyperreals and composition -/

/-- A hyperreal `x : Filter.Germ.HyperrealOn p` is entire if it is represented by an entire
real function `f : ℝ → ℝ`. -/
@[expose]
def IsEntireHyperreal (p : Ultrafilter ℝ) (x : Filter.Germ.HyperrealOn p) : Prop :=
  ∃ f : ℝ → ℝ, Real.IsEntire f ∧ Filter.Germ.HyperrealOn.ofFun p f = x

/-- Definitional unfolding of `IsEntireHyperreal`. -/
theorem isEntireHyperreal_def (p : Ultrafilter ℝ) (x : Filter.Germ.HyperrealOn p) :
    IsEntireHyperreal p x ↔ ∃ f : ℝ → ℝ, Real.IsEntire f ∧ Filter.Germ.HyperrealOn.ofFun p f = x :=
  Iff.rfl

/-- Every entire real function represents an entire hyperreal. -/
@[simp]
theorem isEntireHyperreal_ofFun {p : Ultrafilter ℝ} {f : ℝ → ℝ} (hf : Real.IsEntire f) :
    IsEntireHyperreal p (Filter.Germ.HyperrealOn.ofFun p f) :=
  ⟨f, hf, rfl⟩

/-- Injectivity of `[f]_p` on entire real functions when `p ∈ 0^+` is idempotent. -/
theorem eq_of_ofFun_eq_of_isEntire {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {f g : ℝ → ℝ} (hf : Real.IsEntire f) (hg : Real.IsEntire g)
    (hfg : Filter.Germ.HyperrealOn.ofFun p f = Filter.Germ.HyperrealOn.ofFun p g) : f = g := by
  have hiter : ∀ k : ℕ,
      Real.IsEntire (iteratedDeriv k f) ∧
        Real.IsEntire (iteratedDeriv k g) ∧
        Filter.Germ.HyperrealOn.ofFun p (iteratedDeriv k f) =
          Filter.Germ.HyperrealOn.ofFun p (iteratedDeriv k g) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hf, hg, hfg⟩
    | succ k ih =>
      rcases ih with ⟨hfk, hgk, heqk⟩
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfk_diff : {t : ℝ | DifferentiableAt ℝ (iteratedDeriv k f) t} ∈ p :=
        Filter.univ_mem' fun t ↦ (hfk.contDiff (n := 1)).differentiable (by simp) t
      have hgk_diff : {t : ℝ | DifferentiableAt ℝ (iteratedDeriv k g) t} ∈ p :=
        Filter.univ_mem' fun t ↦ (hgk.contDiff (n := 1)).differentiable (by simp) t
      exact ⟨hfk.deriv, hgk.deriv, deriv_germ_eq_of_germ_eq hp0 hpId hfk_diff hgk_diff heqk⟩
  refine hf.eq_of_iteratedDeriv_zero_eq hg fun k ↦ ?_
  rcases hiter k with ⟨hfk, hgk, heqk⟩
  have h1 := (stdPart_of_continuousAt_zero hp0 (hfk.contDiff (n := 0)).continuous.continuousAt).2
  have h2 := (stdPart_of_continuousAt_zero hp0 (hgk.contDiff (n := 0)).continuous.continuousAt).2
  rw [← h1, ← h2, heqk]

/-- Composition `[f] ∘ [g] = [f ∘ g]` on entire hyperreals (defaulting to `0` outside entire
hyperreals). -/
noncomputable def hyperComp (p : Ultrafilter ℝ) (x y : Filter.Germ.HyperrealOn p) :
    Filter.Germ.HyperrealOn p := by
  classical
  exact if h : IsEntireHyperreal p x ∧ IsEntireHyperreal p y then
    Filter.Germ.HyperrealOn.ofFun p (h.1.choose ∘ h.2.choose)
  else 0

/-- Evaluation of `hyperComp p` on germs of entire real functions. -/
theorem hyperComp_ofFun {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {f g : ℝ → ℝ} (hf : Real.IsEntire f) (hg : Real.IsEntire g) :
    hyperComp p (Filter.Germ.HyperrealOn.ofFun p f) (Filter.Germ.HyperrealOn.ofFun p g) =
      Filter.Germ.HyperrealOn.ofFun p (f ∘ g) := by
  classical
  change (if h : IsEntireHyperreal p (Filter.Germ.HyperrealOn.ofFun p f) ∧
      IsEntireHyperreal p (Filter.Germ.HyperrealOn.ofFun p g) then
    Filter.Germ.HyperrealOn.ofFun p (h.1.choose ∘ h.2.choose) else 0) =
    Filter.Germ.HyperrealOn.ofFun p (f ∘ g)
  split_ifs with h
  · have hf_eq : h.1.choose = f :=
      eq_of_ofFun_eq_of_isEntire hp0 hpId h.1.choose_spec.1 hf h.1.choose_spec.2
    have hg_eq : h.2.choose = g :=
      eq_of_ofFun_eq_of_isEntire hp0 hpId h.2.choose_spec.1 hg h.2.choose_spec.2
    rw [hf_eq, hg_eq]
  · exact False.elim (h ⟨isEntireHyperreal_ofFun hf, isEntireHyperreal_ofFun hg⟩)

/-- Every entire hyperreal belongs to `DerivDomain p`. -/
theorem IsEntireHyperreal.mem_derivDomain {p : Ultrafilter ℝ} {x : Filter.Germ.HyperrealOn p}
    (hx : IsEntireHyperreal p x) : x ∈ DerivDomain p := by
  rcases hx with ⟨f, hf, rfl⟩
  exact ⟨f, Filter.univ_mem' fun t ↦ (hf.contDiff (n := 1)).differentiable (by simp) t, rfl⟩

/-- The hyperreal derivative of an entire hyperreal is entire. -/
theorem IsEntireHyperreal.hyperDeriv_mem {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x : Filter.Germ.HyperrealOn p} (hx : IsEntireHyperreal p x) :
    IsEntireHyperreal p (hyperDeriv p x) := by
  rcases hx with ⟨f, hf, rfl⟩
  have hf_diff : {t : ℝ | DifferentiableAt ℝ f t} ∈ p :=
    Filter.univ_mem' fun t ↦ (hf.contDiff (n := 1)).differentiable (by simp) t
  rw [hyperDeriv_ofFun hp0 hpId hf_diff]
  exact isEntireHyperreal_ofFun hf.deriv

/-- The composition of two entire hyperreals is entire. -/
theorem IsEntireHyperreal.hyperComp_mem {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x y : Filter.Germ.HyperrealOn p}
    (hx : IsEntireHyperreal p x) (hy : IsEntireHyperreal p y) :
    IsEntireHyperreal p (hyperComp p x y) := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  rw [hyperComp_ofFun hp0 hpId hf hg]
  exact isEntireHyperreal_ofFun (hf.comp hg)

/-- Chain rule for entire hyperreals: `(x ∘ y)' = (x' ∘ y) * y'`. -/
theorem hyperDeriv_hyperComp {p : Ultrafilter ℝ} (hp0 : IsRightZeroUltrafilter p)
    (hpId : IsIdempotentReal p) {x y : Filter.Germ.HyperrealOn p}
    (hx : IsEntireHyperreal p x) (hy : IsEntireHyperreal p y) :
    hyperDeriv p (hyperComp p x y) = hyperComp p (hyperDeriv p x) y * hyperDeriv p y := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  have hf_diff : ∀ t : ℝ, DifferentiableAt ℝ f t :=
    (hf.contDiff (n := 1)).differentiable (by simp)
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t :=
    (hg.contDiff (n := 1)).differentiable (by simp)
  have hcomp_diff : {t : ℝ | DifferentiableAt ℝ (f ∘ g) t} ∈ p :=
    Filter.univ_mem' fun t ↦ (hf_diff (g t)).comp t (hg_diff t)
  rw [hyperComp_ofFun hp0 hpId hf hg, hyperDeriv_ofFun hp0 hpId hcomp_diff,
    hyperDeriv_ofFun hp0 hpId (Filter.univ_mem' hf_diff),
    hyperDeriv_ofFun hp0 hpId (Filter.univ_mem' hg_diff),
    hyperComp_ofFun hp0 hpId hf.deriv hg, ← Filter.Germ.ofFun_mul, Filter.Germ.ofFun_eq_iff]
  refine Filter.univ_mem' fun t ↦ ?_
  exact deriv_comp t (hf_diff (g t)) (hg_diff t)

/-- Non-vacuity witness for `IsEntireHyperreal` and `hyperDeriv_hyperComp`: there exist an
idempotent `p ∈ 0^+` and entire hyperreals `x ≠ 0` and `y` satisfying the hyperreal chain rule. -/
theorem entireHyperreal_nonvacuity_witness :
    ∃ (p : Ultrafilter ℝ) (x y : Filter.Germ.HyperrealOn p),
      IsRightZeroUltrafilter p ∧ IsIdempotentReal p ∧
        IsEntireHyperreal p x ∧ IsEntireHyperreal p y ∧
        x ≠ Filter.Germ.ofReal p 0 ∧
        hyperDeriv p (hyperComp p x y) = hyperComp p (hyperDeriv p x) y * hyperDeriv p y := by
  obtain ⟨p, hp0, hpId⟩ := exists_idempotent_rightZeroUltrafilter
  let f : ℝ → ℝ := id * id + fun _ ↦ 1
  let g : ℝ → ℝ := (2 : ℝ) • id
  have hf : Real.IsEntire f :=
    (Real.isEntire_id.mul Real.isEntire_id).add (Real.isEntire_const 1)
  have hg : Real.IsEntire g := Real.isEntire_id.smul 2
  let x : Filter.Germ.HyperrealOn p := Filter.Germ.HyperrealOn.ofFun p f
  let y : Filter.Germ.HyperrealOn p := Filter.Germ.HyperrealOn.ofFun p g
  have hx : IsEntireHyperreal p x := isEntireHyperreal_ofFun hf
  have hy : IsEntireHyperreal p y := isEntireHyperreal_ofFun hg
  have hx_ne : x ≠ Filter.Germ.ofReal p 0 := fun h0 ↦ by
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem ((Filter.Germ.ofFun_eq_iff p f fun _ ↦ 0).mp h0)
    have hpos : 0 < f t := by
      dsimp [f]
      nlinarith [sq_nonneg t]
    exact hpos.ne' ht
  exact ⟨p, x, y, hp0, hpId, hx, hy, hx_ne, hyperDeriv_hyperComp hp0 hpId hx hy⟩

/-! ### Subsection 3.3: Approximately space-filling sets, finite shadows, and slope matching -/

/-- A subset `C ⊆ (Filter.Germ.HyperrealOn p)^2` is approximately space-filling if every real
pair `(x₀, y₀)` is the standard part of some finite pair `(x, y) ∈ C`. -/
@[expose]
def IsApproxSpaceFilling (p : Ultrafilter ℝ)
    (C : Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p)) : Prop :=
  ∀ x₀ y₀ : ℝ, ∃ x y : Filter.Germ.HyperrealOn p,
    (x, y) ∈ C ∧ Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite y ∧
      Filter.Germ.stdPart x = x₀ ∧ Filter.Germ.stdPart y = y₀

/-- The hyperreal graph `{(x, x') | x ∈ DerivDomain p}` of hyperreal differentiation. -/
@[expose]
def hyperDerivGraph (p : Ultrafilter ℝ) :
    Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p) :=
  {q | q.1 ∈ DerivDomain p ∧ q.2 = hyperDeriv p q.1}

/-- The hyperreal graph `y = x'` is approximately space-filling for any idempotent `p ∈ 0^+`. -/
theorem isApproxSpaceFilling_hyperDerivGraph {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) (hpId : IsIdempotentReal p) :
    IsApproxSpaceFilling p (hyperDerivGraph p) := by
  intro x₀ y₀
  let f : ℝ → ℝ := fun t ↦ x₀ + y₀ * t
  have hf_diff : {t : ℝ | DifferentiableAt ℝ f t} ∈ p :=
    Filter.univ_mem' fun t ↦ (differentiableAt_const x₀).add (differentiableAt_id.const_mul y₀)
  have hf_cont : ContinuousAt f 0 :=
    (continuous_const.add
      (continuous_const.mul (continuous_id : Continuous fun t : ℝ ↦ t))).continuousAt
  have hst_x := stdPart_of_continuousAt_zero hp0 hf_cont
  have hx0 : f 0 = x₀ := by simp [f]
  rw [hx0] at hst_x
  have hderiv : deriv f = fun _ : ℝ ↦ y₀ := by
    ext t
    simp [f]
  let x := Filter.Germ.HyperrealOn.ofFun p f
  let y := hyperDeriv p x
  have hy_eq : y = Filter.Germ.ofReal p y₀ := by
    simp only [y, x]
    rw [hyperDeriv_ofFun hp0 hpId hf_diff, hderiv]
    rfl
  refine ⟨x, y, ⟨⟨f, hf_diff, rfl⟩, rfl⟩, hst_x.1, ?_, hst_x.2, ?_⟩
  · rw [hy_eq]
    exact Filter.Germ.isFinite_ofReal p y₀
  · rw [hy_eq]
    exact Filter.Germ.stdPart_ofReal p y₀

/-- The finite shadow `{(stdPart x, stdPart y) | (x, y) ∈ C, x ∈ S, x, y finite}` of `C`
restricted to `S`. -/
@[expose]
def finiteShadow (p : Ultrafilter ℝ)
    (C : Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p))
    (S : Set (Filter.Germ.HyperrealOn p)) : Set (ℝ × ℝ) :=
  {z | ∃ x y : Filter.Germ.HyperrealOn p,
    (x, y) ∈ C ∧ x ∈ S ∧ Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite y ∧
      z = (Filter.Germ.stdPart x, Filter.Germ.stdPart y)}

/-- Repaired shadow theorem for general approximately space-filling sets: if `C` is
approximately space-filling and single-valued up to infinitesimals, then every `X ⊆ ℝ × ℝ` is
realized as `finiteShadow p C S` for some `S ⊆ Filter.Germ.HyperrealOn p`. -/
theorem exists_subset_finiteShadow_eq_of_singleValued {p : Ultrafilter ℝ}
    {C : Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p)}
    (hC : IsApproxSpaceFilling p C)
    (hSingle : ∀ x y₁ y₂ : Filter.Germ.HyperrealOn p,
      (x, y₁) ∈ C → (x, y₂) ∈ C → Filter.Germ.IsFinite y₁ → Filter.Germ.IsFinite y₂ →
        Filter.Germ.stdPart y₁ = Filter.Germ.stdPart y₂)
    (X : Set (ℝ × ℝ)) :
    ∃ S : Set (Filter.Germ.HyperrealOn p), finiteShadow p C S = X := by
  classical
  let wx : ℝ × ℝ → Filter.Germ.HyperrealOn p := fun z ↦ (hC z.1 z.2).choose
  let wy : ℝ × ℝ → Filter.Germ.HyperrealOn p := fun z ↦ (hC z.1 z.2).choose_spec.choose
  have hspec : ∀ z : ℝ × ℝ,
      (wx z, wy z) ∈ C ∧ Filter.Germ.IsFinite (wx z) ∧ Filter.Germ.IsFinite (wy z) ∧
        Filter.Germ.stdPart (wx z) = z.1 ∧ Filter.Germ.stdPart (wy z) = z.2 :=
    fun z ↦ (hC z.1 z.2).choose_spec.choose_spec
  let S : Set (Filter.Germ.HyperrealOn p) := {x | ∃ z ∈ X, wx z = x}
  refine ⟨S, ?_⟩
  ext ⟨x₀, y₀⟩
  constructor
  · rintro ⟨x, y, hxyC, ⟨⟨x₁, y₁⟩, hzX, rfl⟩, _, hyfin, heq⟩
    have hs := hspec (x₁, y₁)
    have hx_eq : x₀ = x₁ := by
      have h1 : x₀ = Filter.Germ.stdPart (wx (x₁, y₁)) := congrArg Prod.fst heq
      exact h1.trans hs.2.2.2.1
    have hy_eq : y₀ = y₁ := by
      have h2 : y₀ = Filter.Germ.stdPart y := congrArg Prod.snd heq
      exact h2.trans ((hSingle (wx (x₁, y₁)) y (wy (x₁, y₁)) hxyC hs.1 hyfin hs.2.2.1).trans
        hs.2.2.2.2)
    rw [hx_eq, hy_eq]
    exact hzX
  · intro hzX
    have hs := hspec (x₀, y₀)
    exact ⟨wx (x₀, y₀), wy (x₀, y₀), hs.1, ⟨(x₀, y₀), hzX, rfl⟩, hs.2.1, hs.2.2.1,
      Prod.ext hs.2.2.2.1.symm hs.2.2.2.2.symm⟩

/-- Every subset `X ⊆ ℝ × ℝ` is the finite shadow of the hyperreal derivative graph restricted
to some `S ⊆ DerivDomain p`. -/
theorem exists_subset_hyperDeriv_shadow_eq {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) (hpId : IsIdempotentReal p) (X : Set (ℝ × ℝ)) :
    ∃ S ⊆ DerivDomain p, finiteShadow p (hyperDerivGraph p) S = X := by
  have hSingle : ∀ x y₁ y₂ : Filter.Germ.HyperrealOn p,
      (x, y₁) ∈ hyperDerivGraph p → (x, y₂) ∈ hyperDerivGraph p →
        Filter.Germ.IsFinite y₁ → Filter.Germ.IsFinite y₂ →
          Filter.Germ.stdPart y₁ = Filter.Germ.stdPart y₂ := by
    intro x y₁ y₂ h1 h2 _ _
    obtain ⟨_, hy1⟩ := h1
    obtain ⟨_, hy2⟩ := h2
    dsimp only at hy1 hy2
    rw [hy1, hy2]
  obtain ⟨S', hS'⟩ := exists_subset_finiteShadow_eq_of_singleValued
    (isApproxSpaceFilling_hyperDerivGraph hp0 hpId) hSingle X
  refine ⟨S' ∩ DerivDomain p, Set.inter_subset_right, ?_⟩
  rw [← hS']
  ext z
  constructor
  · rintro ⟨x, y, hxy, hxS, hxfin, hyfin, hz⟩
    exact ⟨x, y, hxy, hxS.1, hxfin, hyfin, hz⟩
  · rintro ⟨x, y, hxy, hxS', hxfin, hyfin, hz⟩
    exact ⟨x, y, hxy, ⟨hxS', hxy.1⟩, hxfin, hyfin, hz⟩

/-- The graph of a partial function `F` on domain `D ⊆ Filter.Germ.HyperrealOn p`. -/
@[expose]
def partialGraph (p : Ultrafilter ℝ) (D : Set (Filter.Germ.HyperrealOn p))
    (F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p) :
    Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p) :=
  {q | q.1 ∈ D ∧ q.2 = F q.1}

/-- `F` restricted to `S` has the same slope as `f` at every point of `S`. -/
@[expose]
def HasSameSlope (p : Ultrafilter ℝ)
    (F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p)
    (S : Set (Filter.Germ.HyperrealOn p)) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Filter.Germ.HyperrealOn p, 0 < |h| → |h| < Filter.Germ.ofReal p δ → x + h ∈ S →
      |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) - (F (x + h) - F x) / h| <
        Filter.Germ.ofReal p ε

/-- `F` restricted to `S` has the same slope as `f` along non-infinitesimal increments. -/
@[expose]
def HasSameSlopeNoninfinitesimal (p : Ultrafilter ℝ)
    (F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p)
    (S : Set (Filter.Germ.HyperrealOn p)) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Filter.Germ.HyperrealOn p,
      ¬ Filter.Germ.IsInfinitesimal h → |h| < Filter.Germ.ofReal p δ → x + h ∈ S →
        |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) - (F (x + h) - F x) / h| <
          Filter.Germ.ofReal p ε

private lemma slope_approx_core {p : Ultrafilter ℝ}
    {F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p}
    {f : ℝ → ℝ} {x h : Filter.Germ.HyperrealOn p}
    (hx_fin : Filter.Germ.IsFinite x) (hFx_fin : Filter.Germ.IsFinite (F x))
    (hFx_st : Filter.Germ.stdPart (F x) = f (Filter.Germ.stdPart x))
    (hxh_fin : Filter.Germ.IsFinite (x + h)) (hFxh_fin : Filter.Germ.IsFinite (F (x + h)))
    (hFxh_st : Filter.Germ.stdPart (F (x + h)) = f (Filter.Germ.stdPart (x + h)))
    {ε δ₀ : ℝ} (hε : 0 < ε)
    (hdiff_bound : ∀ {k : ℝ}, k ≠ 0 → |k| < δ₀ →
      |k⁻¹ * (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x)) -
        deriv f (Filter.Germ.stdPart x)| < ε / 2)
    (hh_ninf : ¬ Filter.Germ.IsInfinitesimal h)
    (hh_lt : |h| < Filter.Germ.ofReal p (δ₀ / 2)) :
    |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) - (F (x + h) - F x) / h| <
      Filter.Germ.ofReal p ε := by
  have hh_eq : h = (x + h) - x := (add_sub_cancel_left x h).symm
  have hh_fin : Filter.Germ.IsFinite h := by
    rw [hh_eq]
    exact Filter.Germ.isFinite_sub hxh_fin hx_fin
  have hst_add : Filter.Germ.stdPart (x + h) = Filter.Germ.stdPart x + Filter.Germ.stdPart h :=
    Filter.Germ.stdPart_add hx_fin hh_fin
  set k : ℝ := Filter.Germ.stdPart h
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hinf : Filter.Germ.IsInfinitesimal h := by
      have h0 : h - Filter.Germ.ofReal p 0 = h := by simp
      rw [← h0, ← Filter.Germ.stdPart_eq_iff hh_fin 0]
      exact hk0
    exact hh_ninf hinf
  have hδ₀_pos : 0 < δ₀ := by
    have hlt0 : (0 : Filter.Germ.HyperrealOn p) < Filter.Germ.ofReal p (δ₀ / 2) :=
      (abs_nonneg h).trans_lt hh_lt
    have hlt0' : (0 : ℝ) < δ₀ / 2 := (Filter.Germ.ofReal_lt_iff p 0 (δ₀ / 2)).mp hlt0
    linarith
  have hk_lt : |k| < δ₀ := by
    have hinf_sub : Filter.Germ.IsInfinitesimal (h - Filter.Germ.ofReal p k) :=
      Filter.Germ.isInfinitesimal_sub_stdPart hh_fin
    have hsub_lt : |h - Filter.Germ.ofReal p k| < Filter.Germ.ofReal p (δ₀ / 2) :=
      (Filter.Germ.isInfinitesimal_iff_forall_pos_lt _).mp hinf_sub (δ₀ / 2) (half_pos hδ₀_pos)
    have hofReal_abs : Filter.Germ.ofReal p |k| = |Filter.Germ.ofReal p k| :=
      Filter.Germ.ofReal_abs p k
    have htri : |Filter.Germ.ofReal p k| ≤ |h| + |h - Filter.Germ.ofReal p k| := by
      have heq : Filter.Germ.ofReal p k = h - (h - Filter.Germ.ofReal p k) := by ring
      calc
        |Filter.Germ.ofReal p k| = |h - (h - Filter.Germ.ofReal p k)| := by
          conv_lhs => rw [heq]
        _ ≤ |h| + |h - Filter.Germ.ofReal p k| := abs_sub h (h - Filter.Germ.ofReal p k)
    have hsum_lt : Filter.Germ.ofReal p |k| < Filter.Germ.ofReal p δ₀ := by
      calc
        Filter.Germ.ofReal p |k| = |Filter.Germ.ofReal p k| := hofReal_abs
        _ ≤ |h| + |h - Filter.Germ.ofReal p k| := htri
        _ < Filter.Germ.ofReal p (δ₀ / 2) + Filter.Germ.ofReal p (δ₀ / 2) :=
          add_lt_add hh_lt hsub_lt
        _ = Filter.Germ.ofReal p (δ₀ / 2 + δ₀ / 2) := (Filter.Germ.ofReal_add p _ _).symm
        _ = Filter.Germ.ofReal p δ₀ := by rw [add_halves]
    exact (Filter.Germ.ofReal_lt_iff p |k| δ₀).mp hsum_lt
  have hreal_bound := hdiff_bound hk_ne hk_lt
  set Q : Filter.Germ.HyperrealOn p := (F (x + h) - F x) / h
  have hnum_fin : Filter.Germ.IsFinite (F (x + h) - F x) :=
    Filter.Germ.isFinite_sub hFxh_fin hFx_fin
  have hQ_fin : Filter.Germ.IsFinite Q :=
    Filter.Germ.isFinite_div_of_not_isInfinitesimal hnum_fin hh_ninf
  have hQ_st : Filter.Germ.stdPart Q =
      k⁻¹ * (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x)) := by
    rw [Filter.Germ.stdPart_div hnum_fin hh_ninf, Filter.Germ.stdPart_sub hFxh_fin hFx_fin,
      hFxh_st, hFx_st, hst_add]
    change (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x)) / k =
      k⁻¹ * (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x))
    rw [div_eq_inv_mul]
  have hQ_inf : Filter.Germ.IsInfinitesimal (Q - Filter.Germ.ofReal p (Filter.Germ.stdPart Q)) :=
    Filter.Germ.isInfinitesimal_sub_stdPart hQ_fin
  have hQ_lt :
      |Filter.Germ.ofReal p (Filter.Germ.stdPart Q) - Q| < Filter.Germ.ofReal p (ε / 2) := by
    rw [abs_sub_comm]
    exact (Filter.Germ.isInfinitesimal_iff_forall_pos_lt _).mp hQ_inf (ε / 2) (half_pos hε)
  have hreal_lt :
      |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) -
        Filter.Germ.ofReal p (Filter.Germ.stdPart Q)| < Filter.Germ.ofReal p (ε / 2) := by
    rw [← Filter.Germ.ofReal_sub, ← Filter.Germ.ofReal_abs, Filter.Germ.ofReal_lt_iff, hQ_st,
      abs_sub_comm]
    exact hreal_bound
  have htri2 := abs_sub_le
    (Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)))
    (Filter.Germ.ofReal p (Filter.Germ.stdPart Q)) Q
  calc
    |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) - Q|
        ≤ |Filter.Germ.ofReal p (deriv f (Filter.Germ.stdPart x)) -
            Filter.Germ.ofReal p (Filter.Germ.stdPart Q)| +
          |Filter.Germ.ofReal p (Filter.Germ.stdPart Q) - Q| := htri2
    _ < Filter.Germ.ofReal p (ε / 2) + Filter.Germ.ofReal p (ε / 2) :=
      add_lt_add hreal_lt hQ_lt
    _ = Filter.Germ.ofReal p (ε / 2 + ε / 2) := (Filter.Germ.ofReal_add p _ _).symm
    _ = Filter.Germ.ofReal p ε := by rw [add_halves]

/-- Repaired slope-matching proposition for non-infinitesimal increments `h`: if `S ⊆ D`, all
`x ∈ S` have `x` and `F x` finite, and `finiteShadow p (partialGraph p D F) S = graph(f)`, then
`F|_S` has the same slope as `y = f(x)` along non-infinitesimal increments. -/
theorem forall_subset_shadow_eq_hasSameSlope_noninfinitesimal {p : Ultrafilter ℝ}
    {D : Set (Filter.Germ.HyperrealOn p)}
    {F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {S : Set (Filter.Germ.HyperrealOn p)} (hSD : S ⊆ D)
    (hSfin : ∀ x ∈ S, Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite (F x))
    (hshadow : finiteShadow p (partialGraph p D F) S = {z | z.2 = f z.1}) :
    HasSameSlopeNoninfinitesimal p F S f := by
  have hst_eq : ∀ x ∈ S, Filter.Germ.stdPart (F x) = f (Filter.Germ.stdPart x) := by
    intro x hx
    have hmem :
        (Filter.Germ.stdPart x, Filter.Germ.stdPart (F x)) ∈
          finiteShadow p (partialGraph p D F) S :=
      ⟨x, F x, ⟨hSD hx, rfl⟩, hx, (hSfin x hx).1, (hSfin x hx).2, rfl⟩
    rw [hshadow] at hmem
    exact hmem
  intro x hx ε hε
  have hderiv_lim :
      Filter.Tendsto
        (fun k : ℝ ↦ k⁻¹ * (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x)))
        (𝓝[≠] 0) (𝓝 (deriv f (Filter.Germ.stdPart x))) := by
    simpa [smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hf (Filter.Germ.stdPart x)).hasDerivAt
  obtain ⟨δ₀, hδ₀, hdiff_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hderiv_lim (ε / 2) (half_pos hε)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun h hh_ninf hh_lt hxh ↦ ?_⟩
  have hdiff_bound' : ∀ {k : ℝ}, k ≠ 0 → |k| < δ₀ →
      |k⁻¹ * (f (Filter.Germ.stdPart x + k) - f (Filter.Germ.stdPart x)) -
        deriv f (Filter.Germ.stdPart x)| < ε / 2 := by
    intro k hk0 hkabs
    have hdist := hdiff_bound hk0 (by simpa [Real.dist_eq] using hkabs)
    simpa [Real.dist_eq] using hdist
  exact slope_approx_core (hSfin x hx).1 (hSfin x hx).2 (hst_eq x hx)
    (hSfin (x + h) hxh).1 (hSfin (x + h) hxh).2 (hst_eq (x + h) hxh) hε hdiff_bound' hh_ninf hh_lt

/-- Repaired slope-matching proposition when `stdPart` is injective on `S`: if
`finiteShadow p (partialGraph p D F) S = graph(f)` and `Set.InjOn Filter.Germ.stdPart S`, then
`F|_S` has the same slope as `y = f(x)` for all `h` with `0 < |h| < δ` and `x + h ∈ S`. -/
theorem forall_subset_shadow_eq_hasSameSlope_of_injOn {p : Ultrafilter ℝ}
    {D : Set (Filter.Germ.HyperrealOn p)}
    {F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {S : Set (Filter.Germ.HyperrealOn p)}
    (hshadow : finiteShadow p (partialGraph p D F) S = {z | z.2 = f z.1})
    (hinj : Set.InjOn Filter.Germ.stdPart S) :
    HasSameSlope p F S f := by
  have hSprop : ∀ x ∈ S, x ∈ D ∧ Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite (F x) := by
    intro x hx
    have hmem : (Filter.Germ.stdPart x, f (Filter.Germ.stdPart x)) ∈
        finiteShadow p (partialGraph p D F) S := by
      rw [hshadow]
      rfl
    rcases hmem with ⟨x', y', hxy', hx'S, hx'fin, hFx'fin, heq⟩
    obtain ⟨hx'D, hy'eq⟩ := hxy'
    dsimp only at hx'D hy'eq
    subst hy'eq
    have hst_eq : Filter.Germ.stdPart x = Filter.Germ.stdPart x' := congrArg Prod.fst heq
    have hxx' : x = x' := hinj hx hx'S hst_eq
    rw [hxx']
    exact ⟨hx'D, hx'fin, hFx'fin⟩
  have hnoninf := forall_subset_shadow_eq_hasSameSlope_noninfinitesimal hf
    (fun x hx ↦ (hSprop x hx).1) (fun x hx ↦ ⟨(hSprop x hx).2.1, (hSprop x hx).2.2⟩) hshadow
  intro x hx ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnoninf x hx ε hε
  refine ⟨δ, hδ, fun h hh_pos hh_lt hxh ↦ ?_⟩
  have hh_ninf : ¬ Filter.Germ.IsInfinitesimal h := by
    intro hh_inf
    have hh_fin : Filter.Germ.IsFinite h := by
      have h0 : h = (x + h) - x := (add_sub_cancel_left x h).symm
      rw [h0]
      exact Filter.Germ.isFinite_sub (hSprop (x + h) hxh).2.1 (hSprop x hx).2.1
    have hst_h : Filter.Germ.stdPart h = 0 := by
      rw [Filter.Germ.stdPart_eq_iff hh_fin 0]
      simpa using hh_inf
    have hst_xh : Filter.Germ.stdPart (x + h) = Filter.Germ.stdPart x := by
      rw [Filter.Germ.stdPart_add (hSprop x hx).2.1 hh_fin, hst_h, add_zero]
    have hxh_eq : x + h = x := hinj hxh hx hst_xh
    have hh0 : h = 0 := by simpa using congrArg (· - x) hxh_eq
    rw [hh0, abs_zero] at hh_pos
    exact lt_irrefl 0 hh_pos
  exact hbound h hh_ninf hh_lt hxh

/-- Existence form of the slope-matching proposition: for any approximately space-filling partial
function graph `partialGraph p D F` and any everywhere-differentiable `f : ℝ → ℝ`, there exists
`S ⊆ D` whose finite shadow is the graph of `f` and such that `F|_S` has the same slope as `f`. -/
theorem exists_subset_shadow_eq_and_hasSameSlope {p : Ultrafilter ℝ}
    {D : Set (Filter.Germ.HyperrealOn p)}
    {F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p}
    (hC : IsApproxSpaceFilling p (partialGraph p D F))
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    ∃ S ⊆ D,
      finiteShadow p (partialGraph p D F) S = {z | z.2 = f z.1} ∧
      HasSameSlope p F S f := by
  classical
  let wx : ℝ → Filter.Germ.HyperrealOn p := fun x₀ ↦ (hC x₀ (f x₀)).choose
  let wy : ℝ → Filter.Germ.HyperrealOn p := fun x₀ ↦ (hC x₀ (f x₀)).choose_spec.choose
  have hspec : ∀ x₀ : ℝ,
      (wx x₀, wy x₀) ∈ partialGraph p D F ∧
        Filter.Germ.IsFinite (wx x₀) ∧ Filter.Germ.IsFinite (wy x₀) ∧
        Filter.Germ.stdPart (wx x₀) = x₀ ∧ Filter.Germ.stdPart (wy x₀) = f x₀ :=
    fun x₀ ↦ (hC x₀ (f x₀)).choose_spec.choose_spec
  let S : Set (Filter.Germ.HyperrealOn p) := Set.range wx
  have hSD : S ⊆ D := by
    rintro x ⟨x₀, rfl⟩
    exact (hspec x₀).1.1
  have hinj : Set.InjOn Filter.Germ.stdPart S := by
    rintro x₁ ⟨t₁, rfl⟩ x₂ ⟨t₂, rfl⟩ heq
    have ht : t₁ = t₂ := (hspec t₁).2.2.2.1.symm.trans (heq.trans (hspec t₂).2.2.2.1)
    rw [ht]
  have hshadow : finiteShadow p (partialGraph p D F) S = {z | z.2 = f z.1} := by
    ext ⟨x₀, y₀⟩
    constructor
    · rintro ⟨x, y, hxy, ⟨t, rfl⟩, _, _, heq⟩
      obtain ⟨_, hy_eq'⟩ := hxy
      dsimp only at hy_eq'
      subst hy_eq'
      have hs := hspec t
      have hy_eq : F (wx t) = wy t := hs.1.2.symm
      have hx₀ : x₀ = t := (congrArg Prod.fst heq).trans hs.2.2.2.1
      have hy₀ : y₀ = f t := by
        have h2 : y₀ = Filter.Germ.stdPart (F (wx t)) := congrArg Prod.snd heq
        rw [hy_eq, hs.2.2.2.2] at h2
        exact h2
      rw [hx₀, hy₀]
      rfl
    · intro hy₀
      have hs := hspec x₀
      exact ⟨wx x₀, wy x₀, hs.1, ⟨x₀, rfl⟩, hs.2.1, hs.2.2.1,
        Prod.ext hs.2.2.2.1.symm (hy₀.trans hs.2.2.2.2.symm)⟩
  exact ⟨S, hSD, hshadow, forall_subset_shadow_eq_hasSameSlope_of_injOn hf hshadow hinj⟩

/-- Specialization of `exists_subset_shadow_eq_and_hasSameSlope` to `F = hyperDeriv p`. -/
theorem exists_subset_hyperDeriv_shadow_eq_and_hasSameSlope {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) (hpId : IsIdempotentReal p)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    ∃ S ⊆ DerivDomain p,
      finiteShadow p (hyperDerivGraph p) S = {z | z.2 = f z.1} ∧
      HasSameSlope p (hyperDeriv p) S f :=
  exists_subset_shadow_eq_and_hasSameSlope (isApproxSpaceFilling_hyperDerivGraph hp0 hpId) hf

/-- Specialization of `forall_subset_shadow_eq_hasSameSlope_of_injOn` to `F = hyperDeriv p`. -/
theorem forall_subset_hyperDeriv_shadow_eq_hasSameSlope_of_injOn {p : Ultrafilter ℝ}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {S : Set (Filter.Germ.HyperrealOn p)}
    (hshadow : finiteShadow p (hyperDerivGraph p) S = {z | z.2 = f z.1})
    (hinj : Set.InjOn Filter.Germ.stdPart S) :
    HasSameSlope p (hyperDeriv p) S f :=
  forall_subset_shadow_eq_hasSameSlope_of_injOn hf hshadow hinj

/-- Specialization of `forall_subset_shadow_eq_hasSameSlope_noninfinitesimal` to
`F = hyperDeriv p`. -/
theorem forall_subset_hyperDeriv_shadow_eq_hasSameSlope_noninfinitesimal {p : Ultrafilter ℝ}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {S : Set (Filter.Germ.HyperrealOn p)} (hSD : S ⊆ DerivDomain p)
    (hSfin : ∀ x ∈ S, Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite (hyperDeriv p x))
    (hshadow : finiteShadow p (hyperDerivGraph p) S = {z | z.2 = f z.1}) :
    HasSameSlopeNoninfinitesimal p (hyperDeriv p) S f :=
  forall_subset_shadow_eq_hasSameSlope_noninfinitesimal hf hSD hSfin hshadow

end Papers.arxiv_2411_14689

end
