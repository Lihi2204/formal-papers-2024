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

public import Papers.arxiv_2411_14689.FiniteCalculus
public import Papers.arxiv_2411_14689.HyperrealDeriv

import PaperLib.Analysis.Calculus.Nonstandard.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Instances.Irrational

/-!
# Counterexamples to Unrepaired Statements in Hyperreal Differentiation

Formalized counterexamples in Lean with standard Lean axioms for five mathematical discrepancies
in Samuel Allen Alexander and Bryan Dawson, *"Hyperreal differentiation with an idempotent
ultrafilter"* (`arXiv:2411.14689`), constructed directly on the genuine ultraproduct hyperreals
`Filter.Germ.HyperrealOn p`, the hyperreal derivative `hyperDeriv p`, idempotent right-zero-limit
ultrafilters `p` on `ℝ`, and the finite derivative `finiteDeriv q` over idempotent ultrafilters
`q` on `ℕ+`.

## Main declarations

- `Papers.arxiv_2411_14689.counterexample_shadow_unrestricted`,
  `Papers.arxiv_2411_14689.not_shadowprop_part1`: for any `p : Ultrafilter ℝ`, the full
  product `Set.univ` is approximately space-filling, yet no subset `S` has finite shadow
  `{(0, 0)}`, refuting the unrestricted finite-shadow claim under Section 3 hypotheses.
- `Papers.arxiv_2411_14689.counterexample_sameSlope_universal_S`,
  `Papers.arxiv_2411_14689.not_sameSlope_universal_S`: for any idempotent
  right-zero-limit ultrafilter `p`, taking `F = hyperDeriv p`, `D = DerivDomain p`, `f = 0`, and
  `S` to be the maximal set of finite `x ∈ DerivDomain p` whose hyperreal derivative has standard
  part `0`, the finite shadow of `partialGraph p D F` on `S` equals the graph of `f`, yet
  `HasSameSlope p F S f` fails, refuting the universal-`S` slope-matching claim under Section 3
  hypotheses.
- `Papers.arxiv_2411_14689.counterexample_closed_avoiding_zero_flat_right`,
  `Papers.arxiv_2411_14689.closed_avoiding_zero_nonvacuity_witness`: any function locally
  constant off a closed set `C ⊆ ℝ` with `0 ∉ C` is constant on `(0, ε)` for some `ε > 0`, and
  hence `p`-almost everywhere equal to `f 0` for every `p ∈ 0^+`, together with a non-vacuity
  witness.
- `Papers.arxiv_2411_14689.counterexample_dense_diff_not_mem_idempotent`: there exist an
  idempotent right-zero-limit ultrafilter `p` and a function `f : ℝ → ℝ` differentiable on `ℚᶜ`
  (hence meeting `(0, ε)` for every `ε > 0`) such that `{x : ℝ | DifferentiableAt ℝ f x} ∉ p`.
- `Papers.arxiv_2411_14689.counterexample_finiteDeriv_chain_rule`: for every idempotent
  ultrafilter `q` on `ℕ+` and every irrational `γ > 0`, the prose chain rule for `Δ / [rm_γ]`
  fails when `f` is not `γ`-periodic (`f = id`, `g t = sin (2 * π / γ * t)`, `x = 0`).

## Source correspondence

- `main.tex` (`arXiv:2411.14689`):
  - Section 3:
    - Remark on existence of `[f']` (lines 290–293):
      `counterexample_dense_diff_not_mem_idempotent`.
    - Proposition on non-constant functions with `[f'] = 0` (lines 386–401):
      `counterexample_closed_avoiding_zero_flat_right`,
      `closed_avoiding_zero_nonvacuity_witness`.
  - Subsection 3.3:
    - `\label{shadowprop}` (lines 572–585): `counterexample_shadow_unrestricted`,
      `not_shadowprop_part1`.
    - Slope-matching proposition (lines 591–607): `counterexample_sameSlope_universal_S`.
  - Section 4:
    - Prose chain rule for `Δ / [rm_γ]` (lines 769–776):
      `counterexample_finiteDeriv_chain_rule`.

## Formalization notes

- In Subsection 3.3, the general shadow claim omits the hypothesis that `C` is single-valued up to
  infinitesimals; `C = Set.univ` is approximately space-filling but cannot realize `{(0, 0)}` as a
  finite shadow.
- In Subsection 3.3, the slope-matching claim for arbitrary `S` realizing the graph of `f` fails
  when `S` contains distinct points with the same standard part (e.g., `x = Ω^2` and
  `x + h = 2 * Ω^2` for `f = 0` and `F = hyperDeriv p`, giving an infinite difference quotient
  `2 / Ω` at `h = Ω^2`).
- In Section 3, choosing a closed (e.g., Cantor) set `C ∉ p` without requiring `0` to be a right
  accumulation point of `C` leaves `0 ∈ Cᶜ`, so any function locally constant on `Cᶜ` is constant
  on `(0, ε)` for some `ε > 0` and thus `p`-almost everywhere constant.
- In Section 3, having `f'(δ)` exist for some `δ ∈ (0, ε)` for every `ε > 0` does not imply that
  `[f']` exists (`{x | DifferentiableAt ℝ f x} ∈ p`), even when `p ∈ 0^+` is idempotent.
- In Section 4, the prose chain rule `Δ(f ∘ g)(x)/[rm_γ] ≈ (Δf(g x)/[rm_γ])(Δg(x)/[rm_γ])` omits
  the hypothesis that `f` is `γ`-periodic, without which `Δf(g x)/[rm_γ]` can be infinite.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2411_14689

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-! ### Counterexamples to unrestricted finite-shadow and slope-matching claims -/

/-- Counterexample to the unrestricted shadow claim: for any ultrafilter `p` on `ℝ`, the full
product `Set.univ` is approximately space-filling, yet no subset `S` has finite shadow
`{(0, 0)}`. -/
theorem counterexample_shadow_unrestricted (p : Ultrafilter ℝ) :
    IsApproxSpaceFilling p
        (Set.univ : Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p)) ∧
      ¬ ∃ S : Set (Filter.Germ.HyperrealOn p),
        finiteShadow p Set.univ S = ({(0, 0)} : Set (ℝ × ℝ)) := by
  refine ⟨fun x₀ y₀ ↦ ⟨Filter.Germ.ofReal p x₀, Filter.Germ.ofReal p y₀, Set.mem_univ _,
    Filter.Germ.isFinite_ofReal p x₀, Filter.Germ.isFinite_ofReal p y₀,
    Filter.Germ.stdPart_ofReal p x₀, Filter.Germ.stdPart_ofReal p y₀⟩, ?_⟩
  rintro ⟨S, hS⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ finiteShadow p Set.univ S := by
    rw [hS]
    exact Set.mem_singleton (0, 0)
  rcases h00 with ⟨x, y, _, hxS, hxfin, _, hxy⟩
  have hx0 : Filter.Germ.stdPart x = 0 := (congrArg Prod.fst hxy).symm
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ finiteShadow p Set.univ S :=
    ⟨x, Filter.Germ.ofReal p 1, Set.mem_univ _, hxS, hxfin, Filter.Germ.isFinite_ofReal p 1,
      Prod.ext hx0.symm (Filter.Germ.stdPart_ofReal p 1).symm⟩
  rw [hS, Set.mem_singleton_iff, Prod.mk.injEq] at h01
  exact one_ne_zero h01.2

/-- Direct negation of the unrestricted finite-shadow claim (`main.tex:572-585`) under the
standing hypotheses of Section 3 (`IsRightZeroUltrafilter p` and `IsIdempotentReal p`). -/
theorem not_shadowprop_part1 :
    ¬ ∀ (p : Ultrafilter ℝ), IsRightZeroUltrafilter p → IsIdempotentReal p →
      ∀ C : Set (Filter.Germ.HyperrealOn p × Filter.Germ.HyperrealOn p),
        IsApproxSpaceFilling p C →
        ∀ X : Set (ℝ × ℝ), ∃ S : Set (Filter.Germ.HyperrealOn p), finiteShadow p C S = X := by
  intro h
  obtain ⟨p, hp0, hpId⟩ := exists_idempotent_rightZeroUltrafilter
  obtain ⟨hC, hno⟩ := counterexample_shadow_unrestricted p
  exact hno (h p hp0 hpId Set.univ hC {(0, 0)})

/-- Counterexample to the unrestricted slope-matching claim: for any idempotent right-zero
ultrafilter `p` on `ℝ`, taking `F = hyperDeriv p`, `D = DerivDomain p`, `f = 0`, and `S` to be
the set of all finite `x ∈ DerivDomain p` whose hyperreal derivative is finite with standard part
`0`, `partialGraph p D F` is approximately space-filling and has finite shadow equal to the
graph of `f` on `S`, yet `HasSameSlope p F S f` fails. -/
theorem counterexample_sameSlope_universal_S {p : Ultrafilter ℝ}
    (hp0 : IsRightZeroUltrafilter p) (hpId : IsIdempotentReal p) :
    let F := hyperDeriv p
    let D := DerivDomain p
    let f : ℝ → ℝ := fun _ ↦ 0
    let S : Set (Filter.Germ.HyperrealOn p) :=
      {x ∈ D | Filter.Germ.IsFinite x ∧ Filter.Germ.IsFinite (F x) ∧
        Filter.Germ.stdPart (F x) = f (Filter.Germ.stdPart x)}
    IsApproxSpaceFilling p (partialGraph p D F) ∧
      finiteShadow p (partialGraph p D F) S = {z : ℝ × ℝ | z.2 = f z.1} ∧
      ¬ HasSameSlope p F S f := by
  intro F D f S
  refine ⟨isApproxSpaceFilling_hyperDerivGraph hp0 hpId, ?_, ?_⟩
  · ext ⟨x₀, y₀⟩
    constructor
    · rintro ⟨x, y, hxy', hxS, _, _, hxy⟩
      obtain ⟨_, hy'eq⟩ := hxy'
      dsimp only at hy'eq
      subst hy'eq
      have hx₀ : x₀ = Filter.Germ.stdPart x := congrArg Prod.fst hxy
      have hy₀ : y₀ = Filter.Germ.stdPart (F x) := congrArg Prod.snd hxy
      rw [hx₀, hy₀]
      exact hxS.2.2.2
    · intro hy₀
      change y₀ = 0 at hy₀
      subst hy₀
      let x := Filter.Germ.ofReal p x₀
      have hxD : x ∈ D := ofReal_mem_derivDomain p x₀
      have hFx : F x = 0 := hyperDeriv_ofReal hp0 hpId x₀
      have hx_fin : Filter.Germ.IsFinite x := Filter.Germ.isFinite_ofReal p x₀
      have hFx_fin : Filter.Germ.IsFinite (F x) := by
        rw [hFx]
        exact Filter.Germ.isFinite_ofReal p 0
      have hFx_st : Filter.Germ.stdPart (F x) = f (Filter.Germ.stdPart x) := by
        rw [hFx]
        exact Filter.Germ.stdPart_ofReal p 0
      exact ⟨x, F x, ⟨hxD, rfl⟩, ⟨hxD, hx_fin, hFx_fin, hFx_st⟩, hx_fin, hFx_fin,
        Prod.ext (Filter.Germ.stdPart_ofReal p x₀).symm hFx_st.symm⟩
  · intro hsl
    let Ω : Filter.Germ.HyperrealOn p := Filter.Germ.HyperrealOn.ofFun p id
    have hΩ_mem : Ω ∈ DerivDomain p := omega_mem_derivDomain p
    have hΩ_deriv : hyperDeriv p Ω = 1 := hyperDeriv_omega hp0 hpId
    have hΩ_pos : 0 < Ω := by
      change Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ 0) < Filter.Germ.HyperrealOn.ofFun p id
      rw [Filter.Germ.ofFun_lt_iff]
      filter_upwards [hp0 1 zero_lt_one] with t ht
      exact ht.1
    have hΩ_lt : ∀ r : ℝ, 0 < r → Ω < Filter.Germ.ofReal p r := by
      intro r hr
      change Filter.Germ.HyperrealOn.ofFun p id < Filter.Germ.HyperrealOn.ofFun p (fun _ ↦ r)
      rw [Filter.Germ.ofFun_lt_iff]
      filter_upwards [hp0 r hr] with t ht
      exact ht.2
    have hΩ_st : Filter.Germ.IsFinite Ω ∧ Filter.Germ.stdPart Ω = 0 :=
      stdPart_of_continuousAt_zero hp0 continuous_id.continuousAt
    have hΩ_fin : Filter.Germ.IsFinite Ω := hΩ_st.1
    have hΩ_zero : Filter.Germ.stdPart Ω = 0 := hΩ_st.2
    let x : Filter.Germ.HyperrealOn p := Ω ^ 2
    let h : Filter.Germ.HyperrealOn p := Ω ^ 2
    have hxD : x ∈ D := DerivDomain.pow_mem hΩ_mem 2
    have hx_deriv : F x = 2 * Ω := by
      change hyperDeriv p (Ω ^ 2) = 2 * Ω
      rw [hyperDeriv_pow hp0 hpId hΩ_mem 2, hΩ_deriv]
      norm_num
    have hx_fin : Filter.Germ.IsFinite x := by
      change Filter.Germ.IsFinite (Ω ^ 2)
      rw [sq]
      exact Filter.Germ.isFinite_mul hΩ_fin hΩ_fin
    have hFx_fin : Filter.Germ.IsFinite (F x) := by
      rw [hx_deriv]
      exact Filter.Germ.isFinite_mul (Filter.Germ.isFinite_ofReal p 2) hΩ_fin
    have hFx_st : Filter.Germ.stdPart (F x) = f (Filter.Germ.stdPart x) := by
      rw [hx_deriv]
      change Filter.Germ.stdPart (Filter.Germ.ofReal p 2 * Ω) = 0
      rw [Filter.Germ.stdPart_mul (Filter.Germ.isFinite_ofReal p 2) hΩ_fin, hΩ_zero, mul_zero]
    have hxS : x ∈ S := ⟨hxD, hx_fin, hFx_fin, hFx_st⟩
    have hxhD : x + h ∈ D := DerivDomain.add_mem hxD hxD
    have hxh_deriv : F (x + h) = 4 * Ω := by
      change hyperDeriv p (x + h) = 4 * Ω
      rw [hyperDeriv_add hp0 hpId hxD hxD]
      change F x + F x = 4 * Ω
      rw [hx_deriv]
      ring
    have hxh_fin : Filter.Germ.IsFinite (x + h) := Filter.Germ.isFinite_add hx_fin hx_fin
    have hFxh_fin : Filter.Germ.IsFinite (F (x + h)) := by
      rw [hxh_deriv]
      exact Filter.Germ.isFinite_mul (Filter.Germ.isFinite_ofReal p 4) hΩ_fin
    have hFxh_st : Filter.Germ.stdPart (F (x + h)) = f (Filter.Germ.stdPart (x + h)) := by
      rw [hxh_deriv]
      change Filter.Germ.stdPart (Filter.Germ.ofReal p 4 * Ω) = 0
      rw [Filter.Germ.stdPart_mul (Filter.Germ.isFinite_ofReal p 4) hΩ_fin, hΩ_zero, mul_zero]
    have hxhS : x + h ∈ S := ⟨hxhD, hxh_fin, hFxh_fin, hFxh_st⟩
    obtain ⟨δ, hδ, hbound⟩ := hsl x hxS 1 zero_lt_one
    have hh_pos : 0 < |h| := abs_pos.mpr (pow_pos hΩ_pos 2).ne'
    have hh_lt : |h| < Filter.Germ.ofReal p δ := by
      have hh_abs : |h| = Ω * Ω := by
        change |Ω ^ 2| = Ω * Ω
        rw [sq, abs_mul, abs_of_pos hΩ_pos]
      rw [hh_abs]
      have hmul : Ω * Ω < Filter.Germ.ofReal p δ * Filter.Germ.ofReal p 1 :=
        mul_lt_mul'' (hΩ_lt δ hδ) (hΩ_lt 1 zero_lt_one) hΩ_pos.le hΩ_pos.le
      simpa [← Filter.Germ.ofReal_mul] using hmul
    have hlt := hbound h hh_pos hh_lt hxhS
    have hderiv_zero : deriv f (Filter.Germ.stdPart x) = 0 :=
      deriv_const (Filter.Germ.stdPart x) (0 : ℝ)
    have hquot : (F (x + h) - F x) / h = 2 / Ω := by
      rw [hxh_deriv, hx_deriv]
      have hΩ_ne : Ω ≠ 0 := hΩ_pos.ne'
      change (4 * Ω - 2 * Ω) / Ω ^ 2 = 2 / Ω
      field_simp
      ring
    rw [hderiv_zero, Filter.Germ.ofReal_zero, zero_sub, abs_neg, hquot,
      abs_of_pos (div_pos zero_lt_two hΩ_pos), Filter.Germ.ofReal_one] at hlt
    have h2_lt_Ω : 2 < Ω := (div_lt_one hΩ_pos).mp hlt
    have hΩ_lt_1 : Ω < 1 := hΩ_lt 1 zero_lt_one
    linarith

/-- Direct negation of the universal-`S` slope-matching proposition (`main.tex:591–603`)
under the standing hypotheses of Section 3 (`IsRightZeroUltrafilter p` and
`IsIdempotentReal p`). -/
theorem not_sameSlope_universal_S :
    ¬ ∀ (p : Ultrafilter ℝ), IsRightZeroUltrafilter p → IsIdempotentReal p →
      ∀ (D : Set (Filter.Germ.HyperrealOn p))
        (F : Filter.Germ.HyperrealOn p → Filter.Germ.HyperrealOn p),
        IsApproxSpaceFilling p (partialGraph p D F) →
        ∀ (f : ℝ → ℝ), Differentiable ℝ f →
        ∀ (S : Set (Filter.Germ.HyperrealOn p)),
          S ⊆ D →
          finiteShadow p (partialGraph p D F) S = {z : ℝ × ℝ | z.2 = f z.1} →
          HasSameSlope p F S f := by
  intro h
  obtain ⟨p, hp0, hpId⟩ := exists_idempotent_rightZeroUltrafilter
  obtain ⟨hC, hsh, hno⟩ := counterexample_sameSlope_universal_S hp0 hpId
  exact hno (h p hp0 hpId (DerivDomain p) (hyperDeriv p) hC (fun _ ↦ 0)
    (differentiable_const 0) _ (fun _ hx ↦ hx.1) hsh)

/-! ### Counterexample to flat-avoidance off closed sets avoiding `0` -/

/-- Counterexample to the proof step for functions locally constant off a closed set: if `C : Set ℝ`
is closed and `0 ∉ C`, and `f : ℝ → ℝ` is locally constant on `Cᶜ`, then there exists `ε > 0`
such that `f` is constant on `Metric.ball 0 ε` and `Set.Ioo 0 ε`, and hence
`{x : ℝ | f x = f 0} ∈ p` for every right-zero-limit ultrafilter `p` on `ℝ`. -/
theorem counterexample_closed_avoiding_zero_flat_right
    {C : Set ℝ} (hC : IsClosed C) (h0 : (0 : ℝ) ∉ C)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Cᶜ, ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y = f x) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ y ∈ Metric.ball (0 : ℝ) ε, f y = f 0) ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) ε, f y = f 0) ∧
      (∀ p : Ultrafilter ℝ, IsRightZeroUltrafilter p → {x : ℝ | f x = f 0} ∈ p) := by
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hC.isOpen_compl 0 h0
  let B : Set ℝ := Metric.ball (0 : ℝ) ε
  let A : Set ℝ := {y ∈ B | f y = f 0}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro y ⟨hyB, hyf⟩
    obtain ⟨U, hU_nhds, hUf⟩ := hf y (hball_sub hyB)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
    refine ⟨min r s, lt_min hr hs, fun z hz ↦ ?_⟩
    have hzr : z ∈ Metric.ball y r :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left r s))
    have hzs : z ∈ Metric.ball y s :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_right r s))
    exact ⟨hsB hzs, (hUf z (hrU hzr)).trans hyf⟩
  have hBA_open : IsOpen (B \ A) := by
    rw [Metric.isOpen_iff]
    intro y ⟨hyB, hyA⟩
    have hyf : f y ≠ f 0 := fun h ↦ hyA ⟨hyB, h⟩
    obtain ⟨U, hU_nhds, hUf⟩ := hf y (hball_sub hyB)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
    refine ⟨min r s, lt_min hr hs, fun z hz ↦ ?_⟩
    have hzr : z ∈ Metric.ball y r :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left r s))
    have hzs : z ∈ Metric.ball y s :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_right r s))
    refine ⟨hsB hzs, fun hzA ↦ hyf ?_⟩
    exact (hUf z (hrU hzr)).symm.trans hzA.2
  have hB_conn : IsPreconnected B := (convex_ball (0 : ℝ) ε).isPreconnected
  have hB_sub_A : B ⊆ A := by
    intro y hyB
    by_contra hyA
    have hne := hB_conn A (B \ A) hA_open hBA_open
      (fun z hz ↦ by_cases (fun h : z ∈ A ↦ Or.inl h) (fun h ↦ Or.inr ⟨hz, h⟩))
      ⟨0, Metric.mem_ball_self hε, Metric.mem_ball_self hε, rfl⟩
      ⟨y, hyB, hyB, hyA⟩
    rcases hne with ⟨z, _, hzA, _, hzNotA⟩
    exact hzNotA hzA
  have hball_const : ∀ y ∈ Metric.ball (0 : ℝ) ε, f y = f 0 :=
    fun y hy ↦ (hB_sub_A hy).2
  have hIoo_const : ∀ y ∈ Set.Ioo (0 : ℝ) ε, f y = f 0 := by
    intro y hy
    apply hball_const
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact hy.2
  exact ⟨ε, hε, hball_const, hIoo_const,
    fun p hp0 ↦ Filter.mem_of_superset (hp0 ε hε) hIoo_const⟩

/-- Non-vacuity witness for `counterexample_closed_avoiding_zero_flat_right`: the closed interval
`[1, 2]` avoids `0`, the zero function is locally constant on its complement, and there exists
a right-zero-limit ultrafilter `p` on `ℝ`. -/
theorem closed_avoiding_zero_nonvacuity_witness :
    ∃ (C : Set ℝ) (f : ℝ → ℝ) (p : Ultrafilter ℝ),
      IsClosed C ∧ (0 : ℝ) ∉ C ∧ (∀ x ∈ Cᶜ, ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y = f x) ∧
        IsRightZeroUltrafilter p := by
  obtain ⟨p, hp0, _⟩ := exists_idempotent_rightZeroUltrafilter
  refine ⟨Set.Icc (1 : ℝ) 2, fun _ : ℝ ↦ (0 : ℝ), p, isClosed_Icc, ?_, ?_, hp0⟩
  · intro h
    linarith [h.1]
  · intro _ _
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ rfl⟩

/-! ### Counterexample to dense differentiability implying existence of `[f']` -/

private lemma exists_idempotent_rightZeroUltrafilter_mem_rat :
    ∃ p : Ultrafilter ℝ,
      IsRightZeroUltrafilter p ∧ IsIdempotentReal p ∧
        Set.range (Rat.cast : ℚ → ℝ) ∈ p := by
  let Q : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
  let S : Set (Ultrafilter ℝ) := {p | IsRightZeroUltrafilter p ∧ Q ∈ p}
  have hS_eq :
      S = (⋂ (r : ℝ) (_ : 0 < r), {p : Ultrafilter ℝ | Set.Ioo 0 r ∈ p}) ∩
        {p : Ultrafilter ℝ | Q ∈ p} := by
    ext p
    simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Ultrafilter.isRightZeroLimit_def]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦
      ultrafilter_isClosed_basic (Set.Ioo 0 r)).inter
      (ultrafilter_isClosed_basic Q)
  have hF_neBot : (𝓝[>] (0 : ℝ) ⊓ Filter.principal Q).NeBot := by
    rw [Filter.inf_neBot_iff]
    intro U hU V hV
    obtain ⟨ε, hε, hIoo⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hU
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    exact ⟨(q : ℝ), hIoo ⟨hq0, hqε⟩, hV ⟨q, rfl⟩⟩
  have hS_nonempty : S.Nonempty := by
    let p₀ : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ Filter.principal Q)
    have hp₀_le : (p₀ : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) ⊓ Filter.principal Q :=
      Ultrafilter.of_le _
    refine ⟨p₀, ?_, ?_⟩
    · change Ultrafilter.IsRightZeroLimit p₀
      rw [Ultrafilter.isRightZeroLimit_iff]
      exact hp₀_le.trans inf_le_left
    · exact (hp₀_le.trans inf_le_right) (Filter.mem_principal_self Q)
  have hS_add : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S := by
    intro p hp q hq
    refine ⟨fun ε hε ↦ ?_, ?_⟩
    · change ∀ᶠ m : ℝ in ↑(p + q), m ∈ Set.Ioo 0 ε
      rw [Ultrafilter.eventually_add]
      filter_upwards [hp.1 (ε / 2) (half_pos hε)] with x hx
      filter_upwards [hq.1 (ε / 2) (half_pos hε)] with y hy
      exact ⟨add_pos hx.1 hy.1, by linarith [hx.2, hy.2]⟩
    · change ∀ᶠ m : ℝ in ↑(p + q), m ∈ Q
      rw [Ultrafilter.eventually_add]
      filter_upwards [hp.2] with x hx
      filter_upwards [hq.2] with y hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact ⟨a + b, Rat.cast_add a b⟩
  obtain ⟨p, hpS, hp_add⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left S hS_nonempty hS_closed.isCompact hS_add
  exact ⟨p, hpS.1, (isIdempotentReal_iff_add_eq p).mpr hp_add, hpS.2⟩

private noncomputable def ratSeq (n : ℕ) : ℝ :=
  ((Denumerable.eqv ℚ).symm n : ℝ)

private lemma ratSeq_injective : Function.Injective ratSeq :=
  Rat.cast_injective.comp (Denumerable.eqv ℚ).symm.injective

private lemma ratSeq_surjective : ∀ q : ℚ, ∃ n : ℕ, ratSeq n = (q : ℝ) := by
  intro q
  refine ⟨Denumerable.eqv ℚ q, ?_⟩
  simp [ratSeq]

private noncomputable def ratWeight (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n / (1 + |ratSeq n|)

private lemma ratWeight_pos (n : ℕ) : 0 < ratWeight n := by
  dsimp only [ratWeight]
  positivity

private lemma ratWeight_le (n : ℕ) : ratWeight n ≤ (2 : ℝ)⁻¹ ^ n :=
  div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg _))

private noncomputable def ratTentSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, ratWeight n * |x - ratSeq n|

private lemma summable_ratTentSeries (x : ℝ) :
    Summable fun n : ℕ ↦ ratWeight n * |x - ratSeq n| := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (ratWeight_pos n).le (abs_nonneg _))
    (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (|x| + 1))
  have hden : 0 < 1 + |ratSeq n| := by positivity
  have habs : |x - ratSeq n| ≤ (|x| + 1) * (1 + |ratSeq n|) := by
    have htri : |x - ratSeq n| ≤ |x| + |ratSeq n| := abs_sub x (ratSeq n)
    have hx_mul : |x| ≤ |x| * (1 + |ratSeq n|) :=
      le_mul_of_one_le_right (abs_nonneg x) (le_add_of_nonneg_right (abs_nonneg _))
    have hr_le : |ratSeq n| ≤ 1 + |ratSeq n| := le_add_of_nonneg_left zero_le_one
    linarith
  calc
    ratWeight n * |x - ratSeq n|
        = (2 : ℝ)⁻¹ ^ n * |x - ratSeq n| / (1 + |ratSeq n|) := div_mul_eq_mul_div _ _ _
    _ ≤ (2 : ℝ)⁻¹ ^ n * ((|x| + 1) * (1 + |ratSeq n|)) / (1 + |ratSeq n|) := by
        gcongr
    _ = (|x| + 1) * (2 : ℝ)⁻¹ ^ n := by
        field_simp

private lemma abs_sub_add_sub_of_lt_left {x a h : ℝ} (hax : a < x) (hh : |h| < x - a) :
    |x + h - a| - |x - a| = h := by
  have h1 : 0 < x - a := sub_pos.mpr hax
  have hneg : -h ≤ |h| := neg_le_abs h
  have h2 : 0 < x + h - a := by linarith
  rw [abs_of_pos h2, abs_of_pos h1]
  ring

private lemma abs_sub_add_sub_of_lt_right {x a h : ℝ} (hxa : x < a) (hh : |h| < a - x) :
    |x + h - a| - |x - a| = -h := by
  have h1 : x - a < 0 := sub_neg.mpr hxa
  have hpos : h ≤ |h| := le_abs_self h
  have h2 : x + h - a < 0 := by linarith
  rw [abs_of_neg h2, abs_of_neg h1]
  ring

private lemma finset_fold_min_pos (g : ℕ → ℝ) (s : Finset ℕ) (hg : ∀ n ∈ s, 0 < g n) :
    0 < s.fold min (1 : ℝ) g := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact zero_lt_one
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hg a (Finset.mem_insert_self a s))
      (ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn))

private lemma finset_fold_min_le (g : ℕ → ℝ) (s : Finset ℕ) {n : ℕ} (hn : n ∈ s) :
    s.fold min (1 : ℝ) g ≤ g n := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact False.elim (Finset.notMem_empty n hn)
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hn')

private lemma ratTentSeries_differentiableAt_irrational {x : ℝ}
    (hx : x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    DifferentiableAt ℝ ratTentSeries x := by
  have hx_ne : ∀ n : ℕ, x ≠ ratSeq n := fun n heq ↦
    hx ⟨(Denumerable.eqv ℚ).symm n, heq.symm⟩
  let s : ℕ → ℝ := fun n ↦ if ratSeq n < x then 1 else -1
  have hs_abs : ∀ n : ℕ, |s n| = 1 := fun n ↦ by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_sum : Summable fun n : ℕ ↦ ratWeight n * s n := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos n), hs_abs n, mul_one]
    exact ratWeight_le n
  let L : ℝ := ∑' n : ℕ, ratWeight n * s n
  have hderiv : HasDerivAt ratTentSeries L x := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hpow_tend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tend (ε / 4) (by positivity)
    have hN_lt : (2 : ℝ)⁻¹ ^ N < ε / 4 := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
      exact h0
    let δ : ℝ := (Finset.range N).fold min (1 : ℝ) fun n ↦ |x - ratSeq n|
    have hδ : 0 < δ := finset_fold_min_pos _ _ fun n _ ↦ abs_sub_pos.mpr (hx_ne n)
    refine ⟨δ, hδ, fun {h} hh0 hh_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist
    have hhL_sum : Summable fun n : ℕ ↦ ratWeight n * (h * s n) := by
      have heq : (fun n : ℕ ↦ ratWeight n * (h * s n)) =
          fun n : ℕ ↦ h * (ratWeight n * s n) := by
        ext n
        ring
      rw [heq]
      exact hs_sum.mul_left h
    have hdiff_sum : Summable fun n : ℕ ↦
        ratWeight n * (|x + h - ratSeq n| - |x - ratSeq n| - h * s n) := by
      have heq :
          (fun n : ℕ ↦ ratWeight n * (|x + h - ratSeq n| - |x - ratSeq n| - h * s n)) =
            fun n : ℕ ↦
              (ratWeight n * |x + h - ratSeq n| - ratWeight n * |x - ratSeq n|) -
                ratWeight n * (h * s n) := by
        ext n
        ring
      rw [heq]
      exact ((summable_ratTentSeries (x + h)).sub (summable_ratTentSeries x)).sub hhL_sum
    have hdiff_tsum :
        ratTentSeries (x + h) - ratTentSeries x - h * L =
          ∑' n : ℕ, ratWeight n * (|x + h - ratSeq n| - |x - ratSeq n| - h * s n) := by
      have hL_eq : h * L = ∑' n : ℕ, ratWeight n * (h * s n) := by
        dsimp only [L]
        rw [← tsum_mul_left]
        congr 1
        ext n
        ring
      rw [ratTentSeries, ratTentSeries, hL_eq,
        ← (summable_ratTentSeries (x + h)).tsum_sub (summable_ratTentSeries x),
        ← ((summable_ratTentSeries (x + h)).sub (summable_ratTentSeries x)).tsum_sub hhL_sum]
      congr 1
      ext n
      ring
    have hsplit := hdiff_sum.sum_add_tsum_nat_add N
    have hhead :
        (∑ n ∈ Finset.range N,
          ratWeight n * (|x + h - ratSeq n| - |x - ratSeq n| - h * s n)) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn_le : |h| < |x - ratSeq n| :=
        hh_dist.trans_le (finset_fold_min_le (fun m ↦ |x - ratSeq m|) (Finset.range N) hn)
      by_cases hlt : ratSeq n < x
      · have hs_eq : s n = 1 := ite_eq_left_iff.mpr fun hlt' ↦ False.elim (hlt' hlt)
        rw [abs_of_pos (sub_pos.mpr hlt)] at hn_le
        rw [abs_sub_add_sub_of_lt_left hlt hn_le, hs_eq, mul_one, sub_self, mul_zero]
      · have hgt : x < ratSeq n := lt_of_le_of_ne (not_lt.mp hlt) (hx_ne n)
        have hs_eq : s n = -1 := ite_eq_right_iff.mpr fun hlt' ↦ False.elim (hlt hlt')
        rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hn_le
        rw [abs_sub_add_sub_of_lt_right hgt hn_le, hs_eq]
        ring
    have htail_bound : Summable fun k : ℕ ↦ (2 * |h| * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k :=
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
        (2 * |h| * (2 : ℝ)⁻¹ ^ N)
    have htail_norm :
        ‖∑' k : ℕ,
          ratWeight (k + N) *
            (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N))‖ ≤
          4 * (2 : ℝ)⁻¹ ^ N * |h| := by
      have hdiff_tail :
          Summable fun k : ℕ ↦
            ‖ratWeight (k + N) *
              (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N))‖ :=
        (hdiff_sum.comp_injective (add_left_injective N)).abs
      have h1 := norm_tsum_le_tsum_norm hdiff_tail
      have h2 :
          (∑' k : ℕ,
            ‖ratWeight (k + N) *
              (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N))‖) ≤
            ∑' k : ℕ, (2 * |h| * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hdiff_tail htail_bound
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos (k + N))]
        have hterm1 : abs (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)|) ≤ |h| := by
          simpa [sub_sub_sub_cancel_right] using
            abs_abs_sub_abs_le_abs_sub (x + h - ratSeq (k + N)) (x - ratSeq (k + N))
        have hterm2 : |h * s (k + N)| = |h| := by
          rw [abs_mul, hs_abs (k + N), mul_one]
        have hterm :
            abs (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N)) ≤ 2 * |h| :=
          calc
            abs (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N))
                ≤ abs (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)|) + |h * s (k + N)| :=
              abs_sub _ _
            _ ≤ |h| + |h| := add_le_add hterm1 hterm2.le
            _ = 2 * |h| := (two_mul |h|).symm
        calc
          ratWeight (k + N) *
              abs (|x + h - ratSeq (k + N)| - |x - ratSeq (k + N)| - h * s (k + N))
              ≤ (2 : ℝ)⁻¹ ^ (k + N) * (2 * |h|) :=
            mul_le_mul (ratWeight_le (k + N)) hterm (abs_nonneg _) (by positivity)
          _ = (2 * |h| * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
            rw [pow_add]
            ring
      have h3 : (∑' k : ℕ, (2 * |h| * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k) =
          4 * (2 : ℝ)⁻¹ ^ N * |h| := by
        rw [tsum_mul_left, tsum_geometric_inv_two]
        ring
      exact h1.trans (h2.trans_eq h3)
    have habs_diff :
        |ratTentSeries (x + h) - ratTentSeries x - h * L| ≤ 4 * (2 : ℝ)⁻¹ ^ N * |h| := by
      rw [hdiff_tsum, ← hsplit, hhead, zero_add]
      simpa [Real.norm_eq_abs] using htail_norm
    rw [Real.dist_eq, smul_eq_mul]
    have hh_ne : h ≠ 0 := hh0
    have hslope_eq : h⁻¹ * (ratTentSeries (x + h) - ratTentSeries x) - L =
        h⁻¹ * (ratTentSeries (x + h) - ratTentSeries x - h * L) := by
      field_simp
    rw [hslope_eq, abs_mul, abs_inv]
    have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne
    calc
      |h|⁻¹ * |ratTentSeries (x + h) - ratTentSeries x - h * L|
          ≤ |h|⁻¹ * (4 * (2 : ℝ)⁻¹ ^ N * |h|) := by gcongr
      _ = 4 * (2 : ℝ)⁻¹ ^ N := by
          field_simp
      _ < ε := by linarith
  exact hderiv.differentiableAt

private lemma ratTentSeries_symm_diff_ge (r : ℚ) :
    let m : ℕ := Denumerable.eqv ℚ r
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ {h : ℝ}, 0 < h → h < δ₁ →
      ratWeight m * h ≤
        ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) - 2 * ratTentSeries (r : ℝ) := by
  intro m
  have hm : ratSeq m = (r : ℝ) := by simp [m, ratSeq]
  have hwm_pos : 0 < ratWeight m := ratWeight_pos m
  have hpow_tend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow_tend (ratWeight m / 4) (by positivity)
  let N : ℕ := max N₀ (m + 1)
  have hmN : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N₀ (m + 1))
  have hN_le : (2 : ℝ)⁻¹ ^ N ≤ ratWeight m / 4 := by
    have h0 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    have hpow_le : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left N₀ (m + 1))
    exact hpow_le.trans h0.le
  let g : ℕ → ℝ := fun n ↦ if n = m then 1 else |(r : ℝ) - ratSeq n|
  have hg_pos : ∀ n : ℕ, 0 < g n := by
    intro n
    dsimp only [g]
    split_ifs with hnm
    · exact zero_lt_one
    · rw [← hm]
      exact abs_sub_pos.mpr (fun h ↦ hnm (ratSeq_injective h).symm)
  let δ₁ : ℝ := (Finset.range N).fold min (1 : ℝ) g
  refine ⟨δ₁, finset_fold_min_pos g (Finset.range N) fun n _ ↦ hg_pos n, fun {h} hh_pos hh_lt ↦ ?_⟩
  let term : ℕ → ℝ := fun n ↦
    ratWeight n *
      (|(r : ℝ) + h - ratSeq n| + |(r : ℝ) - h - ratSeq n| - 2 * |(r : ℝ) - ratSeq n|)
  have hterm_sum : Summable term := by
    have heq : term = fun n : ℕ ↦
        (ratWeight n * |(r : ℝ) + h - ratSeq n| + ratWeight n * |(r : ℝ) - h - ratSeq n|) -
          2 * (ratWeight n * |(r : ℝ) - ratSeq n|) := by
      ext n
      dsimp only [term]
      ring
    rw [heq]
    exact ((summable_ratTentSeries ((r : ℝ) + h)).add (summable_ratTentSeries ((r : ℝ) - h))).sub
      ((summable_ratTentSeries (r : ℝ)).mul_left 2)
  have hdiff2_tsum :
      ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) - 2 * ratTentSeries (r : ℝ) =
        ∑' n : ℕ, term n := by
    have h2eq :
        2 * ratTentSeries (r : ℝ) = ∑' n : ℕ, 2 * (ratWeight n * |(r : ℝ) - ratSeq n|) := by
      rw [ratTentSeries, ← tsum_mul_left]
    rw [ratTentSeries, ratTentSeries, h2eq,
      ← (summable_ratTentSeries ((r : ℝ) + h)).tsum_add (summable_ratTentSeries ((r : ℝ) - h)),
      ← ((summable_ratTentSeries ((r : ℝ) + h)).add
          (summable_ratTentSeries ((r : ℝ) - h))).tsum_sub
        ((summable_ratTentSeries (r : ℝ)).mul_left 2)]
    congr 1
    ext n
    dsimp only [term]
    ring
  have hsplit := hterm_sum.sum_add_tsum_nat_add N
  have hm_mem : m ∈ Finset.range N := Finset.mem_range.mpr hmN
  have hhead : (∑ n ∈ Finset.range N, term n) = 2 * ratWeight m * h := by
    rw [← Finset.add_sum_erase (Finset.range N) term hm_mem]
    have hm_term : term m = 2 * ratWeight m * h := by
      dsimp only [term]
      rw [hm, add_sub_cancel_left, sub_sub_cancel_left, sub_self, abs_zero, mul_zero, sub_zero,
        abs_of_pos hh_pos, abs_neg, abs_of_pos hh_pos]
      ring
    have herase_zero : (∑ n ∈ (Finset.range N).erase m, term n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnm : n ≠ m := (Finset.mem_erase.mp hn).1
      have hn_range : n ∈ Finset.range N := (Finset.mem_erase.mp hn).2
      have hn_le : h < |(r : ℝ) - ratSeq n| := by
        have hle := finset_fold_min_le g (Finset.range N) hn_range
        have hg_eq : g n = |(r : ℝ) - ratSeq n| :=
          ite_eq_right_iff.mpr fun hnm' ↦ False.elim (hnm hnm')
        rw [hg_eq] at hle
        exact hh_lt.trans_le hle
      have hne_rn : (r : ℝ) ≠ ratSeq n := by
        rw [← hm]
        exact fun heq ↦ hnm (ratSeq_injective heq).symm
      dsimp only [term]
      rcases lt_or_gt_of_ne hne_rn with hr_lt | hr_gt
      · have hn_le' : |h| < ratSeq n - (r : ℝ) := by
          rw [abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at hn_le
          rwa [abs_of_pos hh_pos]
        have hneg_le : |-h| < ratSeq n - (r : ℝ) := by rwa [abs_neg]
        have hpos_eq := abs_sub_add_sub_of_lt_right hr_lt hn_le'
        have hneg_eq : |(r : ℝ) - h - ratSeq n| - |(r : ℝ) - ratSeq n| = h := by
          simpa [sub_eq_add_neg, neg_neg] using abs_sub_add_sub_of_lt_right hr_lt hneg_le
        have hsum0 :
            |(r : ℝ) + h - ratSeq n| + |(r : ℝ) - h - ratSeq n| -
              2 * |(r : ℝ) - ratSeq n| = 0 := by
          linarith
        rw [hsum0, mul_zero]
      · have hn_le' : |h| < (r : ℝ) - ratSeq n := by
          rw [abs_of_pos (sub_pos.mpr hr_gt)] at hn_le
          rwa [abs_of_pos hh_pos]
        have hneg_le : |-h| < (r : ℝ) - ratSeq n := by rwa [abs_neg]
        have hpos_eq := abs_sub_add_sub_of_lt_left hr_gt hn_le'
        have hneg_eq : |(r : ℝ) - h - ratSeq n| - |(r : ℝ) - ratSeq n| = -h := by
          simpa [sub_eq_add_neg] using abs_sub_add_sub_of_lt_left hr_gt hneg_le
        have hsum0 :
            |(r : ℝ) + h - ratSeq n| + |(r : ℝ) - h - ratSeq n| -
              2 * |(r : ℝ) - ratSeq n| = 0 := by
          linarith
        rw [hsum0, mul_zero]
    rw [hm_term, herase_zero, add_zero]
  have htail_bound : Summable fun k : ℕ ↦ (2 * h * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k :=
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 * h * (2 : ℝ)⁻¹ ^ N)
  have htail_abs : |∑' k : ℕ, term (k + N)| ≤ ratWeight m * h := by
    have hterm_tail : Summable fun k : ℕ ↦ ‖term (k + N)‖ :=
      (hterm_sum.comp_injective (add_left_injective N)).abs
    have h1 := norm_tsum_le_tsum_norm hterm_tail
    have h2 :
        (∑' k : ℕ, ‖term (k + N)‖) ≤
          ∑' k : ℕ, (2 * h * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_tail htail_bound
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos (k + N))]
      have ha1 : abs (|(r : ℝ) + h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|) ≤ h := by
        have hle := abs_abs_sub_abs_le_abs_sub
          ((r : ℝ) + h - ratSeq (k + N)) ((r : ℝ) - ratSeq (k + N))
        simpa [sub_sub_sub_cancel_right, abs_of_pos hh_pos] using hle
      have ha2 : abs (|(r : ℝ) - h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|) ≤ h := by
        have hle := abs_abs_sub_abs_le_abs_sub
          ((r : ℝ) - h - ratSeq (k + N)) ((r : ℝ) - ratSeq (k + N))
        simpa [sub_sub_sub_cancel_right, abs_neg, abs_of_pos hh_pos] using hle
      have hsum_le :
          abs (|(r : ℝ) + h - ratSeq (k + N)| + |(r : ℝ) - h - ratSeq (k + N)| -
            2 * |(r : ℝ) - ratSeq (k + N)|) ≤ 2 * h := by
        have heq :
            |(r : ℝ) + h - ratSeq (k + N)| + |(r : ℝ) - h - ratSeq (k + N)| -
              2 * |(r : ℝ) - ratSeq (k + N)| =
              (|(r : ℝ) + h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|) +
                (|(r : ℝ) - h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|) := by
          ring
        rw [heq]
        linarith [abs_add_le
          (|(r : ℝ) + h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|)
          (|(r : ℝ) - h - ratSeq (k + N)| - |(r : ℝ) - ratSeq (k + N)|)]
      calc
        ratWeight (k + N) *
            abs (|(r : ℝ) + h - ratSeq (k + N)| + |(r : ℝ) - h - ratSeq (k + N)| -
              2 * |(r : ℝ) - ratSeq (k + N)|)
            ≤ (2 : ℝ)⁻¹ ^ (k + N) * (2 * h) :=
          mul_le_mul (ratWeight_le (k + N)) hsum_le (abs_nonneg _) (by positivity)
        _ = (2 * h * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
          rw [pow_add]
          ring
    have h3 : (∑' k : ℕ, (2 * h * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k) =
        4 * (2 : ℝ)⁻¹ ^ N * h := by
      rw [tsum_mul_left, tsum_geometric_inv_two]
      ring
    have h4 : 4 * (2 : ℝ)⁻¹ ^ N * h ≤ ratWeight m * h := by
      nlinarith
    have hnorm_eq : |∑' k : ℕ, term (k + N)| = ‖∑' k : ℕ, term (k + N)‖ := rfl
    exact hnorm_eq ▸ h1.trans (h2.trans (h3.le.trans h4))
  rw [hdiff2_tsum, ← hsplit, hhead]
  have hneg_le : -(ratWeight m * h) ≤ ∑' k : ℕ, term (k + N) :=
    neg_le_of_abs_le htail_abs
  linarith

private lemma ratTentSeries_not_differentiableAt_rat {x : ℝ}
    (hx : x ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ¬ DifferentiableAt ℝ ratTentSeries x := by
  rcases hx with ⟨r, rfl⟩
  let m : ℕ := Denumerable.eqv ℚ r
  obtain ⟨δ₁, hδ₁, hlower_num⟩ := ratTentSeries_symm_diff_ge r
  intro hdiff
  let L : ℝ := deriv ratTentSeries (r : ℝ)
  have hlim :
      Filter.Tendsto
        (fun h : ℝ ↦ h⁻¹ * (ratTentSeries ((r : ℝ) + h) - ratTentSeries (r : ℝ)))
        (𝓝[≠] 0) (𝓝 L) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  have hwm_pos : 0 < ratWeight m := ratWeight_pos m
  obtain ⟨δ₂, hδ₂, hbound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hlim (ratWeight m / 2) (half_pos hwm_pos)
  let h : ℝ := min δ₁ δ₂ / 2
  have hh_pos : 0 < h := half_pos (lt_min hδ₁ hδ₂)
  have hh_lt_δ₁ : h < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left δ₁ δ₂)
  have hh_lt_δ₂ : h < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right δ₁ δ₂)
  have h1 :
      |h⁻¹ * (ratTentSeries ((r : ℝ) + h) - ratTentSeries (r : ℝ)) - L| < ratWeight m / 2 := by
    have hd := hbound hh_pos.ne' (by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt_δ₂)
    simpa [Real.dist_eq] using hd
  have h2 :
      |(-h)⁻¹ * (ratTentSeries ((r : ℝ) + -h) - ratTentSeries (r : ℝ)) - L| <
        ratWeight m / 2 := by
    have hd := hbound (neg_ne_zero.mpr hh_pos.ne')
      (by simpa [Real.dist_eq, abs_neg, abs_of_pos hh_pos] using hh_lt_δ₂)
    simpa [Real.dist_eq] using hd
  have hupper :
      |h⁻¹ * (ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) -
        2 * ratTentSeries (r : ℝ))| < ratWeight m := by
    have heq :
        h⁻¹ * (ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) -
            2 * ratTentSeries (r : ℝ)) =
          (h⁻¹ * (ratTentSeries ((r : ℝ) + h) - ratTentSeries (r : ℝ)) - L) -
            ((-h)⁻¹ * (ratTentSeries ((r : ℝ) + -h) - ratTentSeries (r : ℝ)) - L) := by
      rw [sub_eq_add_neg (r : ℝ) h, inv_neg]
      ring
    rw [heq]
    calc
      |(h⁻¹ * (ratTentSeries ((r : ℝ) + h) - ratTentSeries (r : ℝ)) - L) -
          ((-h)⁻¹ * (ratTentSeries ((r : ℝ) + -h) - ratTentSeries (r : ℝ)) - L)|
          ≤ |h⁻¹ * (ratTentSeries ((r : ℝ) + h) - ratTentSeries (r : ℝ)) - L| +
            |(-h)⁻¹ * (ratTentSeries ((r : ℝ) + -h) - ratTentSeries (r : ℝ)) - L| :=
        abs_sub _ _
      _ < ratWeight m / 2 + ratWeight m / 2 := add_lt_add h1 h2
      _ = ratWeight m := add_halves (ratWeight m)
  have hlower :
      ratWeight m ≤
        h⁻¹ * (ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) -
          2 * ratTentSeries (r : ℝ)) := by
    calc
      ratWeight m = h⁻¹ * (ratWeight m * h) := by field_simp
      _ ≤ h⁻¹ * (ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) -
          2 * ratTentSeries (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlower_num hh_pos hh_lt_δ₁) (inv_nonneg.mpr hh_pos.le)
  have hle_abs := le_abs_self
    (h⁻¹ * (ratTentSeries ((r : ℝ) + h) + ratTentSeries ((r : ℝ) - h) -
      2 * ratTentSeries (r : ℝ)))
  linarith

/-- Counterexample to dense differentiability implying existence of `[f']`: there exist an
idempotent right-zero-limit ultrafilter `p` on `ℝ` and a function `f : ℝ → ℝ` whose
differentiability locus is `ℚᶜ` (hence meets `(0, ε)` for every `ε > 0`), yet
`{x : ℝ | DifferentiableAt ℝ f x} ∉ p`. -/
theorem counterexample_dense_diff_not_mem_idempotent :
    ∃ (p : Ultrafilter ℝ) (f : ℝ → ℝ),
      IsRightZeroUltrafilter p ∧ IsIdempotentReal p ∧
        {x : ℝ | DifferentiableAt ℝ f x} = (Set.range (Rat.cast : ℚ → ℝ))ᶜ ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) ε, DifferentiableAt ℝ f δ) ∧
        {x : ℝ | DifferentiableAt ℝ f x} ∉ p := by
  obtain ⟨p, hp0, hpId, hQ⟩ := exists_idempotent_rightZeroUltrafilter_mem_rat
  refine ⟨p, ratTentSeries, hp0, hpId, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro hdiff hxQ
      exact ratTentSeries_not_differentiableAt_rat hxQ hdiff
    · exact ratTentSeries_differentiableAt_irrational
  · intro ε hε
    obtain ⟨δ, hδ_irr, hδ0, hδε⟩ := exists_irrational_btwn hε
    exact ⟨δ, ⟨hδ0, hδε⟩, ratTentSeries_differentiableAt_irrational hδ_irr⟩
  · intro hmem
    have hempty : ({x : ℝ | DifferentiableAt ℝ ratTentSeries x} ∩
        Set.range (Rat.cast : ℚ → ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hdiff hxQ
      exact ratTentSeries_not_differentiableAt_rat hxQ hdiff
    have hbot : (∅ : Set ℝ) ∈ p := hempty ▸ Filter.inter_mem hmem hQ
    exact p.empty_notMem hbot

/-! ### Counterexample to the Section 4 prose chain rule without `γ`-periodicity of `f` -/

/-- Counterexample to the Section 4 prose chain rule for `Δ / [rm_γ]` (`main.tex:769–776`):
for every idempotent ultrafilter `q` on `ℕ+` and every irrational `γ > 0`, taking `f = id`,
`g t = sin (2 * π / γ * t)`, and `x = 0`, `g` is `γ`-periodic, `f` is differentiable at `g 0`,
and `g` is differentiable at `0`, yet
`Δ (f ∘ g) 0 / [rm_γ] - (Δ f (g 0) / [rm_γ]) * (Δ g 0 / [rm_γ])` is not infinitesimal. -/
theorem counterexample_finiteDeriv_chain_rule {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) :
    ∃ (f g : ℝ → ℝ) (x : ℝ),
      Function.Periodic g γ ∧
        DifferentiableAt ℝ f (g x) ∧
        DifferentiableAt ℝ g x ∧
        ¬ Filter.Germ.IsInfinitesimal
          (finiteDeriv q (f ∘ g) x / ofPNatFun q (rm γ hγ) -
            (finiteDeriv q f (g x) / ofPNatFun q (rm γ hγ)) *
              (finiteDeriv q g x / ofPNatFun q (rm γ hγ))) := by
  let f : ℝ → ℝ := id
  let ω : ℝ := 2 * Real.pi / γ
  let g : ℝ → ℝ := fun t ↦ Real.sin (ω * t)
  have hgper : Function.Periodic g γ := by
    intro t
    have hmul : ω * (t + γ) = ω * t + 2 * Real.pi := by
      dsimp only [ω]
      field_simp
    change Real.sin (ω * (t + γ)) = Real.sin (ω * t)
    rw [hmul, Real.sin_add_two_pi]
  have hω_pos : 0 < ω := by
    dsimp only [ω]
    positivity
  have hdg : HasDerivAt g (ω * Real.cos (ω * 0)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    exact ((Real.hasDerivAt_sin (ω * 0)).comp 0 hlin).congr_deriv (mul_comm _ _)
  have hg_diff : DifferentiableAt ℝ g 0 := hdg.differentiableAt
  have hg_deriv : deriv g 0 = ω := by
    rw [hdg.deriv]
    simp
  refine ⟨f, g, 0, hgper, differentiableAt_id, hg_diff, ?_⟩
  intro hinf
  let R : PNatHyperreal q := ofPNatFun q (rm γ hγ)
  let lhs : PNatHyperreal q := finiteDeriv q (f ∘ g) 0 / R
  let A : PNatHyperreal q := finiteDeriv q f (g 0) / R
  let B : PNatHyperreal q := finiteDeriv q g 0 / R
  have hlhs_fin : Filter.Germ.IsFinite lhs :=
    (stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hgper hg_diff).1
  obtain ⟨C, hC⟩ := (Filter.Germ.isFinite_iff_exists_real_abs_le lhs).mp hlhs_fin
  have hdiff_lt : |lhs - A * B| < Filter.Germ.ofReal q 1 :=
    (Filter.Germ.isInfinitesimal_iff_forall_pos_lt (lhs - A * B)).mp hinf 1 zero_lt_one
  have hB_eq : B = finiteDeriv q g 0 / ofPNatFun q (rm γ hγ) := rfl
  obtain ⟨hB_fin, hB_std⟩ := stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hgper hg_diff
  have hB_inf : Filter.Germ.IsInfinitesimal (B - Filter.Germ.ofReal q ω) := by
    rw [← hg_deriv, ← hB_std]
    exact Filter.Germ.isInfinitesimal_sub_stdPart hB_fin
  have hB_close : |B - Filter.Germ.ofReal q ω| < Filter.Germ.ofReal q (ω / 2) :=
    (Filter.Germ.isInfinitesimal_iff_forall_pos_lt _).mp hB_inf (ω / 2) (half_pos hω_pos)
  have hB_gt : Filter.Germ.ofReal q (ω / 2) < B := by
    have hsub : Filter.Germ.ofReal q ω - B ≤ |B - Filter.Germ.ofReal q ω| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hhalf : Filter.Germ.ofReal q ω - Filter.Germ.ofReal q (ω / 2) =
        Filter.Germ.ofReal q (ω / 2) := by
      rw [← Filter.Germ.ofReal_sub]
      congr 1
      ring
    linarith
  have hB_abs : Filter.Germ.ofReal q (ω / 2) < |B| :=
    hB_gt.trans_le (le_abs_self B)
  have hg0 : g 0 = 0 := by simp [g]
  have hA_eq : A = ofPNatFun q (fun n : ℕ+ ↦ (n : ℝ) / rm γ hγ n) := by
    change finiteDeriv q f (g 0) / ofPNatFun q (rm γ hγ) = _
    rw [hg0, finiteDeriv_eq_ofPNatFun, ← ofPNatFun_div]
    congr 1
    ext n
    simp [f]
  let M : ℝ := (max C 0 + 2) / (ω / 2)
  have hA_gt : Filter.Germ.ofReal q M < |A| := by
    rw [hA_eq, ← ofPNatFun_abs, ← ofPNatFun_const, ofPNatFun_lt_iff]
    obtain ⟨K, hK⟩ := exists_nat_gt (M * (γ / 2))
    have hfin : ({n : ℕ+ | K < (n : ℕ)}ᶜ : Set ℕ+).Finite := by
      refine ((Finset.range (K + 1)).finite_toSet.preimage
        Subtype.val_injective.injOn).subset ?_
      intro n hn
      change ¬ K < (n : ℕ) at hn
      rw [not_lt] at hn
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le hn
    have hcof : {n : ℕ+ | K < (n : ℕ)} ∈ Filter.cofinite := by
      simpa using hfin.compl_mem_cofinite
    have hgt_mem : {n : ℕ+ | K < (n : ℕ)} ∈ q :=
      (Ultrafilter.isFree_iff q).mp (isFree_of_idempotent_pnat hq) hcof
    filter_upwards [hgt_mem] with n hn
    have hrm_pos : 0 < |rm γ hγ n| := abs_pos.mpr (rm_ne_zero hγ hirr n)
    have hrm_Ioo := rm_mem_Ioo hγ hirr n
    rw [Set.mem_Ioo, neg_div] at hrm_Ioo
    have hrm_lt : |rm γ hγ n| < γ / 2 := abs_lt.mpr hrm_Ioo
    have hn_gt : M * (γ / 2) < (n : ℝ) := hK.trans (Nat.cast_lt.mpr hn)
    change M < |(n : ℝ) / rm γ hγ n|
    rw [abs_div, abs_of_pos (Nat.cast_pos.mpr n.pos)]
    calc
      M < (n : ℝ) / (γ / 2) := (lt_div_iff₀ (half_pos hγ)).mpr hn_gt
      _ < (n : ℝ) / |rm γ hγ n| :=
        div_lt_div_of_pos_left (Nat.cast_pos.mpr n.pos) hrm_pos hrm_lt
  have hprod_gt : Filter.Germ.ofReal q (max C 0 + 2) < |A * B| := by
    have hM_nonneg : 0 ≤ Filter.Germ.ofReal q M := by
      rw [← Filter.Germ.ofReal_zero, Filter.Germ.ofReal_le_iff]
      dsimp only [M]
      positivity
    have hω_nonneg : 0 ≤ Filter.Germ.ofReal q (ω / 2) := by
      rw [← Filter.Germ.ofReal_zero, Filter.Germ.ofReal_le_iff]
      positivity
    have hmul := mul_lt_mul'' hA_gt hB_abs hM_nonneg hω_nonneg
    have hprod_eq : Filter.Germ.ofReal q M * Filter.Germ.ofReal q (ω / 2) =
        Filter.Germ.ofReal q (max C 0 + 2) := by
      rw [← Filter.Germ.ofReal_mul]
      congr 1
      dsimp only [M]
      have hω2_ne : ω / 2 ≠ 0 := (half_pos hω_pos).ne'
      field_simp [hω2_ne]
    rw [abs_mul]
    exact hprod_eq ▸ hmul
  have habs_le : |A * B| ≤ |lhs| + |lhs - A * B| := by
    have hsub : A * B = lhs - (lhs - A * B) := by ring
    calc
      |A * B| = |lhs - (lhs - A * B)| := congrArg abs hsub
      _ ≤ |lhs| + |lhs - A * B| := abs_sub lhs (lhs - A * B)
  have hC_lt : |A * B| < Filter.Germ.ofReal q (max C 0 + 1) := by
    have h1 : Filter.Germ.ofReal q C + Filter.Germ.ofReal q 1 =
        Filter.Germ.ofReal q (C + 1) := (Filter.Germ.ofReal_add q C 1).symm
    have hle : Filter.Germ.ofReal q (C + 1) ≤ Filter.Germ.ofReal q (max C 0 + 1) := by
      rw [Filter.Germ.ofReal_le_iff]
      linarith [le_max_left C 0]
    linarith
  have hbad : Filter.Germ.ofReal q (max C 0 + 2) < Filter.Germ.ofReal q (max C 0 + 1) :=
    hprod_gt.trans hC_lt
  rw [Filter.Germ.ofReal_lt_iff] at hbad
  linarith

end Papers.arxiv_2411_14689

end
