module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Tanimoto, "Best Simultaneous
   Approximation of Functions and a Generalized Minimax Theorem", arXiv:2404.12662 (v1),
   https://arxiv.org/abs/2404.12662v1. Original paper copyright (c) 2024 Shinji Tanimoto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_12662.Minimax

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Best Simultaneous Approximation on `L^p` Spaces

This module formalizes under standard Lean axioms Section 4 of Shinji Tanimoto, *Best Simultaneous
Approximation of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`), characterizing
best simultaneous approximations (BSAs) in `L^p(S, m)` (`1 ≤ p < ∞`) from an `n`-dimensional
subspace `H` to a continuous family `{f_a}_{a ∈ A}` indexed by a nonempty compact topological space
`A` on a `σ`-finite measure space `(S, m)`.

For Hölder conjugate exponents `p, q : ℝ≥0∞` with `1 ≤ p < ∞` (so `q = ∞` when `p = 1` and
`p⁻¹ + q⁻¹ = 1` when `1 < p < ∞`), we equip `L^q(S, m)` with the genuine weak-* topology
`σ(L^q(S, m), L^p(S, m))` via `WeakBilin` on the integral pairing `(g, f) ↦ ∫ x, g x * f x ∂m`.
Using the unified `σ`-finite Riesz representation `MeasureTheory.Lp.dualEquivOfHolderConjugate` and
the Banach–Alaoglu theorem on `WeakDual ℝ (Lp ℝ p m)`, we establish weak-* compactness of the closed
unit ball `G = {g ∈ L^q(S, m) | ‖g‖_q ≤ 1}`, the norming duality formula
`‖f‖_p = max_{g ∈ G} ∫ x, g x * f x ∂m`, the reformulation of simultaneous `L^p` approximation over
`A × G`, and the joint continuity and slicewise convexity of the integral payoff
`J(f, a, g) = ∫ x, g x * (f_a - f) x ∂m` on `L^p(S, m) × A × G`. Applying the positive-weight
generalized minimax theorem from `Papers.arxiv_2404_12662.Minimax` yields the `1 ≤ k ≤ n + 1`
extremal characterization of `L^p` BSAs. Nonemptiness of `A` (`[Nonempty A]`) is included explicitly
so that `max_{a ∈ A} ‖f_a - f‖_p` is attained; Hausdorffness of `A` and positivity of `n` are not
needed in the proofs and are omitted for full generality.

## Main declarations

* `Papers.arxiv_2404_12662.maxLpError` and `Papers.arxiv_2404_12662.IsLpBSA`: worst-case `L^p`
  approximation error `⨆ a : A, ‖F a - f‖` and best simultaneous approximation from a subspace `H`,
  with attainment (`exists_eq_maxLpError`) and finite-dimensional existence (`exists_isLpBSA`).
* `Papers.arxiv_2404_12662.lpIntegralPairing`, `Papers.arxiv_2404_12662.WeakStarLp`,
  `Papers.arxiv_2404_12662.weakStarLpEquivWeakDual`, and
  `Papers.arxiv_2404_12662.lpDualUnitBall`: the weak-* space `(L^q(S, m), σ(L^q, L^p))`, its
  continuous linear equivalence with `WeakDual ℝ (Lp ℝ p m)`, and its closed unit ball `G`.
* `Papers.arxiv_2404_12662.isCompact_lpDualUnitBall`: weak-* compactness of `G` in
  `σ(L^q(S, m), L^p(S, m))` via Riesz duality and Banach–Alaoglu.
* `Papers.arxiv_2404_12662.exists_norm_le_one_integral_mul_eq_norm` and
  `Papers.arxiv_2404_12662.ciSup_integral_lpDualUnitBall_eq_norm`: norming duality
  `‖f‖_p = max_{g ∈ G} ∫ x, g x * f x ∂m` with attainment on `G`.
* `Papers.arxiv_2404_12662.lpPayoff`, `Papers.arxiv_2404_12662.isLpBSA_iff_ciSup_lpPayoff_le`,
  `Papers.arxiv_2404_12662.continuous_lpPayoff_on_unitBall`, and
  `Papers.arxiv_2404_12662.convexOn_lpPayoff`: duality reformulation, joint continuity on
  `L^p(S, m) × A × G`, and convexity in `f` of `J(f, a, g) = ∫ x, g x * (f_a - f) x ∂m`.
* `Papers.arxiv_2404_12662.isLpBSA_characterization_iff` and
  `Papers.arxiv_2404_12662.isLpBSA_conjExponent_characterization_iff`: extremal characterization
  of `L^p` BSAs with `1 ≤ k ≤ n + 1` points, unit-ball dual witnesses in `L^q(S, m)`, and positive
  simplex weights.
* `Papers.arxiv_2404_12662.lpBSA_volume_L1_benchmark` and
  `Papers.arxiv_2404_12662.lpBSA_volume_L2_benchmark`: concrete non-degenerate witnesses for an
  infinite parameter space `A = [-1, 1]` on the non-finite `σ`-finite space `(ℝ, volume)` for both
  `(p = 1, q = ∞)` and `(p = 2, q = 2)`.

## Source correspondence

* Section 4, conjugate exponents (`main.tex`, lines 259–266):
  `eq_top_of_one_holderConjugate` and `inv_add_inv_toReal_of_holderConjugate`.
* Section 4, equation (4) (`main.tex`, lines 268–276): `maxLpError`, `IsLpBSA`, `isLpBSA_iff`,
  `exists_eq_maxLpError`, and `exists_isLpBSA`.
* Section 4, Property (a) (`main.tex`, lines 281–283): `WeakStarLp`, `weakStarLpEquivWeakDual`,
  `lpDualUnitBall`, and `isCompact_lpDualUnitBall`.
* Section 4, Property (b) (`main.tex`, line 284): `integral_mul_le_norm_of_norm_le_one`,
  `exists_norm_le_one_integral_mul_eq_norm`, `isLUB_integral_lpDualUnitBall`, and
  `ciSup_integral_lpDualUnitBall_eq_norm`.
* Section 4, equation (5) and payoff properties (`main.tex`, lines 287–297): `lpPayoff`,
  `ciSup_lpPayoff_eq_maxLpError`, `isLpBSA_iff_ciSup_lpPayoff_le`,
  `continuous_lpPayoff_on_unitBall`, `continuous_lpPayoff_submodule`, and `convexOn_lpPayoff`.
* Section 4, Theorem 5 and equations (6)–(9) (`main.tex`, lines 300–386):
  `isLpBSA_of_posSimplexWeight`, `isLpBSA_characterization_iff`, and
  `isLpBSA_conjExponent_characterization_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_12662

/-! ### Hölder conjugate exponent bridges -/

/-- Packaging `1 ≤ p.conjExponent` (`p.conjExponent = 1 + (p - 1)⁻¹`) as a `Fact` for `Lp`
typeclass synthesis without requiring an explicit dual exponent parameter. -/
private theorem fact_one_le_conjExponent (p : ℝ≥0∞) : Fact (1 ≤ p.conjExponent) :=
  ⟨by simp [ENNReal.conjExponent]⟩

/-- For `p = 1`, the Hölder conjugate exponent is `∞`. -/
private theorem conjExponent_one_eq_top : (1 : ℝ≥0∞).conjExponent = ∞ := by
  simp [ENNReal.conjExponent]

/-- When `p = 1`, any `q` satisfying `p.HolderConjugate q` equals `∞`. -/
theorem eq_top_of_one_holderConjugate {q : ℝ≥0∞} [hpq : (1 : ℝ≥0∞).HolderConjugate q] :
    q = ∞ := by
  rw [← hpq.conjExponent_eq, conjExponent_one_eq_top]

/-- When `1 < p < ∞` and `p.HolderConjugate q`, `q` is finite and the real exponents satisfy
`(p.toReal)⁻¹ + (q.toReal)⁻¹ = 1`. -/
theorem inv_add_inv_toReal_of_holderConjugate {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    q ≠ ∞ ∧ p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
  have hq : q ≠ ∞ := by
    rw [hpq.conj_eq]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp1).ne'⟩
  have hreal : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  exact ⟨hq, hreal.inv_add_inv_eq_one⟩

/-! ### Worst-case `L^p` simultaneous approximation error and `IsLpBSA` -/

/-- Worst-case `L^p` approximation error `⨆ a : A, ‖F a - f‖` of a candidate `f ∈ L^p(S, m)`
against a family `F : A → L^p(S, m)`. -/
@[expose]
noncomputable def maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) : ℝ :=
  ⨆ a : A, ‖F a - f‖

/-- Definitional unfolding of `maxLpError`. -/
theorem maxLpError_def {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) :
    maxLpError F f = ⨆ a : A, ‖F a - f‖ :=
  rfl

/-- Simp unfolding of `maxLpError`. -/
@[simp, grind =]
theorem maxLpError_apply {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) :
    maxLpError F f = ⨆ a : A, ‖F a - f‖ :=
  rfl

/-- `maxLpError F f` is always nonnegative. -/
theorem maxLpError_nonneg {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) :
    0 ≤ maxLpError F f :=
  Real.iSup_nonneg fun a ↦ by
    rw [Lp.norm_def]
    exact ENNReal.toReal_nonneg

/-- When `A` is compact and `F : A → Lp ℝ p m` is continuous, the family of error norms
`a ↦ ‖F a - f‖` is bounded above. -/
theorem bddAbove_range_lpNorm_sub {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A]
    {F : A → Lp ℝ p m} (hF : Continuous F) (f : Lp ℝ p m) :
    BddAbove (Set.range fun a : A ↦ ‖F a - f‖) :=
  (isCompact_range (hF.sub continuous_const).norm).bddAbove

/-- Pointwise bound `‖F a - f‖ ≤ maxLpError F f` for a continuous family `F` on a compact space
`A`. -/
theorem norm_sub_le_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A]
    {F : A → Lp ℝ p m} (hF : Continuous F) (f : Lp ℝ p m) (a : A) :
    ‖F a - f‖ ≤ maxLpError F f :=
  le_ciSup (bddAbove_range_lpNorm_sub hF f) a

/-- On a nonempty compact space `A`, a continuous family `F : A → Lp ℝ p m` attains its worst-case
`L^p` error `maxLpError F f`, which is the least upper bound of `{‖F a - f‖ | a ∈ A}`. -/
theorem exists_eq_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) (f : Lp ℝ p m) :
    (∃ a₀ : A, ‖F a₀ - f‖ = maxLpError F f) ∧
      IsLUB (Set.range fun a : A ↦ ‖F a - f‖) (maxLpError F f) := by
  have hcont : Continuous (fun a : A ↦ ‖F a - f‖) := (hF.sub continuous_const).norm
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have ha₀_eq : ‖F a₀ - f‖ = maxLpError F f :=
    le_antisymm (norm_sub_le_maxLpError hF f a₀) (ciSup_le fun a ↦ ha₀ (Set.mem_univ a))
  exact ⟨⟨a₀, ha₀_eq⟩, isLUB_ciSup (bddAbove_range_lpNorm_sub hF f)⟩

/-- `maxLpError F` is `1`-Lipschitz on `Lp ℝ p m` when `A` is nonempty compact and `F` is
continuous. -/
theorem lipschitzWith_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) :
    LipschitzWith 1 (maxLpError F) := by
  refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have hle : ∀ g₁ g₂ : Lp ℝ p m, maxLpError F g₁ - maxLpError F g₂ ≤ ‖g₁ - g₂‖ := by
    intro g₁ g₂
    rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    calc
      ‖F a - g₁‖ = ‖(F a - g₂) + (g₂ - g₁)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖F a - g₂‖ + ‖g₂ - g₁‖ := norm_add_le _ _
      _ ≤ maxLpError F g₂ + ‖g₁ - g₂‖ :=
        add_le_add (norm_sub_le_maxLpError hF g₂ a) (norm_sub_rev g₂ g₁).le
      _ = ‖g₁ - g₂‖ + maxLpError F g₂ := add_comm _ _
  exact ⟨by linarith [hle f₂ f₁, norm_sub_rev f₂ f₁], hle f₁ f₂⟩

/-- Continuity of `maxLpError F : Lp ℝ p m → ℝ` for a continuous family `F` on a nonempty compact
space `A`. -/
theorem continuous_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) :
    Continuous (maxLpError F) :=
  (lipschitzWith_maxLpError hF).continuous

/-- Convexity of `maxLpError F` on any convex subset of `Lp ℝ p m` when `A` is nonempty compact and
`F` is continuous. -/
theorem convexOn_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) {s : Set (Lp ℝ p m)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (maxLpError F) := by
  refine ⟨hs, fun f₁ _ f₂ _ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  refine ciSup_le fun a ↦ ?_
  have hdecomp : F a - (c₁ • f₁ + c₂ • f₂) = c₁ • (F a - f₁) + c₂ • (F a - f₂) := by
    calc
      F a - (c₁ • f₁ + c₂ • f₂) = (c₁ + c₂) • F a - (c₁ • f₁ + c₂ • f₂) := by rw [hc, one_smul]
      _ = c₁ • (F a - f₁) + c₂ • (F a - f₂) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  calc
    ‖F a - (c₁ • f₁ + c₂ • f₂)‖
      = ‖c₁ • (F a - f₁) + c₂ • (F a - f₂)‖ := by rw [hdecomp]
    _ ≤ ‖c₁ • (F a - f₁)‖ + ‖c₂ • (F a - f₂)‖ := norm_add_le _ _
    _ = c₁ * ‖F a - f₁‖ + c₂ * ‖F a - f₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    _ ≤ c₁ * maxLpError F f₁ + c₂ * maxLpError F f₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le_maxLpError hF f₁ a) hc₁)
        (mul_le_mul_of_nonneg_left (norm_sub_le_maxLpError hF f₂ a) hc₂)

/-- An element `fStar ∈ L^p(S, m)` is a best simultaneous approximation (BSA) to the family
`F : A → L^p(S, m)` from the subspace `H` if `fStar ∈ H` and `maxLpError F fStar ≤ maxLpError F f`
for every `f ∈ H`. -/
@[expose]
def IsLpBSA {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (H : Submodule ℝ (Lp ℝ p m)) (F : A → Lp ℝ p m) (fStar : Lp ℝ p m) : Prop :=
  fStar ∈ H ∧ ∀ f ∈ H, maxLpError F fStar ≤ maxLpError F f

/-- Definitional unfolding of `IsLpBSA`. -/
theorem isLpBSA_def {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    (H : Submodule ℝ (Lp ℝ p m)) (F : A → Lp ℝ p m) (fStar : Lp ℝ p m) :
    IsLpBSA H F fStar = (fStar ∈ H ∧ ∀ f ∈ H, maxLpError F fStar ≤ maxLpError F f) :=
  rfl

/-- Characterization of `IsLpBSA` by subspace membership and optimality of `maxLpError`. -/
@[simp, grind =]
theorem isLpBSA_iff {S A : Type*} [MeasurableSpace S] {m : Measure S} {p : ℝ≥0∞}
    {H : Submodule ℝ (Lp ℝ p m)} {F : A → Lp ℝ p m} {fStar : Lp ℝ p m} :
    IsLpBSA H F fStar ↔ fStar ∈ H ∧ ∀ f ∈ H, maxLpError F fStar ≤ maxLpError F f :=
  Iff.rfl

/-- Every finite-dimensional subspace `H` of `L^p(S, m)` admits at least one best simultaneous
approximation to a continuous family `F : A → L^p(S, m)` indexed by a nonempty compact space
`A`. -/
theorem exists_isLpBSA {S A : Type*} [MeasurableSpace S] {m : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F)
    (H : Submodule ℝ (Lp ℝ p m)) [FiniteDimensional ℝ H] :
    ∃ fStar : Lp ℝ p m, IsLpBSA H F fStar := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let R : ℝ := ‖F a₀‖ + maxLpError F 0
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (maxLpError_nonneg F 0)
  let B : Set (Lp ℝ p m) := {f ∈ (H : Set (Lp ℝ p m)) | ‖f - 0‖ ≤ R}
  have h0B : (0 : Lp ℝ p m) ∈ B := mem_sub_norm_le_self H.zero_mem hR
  have hB_cpt : IsCompact B := isCompact_sub_norm_le H H.zero_mem R
  obtain ⟨fStar, hfStarB, hfStarMin⟩ :=
    hB_cpt.exists_isMinOn ⟨0, h0B⟩ (continuous_maxLpError hF).continuousOn
  refine ⟨fStar, hfStarB.1, fun f hf ↦ ?_⟩
  by_cases hfB : f ∈ B
  · exact hfStarMin hfB
  · have hgt : R < ‖f‖ := by
      rw [← sub_zero f]
      exact not_le.mp fun hle ↦ hfB ⟨hf, hle⟩
    have h0_le : maxLpError F fStar ≤ maxLpError F 0 := hfStarMin h0B
    have hcoercive : maxLpError F 0 < maxLpError F f := by
      have htri : ‖f‖ - ‖F a₀‖ ≤ ‖F a₀ - f‖ := by
        calc
          ‖f‖ - ‖F a₀‖ ≤ ‖f - F a₀‖ := norm_sub_norm_le f (F a₀)
          _ = ‖F a₀ - f‖ := norm_sub_rev f (F a₀)
      have hsup : ‖F a₀ - f‖ ≤ maxLpError F f := norm_sub_le_maxLpError hF f a₀
      dsimp only [R] at hgt
      linarith
    linarith

/-! ### Weak-* topology `σ(L^q(S, m), L^p(S, m))` and Banach–Alaoglu compactness -/

/-- The integral duality pairing `(g, f) ↦ ∫ x, g x * f x ∂m` between `L^q(S, m)` and `L^p(S, m)`
as an `ℝ`-bilinear map. -/
@[expose]
noncomputable def lpIntegralPairing {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Lp ℝ q m →ₗ[ℝ] Lp ℝ p m →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (MeasureTheory.Lp.toDual ℝ m q p).toLinearMap

/-- Definitional unfolding of `lpIntegralPairing`. -/
theorem lpIntegralPairing_def {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    lpIntegralPairing m p q =
      (ContinuousLinearMap.coeLM ℝ).comp (MeasureTheory.Lp.toDual ℝ m q p).toLinearMap :=
  rfl

/-- Evaluation of `lpIntegralPairing` as the Bochner integral `∫ x, g x * f x ∂m`. -/
@[simp, grind =]
theorem lpIntegralPairing_apply {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : Lp ℝ q m) (f : Lp ℝ p m) :
    lpIntegralPairing m p q g f = ∫ x, g x * f x ∂m :=
  MeasureTheory.Lp.toDual_apply g f

/-- On a `σ`-finite measure space, the integral pairing `lpIntegralPairing m p q` separates points
of `L^q(S, m)`. -/
theorem injective_lpIntegralPairing {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Function.Injective (lpIntegralPairing m p q) := by
  intro g₁ g₂ h
  apply (MeasureTheory.Lp.toDual ℝ m q p).injective
  ext f
  exact LinearMap.congr_fun h f

/-- The space `L^q(S, m)` equipped with the weak-* topology `σ(L^q(S, m), L^p(S, m))` induced by
the integral pairing `(g, f) ↦ ∫ x, g x * f x ∂m` against `L^p(S, m)`. -/
abbrev WeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] : Type _ :=
  WeakBilin (lpIntegralPairing m p q)

/-- Canonical linear equivalence viewing `g : Lp ℝ q m` as an element of `WeakStarLp m p q`. -/
@[expose]
def toWeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Lp ℝ q m ≃ₗ[ℝ] WeakStarLp m p q :=
  LinearEquiv.refl ℝ (Lp ℝ q m)

/-- Canonical linear equivalence recovering the underlying `Lp ℝ q m` element from
`WeakStarLp m p q`. -/
@[expose]
def ofWeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    WeakStarLp m p q ≃ₗ[ℝ] Lp ℝ q m :=
  LinearEquiv.refl ℝ (Lp ℝ q m)

/-- `ofWeakStarLp` is left-inverse to `toWeakStarLp`. -/
@[simp, grind =]
theorem ofWeakStarLp_toWeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (g : Lp ℝ q m) :
    ofWeakStarLp m p q (toWeakStarLp m p q g) = g :=
  rfl

/-- `toWeakStarLp` is left-inverse to `ofWeakStarLp`. -/
@[simp, grind =]
theorem toWeakStarLp_ofWeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (g : WeakStarLp m p q) :
    toWeakStarLp m p q (ofWeakStarLp m p q g) = g :=
  rfl

/-- The weak-* space `WeakStarLp m p q` is Hausdorff (`T2Space`). -/
instance instT2SpaceWeakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    T2Space (WeakStarLp m p q) :=
  (WeakBilin.isEmbedding (injective_lpIntegralPairing m p q)).t2Space

/-- For each fixed `f ∈ L^p(S, m)`, the integral functional `g ↦ ∫ x, (ofWeakStarLp g) x * f x ∂m`
is continuous in the weak-* topology `σ(L^q(S, m), L^p(S, m))`. -/
theorem continuous_integral_weakStarLp {S : Type*} [MeasurableSpace S] (m : Measure S)
    [SigmaFinite m] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (f : Lp ℝ p m) :
    Continuous (fun g : WeakStarLp m p q ↦ ∫ x, (ofWeakStarLp m p q g) x * f x ∂m) := by
  have heq : (fun g : WeakStarLp m p q ↦ ∫ x, (ofWeakStarLp m p q g) x * f x ∂m) =
      fun g : WeakStarLp m p q ↦ lpIntegralPairing m p q g f := by
    ext g
    exact (lpIntegralPairing_apply m p q (ofWeakStarLp m p q g) f).symm
  rw [heq]
  exact WeakBilin.eval_continuous (lpIntegralPairing m p q) f

/-- For `1 ≤ p < ∞` on a `σ`-finite measure space, the Riesz integral pairing induces a topological
linear isomorphism `(L^q(S, m), σ(L^q, L^p)) ≃L[ℝ] WeakDual ℝ (Lp ℝ p m)`. -/
@[expose]
noncomputable def weakStarLpEquivWeakDual {S : Type*} [MeasurableSpace S] (m : Measure S)
    [SigmaFinite m] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) :
    WeakStarLp m p q ≃L[ℝ] WeakDual ℝ (Lp ℝ p m) where
  toLinearEquiv :=
    (ofWeakStarLp m p q).trans
      ((MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).toLinearEquiv.trans
        StrongDual.toWeakDual)
  continuous_toFun := by
    refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
    refine (continuous_integral_weakStarLp m p q f).congr fun g ↦ ?_
    exact (MeasureTheory.Lp.dualEquivOfHolderConjugate_apply hp (ofWeakStarLp m p q g) f).symm
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval (lpIntegralPairing m p q) fun f ↦ ?_
    refine (WeakDual.eval_continuous f).congr fun φ ↦ ?_
    exact ((MeasureTheory.Lp.integral_dualEquivOfHolderConjugate_symm_mul hp
      (WeakDual.toStrongDual φ) f).symm).trans
      (lpIntegralPairing_apply m p q
        ((MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).symm
          (WeakDual.toStrongDual φ)) f).symm

/-- Evaluation of `weakStarLpEquivWeakDual` on `g` and `f` equals `∫ x, g x * f x ∂m`. -/
@[simp, grind =]
theorem weakStarLpEquivWeakDual_apply {S : Type*} [MeasurableSpace S] (m : Measure S)
    [SigmaFinite m] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (g : WeakStarLp m p q) (f : Lp ℝ p m) :
    weakStarLpEquivWeakDual m p q hp g f = ∫ x, (ofWeakStarLp m p q g) x * f x ∂m :=
  MeasureTheory.Lp.dualEquivOfHolderConjugate_apply hp (ofWeakStarLp m p q g) f

/-- The closed unit ball `G = {g ∈ L^q(S, m) | ‖g‖_q ≤ 1}` viewed inside the weak-* topological
space `WeakStarLp m p q = (L^q(S, m), σ(L^q, L^p))`. -/
@[expose]
def lpDualUnitBall {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Set (WeakStarLp m p q) :=
  {g : WeakStarLp m p q | ‖ofWeakStarLp m p q g‖ ≤ 1}

/-- Definitional unfolding of `lpDualUnitBall`. -/
theorem lpDualUnitBall_def {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    lpDualUnitBall m p q = {g : WeakStarLp m p q | ‖ofWeakStarLp m p q g‖ ≤ 1} :=
  rfl

/-- Membership characterization for `lpDualUnitBall`. -/
@[simp, grind =]
theorem mem_lpDualUnitBall_iff {S : Type*} [MeasurableSpace S] {m : Measure S} [SigmaFinite m]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {g : WeakStarLp m p q} :
    g ∈ lpDualUnitBall m p q ↔ ‖ofWeakStarLp m p q g‖ ≤ 1 :=
  Iff.rfl

/-- The zero function belongs to `lpDualUnitBall m p q`. -/
theorem zero_mem_lpDualUnitBall {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    (0 : WeakStarLp m p q) ∈ lpDualUnitBall m p q := by
  simp

/-- `lpDualUnitBall m p q` is nonempty. -/
theorem nonempty_lpDualUnitBall {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    (lpDualUnitBall m p q).Nonempty :=
  ⟨0, zero_mem_lpDualUnitBall m p q⟩

/-- `lpDualUnitBall m p q` is convex in `WeakStarLp m p q`. -/
theorem convex_lpDualUnitBall {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Convex ℝ (lpDualUnitBall m p q) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_lpDualUnitBall_iff, map_add, map_smul, map_smul]
  calc
    ‖a • ofWeakStarLp m p q g₁ + b • ofWeakStarLp m p q g₂‖
      ≤ ‖a • ofWeakStarLp m p q g₁‖ + ‖b • ofWeakStarLp m p q g₂‖ := norm_add_le _ _
    _ = a * ‖ofWeakStarLp m p q g₁‖ + b * ‖ofWeakStarLp m p q g₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
    _ = 1 := by linarith

/-- Banach–Alaoglu compactness for `L^p`–`L^q` duality: for `1 ≤ p < ∞` and its Hölder conjugate
`q` on a `σ`-finite measure space `(S, m)`, the closed unit ball
`G = {g ∈ L^q(S, m) | ‖g‖_q ≤ 1}` is compact in the weak-* topology `σ(L^q(S, m), L^p(S, m))`. -/
theorem isCompact_lpDualUnitBall {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    IsCompact (lpDualUnitBall m p q) := by
  let e := weakStarLpEquivWeakDual m p q hp
  let K : Set (WeakDual ℝ (Lp ℝ p m)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ p m)) 1
  have hball : IsCompact K :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ p m)) 1
  have himg : e.symm '' K = lpDualUnitBall m p q := by
    ext g
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hφ
      rw [mem_lpDualUnitBall_iff]
      have hnorm : ‖ofWeakStarLp m p q (e.symm φ)‖ = ‖WeakDual.toStrongDual φ‖ := by
        change ‖(MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).symm
          (WeakDual.toStrongDual φ)‖ = ‖WeakDual.toStrongDual φ‖
        exact (MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).symm.norm_map _
      rwa [hnorm]
    · intro hg
      refine ⟨e g, ?_, e.symm_apply_apply g⟩
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖WeakDual.toStrongDual (e g)‖ = ‖ofWeakStarLp m p q g‖ := by
        change ‖MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp (ofWeakStarLp m p q g)‖ =
          ‖ofWeakStarLp m p q g‖
        exact (MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).norm_map _
      rwa [hnorm]
  rw [← himg]
  exact hball.image e.symm.continuous

/-! ### Norming duality `‖f‖_p = max_{g ∈ G} ∫ g f dm` and `Lp` integral identities -/

/-- Hölder's inequality for `L^q`–`L^p` elements: `‖∫ x, g x * f x ∂m‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_integral_mul_le {S : Type*} [MeasurableSpace S] {m : Measure S}
    {p q : ℝ≥0∞} [p.HolderConjugate q] (g : Lp ℝ q m) (f : Lp ℝ p m) :
    ‖∫ x, g x * f x ∂m‖ ≤ ‖g‖ * ‖f‖ := by
  have hen : ‖∫ x, g x * f x ∂m‖ₑ ≤ ‖g‖ₑ * ‖f‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def]
    exact TauCeti.enorm_integral_mul_le (p := q) (q := p)
  have hfin : ‖g‖ₑ * ‖f‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (by simp [Lp.eNorm_def, Lp.eLpNorm_ne_top])
      (by simp [Lp.eNorm_def, Lp.eLpNorm_ne_top])
  have hreal := ENNReal.toReal_mono hfin hen
  rw [ENNReal.toReal_mul, toReal_eNorm, Lp.eNorm_def, Lp.eNorm_def, ← Lp.norm_def,
    ← Lp.norm_def] at hreal
  exact hreal

/-- Upper bound `∫ x, g x * f x ∂m ≤ ‖g‖ * ‖f‖` for Hölder conjugate exponents `p` and `q`. -/
theorem integral_mul_le_norm_mul_norm {S : Type*} [MeasurableSpace S] {m : Measure S}
    {p q : ℝ≥0∞} [p.HolderConjugate q] (g : Lp ℝ q m) (f : Lp ℝ p m) :
    ∫ x, g x * f x ∂m ≤ ‖g‖ * ‖f‖ := by
  calc
    ∫ x, g x * f x ∂m ≤ |∫ x, g x * f x ∂m| := le_abs_self _
    _ = ‖∫ x, g x * f x ∂m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g‖ * ‖f‖ := norm_integral_mul_le g f

/-- For any `g ∈ L^q(S, m)` with `‖g‖ ≤ 1` and `f ∈ L^p(S, m)`, `∫ x, g x * f x ∂m ≤ ‖f‖`. -/
theorem integral_mul_le_norm_of_norm_le_one {S : Type*} [MeasurableSpace S] {m : Measure S}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {g : Lp ℝ q m} (hg : ‖g‖ ≤ 1) (f : Lp ℝ p m) :
    ∫ x, g x * f x ∂m ≤ ‖f‖ := by
  have hf0 : 0 ≤ ‖f‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_nonneg
  exact (integral_mul_le_norm_mul_norm g f).trans (mul_le_of_le_one_left hf0 hg)

/-- Norming attainment in `L^q(S, m)`: for `1 ≤ p < ∞` on a `σ`-finite measure space `(S, m)` and
every `f ∈ L^p(S, m)`, there exists `g ∈ L^q(S, m)` with `‖g‖ ≤ 1` such that
`∫ x, g x * f x ∂m = ‖f‖`. -/
theorem exists_norm_le_one_integral_mul_eq_norm {S : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (f : Lp ℝ p m) :
    ∃ g : Lp ℝ q m, ‖g‖ ≤ 1 ∧ ∫ x, g x * f x ∂m = ‖f‖ := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ f
  let g : Lp ℝ q m := (MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).symm φ
  have hg_norm : ‖g‖ ≤ 1 := by
    rwa [(MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ m q p hp).symm.norm_map]
  have hg_int : ∫ x, g x * f x ∂m = ‖f‖ := by
    rw [MeasureTheory.Lp.integral_dualEquivOfHolderConjugate_symm_mul hp φ f]
    simpa using hφ_eq
  exact ⟨g, hg_norm, hg_int⟩

/-- Least-upper-bound formulation of `‖f‖_p = max_{g ∈ G} ∫ x, g x * f x ∂m` over the weak-* unit
ball `G = lpDualUnitBall m p q`. -/
theorem isLUB_integral_lpDualUnitBall {S : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (f : Lp ℝ p m) :
    (∃ g : lpDualUnitBall m p q, ∫ x, (ofWeakStarLp m p q g.1) x * f x ∂m = ‖f‖) ∧
      IsLUB (Set.range fun g : lpDualUnitBall m p q ↦
        ∫ x, (ofWeakStarLp m p q g.1) x * f x ∂m) ‖f‖ := by
  obtain ⟨g₀, hg₀_norm, hg₀_eq⟩ := exists_norm_le_one_integral_mul_eq_norm (q := q) hp f
  let gSub : lpDualUnitBall m p q := ⟨toWeakStarLp m p q g₀, hg₀_norm⟩
  refine ⟨⟨gSub, hg₀_eq⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨g, rfl⟩
    exact integral_mul_le_norm_of_norm_le_one g.2 f
  · intro c hc
    rw [← hg₀_eq]
    exact hc ⟨gSub, rfl⟩

/-- Norming duality formula `‖f‖_p = ⨆ g : lpDualUnitBall m p q, ∫ x, g x * f x ∂m` for
`1 ≤ p < ∞` on a `σ`-finite measure space. -/
theorem ciSup_integral_lpDualUnitBall_eq_norm {S : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (f : Lp ℝ p m) :
    (⨆ g : lpDualUnitBall m p q, ∫ x, (ofWeakStarLp m p q g.1) x * f x ∂m) = ‖f‖ := by
  have : Nonempty (lpDualUnitBall m p q) := ⟨⟨0, zero_mem_lpDualUnitBall m p q⟩⟩
  exact (isLUB_integral_lpDualUnitBall (q := q) hp f).2.ciSup_eq

/-- Representative-independent subtraction identity: `∫ x, g x * (f₁ - f₂) x ∂m` coincides with
`∫ x, g x * (f₁ x - f₂ x) ∂m`. -/
theorem integral_mul_sub_coeFn {S : Type*} [MeasurableSpace S] {m : Measure S} {p q : ℝ≥0∞}
    (g : Lp ℝ q m) (f₁ f₂ : Lp ℝ p m) :
    ∫ x, g x * (f₁ - f₂ : Lp ℝ p m) x ∂m = ∫ x, g x * (f₁ x - f₂ x) ∂m := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
  rw [hx, Pi.sub_apply]

/-- Linearity of the `L^q`–`L^p` integral pairing in a finite `ℝ`-linear combination of `L^q`
elements: `∫ x, (∑ i, lam i • g i) x * h x ∂m = ∑ i, lam i * ∫ x, g i x * h x ∂m`. -/
theorem integral_sum_smul_mul_eq {S ι : Type*} [MeasurableSpace S] {m : Measure S} [SigmaFinite m]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (s : Finset ι) (lam : ι → ℝ) (g : ι → Lp ℝ q m) (h : Lp ℝ p m) :
    ∫ x, (∑ i ∈ s, lam i • g i : Lp ℝ q m) x * h x ∂m =
      ∑ i ∈ s, lam i * ∫ x, g i x * h x ∂m := by
  rw [← MeasureTheory.Lp.toDual_apply (∑ i ∈ s, lam i • g i) h, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearIsometry.map_smul, smul_apply, smul_eq_mul, MeasureTheory.Lp.toDual_apply]

/-- Pointwise-sum representative form of `integral_sum_smul_mul_eq`:
`∫ x, (∑ i, lam i * g i x) * h x ∂m = ∫ x, (∑ i, lam i • g i) x * h x ∂m`. -/
theorem integral_sum_mul_coeFn_eq {S ι : Type*} [MeasurableSpace S] {m : Measure S}
    {p q : ℝ≥0∞} (s : Finset ι) (lam : ι → ℝ) (g : ι → Lp ℝ q m) (h : Lp ℝ p m) :
    ∫ x, (∑ i ∈ s, lam i * g i x) * h x ∂m =
      ∫ x, (∑ i ∈ s, lam i • g i : Lp ℝ q m) x * h x ∂m := by
  have hsum : ∀ t : Finset ι,
      (∑ i ∈ t, lam i • g i : Lp ℝ q m) =ᵐ[m] fun x ↦ ∑ i ∈ t, lam i * g i x := by
    intro t
    refine Finset.cons_induction ?_ ?_ t
    · rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ q m] with x hx
      rw [hx, Pi.zero_apply, Finset.sum_empty]
    · intro a u hau ih
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (lam a • g a) (∑ i ∈ u, lam i • g i),
        Lp.coeFn_smul (lam a) (g a), ih] with x hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_cons hau]
  refine integral_congr_ae ?_
  filter_upwards [hsum s] with x hx
  rw [hx]

/-! ### Duality payoff `J(f, a, g)` — equivalence, joint continuity, and convexity -/

/-- The integral duality payoff `J(f, a, g) = ∫ x, g x * (F a - f) x ∂m` on
`L^p(S, m) × A × L^q(S, m)`. -/
@[expose]
noncomputable def lpPayoff {S A : Type*} [MeasurableSpace S] {m : Measure S} {p q : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) (a : A) (g : Lp ℝ q m) : ℝ :=
  ∫ x, g x * (F a - f) x ∂m

/-- Definitional unfolding of `lpPayoff`. -/
theorem lpPayoff_def {S A : Type*} [MeasurableSpace S] {m : Measure S} {p q : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) (a : A) (g : Lp ℝ q m) :
    lpPayoff F f a g = ∫ x, g x * (F a - f) x ∂m :=
  rfl

/-- Simp unfolding of `lpPayoff`. -/
@[simp, grind =]
theorem lpPayoff_apply {S A : Type*} [MeasurableSpace S] {m : Measure S} {p q : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) (a : A) (g : Lp ℝ q m) :
    lpPayoff F f a g = ∫ x, g x * (F a - f) x ∂m :=
  rfl

/-- Pointwise subtraction form `lpPayoff F f a g = ∫ x, g x * (F a x - f x) ∂m`. -/
theorem lpPayoff_eq_integral_sub {S A : Type*} [MeasurableSpace S] {m : Measure S} {p q : ℝ≥0∞}
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) (a : A) (g : Lp ℝ q m) :
    lpPayoff F f a g = ∫ x, g x * (F a x - f x) ∂m :=
  integral_mul_sub_coeFn g (F a) f

/-- Expression of `lpPayoff` via `MeasureTheory.Lp.toDual`. -/
theorem lpPayoff_eq_toDual {S A : Type*} [MeasurableSpace S] {m : Measure S} [SigmaFinite m]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : A → Lp ℝ p m) (f : Lp ℝ p m) (a : A) (g : Lp ℝ q m) :
    lpPayoff F f a g = MeasureTheory.Lp.toDual ℝ m q p g (F a - f) :=
  (MeasureTheory.Lp.toDual_apply g (F a - f)).symm

/-- Attainment and least-upper-bound identity
`max_{(a, g) ∈ A × G} ∫ x, g x * (F a - f) x ∂m = maxLpError F f`. -/
theorem exists_eq_lpPayoff_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) (f : Lp ℝ p m) :
    (∃ v₀ : A × lpDualUnitBall m p q,
      lpPayoff F f v₀.1 (ofWeakStarLp m p q v₀.2.1) = maxLpError F f) ∧
      IsLUB (Set.range fun v : A × lpDualUnitBall m p q ↦
        lpPayoff F f v.1 (ofWeakStarLp m p q v.2.1)) (maxLpError F f) := by
  obtain ⟨⟨a₀, ha₀⟩, -⟩ := exists_eq_maxLpError hF f
  obtain ⟨⟨g₀, hg₀⟩, -⟩ := isLUB_integral_lpDualUnitBall (q := q) hp (F a₀ - f)
  let v₀ : A × lpDualUnitBall m p q := (a₀, g₀)
  have hv₀_eq : lpPayoff F f v₀.1 (ofWeakStarLp m p q v₀.2.1) = maxLpError F f :=
    hg₀.trans ha₀
  refine ⟨⟨v₀, hv₀_eq⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩
    exact (integral_mul_le_norm_of_norm_le_one v.2.2 (F v.1 - f)).trans
      (norm_sub_le_maxLpError hF f v.1)
  · intro c hc
    rw [← hv₀_eq]
    exact hc ⟨v₀, rfl⟩

/-- Supremum identity `(⨆ v : A × G, ∫ x, g x * (F a - f) x ∂m) = maxLpError F f`. -/
theorem ciSup_lpPayoff_eq_maxLpError {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F) (f : Lp ℝ p m) :
    (⨆ v : A × lpDualUnitBall m p q, lpPayoff F f v.1 (ofWeakStarLp m p q v.2.1)) =
      maxLpError F f := by
  have : Nonempty (lpDualUnitBall m p q) := ⟨⟨0, zero_mem_lpDualUnitBall m p q⟩⟩
  exact (exists_eq_lpPayoff_maxLpError (q := q) hp hF f).2.ciSup_eq

/-- Equivalence of the `L^p` simultaneous approximation problem with the saddle supremum formulation
over `A × G`: `fStar ∈ H` is an `L^p` BSA if and only if it minimizes
`f ↦ ⨆ (a, g) : A × G, ∫ x, g x * (F a - f) x ∂m` over `H`. -/
theorem isLpBSA_iff_ciSup_lpPayoff_le {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F)
    {H : Submodule ℝ (Lp ℝ p m)} {fStar : Lp ℝ p m} :
    IsLpBSA H F fStar ↔
      fStar ∈ H ∧ ∀ f ∈ H,
        (⨆ v : A × lpDualUnitBall m p q, lpPayoff F fStar v.1 (ofWeakStarLp m p q v.2.1)) ≤
          ⨆ v : A × lpDualUnitBall m p q, lpPayoff F f v.1 (ofWeakStarLp m p q v.2.1) := by
  simp_rw [isLpBSA_iff, ciSup_lpPayoff_eq_maxLpError (q := q) hp hF]

/-- Joint continuity of the payoff `(f, a, g) ↦ ∫ x, g x * (F a - f) x ∂m` on
`Lp ℝ p m × A × G`, where `Lp ℝ p m` carries the `L^p` norm topology and `G = lpDualUnitBall m p q`
carries the subspace topology from the weak-* topology `σ(L^q(S, m), L^p(S, m))`. -/
theorem continuous_lpPayoff_on_unitBall {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    [TopologicalSpace A] {F : A → Lp ℝ p m} (hF : Continuous F) :
    Continuous (fun x : Lp ℝ p m × A × lpDualUnitBall m p q ↦
      lpPayoff F x.1 x.2.1 (ofWeakStarLp m p q x.2.2.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, a₀, g₀⟩
  let ψ : Lp ℝ p m × A × lpDualUnitBall m p q → ℝ :=
    fun x ↦ lpPayoff F x.1 x.2.1 (ofWeakStarLp m p q x.2.2.1)
  let T₁ : Lp ℝ p m × A × lpDualUnitBall m p q → ℝ :=
    fun x ↦ MeasureTheory.Lp.toDual ℝ m q p (ofWeakStarLp m p q x.2.2.1)
      ((F x.2.1 - x.1) - (F a₀ - f₀))
  let T₂ : Lp ℝ p m × A × lpDualUnitBall m p q → ℝ :=
    fun x ↦ (∫ s, (ofWeakStarLp m p q x.2.2.1) s * (F a₀ - f₀) s ∂m) -
      ∫ s, (ofWeakStarLp m p q g₀.1) s * (F a₀ - f₀) s ∂m
  have hsplit : ∀ x, ψ x - ψ (f₀, a₀, g₀) = T₁ x + T₂ x := by
    intro x
    dsimp only [ψ, T₁, T₂]
    rw [lpPayoff_eq_toDual, lpPayoff_eq_toDual,
      ← MeasureTheory.Lp.toDual_apply (ofWeakStarLp m p q x.2.2.1) (F a₀ - f₀),
      ← MeasureTheory.Lp.toDual_apply (ofWeakStarLp m p q g₀.1) (F a₀ - f₀),
      map_sub (MeasureTheory.Lp.toDual ℝ m q p (ofWeakStarLp m p q x.2.2.1))
        (F x.2.1 - x.1) (F a₀ - f₀)]
    ring
  have hT₁ : Tendsto T₁ (𝓝 (f₀, a₀, g₀)) (𝓝 0) := by
    have hnorm_le : ∀ x, ‖T₁ x‖ ≤ ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖ := by
      intro x
      calc
        ‖T₁ x‖ ≤ ‖MeasureTheory.Lp.toDual ℝ m q p (ofWeakStarLp m p q x.2.2.1)‖ *
            ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖ :=
          (MeasureTheory.Lp.toDual ℝ m q p (ofWeakStarLp m p q x.2.2.1)).le_opNorm _
        _ = ‖ofWeakStarLp m p q x.2.2.1‖ * ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖ := by
          rw [(MeasureTheory.Lp.toDual ℝ m q p).norm_map]
        _ ≤ 1 * ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖ :=
          mul_le_mul_of_nonneg_right x.2.2.2 (norm_nonneg _)
        _ = ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖ := one_mul _
    have hcont_rhs : Continuous (fun x : Lp ℝ p m × A × lpDualUnitBall m p q ↦
        ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖) :=
      (((hF.comp (continuous_fst.comp continuous_snd)).sub continuous_fst).sub
        continuous_const).norm
    have hlim_rhs : Tendsto (fun x : Lp ℝ p m × A × lpDualUnitBall m p q ↦
        ‖(F x.2.1 - x.1) - (F a₀ - f₀)‖) (𝓝 (f₀, a₀, g₀)) (𝓝 0) := by
      simpa using hcont_rhs.continuousAt (x := (f₀, a₀, g₀)).tendsto
    exact squeeze_zero_norm hnorm_le hlim_rhs
  have hT₂ : Tendsto T₂ (𝓝 (f₀, a₀, g₀)) (𝓝 0) := by
    have hcont_T₂ : Continuous T₂ :=
      ((continuous_integral_weakStarLp m p q (F a₀ - f₀)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub continuous_const
    simpa [T₂] using hcont_T₂.continuousAt (x := (f₀, a₀, g₀)).tendsto
  have hdiff : Tendsto (fun x ↦ ψ x - ψ (f₀, a₀, g₀)) (𝓝 (f₀, a₀, g₀)) (𝓝 0) := by
    simp_rw [hsplit]
    simpa using hT₁.add hT₂
  have hsum := hdiff.add (tendsto_const_nhds (x := ψ (f₀, a₀, g₀)))
  simpa [ContinuousAt, ψ] using hsum

/-- Joint continuity of `J(f, a, g) = ∫ x, g x * (F a - f) x ∂m` restricted to `H × A × G` for any
subspace `H` of `L^p(S, m)`. -/
theorem continuous_lpPayoff_submodule {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    [TopologicalSpace A] {F : A → Lp ℝ p m} (hF : Continuous F)
    (H : Submodule ℝ (Lp ℝ p m)) :
    Continuous (fun x : H × A × lpDualUnitBall m p q ↦
      lpPayoff F x.1.1 x.2.1 (ofWeakStarLp m p q x.2.2.1)) :=
  (continuous_lpPayoff_on_unitBall hF).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- For fixed `a ∈ A` and `g ∈ L^q(S, m)`, `f ↦ lpPayoff F f a g` is affine-linear and hence convex
on every convex subset `s ⊆ L^p(S, m)`. -/
theorem convexOn_lpPayoff {S A : Type*} [MeasurableSpace S] {m : Measure S} [SigmaFinite m]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (F : A → Lp ℝ p m) {s : Set (Lp ℝ p m)} (hs : Convex ℝ s) (a : A) (g : Lp ℝ q m) :
    ConvexOn ℝ s (fun f ↦ lpPayoff F f a g) := by
  refine ⟨hs, fun f₁ _ f₂ _ c₁ c₂ _ _ hc ↦ ?_⟩
  have hdecomp : F a - (c₁ • f₁ + c₂ • f₂) = c₁ • (F a - f₁) + c₂ • (F a - f₂) := by
    calc
      F a - (c₁ • f₁ + c₂ • f₂) = (c₁ + c₂) • F a - (c₁ • f₁ + c₂ • f₂) := by rw [hc, one_smul]
      _ = c₁ • (F a - f₁) + c₂ • (F a - f₂) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  simp only [lpPayoff_eq_toDual, smul_eq_mul]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-! ### Characterization theorem for best simultaneous approximation in `L^p(S, m)` -/

/-- Sufficiency direction of the `L^p` BSA characterization: if `fStar ∈ H` admits points
`a : Fin k → A`, unit-ball dual witnesses `g : Fin k → Lp ℝ q m`, and positive simplex weights
`lam : Fin k → ℝ` annihilating `H` and norming `F (a i) - fStar` at the maximum error level, then
`fStar` is a best simultaneous approximation to `F` from `H`. -/
theorem isLpBSA_of_posSimplexWeight {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → Lp ℝ p m} (hF : Continuous F)
    {H : Submodule ℝ (Lp ℝ p m)} {fStar : Lp ℝ p m} (hfStar : fStar ∈ H)
    {k : ℕ} {a : Fin k → A} {g : Fin k → Lp ℝ q m} {lam : Fin k → ℝ}
    (hg : ∀ i : Fin k, ‖g i‖ ≤ 1)
    (hlam : IsPosSimplexWeight lam)
    (horth : ∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x ∂m = 0)
    (hext : ∀ i : Fin k,
      (∫ x, g i x * (F (a i) - fStar) x ∂m) = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxLpError F fStar) :
    IsLpBSA H F fStar := by
  refine ⟨hfStar, fun f hf ↦ ?_⟩
  have hsub_mem : fStar - f ∈ H := H.sub_mem hfStar hf
  have hzero : ∑ i : Fin k, lam i * ∫ x, g i x * (fStar - f) x ∂m = 0 := by
    rw [← integral_sum_smul_mul_eq Finset.univ lam g (fStar - f)]
    exact horth (fStar - f) hsub_mem
  have hdiff_eq :
      (∑ i : Fin k, lam i * ∫ x, g i x * (F (a i) - f) x ∂m) -
        (∑ i : Fin k, lam i * ∫ x, g i x * (F (a i) - fStar) x ∂m) = 0 := by
    rw [← Finset.sum_sub_distrib, ← hzero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : (∫ x, g i x * (F (a i) - f) x ∂m) - (∫ x, g i x * (F (a i) - fStar) x ∂m) =
        ∫ x, g i x * (fStar - f) x ∂m := by
      rw [← MeasureTheory.Lp.toDual_apply, ← MeasureTheory.Lp.toDual_apply,
        ← MeasureTheory.Lp.toDual_apply, ← map_sub]
      congr 1
      abel
    rw [← mul_sub, hlin]
  have hstar_sum :
      ∑ i : Fin k, lam i * ∫ x, g i x * (F (a i) - fStar) x ∂m = maxLpError F fStar := by
    have hconst : ∀ i : Fin k, ∫ x, g i x * (F (a i) - fStar) x ∂m = maxLpError F fStar :=
      fun i ↦ (hext i).1.trans (hext i).2
    simp_rw [hconst, ← Finset.sum_mul, hlam.sum_eq_one, one_mul]
  have hf_sum_le :
      ∑ i : Fin k, lam i * ∫ x, g i x * (F (a i) - f) x ∂m ≤ maxLpError F f :=
    hlam.sum_mul_le fun i ↦
      (integral_mul_le_norm_of_norm_le_one (hg i) (F (a i) - f)).trans
        (norm_sub_le_maxLpError hF f (a i))
  linarith

/-- Extremal characterization of best simultaneous approximations in `L^p(S, m)` (`1 ≤ p < ∞`,
Hölder conjugate `q`): for an `n`-dimensional subspace `H` of `L^p(S, m)` on a `σ`-finite measure
space `(S, m)` and a continuous family `F : A → L^p(S, m)` indexed by a nonempty compact space `A`,
an element `fStar ∈ H` is an `L^p` BSA to `F` from `H` if and only if for some `1 ≤ k ≤ n + 1`
there exist `a : Fin k → A`, `g : Fin k → L^q(S, m)` with `‖g i‖_q ≤ 1`, and strictly positive
weights `lam : Fin k → ℝ` summing to `1` such that `∑ i, lam i • g i` annihilates `H` against `m`
and each `g i` norms `F (a i) - fStar` at the maximal error `maxLpError F fStar`. -/
theorem isLpBSA_characterization_iff {S A : Type*} [MeasurableSpace S] {m : Measure S}
    [SigmaFinite m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F)
    {H : Submodule ℝ (Lp ℝ p m)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : Lp ℝ p m} (hfStar : fStar ∈ H) :
    IsLpBSA H F fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (a : Fin k → A) (g : Fin k → Lp ℝ q m) (lam : Fin k → ℝ),
          (∀ i : Fin k, ‖g i‖ ≤ 1) ∧
          IsPosSimplexWeight lam ∧
          (∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x ∂m = 0) ∧
          (∀ i : Fin k,
            (∫ x, g i x * (F (a i) - fStar) x ∂m) = ‖F (a i) - fStar‖ ∧
              ‖F (a i) - fStar‖ = maxLpError F fStar) := by
  refine ⟨fun hBSA ↦ ?_, ?_⟩
  · have : CompactSpace (lpDualUnitBall m p q) :=
      isCompact_iff_compactSpace.mp (isCompact_lpDualUnitBall m p q hp)
    have : Nonempty (lpDualUnitBall m p q) := ⟨⟨0, zero_mem_lpDualUnitBall m p q⟩⟩
    let U : Set (Lp ℝ p m) := {f ∈ (H : Set (Lp ℝ p m)) | ‖f - fStar‖ ≤ 1}
    let V := A × lpDualUnitBall m p q
    let J : Lp ℝ p m → V → ℝ := fun f v ↦ lpPayoff F f v.1 (ofWeakStarLp m p q v.2.1)
    have : FiniteDimensional ℝ (vectorSpan ℝ U) :=
      finiteDimensional_vectorSpan_sub_norm_le hfStar zero_lt_one
    have hdim : Module.finrank ℝ (vectorSpan ℝ U) = n :=
      (finrank_vectorSpan_sub_norm_le_one hfStar).trans hn
    have hU_cpt : IsCompact U := isCompact_sub_norm_le H hfStar 1
    have hU_conv : Convex ℝ U := convex_sub_norm_le H fStar 1
    have hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ) :=
      (continuous_lpPayoff_on_unitBall hF).continuousOn
    have hJ_conv : ∀ v : V, ConvexOn ℝ U (fun f ↦ J f v) :=
      fun v ↦ convexOn_lpPayoff F hU_conv v.1 (ofWeakStarLp m p q v.2.1)
    have hfStarU : fStar ∈ U := mem_sub_norm_le_self hfStar zero_le_one
    have hminU : ∀ u ∈ U, (⨆ v : V, J fStar v) ≤ ⨆ v : V, J u v := by
      intro u hu
      dsimp only [J]
      rw [ciSup_lpPayoff_eq_maxLpError (q := q) hp hF fStar,
        ciSup_lpPayoff_eq_maxLpError (q := q) hp hF u]
      exact hBSA.2 u hu.1
    obtain ⟨k, hk1, hkn, lam, vStar, hlam, hineq⟩ :=
      (generalized_minimax_pos_weights_eq_dim_iff hdim hU_cpt hU_conv hJ_cont hJ_conv hfStarU).mp
        hminU
    let a : Fin k → A := fun i ↦ (vStar i).1
    let g : Fin k → Lp ℝ q m := fun i ↦ ofWeakStarLp m p q (vStar i).2.1
    have hg_norm : ∀ i : Fin k, ‖g i‖ ≤ 1 := fun i ↦ (vStar i).2.2
    have hle_zero : ∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x ∂m ≤ 0 := by
      intro h hh
      by_cases hh0 : ‖h‖ = 0
      · rw [norm_eq_zero.mp hh0, ← MeasureTheory.Lp.toDual_apply _ 0, map_zero]
      · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
        let t : ℝ := 1 / ‖h‖
        have ht_pos : 0 < t := one_div_pos.mpr hh_pos
        let u : Lp ℝ p m := fStar + t • h
        have huU : u ∈ U := by
          refine ⟨H.add_mem hfStar (H.smul_mem t hh), ?_⟩
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
            one_div_mul_cancel hh_pos.ne']
        have hstep :=
          (hineq u huU (fun _ ↦ vStar ⟨0, hk1⟩) (Pi.single 0 1) (isSimplexWeight_single 0)).2
        have hexpand : ∑ i : Fin k, lam i * J u (vStar i) =
            (∑ i : Fin k, lam i * J fStar (vStar i)) -
              t * ∑ i : Fin k, lam i * ∫ x, g i x * h x ∂m := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hJ_u : J u (vStar i) = J fStar (vStar i) - t * ∫ x, g i x * h x ∂m := by
            dsimp only [J, u, g]
            rw [lpPayoff_eq_toDual, lpPayoff_eq_toDual, ← MeasureTheory.Lp.toDual_apply]
            have hsub_eq : F (vStar i).1 - (fStar + t • h) = (F (vStar i).1 - fStar) - t • h := by
              abel
            rw [hsub_eq, map_sub, map_smul, smul_eq_mul]
          rw [hJ_u]
          ring
        rw [hexpand] at hstep
        have hmul_nonpos : t * (∑ i : Fin k, lam i * ∫ x, g i x * h x ∂m) ≤ 0 := by linarith
        have hsum_nonpos : ∑ i : Fin k, lam i * ∫ x, g i x * h x ∂m ≤ 0 := by
          by_contra! hpos
          linarith [mul_pos ht_pos hpos]
        rwa [integral_sum_smul_mul_eq Finset.univ lam g h]
    have horth : ∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x ∂m = 0 := by
      intro h hh
      have hpos := hle_zero (-h) (H.neg_mem hh)
      rw [← MeasureTheory.Lp.toDual_apply _ (-h), map_neg, MeasureTheory.Lp.toDual_apply] at hpos
      linarith [hle_zero h hh]
    have hM_le_sum : maxLpError F fStar ≤ ∑ i : Fin k, lam i * J fStar (vStar i) := by
      refine ciSup_le fun b ↦ ?_
      obtain ⟨⟨g_b, hg_b⟩, -⟩ := isLUB_integral_lpDualUnitBall (q := q) hp (F b - fStar)
      let mu₀ : Fin (n + 1) → ℝ := Pi.single 0 1
      have hleft :=
        (hineq fStar hfStarU (fun _ ↦ (b, g_b)) mu₀ (isSimplexWeight_single 0)).1
      have heval : ∑ j : Fin (n + 1), mu₀ j * J fStar (b, g_b) = ‖F b - fStar‖ := by
        dsimp [mu₀]
        rw [Finset.sum_eq_single 0]
        · simpa [J] using hg_b
        · intro j _ hj
          simp [hj]
        · simp
      linarith
    have hJ_le_norm : ∀ i : Fin k, J fStar (vStar i) ≤ ‖F (a i) - fStar‖ := fun i ↦
      integral_mul_le_norm_of_norm_le_one (hg_norm i) (F (a i) - fStar)
    have hnorm_le_M : ∀ i : Fin k, ‖F (a i) - fStar‖ ≤ maxLpError F fStar := fun i ↦
      norm_sub_le_maxLpError hF fStar (a i)
    have hJ_le_M : ∀ i : Fin k, J fStar (vStar i) ≤ maxLpError F fStar := fun i ↦
      (hJ_le_norm i).trans (hnorm_le_M i)
    have hJ_eq_M : ∀ i : Fin k, J fStar (vStar i) = maxLpError F fStar :=
      hlam.eq_of_le_of_le_sum_mul hJ_le_M hM_le_sum
    refine ⟨k, hk1, hkn, a, g, lam, hg_norm, hlam, horth, fun i ↦ ?_⟩
    have hnorm_eq : ‖F (a i) - fStar‖ = maxLpError F fStar :=
      le_antisymm (hnorm_le_M i) ((hJ_eq_M i) ▸ hJ_le_norm i)
    exact ⟨(hJ_eq_M i).trans hnorm_eq.symm, hnorm_eq⟩
  · rintro ⟨k, -, -, a, g, lam, hg_norm, hlam, horth, hext⟩
    exact isLpBSA_of_posSimplexWeight hF hfStar hg_norm hlam horth hext

/-- Specialization of `isLpBSA_characterization_iff` to `q = p.conjExponent`, eliminating the need
to supply a separate dual exponent `q` or `[p.HolderConjugate q]` instance. -/
theorem isLpBSA_conjExponent_characterization_iff {S A : Type*} [MeasurableSpace S]
    {m : Measure S} [SigmaFinite m] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → Lp ℝ p m} (hF : Continuous F)
    {H : Submodule ℝ (Lp ℝ p m)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : Lp ℝ p m} (hfStar : fStar ∈ H) :
    IsLpBSA H F fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (a : Fin k → A) (g : Fin k → Lp ℝ p.conjExponent m) (lam : Fin k → ℝ),
          (∀ i : Fin k, ‖g i‖ ≤ 1) ∧
          IsPosSimplexWeight lam ∧
          (∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x ∂m = 0) ∧
          (∀ i : Fin k,
            (∫ x, g i x * (F (a i) - fStar) x ∂m) = ‖F (a i) - fStar‖ ∧
              ‖F (a i) - fStar‖ = maxLpError F fStar) := by
  have : Fact (1 ≤ p.conjExponent) := fact_one_le_conjExponent p
  exact isLpBSA_characterization_iff hp hF hn hfStar

/-! ### Concrete intended-domain benchmarks on `(ℝ, volume)` for `p = 1` and `p = 2` -/

/-- Unit indicator `1_{[0, 1]} ∈ L^p(ℝ, volume)` used in concrete simultaneous approximation
benchmarks on the non-finite `σ`-finite measure space `(ℝ, volume)`. -/
@[expose]
noncomputable def unitIntervalIndicatorLp (p : ℝ≥0∞) : Lp ℝ p (volume : Measure ℝ) :=
  indicatorConstLp p (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) measure_Icc_lt_top.ne (1 : ℝ)

/-- Definitional unfolding of `unitIntervalIndicatorLp`. -/
theorem unitIntervalIndicatorLp_def (p : ℝ≥0∞) :
    unitIntervalIndicatorLp p =
      indicatorConstLp p (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        measure_Icc_lt_top.ne (1 : ℝ) :=
  rfl

/-- For every `p ≠ 0` (`1 ≤ p ≤ ∞`), `1_{[0, 1]} ∈ L^p(ℝ, volume)` has norm `1`. -/
theorem norm_unitIntervalIndicatorLp {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    ‖unitIntervalIndicatorLp p‖ = 1 := by
  have hμs : (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h
    simp [Real.volume_Icc] at h0
  rw [unitIntervalIndicatorLp, Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    eLpNorm_const (c := (1 : ℝ)) hp0 hμs]
  simp [Real.volume_Icc]

/-- Continuous infinite family `F(t) = t • 1_{[0, 1]}` (`t ∈ [-1, 1]`) in `L^p(ℝ, volume)`. -/
@[expose]
noncomputable def symmetricIntervalFamilyLp (p : ℝ≥0∞) (t : Set.Icc (-1 : ℝ) 1) :
    Lp ℝ p (volume : Measure ℝ) :=
  (t : ℝ) • unitIntervalIndicatorLp p

/-- Definitional unfolding of `symmetricIntervalFamilyLp`. -/
theorem symmetricIntervalFamilyLp_def (p : ℝ≥0∞) (t : Set.Icc (-1 : ℝ) 1) :
    symmetricIntervalFamilyLp p t = (t : ℝ) • unitIntervalIndicatorLp p :=
  rfl

/-- Simp unfolding of `symmetricIntervalFamilyLp`. -/
@[simp, grind =]
theorem symmetricIntervalFamilyLp_apply (p : ℝ≥0∞) (t : Set.Icc (-1 : ℝ) 1) :
    symmetricIntervalFamilyLp p t = (t : ℝ) • unitIntervalIndicatorLp p :=
  rfl

/-- General `1 ≤ p < ∞` benchmark on the non-finite `σ`-finite space `(ℝ, volume)`: for the
`1`-dimensional subspace `H = ℝ ∙ 1_{[0, 1]} ⊂ L^p(ℝ, volume)` and the infinite continuous family
`F(t) = t • 1_{[0, 1]}` (`t ∈ [-1, 1]`), `0 ∈ H` is the unique `L^p` BSA with strictly positive
optimal simultaneous error `maxLpError F 0 = 1`, and satisfies the `1 ≤ k ≤ 2` characterization in
`L^q(ℝ, volume)`. -/
theorem lpBSA_volume_interval_benchmark (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) :
    let e := unitIntervalIndicatorLp p
    let H : Submodule ℝ (Lp ℝ p (volume : Measure ℝ)) := ℝ ∙ e
    let F := symmetricIntervalFamilyLp p
    Continuous F ∧
      Module.finrank ℝ H = 1 ∧
      maxLpError F 0 = 1 ∧
      (∀ f : Lp ℝ p (volume : Measure ℝ), IsLpBSA H F f ↔ f = 0) ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
        ∃ (a : Fin k → Set.Icc (-1 : ℝ) 1) (g : Fin k → Lp ℝ q (volume : Measure ℝ))
          (lam : Fin k → ℝ),
          (∀ i : Fin k, ‖g i‖ ≤ 1) ∧
          IsPosSimplexWeight lam ∧
          (∀ h ∈ H, ∫ x, (∑ i : Fin k, lam i • g i) x * h x = 0) ∧
          (∀ i : Fin k,
            (∫ x, g i x * (F (a i) - 0) x) = ‖F (a i) - 0‖ ∧
              ‖F (a i) - 0‖ = maxLpError F 0)) := by
  intro e H F
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have he_norm : ‖e‖ = 1 := norm_unitIntervalIndicatorLp hp0
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he_norm
  have hF_cont : Continuous F := continuous_subtype_val.smul continuous_const
  have hdim : Module.finrank ℝ H = 1 := finrank_span_singleton he_ne
  let tPos : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let tNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  have hmax0 : maxLpError F 0 = 1 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · change ‖(t : ℝ) • e - 0‖ ≤ 1
      rw [sub_zero, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_le]
      exact t.2
    · have hle := norm_sub_le_maxLpError hF_cont 0 tPos
      have h1 : ‖F tPos - 0‖ = 1 := by
        change ‖(1 : ℝ) • e - 0‖ = 1
        rw [one_smul, sub_zero, he_norm]
      linarith
  have herr_smul : ∀ c : ℝ, 1 + |c| ≤ maxLpError F (c • e) := by
    intro c
    rcases le_total 0 c with hc | hc
    · have hle := norm_sub_le_maxLpError hF_cont (c • e) tNeg
      have hnorm : ‖F tNeg - c • e‖ = 1 + |c| := by
        change ‖(-1 : ℝ) • e - c • e‖ = 1 + |c|
        rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hc,
          show -1 - c = -(1 + c) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    · have hle := norm_sub_le_maxLpError hF_cont (c • e) tPos
      have hnorm : ‖F tPos - c • e‖ = 1 + |c| := by
        change ‖(1 : ℝ) • e - c • e‖ = 1 + |c|
        rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos hc,
          abs_of_nonneg (by linarith : 0 ≤ 1 - c), sub_eq_add_neg]
      linarith
  have hBSA0 : IsLpBSA H F 0 := by
    refine ⟨H.zero_mem, fun f hf ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    have habs : 0 ≤ |c| := abs_nonneg c
    linarith [hmax0, herr_smul c]
  have hBSA_iff : ∀ f : Lp ℝ p (volume : Measure ℝ), IsLpBSA H F f ↔ f = 0 := by
    intro f
    refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ hBSA0⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf.1
    have hle0 : maxLpError F (c • e) ≤ maxLpError F 0 := hf.2 0 H.zero_mem
    have hc0 : |c| ≤ 0 := by linarith [herr_smul c, hmax0]
    have hc_eq : c = 0 := abs_eq_zero.mp (le_antisymm hc0 (abs_nonneg c))
    simp [hc_eq]
  have hex := (isLpBSA_characterization_iff (q := q) hp hF_cont hdim H.zero_mem).mp hBSA0
  exact ⟨hF_cont, hdim, hmax0, hBSA_iff, hex⟩

/-- Concrete non-reflexive `L¹`–`L^∞` benchmark (`p = 1`, `q = ∞`) on the non-finite `σ`-finite
measure space `(ℝ, volume)`. -/
theorem lpBSA_volume_L1_benchmark :
    Continuous (symmetricIntervalFamilyLp 1) ∧
      Module.finrank ℝ (ℝ ∙ unitIntervalIndicatorLp 1) = 1 ∧
      maxLpError (symmetricIntervalFamilyLp 1) 0 = 1 ∧
      (∀ f : Lp ℝ 1 (volume : Measure ℝ),
        IsLpBSA (ℝ ∙ unitIntervalIndicatorLp 1) (symmetricIntervalFamilyLp 1) f ↔ f = 0) ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
        ∃ (a : Fin k → Set.Icc (-1 : ℝ) 1) (g : Fin k → Lp ℝ ∞ (volume : Measure ℝ))
          (lam : Fin k → ℝ),
          (∀ i : Fin k, ‖g i‖ ≤ 1) ∧ IsPosSimplexWeight lam ∧
          (∀ h ∈ (ℝ ∙ unitIntervalIndicatorLp 1), ∫ x, (∑ i : Fin k, lam i • g i) x * h x = 0) ∧
          (∀ i : Fin k,
            (∫ x, g i x * (symmetricIntervalFamilyLp 1 (a i) - 0) x) =
                ‖symmetricIntervalFamilyLp 1 (a i) - 0‖ ∧
              ‖symmetricIntervalFamilyLp 1 (a i) - 0‖ =
                maxLpError (symmetricIntervalFamilyLp 1) 0)) := by
  have : (1 : ℝ≥0∞).HolderConjugate ∞ := ENNReal.HolderConjugate.one_top
  exact lpBSA_volume_interval_benchmark 1 ∞ ENNReal.one_ne_top

/-- Concrete Hilbert-space `L²` benchmark (`p = 2`, `q = 2`) on the non-finite `σ`-finite measure
space `(ℝ, volume)`. -/
theorem lpBSA_volume_L2_benchmark :
    Continuous (symmetricIntervalFamilyLp 2) ∧
      Module.finrank ℝ (ℝ ∙ unitIntervalIndicatorLp 2) = 1 ∧
      maxLpError (symmetricIntervalFamilyLp 2) 0 = 1 ∧
      (∀ f : Lp ℝ 2 (volume : Measure ℝ),
        IsLpBSA (ℝ ∙ unitIntervalIndicatorLp 2) (symmetricIntervalFamilyLp 2) f ↔ f = 0) ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
        ∃ (a : Fin k → Set.Icc (-1 : ℝ) 1) (g : Fin k → Lp ℝ 2 (volume : Measure ℝ))
          (lam : Fin k → ℝ),
          (∀ i : Fin k, ‖g i‖ ≤ 1) ∧ IsPosSimplexWeight lam ∧
          (∀ h ∈ (ℝ ∙ unitIntervalIndicatorLp 2), ∫ x, (∑ i : Fin k, lam i • g i) x * h x = 0) ∧
          (∀ i : Fin k,
            (∫ x, g i x * (symmetricIntervalFamilyLp 2 (a i) - 0) x) =
                ‖symmetricIntervalFamilyLp 2 (a i) - 0‖ ∧
              ‖symmetricIntervalFamilyLp 2 (a i) - 0‖ =
                maxLpError (symmetricIntervalFamilyLp 2) 0)) := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := NNReal.HolderConjugate.two_two.coe_ennreal
  exact lpBSA_volume_interval_benchmark 2 2 ENNReal.ofNat_ne_top

end Papers.arxiv_2404_12662
