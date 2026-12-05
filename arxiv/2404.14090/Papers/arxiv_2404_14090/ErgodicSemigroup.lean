module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.AdjacencyIrreducibility
public import Papers.arxiv_2404_14090.PositiveCompactPerturbation

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Irreducible Positive Semigroups, Atom Domination, and Ergodic Convergence

This module develops the abstract Banach-lattice and operator-theoretic convergence machinery for
positive and stochastic strongly continuous semigroups under standard Lean axioms, formalizing
the general results of Section 5 of Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`):

1. **Core Banach-lattice semigroup predicates and fixed-space calculus**:
   - `IsIrreducibleSemigroup`, `IsQuasiInteriorPoint`, and `IsSuperFixedPoint` with `_def` and
     `@[simp, grind =]` `_iff` characterizations.
   - `forall_map_eq_self_iff_generator_eq_zero`: `x` is fixed by every `S t` (`t ≥ 0`) if and only
     if `x ∈ D(B)` and `B x = 0`, where `B` is the infinitesimal generator of `S`.
   - `norm_lt_norm_of_nonneg_of_lt` and `eq_of_isSuperFixedPoint_of_norm_le_one_hasALNorm`: strict
     monotonicity of abstract `L`-norms on the positive cone and automatic promotion of super fixed
     points to fixed points for contractive semigroups on `AL`-spaces.
2. **Band projections onto closed ideals and irreducibility from one-dimensional fixed spaces**:
   - `exists_bandProjection_of_isClosed_isLatticeIdeal`: in any real normed lattice with solid,
     order-continuous norm, every closed lattice ideal is a projection band admitting contractive
     complementary positive projections `P` and `Q = id - P`.
   - `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior` and its `AL`-space
     specializations `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm` and
     `isIrreducibleSemigroup_of_isStochasticSemigroup_ker_span`.
3. **Atoms in `L^p(Ω, μ)` (`1 ≤ p < ∞`) and rank-one compact domination**:
   - `exists_atom_functional_lp`: construction of the indicator `a` and continuous positive
     evaluation functional `ψ₀` of a measurable atom `ω` (`0 < μ {ω}`) on any σ-finite measure
     space, satisfying `ψ₀ a = 1` and `ψ₀ f • a ≤ f` for `f ≥ 0`.
   - `exists_compactOperator_le_of_isIrreducibleSemigroup_atom`: every positive irreducible
     `C₀`-semigroup on `L^p(Ω, μ)` (`1 ≤ p < ∞`) over a σ-finite space with an atom dominates a
     nonzero positive compact operator `K` at some time `t₀ > 0`.
4. **Strong convergence to equilibrium on `AL`-spaces under rank-one atom domination**:
   - `tendsto_strong_of_isIrreducible_of_atomProj_hasALNorm`: complete proof in Lean with standard
     axioms that any irreducible stochastic `C₀`-semigroup on an `AL`-space admitting a normalized
     quasi-interior fixed point `fStar` and a rank-one atom lower bound converges strongly as
     `t → ∞` to `y ↦ alNormFunctional y • fStar`.
5. **Yosida–Kakutani quasi-compact upgrade from strong to operator-norm convergence**:
   - `tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact` and
     `tendsto_realOperator_of_tendsto_strong_of_eventually_quasiCompact`: strong convergence of a
     contractive `C₀`-semigroup to a compact `S`-invariant projection upgrades to operator-norm
     convergence whenever `‖S t₁ - K‖ < 1` for some `t₁ > 0` and compact `K`.

## Main declarations

* `Papers.«arxiv-2404.14090».IsIrreducibleSemigroup`,
  `Papers.«arxiv-2404.14090».IsQuasiInteriorPoint`,
  `Papers.«arxiv-2404.14090».IsSuperFixedPoint`
* `Papers.«arxiv-2404.14090».forall_map_eq_self_iff_generator_eq_zero`,
  `Papers.«arxiv-2404.14090».norm_lt_norm_of_nonneg_of_lt`,
  `Papers.«arxiv-2404.14090».eq_of_isSuperFixedPoint_of_norm_le_one_hasALNorm`
* `Papers.«arxiv-2404.14090».exists_bandProjection_of_isClosed_isLatticeIdeal`,
  `Papers.«arxiv-2404.14090».isIrreducibleSemigroup_of_ker_generator_span_quasiInterior`,
  `Papers.«arxiv-2404.14090».isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm`,
  `Papers.«arxiv-2404.14090».isIrreducibleSemigroup_of_isStochasticSemigroup_ker_span`
* `Papers.«arxiv-2404.14090».exists_atom_functional_lp`,
  `Papers.«arxiv-2404.14090».exists_compactOperator_le_of_isIrreducibleSemigroup_atom`
* `Papers.«arxiv-2404.14090».tendsto_strong_of_isIrreducible_of_atomProj_hasALNorm`
* `Papers.«arxiv-2404.14090».tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact`,
  `Papers.«arxiv-2404.14090».tendsto_realOperator_of_tendsto_strong_of_eventually_quasiCompact`

## Source correspondence

* Section 5 (`\label{section:long-term-behaviour-of-the-buffered-flow}`), lines 780–846:
  - Proposition 5.6 (`\label{proposition:fixed-space-irreducible-semigroup}`, lines 782–796) and
    the `AL`-space super-fixed-point step in lines 800–804:
    `IsSuperFixedPoint`, `IsQuasiInteriorPoint`, `IsIrreducibleSemigroup`,
    `forall_map_eq_self_iff_generator_eq_zero`,
    `exists_bandProjection_of_isClosed_isLatticeIdeal` (Meyer-Nieberg Corollary 2.4.4),
    `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior` (generalizing the source statement
    by dropping the unused uniform growth-bound assumption on `S`),
    `norm_lt_norm_of_nonneg_of_lt`, `eq_of_isSuperFixedPoint_of_norm_le_one_hasALNorm`,
    `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm`,
    `isIrreducibleSemigroup_of_isStochasticSemigroup_ker_span`.
  - Lemma 5.7 (`\label{lemma:atom-implies-partially-integral}`, lines 808–814):
    `exists_atom_functional_lp`, `exists_compactOperator_le_of_isIrreducibleSemigroup_atom`
    (generalizing the source statement by dropping the unused uniform growth-bound assumption).
  - Strong convergence ingredient in Theorem 5.2 (`\label{theorem:strong-convergence-of-the-flow}`,
    lines 821–824, proving the Gerlach–Glück `AL`-space convergence criterion directly in Lean with
    standard axioms): `tendsto_strong_of_isIrreducible_of_atomProj_hasALNorm`.
  - Operator-norm convergence upgrade for Theorem 5.8
    (`\label{theorem:norm-convergence-of-the-flow}`, lines 844–846):
    `tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact`,
    `tendsto_realOperator_of_tendsto_strong_of_eventually_quasiCompact`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

/-! ### Section 1: Semigroup Lattice Predicates, Fixed Space, and Strict Monotonicity -/

section SemigroupPredicates

/-- A strongly continuous semigroup `S` on a real normed Riesz space `X` is *irreducible* if `S` is
positive and admits no closed `S`-invariant lattice ideals other than `⊥` and `⊤`. -/
def IsIrreducibleSemigroup {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) : Prop :=
  IsPositiveSemigroup S ∧
    ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
      (∀ (t : ℝ≥0) (x : X), x ∈ I → S t x ∈ I) → I = ⊥ ∨ I = ⊤

theorem isIrreducibleSemigroup_def {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) :
    IsIrreducibleSemigroup S =
      (IsPositiveSemigroup S ∧
        ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
          (∀ (t : ℝ≥0) (x : X), x ∈ I → S t x ∈ I) → I = ⊥ ∨ I = ⊤) := rfl

@[simp, grind =]
theorem isIrreducibleSemigroup_iff {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} :
    IsIrreducibleSemigroup S ↔
      IsPositiveSemigroup S ∧
        ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
          (∀ (t : ℝ≥0) (x : X), x ∈ I → S t x ∈ I) → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- An element `x` of a topological ordered real module `X` is a *quasi-interior point* of the
positive cone if `0 ≤ x` and the principal order-interval union `⋃ n : ℕ, [-n • x, n • x]` is dense
in `X`. -/
def IsQuasiInteriorPoint {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Preorder X]
    [Module ℝ X] (x : X) : Prop :=
  0 ≤ x ∧ Dense (⋃ n : ℕ, Set.Icc (-(n : ℝ) • x) ((n : ℝ) • x))

theorem isQuasiInteriorPoint_def {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Preorder X]
    [Module ℝ X] (x : X) :
    IsQuasiInteriorPoint x =
      (0 ≤ x ∧ Dense (⋃ n : ℕ, Set.Icc (-(n : ℝ) • x) ((n : ℝ) • x))) := rfl

@[simp, grind =]
theorem isQuasiInteriorPoint_iff {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Preorder X]
    [Module ℝ X] {x : X} :
    IsQuasiInteriorPoint x ↔
      0 ≤ x ∧ Dense (⋃ n : ℕ, Set.Icc (-(n : ℝ) • x) ((n : ℝ) • x)) := Iff.rfl

/-- A vector `x` in a preordered normed space `X` is a *super fixed point* of a strongly continuous
semigroup `S` if `0 ≤ x` and `x ≤ S t x` for every `t ≥ 0`. -/
def IsSuperFixedPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) (x : X) : Prop :=
  0 ≤ x ∧ ∀ t : ℝ≥0, x ≤ S t x

theorem isSuperFixedPoint_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) (x : X) :
    IsSuperFixedPoint S x = (0 ≤ x ∧ ∀ t : ℝ≥0, x ≤ S t x) := rfl

@[simp, grind =]
theorem isSuperFixedPoint_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {S : StronglyContinuousSemigroup X} {x : X} :
    IsSuperFixedPoint S x ↔ 0 ≤ x ∧ ∀ t : ℝ≥0, x ≤ S t x := Iff.rfl

/-- Fixed-point characterization via the infinitesimal generator: on a Banach space `X`, `x` is
fixed by every `S t` (`t ≥ 0`) if and only if `x` belongs to `S.generator.domain` and
`S.generator ⟨x, hx⟩ = 0`. -/
theorem forall_map_eq_self_iff_generator_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) (x : X) :
    (∀ t : ℝ≥0, S t x = x) ↔ ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0 := by
  refine ⟨fun hfix ↦ ?_, fun ⟨hx, hgen⟩ t ↦ ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) (𝓝[>] 0) (𝓝 0) := by
      have hzero : (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) = fun _ ↦ (0 : X) := by
        ext t
        rw [S.realOperator_def, hfix t.toNNReal, sub_self, smul_zero]
      exact hzero ▸ tendsto_const_nhds
    have hx : x ∈ S.domain := (S.mem_domain_iff_tendsto x).mpr ⟨0, hlim⟩
    exact ⟨S.generator_domain.symm ▸ hx, S.generator_eq_of_tendsto hx hlim⟩
  · have hx' : x ∈ S.domain := S.generator_domain ▸ hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.coe_nonneg
      ((S.realOperator_continuousOn_Ici x).mono Set.Icc_subset_Ici_self)
      (f' := fun _ ↦ (0 : X))
      (fun u hu ↦ by
        have hd := (S.realOperator_hasDerivWithinAt_map_generator ⟨x, hx'⟩ hu.1.le).mono
          Set.Ioi_subset_Ici_self
        have hgen' : S.generator ⟨x, by rw [S.generator_domain]; exact hx'⟩ = 0 := hgen
        simpa [hgen'] using hd)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, S.realOperator_coe, S.realOperator_zero_apply] at hftc
    exact sub_eq_zero.mp hftc.symm

/-- Strict monotonicity of the norm on the positive cone of any abstract `L`-space: if `0 ≤ g` and
`g < h`, then `‖g‖ < ‖h‖`. -/
theorem norm_lt_norm_of_nonneg_of_lt {X : Type*} [NormedAddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [HasALNorm X] {g h : X} (hg : 0 ≤ g) (hgh : g < h) :
    ‖g‖ < ‖h‖ := by
  have hadd := norm_add_eq_add_of_nonneg hg (sub_nonneg.mpr hgh.le)
  rw [add_sub_cancel] at hadd
  have hpos : 0 < ‖h - g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hgh.ne')
  linarith

/-- On an abstract `L`-space, every super fixed point of a contractive `C₀`-semigroup is a fixed
point. -/
theorem eq_of_isSuperFixedPoint_of_norm_le_one_hasALNorm {X : Type*} [NormedAddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [NormedSpace ℝ X] [HasALNorm X]
    {S : StronglyContinuousSemigroup X} (hcontr : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    {x : X} (hx : IsSuperFixedPoint S x) (t : ℝ≥0) :
    S t x = x := by
  refine eq_of_le_of_not_lt' (hx.2 t) fun hlt ↦ ?_
  have h1 : ‖x‖ < ‖S t x‖ := norm_lt_norm_of_nonneg_of_lt hx.1 hlt
  have h2 : ‖S t x‖ ≤ ‖x‖ :=
    ((S t).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hcontr t))
  linarith

end SemigroupPredicates

/-! ### Section 2: Band Projections onto Closed Lattice Ideals and Irreducibility -/

section BandProjectionAndIrreducibility

private lemma smul_mono_left_of_nonneg {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {a b : ℝ} (hab : a ≤ b)
    {x : X} (hx : 0 ≤ x) : a • x ≤ b • x := by
  rw [show b = a + (b - a) by ring, add_smul]
  exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hab) hx)

private lemma abs_sub_le_add_of_nonneg {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {u v : X} (hu : 0 ≤ u) (hv : 0 ≤ v) : |u - v| ≤ u + v := by
  calc |u - v| = |u + -v| := by rw [sub_eq_add_neg]
    _ ≤ |u| + |-v| := abs_add_le u (-v)
    _ = u + v := by rw [abs_neg, abs_of_nonneg hu, abs_of_nonneg hv]

private lemma isDirectedOrder_of_directedOn_set {α : Type*} [PartialOrder α] {S : Set α}
    (hdir : DirectedOn (· ≤ ·) S) : IsDirectedOrder S where
  directed a b := by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hcS⟩, hac, hbc⟩

private def extendConeLinearEndo {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (P₀ : E → E)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → P₀ (u + v) = P₀ u + P₀ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → P₀ (c • u) = c • P₀ u) : E →ₗ[ℝ] E where
  toFun x := P₀ x⁺ - P₀ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hP := congrArg P₀ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hP
    calc P₀ (x + y)⁺ - P₀ (x + y)⁻
        = (P₀ (x + y)⁺ + (P₀ x⁻ + P₀ y⁻)) - (P₀ x⁻ + P₀ y⁻ + P₀ (x + y)⁻) := by abel
      _ = ((P₀ x⁺ + P₀ y⁺) + P₀ (x + y)⁻) - (P₀ x⁻ + P₀ y⁻ + P₀ (x + y)⁻) := by rw [hP]
      _ = (P₀ x⁺ - P₀ x⁻) + (P₀ y⁺ - P₀ y⁻) := by abel
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), smul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x), neg_smul, neg_smul, smul_sub]
      abel

private lemma exists_isGreatest_ideal_interval {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    [HasOrderContinuousNorm X] {I : Submodule ℝ X} (hclosed : IsClosed (I : Set X))
    (hideal : IsLatticeIdeal I) {x : X} (hx : 0 ≤ x) :
    ∃ u : X, IsGreatest {y : X | y ∈ I ∧ 0 ≤ y ∧ y ≤ x} u := by
  let S : Set X := {y : X | y ∈ I ∧ 0 ≤ y ∧ y ≤ x}
  have hne : S.Nonempty := ⟨0, I.zero_mem, le_rfl, hx⟩
  have hdir : DirectedOn (· ≤ ·) S := fun y₁ hy₁ y₂ hy₂ ↦
    ⟨y₁ ⊔ y₂, ⟨hideal.sup_mem hy₁.1 hy₂.1, le_sup_of_le_left hy₁.2.1, sup_le hy₁.2.2 hy₂.2.2⟩,
      le_sup_left, le_sup_right⟩
  obtain ⟨u, hu⟩ := HasOrderContinuousNorm.exists_tendsto hne (fun _ hy ↦ hy.2.1) hdir
    ⟨x, fun _ hy ↦ hy.2.2⟩
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn_set hdir
  have hlub : IsLUB S u := by
    have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : S → X)) (fun _ _ h ↦ h) hu
    rwa [Subtype.range_coe] at h1
  have huI : u ∈ I := hclosed.mem_of_tendsto hu (Eventually.of_forall fun y ↦ y.2.1)
  exact ⟨u, ⟨huI, hlub.1 ⟨I.zero_mem, le_rfl, hx⟩, hlub.2 fun _ hy ↦ hy.2.2⟩, fun _ hy ↦ hlub.1 hy⟩

/-- Every closed lattice ideal `I` in a real normed lattice with solid, order-continuous norm is a
projection band: there exist contractive complementary positive continuous linear projections `P`
and `Q = id - P` onto `I` and `I^⊥` such that `P x ⊓ Q x = 0` for all `x ≥ 0`. -/
theorem exists_bandProjection_of_isClosed_isLatticeIdeal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (hOC : HasOrderContinuousNorm X) {I : Submodule ℝ X}
    (hclosed : IsClosed (I : Set X)) (hideal : IsLatticeIdeal I) :
    ∃ P Q : X →L[ℝ] X,
      P + Q = ContinuousLinearMap.id ℝ X ∧
      P ∘L P = P ∧ Q ∘L Q = Q ∧
      ‖P‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧
      IsPositiveOperator P ∧ IsPositiveOperator Q ∧
      (∀ x : X, P x ∈ I) ∧ (∀ x ∈ I, P x = x) ∧
      (∀ ⦃x : X⦄, 0 ≤ x → P x ≤ x ∧ Q x ≤ x ∧ P x ⊓ Q x = 0) := by
  classical
  let P₀ : X → X := fun x ↦
    if hx : 0 ≤ x then Classical.choose (exists_isGreatest_ideal_interval hclosed hideal hx) else 0
  have hP₀_spec : ∀ {x : X}, 0 ≤ x →
      IsGreatest {y : X | y ∈ I ∧ 0 ≤ y ∧ y ≤ x} (P₀ x) := fun {x} hx ↦ by
    dsimp only [P₀]
    split_ifs
    exact Classical.choose_spec (exists_isGreatest_ideal_interval hclosed hideal hx)
  have hP₀_zero : P₀ 0 = 0 :=
    le_antisymm (hP₀_spec le_rfl).1.2.2 (hP₀_spec le_rfl).1.2.1
  have hmemI_of_le : ∀ {a b : X}, 0 ≤ a → a ≤ b → b ∈ I → a ∈ I := fun {a b} ha hab hb ↦
    (isLatticeIdeal_iff I).mp hideal hb (abs_le_abs_of_nonneg ha hab)
  have hP₀_add : ∀ ⦃x₁ x₂ : X⦄, 0 ≤ x₁ → 0 ≤ x₂ → P₀ (x₁ + x₂) = P₀ x₁ + P₀ x₂ :=
    fun x₁ x₂ hx₁ hx₂ ↦ by
      have hg₁ := hP₀_spec hx₁
      have hg₂ := hP₀_spec hx₂
      have hg₁₂ := hP₀_spec (add_nonneg hx₁ hx₂)
      refine le_antisymm ?_ (hg₁₂.2 ⟨I.add_mem hg₁.1.1 hg₂.1.1,
        add_nonneg hg₁.1.2.1 hg₂.1.2.1, add_le_add hg₁.1.2.2 hg₂.1.2.2⟩)
      let z := P₀ (x₁ + x₂)
      let z₁ := z ⊓ x₁
      let z₂ := z - z₁
      have hz₁0 : 0 ≤ z₁ := le_inf hg₁₂.1.2.1 hx₁
      have hz₁I : z₁ ∈ I := hmemI_of_le hz₁0 inf_le_left hg₁₂.1.1
      have hz₂0 : 0 ≤ z₂ := sub_nonneg.mpr inf_le_left
      have hz₂I : z₂ ∈ I := hmemI_of_le hz₂0 (sub_le_self z hz₁0) hg₁₂.1.1
      have hz₂_le : z₂ ≤ x₂ := by
        dsimp only [z₂, z₁]
        rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
        exact sup_le hx₂ (sub_le_iff_le_add'.mpr hg₁₂.1.2.2)
      calc z = z₁ + z₂ := (add_sub_cancel z₁ z).symm
        _ ≤ P₀ x₁ + P₀ x₂ :=
          add_le_add (hg₁.2 ⟨hz₁I, hz₁0, inf_le_right⟩) (hg₂.2 ⟨hz₂I, hz₂0, hz₂_le⟩)
  have hP₀_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : X⦄, 0 ≤ x → P₀ (c • x) = c • P₀ x :=
    fun c hc x hx ↦ by
      rcases hc.eq_or_lt with rfl | hcpos
      · simp [hP₀_zero]
      · have hle : ∀ {a : ℝ}, 0 < a → ∀ {u : X}, 0 ≤ u → a • P₀ u ≤ P₀ (a • u) :=
          fun {a} ha {u} hu ↦
            (hP₀_spec (smul_nonneg ha.le hu)).2
              ⟨I.smul_mem a (hP₀_spec hu).1.1, smul_nonneg ha.le (hP₀_spec hu).1.2.1,
                smul_le_smul_of_nonneg_left (hP₀_spec hu).1.2.2 ha.le⟩
        refine le_antisymm ?_ (hle hcpos hx)
        have hinv := hle (inv_pos.mpr hcpos) (smul_nonneg hcpos.le hx)
        rw [inv_smul_smul₀ hcpos.ne'] at hinv
        calc P₀ (c • x) = c • (c⁻¹ • P₀ (c • x)) := (smul_inv_smul₀ hcpos.ne' _).symm
          _ ≤ c • P₀ x := smul_le_smul_of_nonneg_left hinv hcpos.le
  have hP₀_disj : ∀ {x : X}, 0 ≤ x → P₀ x ⊓ (x - P₀ x) = 0 := fun {x} hx ↦ by
    have hg := hP₀_spec hx
    let w := P₀ x ⊓ (x - P₀ x)
    have hw0 : 0 ≤ w := le_inf hg.1.2.1 (sub_nonneg.mpr hg.1.2.2)
    have hwI : w ∈ I := hmemI_of_le hw0 inf_le_left hg.1.1
    have hsum_le : P₀ x + w ≤ x :=
      (add_le_add_right inf_le_right (P₀ x)).trans_eq (add_sub_cancel (P₀ x) x)
    have hle : P₀ x + w ≤ P₀ x := hg.2 ⟨I.add_mem hg.1.1 hwI, add_nonneg hg.1.2.1 hw0, hsum_le⟩
    have hw_le : w ≤ 0 := by simpa using add_le_add_left hle (-P₀ x)
    exact le_antisymm hw_le hw0
  let Plin : X →ₗ[ℝ] X := extendConeLinearEndo P₀ hP₀_add hP₀_smul
  have hPlin_nonneg : ∀ {x : X}, 0 ≤ x → Plin x = P₀ x := fun {x} hx ↦ by
    change P₀ x⁺ - P₀ x⁻ = P₀ x
    rw [posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, hP₀_zero, sub_zero]
  have hPlin_abs_le : ∀ x : X, |Plin x| ≤ |x| := fun x ↦ by
    calc |P₀ x⁺ - P₀ x⁻|
        ≤ P₀ x⁺ + P₀ x⁻ := abs_sub_le_add_of_nonneg (hP₀_spec (posPart_nonneg x)).1.2.1
          (hP₀_spec (negPart_nonneg x)).1.2.1
      _ = P₀ |x| := by rw [← hP₀_add (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart]
      _ ≤ |x| := (hP₀_spec (abs_nonneg x)).1.2.2
  let P : X →L[ℝ] X := Plin.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← norm_abs_eq_norm x]
    exact HasSolidNorm.solid ((hPlin_abs_le x).trans_eq (abs_abs x).symm)
  have hP_apply : ∀ x : X, P x = P₀ x⁺ - P₀ x⁻ := fun x ↦ LinearMap.mkContinuous_apply _ _ _ x
  let Q : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P
  have hP_norm : ‖P‖ ≤ 1 := Plin.mkContinuous_norm_le zero_le_one _
  have hQ_abs_le : ∀ x : X, |Q x| ≤ |x| := fun x ↦ by
    have hQx : Q x = (x⁺ - P₀ x⁺) - (x⁻ - P₀ x⁻) := by
      rw [sub_apply, ContinuousLinearMap.id_apply, hP_apply]
      calc x - (P₀ x⁺ - P₀ x⁻)
          = (x⁺ - x⁻) - (P₀ x⁺ - P₀ x⁻) := by conv_lhs => enter [1]; rw [← posPart_sub_negPart x]
        _ = (x⁺ - P₀ x⁺) - (x⁻ - P₀ x⁻) := by abel
    have hsum : (x⁺ - P₀ x⁺) + (x⁻ - P₀ x⁻) = |x| - P₀ |x| := by
      have h1 : (x⁺ - P₀ x⁺) + (x⁻ - P₀ x⁻) = (x⁺ + x⁻) - (P₀ x⁺ + P₀ x⁻) := by abel
      rw [h1, ← hP₀_add (posPart_nonneg x) (negPart_nonneg x), posPart_add_negPart]
    rw [hQx]
    exact (abs_sub_le_add_of_nonneg (sub_nonneg.mpr (hP₀_spec (posPart_nonneg x)).1.2.2)
      (sub_nonneg.mpr (hP₀_spec (negPart_nonneg x)).1.2.2)).trans
      (hsum.trans_le (sub_le_self |x| (hP₀_spec (abs_nonneg x)).1.2.1))
  have hQ_norm : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun x ↦ by
    rw [one_mul, ← norm_abs_eq_norm x]
    exact HasSolidNorm.solid ((hQ_abs_le x).trans_eq (abs_abs x).symm)
  have hP_mem : ∀ x : X, P x ∈ I := fun x ↦ by
    rw [hP_apply]
    exact I.sub_mem (hP₀_spec (posPart_nonneg x)).1.1 (hP₀_spec (negPart_nonneg x)).1.1
  have hP_id_on_I : ∀ x ∈ I, P x = x := fun x hxI ↦ by
    have habsI : |x| ∈ I := hideal.abs_mem hxI
    have hxpI : x⁺ ∈ I :=
      hmemI_of_le (posPart_nonneg x) (sup_le (le_abs_self x) (abs_nonneg x)) habsI
    have hxnI : x⁻ ∈ I :=
      hmemI_of_le (negPart_nonneg x) (sup_le (neg_le_abs x) (abs_nonneg x)) habsI
    have hp_eq : P₀ x⁺ = x⁺ := le_antisymm (hP₀_spec (posPart_nonneg x)).1.2.2
      ((hP₀_spec (posPart_nonneg x)).2 ⟨hxpI, posPart_nonneg x, le_rfl⟩)
    have hn_eq : P₀ x⁻ = x⁻ := le_antisymm (hP₀_spec (negPart_nonneg x)).1.2.2
      ((hP₀_spec (negPart_nonneg x)).2 ⟨hxnI, negPart_nonneg x, le_rfl⟩)
    rw [hP_apply, hp_eq, hn_eq, posPart_sub_negPart]
  have hPP : P ∘L P = P := by ext x; exact hP_id_on_I (P x) (hP_mem x)
  have hQQ : Q ∘L Q = Q := by
    ext x
    change (x - P x) - P (x - P x) = x - P x
    rw [map_sub, hP_id_on_I (P x) (hP_mem x), sub_self, sub_zero]
  refine ⟨P, Q, add_sub_cancel P (ContinuousLinearMap.id ℝ X), hPP, hQQ, hP_norm, hQ_norm,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hP_mem, hP_id_on_I, fun x hx ↦ ?_⟩
  · change 0 ≤ Plin x; rw [hPlin_nonneg hx]; exact (hP₀_spec hx).1.2.1
  · change 0 ≤ x - Plin x; rw [hPlin_nonneg hx]; exact sub_nonneg.mpr (hP₀_spec hx).1.2.2
  · have hPx : P x = P₀ x := hPlin_nonneg hx
    have hQx : Q x = x - P₀ x := by simp [Q, hPx]
    rw [hPx, hQx]
    exact ⟨(hP₀_spec hx).1.2.2, sub_le_self x (hP₀_spec hx).1.2.1, hP₀_disj hx⟩

private lemma clm_eq_zero_of_isQuasiInteriorPoint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] {T : X →L[ℝ] X}
    (hT : IsPositiveOperator T) {x : X} (hx : IsQuasiInteriorPoint x) (hTx : T x = 0) :
    ∀ z : X, T z = 0 := by
  let U : Set X := ⋃ n : ℕ, Set.Icc (-(n : ℝ) • x) ((n : ℝ) • x)
  have hU_sub : U ⊆ {z : X | T z = 0} := by
    rintro z ⟨_, ⟨n, rfl⟩, hlo, hhi⟩
    have h1 : T (-(n : ℝ) • x) ≤ T z := hT.monotone hlo
    have h2 : T z ≤ T ((n : ℝ) • x) := hT.monotone hhi
    simp only [map_smul, hTx, smul_zero] at h1 h2
    exact le_antisymm h2 h1
  have hcl : closure U ⊆ {z : X | T z = 0} :=
    closure_minimal hU_sub (isClosed_eq T.continuous continuous_const)
  exact fun z ↦ hcl (hx.2 z)

/-- Let `S` be a positive `C₀`-semigroup on a real Banach lattice `X` with order-continuous norm
such that every super fixed point of `S` is a fixed point. If the kernel of `S.generator` is
spanned by a quasi-interior point `x` of the positive cone, then `S` is irreducible. -/
theorem isIrreducibleSemigroup_of_ker_generator_span_quasiInterior {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] (hOC : HasOrderContinuousNorm X)
    {S : StronglyContinuousSemigroup X} (hpos : IsPositiveSemigroup S)
    (hsuper : ∀ y : X, IsSuperFixedPoint S y → ∀ t : ℝ≥0, S t y = y)
    {x : X} (hx_qi : IsQuasiInteriorPoint x)
    (hx_ker : ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0)
    (hker_span : ∀ y : S.generator.domain, S.generator y = 0 → ∃ c : ℝ, (y : X) = c • x) :
    IsIrreducibleSemigroup S := by
  refine ⟨hpos, fun I hclosed hideal hinv ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hI_bot, hI_top⟩ := hnot
  obtain ⟨P, Q, hPQ_id, _, _, _, _, hP_pos, hQ_pos, hP_mem, hP_on_I, hcone⟩ :=
    exists_bandProjection_of_isClosed_isLatticeIdeal hOC hclosed hideal
  have hx_fix : ∀ t : ℝ≥0, S t x = x :=
    (forall_map_eq_self_iff_generator_eq_zero S x).mpr hx_ker
  obtain ⟨hPx_le, _, hdisj⟩ := hcone hx_qi.1
  have hPx_add_Qx : P x + Q x = x := by simpa using DFunLike.congr_fun hPQ_id x
  have hSPx_le : ∀ t : ℝ≥0, S t (P x) ≤ P x := fun t ↦ by
    calc S t (P x) = P (S t (P x)) := (hP_on_I _ (hinv t (P x) (hP_mem x))).symm
      _ ≤ P (S t x) := hP_pos.monotone ((hpos t).monotone hPx_le)
      _ = P x := by rw [hx_fix t]
  have hQx_super : IsSuperFixedPoint S (Q x) := by
    refine ⟨hQ_pos hx_qi.1, fun t ↦ ?_⟩
    have hsum : S t (P x) + S t (Q x) = P x + Q x := by rw [← map_add, hPx_add_Qx, hx_fix t]
    have hle := add_le_add_left (hSPx_le t) (S t (Q x))
    rw [hsum] at hle
    exact le_of_add_le_add_left hle
  have hQx_fix : ∀ t : ℝ≥0, S t (Q x) = Q x := hsuper (Q x) hQx_super
  have hPx_fix : ∀ t : ℝ≥0, S t (P x) = P x := fun t ↦ by
    rw [eq_sub_of_add_eq hPx_add_Qx, map_sub, hx_fix t, hQx_fix t]
  have hPx_ne : P x ≠ 0 := fun h0 ↦ hI_bot <| (Submodule.eq_bot_iff I).mpr fun z hz ↦ by
    rw [← hP_on_I z hz]
    exact clm_eq_zero_of_isQuasiInteriorPoint hP_pos hx_qi h0 z
  have hQx_ne : Q x ≠ 0 := fun h0 ↦ hI_top <| Submodule.eq_top_iff'.mpr fun z ↦ by
    have hQz : Q z = 0 := clm_eq_zero_of_isQuasiInteriorPoint hQ_pos hx_qi h0 z
    have hsum : P z + Q z = z := by simpa using DFunLike.congr_fun hPQ_id z
    rw [hQz, add_zero] at hsum
    exact hsum ▸ hP_mem z
  obtain ⟨hPx_dom, hPx_gen⟩ := (forall_map_eq_self_iff_generator_eq_zero S (P x)).mp hPx_fix
  obtain ⟨hQx_dom, hQx_gen⟩ := (forall_map_eq_self_iff_generator_eq_zero S (Q x)).mp hQx_fix
  obtain ⟨c₁, hc₁⟩ := hker_span ⟨P x, hPx_dom⟩ hPx_gen
  obtain ⟨c₂, hc₂⟩ := hker_span ⟨Q x, hQx_dom⟩ hQx_gen
  change P x = c₁ • x at hc₁
  change Q x = c₂ • x at hc₂
  have hscalar_pos : ∀ {d : ℝ} {v : X}, 0 ≤ v → v ≠ 0 → v = d • x → 0 < d :=
    fun {d v} hv0 hvne hvd ↦ by
      by_contra hle
      push Not at hle
      have hnonpos : d • x ≤ 0 := by
        simpa [neg_smul] using neg_nonpos.mpr (smul_nonneg (neg_nonneg.mpr hle) hx_qi.1)
      exact hvne (le_antisymm (hvd ▸ hnonpos) hv0)
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min (hscalar_pos (hP_pos hx_qi.1) hPx_ne hc₁)
    (hscalar_pos (hQ_pos hx_qi.1) hQx_ne hc₂)
  have hcx_le_Px : c • x ≤ P x := hc₁ ▸ smul_mono_left_of_nonneg (min_le_left c₁ c₂) hx_qi.1
  have hcx_le_Qx : c • x ≤ Q x := hc₂ ▸ smul_mono_left_of_nonneg (min_le_right c₁ c₂) hx_qi.1
  have hcx_zero : c • x = 0 :=
    le_antisymm ((le_inf hcx_le_Px hcx_le_Qx).trans_eq hdisj) (smul_nonneg hc_pos.le hx_qi.1)
  have hx_zero : x = 0 := by rw [← inv_smul_smul₀ hc_pos.ne' x, hcx_zero, smul_zero]
  exact hPx_ne (by rw [hc₁, hx_zero, smul_zero])

/-- Specialization of `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior` to positive
contractive `C₀`-semigroups on an `AL`-space `X`. -/
theorem isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [HasALNorm X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hpos : IsPositiveSemigroup S)
    (hcontr : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    {x : X} (hx_qi : IsQuasiInteriorPoint x)
    (hx_ker : ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0)
    (hker_span : ∀ y : S.generator.domain, S.generator y = 0 → ∃ c : ℝ, (y : X) = c • x) :
    IsIrreducibleSemigroup S :=
  isIrreducibleSemigroup_of_ker_generator_span_quasiInterior
    hasOrderContinuousNorm_of_hasALNorm hpos
    (fun _ hy ↦ eq_of_isSuperFixedPoint_of_norm_le_one_hasALNorm hcontr hy)
    hx_qi hx_ker hker_span

/-- Specialization of `isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm` to
stochastic `C₀`-semigroups on an `AL`-space `X`. -/
theorem isIrreducibleSemigroup_of_isStochasticSemigroup_ker_span {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [HasALNorm X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hstoch : IsStochasticSemigroup S)
    {x : X} (hx_qi : IsQuasiInteriorPoint x)
    (hx_ker : ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0)
    (hker_span : ∀ y : S.generator.domain, S.generator y = 0 → ∃ c : ℝ, (y : X) = c • x) :
    IsIrreducibleSemigroup S :=
  isIrreducibleSemigroup_of_ker_generator_span_quasiInterior_hasALNorm
    hstoch.isPositiveSemigroup (fun t ↦ (hstoch t).norm_le_one) hx_qi hx_ker hker_span

end BandProjectionAndIrreducibility

/-! ### Section 3: Atoms in `L^p(Ω, μ)` and Rank-One Compact Domination -/

section AtomDominationLp

private lemma isCompactOperator_smulRight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : StrongDual ℝ X) (a : X) : IsCompactOperator (φ.smulRight a) := by
  have heq : (φ.smulRight a : X → X) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) ∘ φ := by
    ext x; simp [ContinuousLinearMap.smulRight_apply]
  rw [heq]
  exact (isCompactOperator_of_locallyCompactSpace_dom φ).clm_comp
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a)

private lemma exists_pos_time_one_half_lt_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X) (ψ₀ : StrongDual ℝ X) {a : X}
    (hψ₀_a : ψ₀ a = 1) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃s : ℝ≥0⦄, s ≤ δ → (1 / 2 : ℝ) < ψ₀ (S s a) := by
  have hcont : Tendsto (fun s : ℝ≥0 ↦ ψ₀ (S s a)) (𝓝 0) (𝓝 1) :=
    hψ₀_a ▸ (ψ₀.continuous.tendsto a).comp (S.continuousAt_zero_tendsto a)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (hcont (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let δ : ℝ≥0 := ⟨r / 2, by positivity⟩
  refine ⟨δ, Subtype.mk_lt_mk.mpr (half_pos hr_pos), fun s hs ↦ hr_ball ?_⟩
  rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
  exact (NNReal.coe_le_coe.mpr hs).trans_lt (half_lt_self hr_pos)

private lemma apply_atom_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ω : Ω}
    (hω_pos : 0 < μ {ω}) {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) : P ω := by
  by_contra hnot
  have hle : μ {ω} ≤ μ {x | ¬ P x} := measure_mono (singleton_subset_iff.mpr hnot)
  exact hω_pos.not_ge (hle.trans_eq hP)

/-- Every measurable atom `ω` (`0 < μ {ω}`) of a σ-finite measure space `(Ω, μ)` induces an
indicator vector `a : Lp ℝ p μ` (`1 ≤ p < ∞`) and a positive continuous linear evaluation
functional `ψ₀ : StrongDual ℝ (Lp ℝ p μ)` satisfying `0 ≤ a`, `a ≠ 0`, `ψ₀ a = 1`, and rank-one
order domination `ψ₀ f • a ≤ f` for every `0 ≤ f`. -/
theorem exists_atom_functional_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ω : Ω} (hω_meas : MeasurableSet ({ω} : Set Ω)) (hω_pos : 0 < μ {ω}) :
    ∃ (a : Lp ℝ p μ) (ψ₀ : StrongDual ℝ (Lp ℝ p μ)),
      0 ≤ a ∧ a ≠ 0 ∧
      (∀ ⦃f : Lp ℝ p μ⦄, 0 ≤ f → 0 ≤ ψ₀ f) ∧
      ψ₀ a = 1 ∧
      (∀ ⦃f : Lp ℝ p μ⦄, 0 ≤ f → ψ₀ f • a ≤ f) := by
  have hω_lt_top : μ {ω} < ∞ :=
    (measure_mono (singleton_subset_iff.mpr (mem_spanningSetsIndex μ ω))).trans_lt
      (measure_spanningSets_lt_top μ (spanningSetsIndex μ ω))
  have hω_ne_top : μ {ω} ≠ ∞ := hω_lt_top.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let a : Lp ℝ p μ := indicatorConstLp p hω_meas hω_ne_top (1 : ℝ)
  have ha_coe : (a : Ω → ℝ) =ᵐ[μ] ({ω} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have ha_nonneg : 0 ≤ a := by
    rw [← Lp.coeFn_nonneg a]
    filter_upwards [ha_coe] with x hx
    change 0 ≤ (a : Ω → ℝ) x
    rw [hx]
    by_cases hxω : x ∈ ({ω} : Set Ω) <;> simp [hxω]
  have ha_norm_pos : 0 < ‖a‖ := by
    have ha_norm_eq : ‖a‖ = μ.real {ω} ^ (1 / p.toReal) := by
      simpa [a] using norm_indicatorConstLp (s := {ω}) (hs := hω_meas) (hμs := hω_ne_top)
        (c := (1 : ℝ)) hp0 hp
    rw [ha_norm_eq]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hω_pos.ne' hω_ne_top) _
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_norm_pos
  let ψ_lin : Lp ℝ p μ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (f : Ω → ℝ) ω
      map_add' := fun f g ↦ apply_atom_of_ae hω_pos (Lp.coeFn_add f g)
      map_smul' := fun c f ↦ apply_atom_of_ae hω_pos (Lp.coeFn_smul c f) }
  have habs_smul_le : ∀ f : Lp ℝ p μ, |ψ_lin f| • a ≤ |f| := fun f ↦ by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_smul |ψ_lin f| a, ha_coe, Lp.coeFn_abs f] with x hsm ha habs
    change ((|ψ_lin f| • a : Lp ℝ p μ) : Ω → ℝ) x ≤ ((|f| : Lp ℝ p μ) : Ω → ℝ) x
    rw [hsm, Pi.smul_apply, ha, habs, smul_eq_mul]
    by_cases hxω : x = ω
    · subst hxω; simp [ψ_lin]
    · simp [hxω]
  let ψ₀ : StrongDual ℝ (Lp ℝ p μ) := ψ_lin.mkContinuous ‖a‖⁻¹ fun f ↦ by
    have hle : ‖|ψ_lin f| • a‖ ≤ ‖|f|‖ :=
      norm_le_norm_of_nonneg_of_le (smul_nonneg (abs_nonneg _) ha_nonneg) (habs_smul_le f)
    rw [norm_smul, Real.norm_eq_abs, abs_abs, norm_abs_eq_norm] at hle
    rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ ha_norm_pos]
    exact hle
  refine ⟨a, ψ₀, ha_nonneg, ha_ne, fun f hf ↦ ?_, ?_, fun f hf ↦ ?_⟩
  · exact apply_atom_of_ae hω_pos ((Lp.coeFn_nonneg f).mpr hf)
  · change (a : Ω → ℝ) ω = 1
    simpa using apply_atom_of_ae hω_pos ha_coe
  · rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_smul (ψ₀ f) a, ha_coe, (Lp.coeFn_nonneg f).mpr hf] with x hsm ha hfx
    change ((ψ₀ f • a : Lp ℝ p μ) : Ω → ℝ) x ≤ (f : Ω → ℝ) x
    change 0 ≤ (f : Ω → ℝ) x at hfx
    rw [hsm, Pi.smul_apply, ha, smul_eq_mul]
    by_cases hxω : x = ω
    · subst hxω
      change (f : Ω → ℝ) x * ({x} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) x ≤ (f : Ω → ℝ) x
      simp
    · simpa [hxω] using hfx

private lemma ker_atom_functional_isLatticeIdeal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {a : X} (ha_nonneg : 0 ≤ a) {ψ₀ : StrongDual ℝ X}
    (hψ₀_pos : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ ψ₀ x) (hψ₀_a : ψ₀ a = 1)
    (hdom : ∀ ⦃x : X⦄, 0 ≤ x → ψ₀ x • a ≤ x) :
    IsLatticeIdeal (LinearMap.ker ψ₀.toLinearMap) := by
  rw [isLatticeIdeal_iff]
  intro x y hy hxy
  change ψ₀ y = 0 at hy
  change ψ₀ x = 0
  have hmono := IsPositiveOperator.monotone hψ₀_pos
  let c : ℝ := min (ψ₀ y⁺) (ψ₀ y⁻)
  have hc0 : 0 ≤ c := le_min (hψ₀_pos (posPart_nonneg y)) (hψ₀_pos (negPart_nonneg y))
  have hca_le_pos : c • a ≤ y⁺ :=
    (smul_mono_left_of_nonneg (min_le_left _ _) ha_nonneg).trans (hdom (posPart_nonneg y))
  have hca_le_neg : c • a ≤ y⁻ :=
    (smul_mono_left_of_nonneg (min_le_right _ _) ha_nonneg).trans (hdom (negPart_nonneg y))
  have hca_le_zero : c • a ≤ 0 :=
    (le_inf hca_le_pos hca_le_neg).trans_eq (posPart_inf_negPart_eq_zero y)
  have hc_nonpos : c ≤ 0 := by simpa [hψ₀_a] using hmono hca_le_zero
  have hc_eq : c = 0 := le_antisymm hc_nonpos hc0
  have heq_parts : ψ₀ y⁺ = ψ₀ y⁻ := by
    have hsub : ψ₀ y⁺ - ψ₀ y⁻ = 0 := by rw [← map_sub, posPart_sub_negPart, hy]
    linarith
  have hpos0 : ψ₀ y⁺ = 0 := by simpa [c, heq_parts] using hc_eq
  have habs_y : ψ₀ |y| = 0 := by rw [← posPart_add_negPart y, map_add, ← heq_parts, hpos0, add_zero]
  have habs_x : ψ₀ |x| = 0 := le_antisymm ((hmono hxy).trans_eq habs_y) (hψ₀_pos (abs_nonneg x))
  have hle1 : ψ₀ x ≤ ψ₀ |x| := hmono (le_abs_self x)
  have hle2 : -ψ₀ x ≤ ψ₀ |x| := by rw [← map_neg]; exact hmono (neg_le_abs x)
  linarith

/-- On a σ-finite measure space `(Ω, μ)` possessing a measurable atom `ω` (`0 < μ {ω}`), every
positive irreducible `C₀`-semigroup `S` on `Lp ℝ p μ` (`1 ≤ p < ∞`) dominates a nonzero positive
compact operator `K` at some strictly positive time `t₀ > 0`. -/
theorem exists_compactOperator_le_of_isIrreducibleSemigroup_atom
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : StronglyContinuousSemigroup (Lp ℝ p μ)} (hirr : IsIrreducibleSemigroup S)
    {ω : Ω} (hω_meas : MeasurableSet ({ω} : Set Ω)) (hω_pos : 0 < μ {ω}) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∃ K : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      IsCompactOperator K ∧ K ≠ 0 ∧ IsPositiveOperator K ∧
        ∀ ⦃f : Lp ℝ p μ⦄, 0 ≤ f → K f ≤ S t₀ f := by
  obtain ⟨a, ψ₀, ha_nonneg, ha_ne, hψ₀_pos, hψ₀_a, hdom⟩ :=
    exists_atom_functional_lp (p := p) hp hω_meas hω_pos
  let P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := ψ₀.smulRight a
  have hP_compact : IsCompactOperator P := isCompactOperator_smulRight ψ₀ a
  have hP_pos : IsPositiveOperator P := fun f hf ↦ smul_nonneg (hψ₀_pos hf) ha_nonneg
  by_cases hdim1 : ∀ g : Lp ℝ p μ, ∃ c : ℝ, g = c • a
  · obtain ⟨t₀, ht₀_pos, ht₀_apply⟩ := exists_pos_time_one_half_lt_apply S ψ₀ hψ₀_a
    have hψ_pos_t₀ : (1 / 2 : ℝ) < ψ₀ (S t₀ a) := ht₀_apply le_rfl
    let K : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := P ∘L S t₀
    refine ⟨t₀, ht₀_pos, K, hP_compact.comp_clm (S t₀), ?_, hP_pos.comp (hirr.1 t₀),
      fun f hf ↦ hdom (hirr.1 t₀ hf)⟩
    intro hK0
    have hKa : K a = 0 := by simp [hK0]
    change ψ₀ (S t₀ a) • a = 0 at hKa
    rcases smul_eq_zero.mp hKa with hψ0 | ha0
    · linarith
    · exact ha_ne ha0
  · push Not at hdim1
    obtain ⟨g, hg⟩ := hdim1
    let Bperp : Submodule ℝ (Lp ℝ p μ) := LinearMap.ker ψ₀.toLinearMap
    have hB_closed : IsClosed (Bperp : Set (Lp ℝ p μ)) :=
      isClosed_eq ψ₀.continuous continuous_const
    have hB_ideal : IsLatticeIdeal Bperp :=
      ker_atom_functional_isLatticeIdeal ha_nonneg hψ₀_pos hψ₀_a hdom
    have hB_ne_bot : Bperp ≠ ⊥ := fun hbot ↦ by
      have hmem : g - ψ₀ g • a ∈ Bperp := by
        change ψ₀ (g - ψ₀ g • a) = 0
        rw [map_sub, map_smul, hψ₀_a, smul_eq_mul, mul_one, sub_self]
      rw [hbot, Submodule.mem_bot] at hmem
      exact hg (ψ₀ g) (sub_eq_zero.mp hmem)
    have hB_ne_top : Bperp ≠ ⊤ := fun htop ↦ by
      have hmem : a ∈ Bperp := by rw [htop]; trivial
      exact one_ne_zero (hψ₀_a.symm.trans hmem)
    have hnot_inv : ¬ ∀ (t : ℝ≥0) (x : Lp ℝ p μ), x ∈ Bperp → S t x ∈ Bperp := fun hinv ↦
      (hirr.2 Bperp hB_closed hB_ideal hinv).elim hB_ne_bot hB_ne_top
    push Not at hnot_inv
    obtain ⟨t₀, x, hxB, hSx_not⟩ := hnot_inv
    have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.mpr fun ht0 ↦
      hSx_not (by rw [ht0, S.map_zero_apply]; exact hxB)
    let K : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := P ∘L S t₀
    refine ⟨t₀, ht₀_pos, K, hP_compact.comp_clm (S t₀), ?_, hP_pos.comp (hirr.1 t₀),
      fun f hf ↦ hdom (hirr.1 t₀ hf)⟩
    intro hK0
    have hKx : K x = 0 := by simp [hK0]
    change ψ₀ (S t₀ x) • a = 0 at hKx
    exact (smul_eq_zero.mp hKx).elim hSx_not ha_ne

end AtomDominationLp

/-! ### Section 4: Strong Convergence to Equilibrium on `AL`-Spaces under Atom Domination -/

section StrongConvergenceAL

private lemma abs_smul_le {X : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [PosSMulMono ℝ X] (c : ℝ) (x : X) : |c • x| ≤ |c| • |x| := by
  have h1 : ∀ d : ℝ, d • x ≤ |d| • |x| := fun d ↦ by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]; exact smul_le_smul_of_nonneg_left (le_abs_self x) hd
    · rw [show d • x = (-d) • (-x) by simp, abs_of_nonpos hd]
      exact smul_le_smul_of_nonneg_left (neg_le_abs x) (neg_nonneg.mpr hd)
  exact sup_le (h1 c) (by rw [← neg_smul, ← abs_neg c]; exact h1 (-c))

private lemma abs_map_le_map_abs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] {T : X →L[ℝ] X} (hT : IsPositiveOperator T) (x : X) :
    |T x| ≤ T |x| :=
  sup_le (hT.monotone (le_abs_self x)) (map_neg T x ▸ hT.monotone (neg_le_abs x))

private lemma realOperator_nat_mul_eq_nsmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (k : ℕ) (δ : ℝ≥0) :
    S.realOperator ((k : ℝ) * (δ : ℝ)) = S (k • δ) := by
  rw [S.realOperator_def]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_nsmul, nsmul_eq_mul]

/-- Strong convergence to equilibrium on an `AL`-space under rank-one atom domination: if `S` is
an irreducible stochastic `C₀`-semigroup on a complete real Banach lattice `X` with `HasALNorm`,
`fStar` is a unit-norm quasi-interior fixed point of `S`, and `P = ψ₀.smulRight a` (`0 ≤ a`,
`ψ₀ ≥ 0`, `ψ₀ a = 1`) satisfies `ψ₀ x • a ≤ x` for all `x ≥ 0`, then `S.realOperator t y` converges
in norm as `t → ∞` to `NormedSpace.alNormFunctional y • fStar` for every `y : X`. -/
theorem tendsto_strong_of_isIrreducible_of_atomProj_hasALNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [HasALNorm X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X}
    (hstoch : IsStochasticSemigroup S) (hirr : IsIrreducibleSemigroup S)
    {fStar : X} (hfStar_qi : IsQuasiInteriorPoint fStar) (hfStar_norm : ‖fStar‖ = 1)
    (hfStar_fix : ∀ t : ℝ≥0, S t fStar = fStar)
    {a : X} {ψ₀ : StrongDual ℝ X} (ha_nonneg : 0 ≤ a)
    (hψ₀_pos : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ ψ₀ x) (hψ₀_a : ψ₀ a = 1)
    (hdom : ∀ ⦃x : X⦄, 0 ≤ x → ψ₀ x • a ≤ x) :
    ∀ y : X,
      Tendsto (fun t : ℝ ↦ S.realOperator t y) atTop
        (𝓝 (NormedSpace.alNormFunctional y • fStar)) := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by simpa [h0] using hψ₀_a.symm
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hposS : IsPositiveSemigroup S := hstoch.isPositiveSemigroup
  have hcontr : ∀ t : ℝ≥0, ‖S t‖ ≤ 1 := fun t ↦ (hstoch t).norm_le_one
  have hψ₀_mono : Monotone ψ₀ := IsPositiveOperator.monotone hψ₀_pos
  have hal_inv : ∀ (t : ℝ≥0) (x : X),
      NormedSpace.alNormFunctional (S t x) = NormedSpace.alNormFunctional x := fun t x ↦
    DFunLike.congr_fun ((isStochasticOperator_iff_alNormFunctional (S t)).mp (hstoch t)).2 x
  let P : X →L[ℝ] X := ψ₀.smulRight a
  have hP_compact : IsCompactOperator P := isCompactOperator_smulRight ψ₀ a
  have hP_pos : IsPositiveOperator P := fun x hx ↦ smul_nonneg (hψ₀_pos hx) ha_nonneg
  -- Step 1: The null-orbit lattice ideal `J` vanishes by irreducibility.
  let J : Submodule ℝ X :=
    { carrier := {y : X | ∀ t : ℝ≥0, ψ₀ (S t |y|) = 0}
      zero_mem' := fun t ↦ by simp
      add_mem' := fun {x y} hx hy t ↦ le_antisymm
        ((hψ₀_mono ((hposS t).monotone (abs_add_le x y))).trans_eq
          (by rw [map_add, map_add, hx t, hy t, add_zero]))
        (hψ₀_pos (hposS t (abs_nonneg _)))
      smul_mem' := fun c x hx t ↦ le_antisymm
        ((hψ₀_mono ((hposS t).monotone (abs_smul_le c x))).trans_eq
          (by rw [map_smul, map_smul, smul_eq_mul, hx t, mul_zero]))
        (hψ₀_pos (hposS t (abs_nonneg _))) }
  have hJ_closed : IsClosed (J : Set X) := by
    have heq : (J : Set X) = ⋂ t : ℝ≥0, (fun y : X ↦ ψ₀ (S t |y|)) ⁻¹' {(0 : ℝ)} := by
      ext y; simp [J]
    exact heq ▸ isClosed_iInter fun t ↦ isClosed_singleton.preimage <|
      ψ₀.continuous.comp ((S t).continuous.comp (continuous_id.sup continuous_neg))
  have hJ_ideal : IsLatticeIdeal J := (isLatticeIdeal_iff J).mpr fun x y hy hxy t ↦
    le_antisymm ((hψ₀_mono ((hposS t).monotone hxy)).trans_eq (hy t))
      (hψ₀_pos (hposS t (abs_nonneg x)))
  have hJ_inv : ∀ (s : ℝ≥0) (y : X), y ∈ J → S s y ∈ J := fun s y hy t ↦ le_antisymm
    ((hψ₀_mono ((hposS t).monotone (abs_map_le_map_abs (hposS s) y))).trans_eq
      (by rw [← S.map_add_apply, hy (t + s)]))
    (hψ₀_pos (hposS t (abs_nonneg _)))
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    have h0 : ψ₀ (S 0 |a|) = 0 := (htop ▸ trivial : a ∈ J) 0
    rw [abs_of_nonneg ha_nonneg, S.map_zero_apply, hψ₀_a] at h0
    exact one_ne_zero h0
  have hJ_bot : J = ⊥ := (hirr.2 J hJ_closed hJ_ideal hJ_inv).resolve_right hJ_ne_top
  have hstep1 : ∀ {u : X}, 0 ≤ u → u ≠ 0 → ∃ t : ℝ≥0, 0 < ψ₀ (S t u) := fun {u} hu0 hune ↦ by
    have hu_not_J : ¬ ∀ t : ℝ≥0, ψ₀ (S t |u|) = 0 := fun huJ ↦
      hune ((Submodule.mem_bot ℝ).mp (hJ_bot ▸ huJ))
    push Not at hu_not_J
    obtain ⟨t, ht⟩ := hu_not_J
    rw [abs_of_nonneg hu0] at ht
    exact ⟨t, (hψ₀_pos (hposS t hu0)).lt_of_ne' ht⟩
  -- Step 2: Uniform short-time atom persistence on `[0, δ]` and at all times `t ≥ 0`.
  obtain ⟨δ, hδ_pos, hδ_apply⟩ := exists_pos_time_one_half_lt_apply S ψ₀ hψ₀_a
  have hδ_real : 0 < (δ : ℝ) := hδ_pos
  have hSsa_ge : ∀ {s : ℝ≥0}, s ≤ δ → (1 / 2 : ℝ) • a ≤ S s a := fun {s} hs ↦
    (smul_mono_left_of_nonneg (hδ_apply hs).le ha_nonneg).trans (hdom (hposS s ha_nonneg))
  have hstep2a : ∀ {s : ℝ≥0}, s ≤ δ → ∀ {x : X}, 0 ≤ x → ((1 / 2 : ℝ) • P) x ≤ S s x :=
    fun {s} hs {x} hx ↦ by
      change (1 / 2 : ℝ) • (ψ₀ x • a) ≤ S s x
      rw [smul_comm]
      exact (smul_le_smul_of_nonneg_left (hSsa_ge hs) (hψ₀_pos hx)).trans
        ((map_smul (S s) _ _).symm.trans_le ((hposS s).monotone (hdom hx)))
  have hS_nsmul_a : ∀ m : ℕ, ((1 / 2 : ℝ) ^ m) • a ≤ S (m • δ) a := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul', S.map_add_apply, pow_succ', mul_comm, mul_smul]
      exact (smul_le_smul_of_nonneg_left (hSsa_ge le_rfl) (by positivity)).trans
        ((map_smul (S δ) _ _).symm.trans_le ((hposS δ).monotone ih))
  have hstep2b : ∀ t : ℝ≥0, ∃ β : ℝ, 0 < β ∧ β • a ≤ S t a := fun t ↦ by
    let m : ℕ := ⌊(t : ℝ) / (δ : ℝ)⌋₊
    have hm_le : m • δ ≤ t := by
      rw [← NNReal.coe_le_coe, NNReal.coe_nsmul, nsmul_eq_mul]
      exact (le_div_iff₀ hδ_real).mp (Nat.floor_le (by positivity))
    let r : ℝ≥0 := t - m • δ
    have hr_le : r ≤ δ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hm_le, NNReal.coe_nsmul, nsmul_eq_mul]
      linarith [(div_lt_iff₀ hδ_real).mp (Nat.lt_floor_add_one ((t : ℝ) / (δ : ℝ)))]
    refine ⟨(1 / 2 : ℝ) ^ (m + 1), by positivity, ?_⟩
    rw [show t = r + m • δ from (tsub_add_cancel_of_le hm_le).symm, S.map_add_apply,
      pow_succ', mul_comm, mul_smul]
    exact (smul_le_smul_of_nonneg_left (hSsa_ge hr_le) (by positivity)).trans
      ((map_smul (S r) _ _).symm.trans_le ((hposS r).monotone (hS_nsmul_a m)))
  -- Step 3: Strict norm cancellation on nonzero balanced vectors (`alNormFunctional z = 0`).
  have hstep3 : ∀ {z : X}, z ≠ 0 → NormedSpace.alNormFunctional z = 0 →
      ∃ kStar : ℕ, ‖S (kStar • δ) z‖ < ‖z‖ := fun {z} hzne hzal ↦ by
    have hnorm_split : ‖z‖ = ‖z⁺‖ + ‖z⁻‖ := by
      rw [← norm_abs_eq_norm z, ← posPart_add_negPart z,
        norm_add_eq_add_of_nonneg (posPart_nonneg z) (negPart_nonneg z)]
    have heq_pn : ‖z⁺‖ = ‖z⁻‖ := by rw [NormedSpace.alNormFunctional_apply] at hzal; linarith
    have hzp_pos : 0 < ‖z⁺‖ := by linarith [norm_pos_iff.mpr hzne]
    obtain ⟨t₁, ht₁⟩ := hstep1 (posPart_nonneg z) (norm_pos_iff.mp hzp_pos)
    obtain ⟨t₂, ht₂⟩ := hstep1 (negPart_nonneg z) (norm_pos_iff.mp (heq_pn ▸ hzp_pos))
    let tStar : ℝ≥0 := max t₁ t₂
    have hpropagate : ∀ {u : X} {s : ℝ≥0}, 0 ≤ u → s ≤ tStar → 0 < ψ₀ (S s u) →
        ∃ γ : ℝ, 0 < γ ∧ γ • a ≤ S tStar u := fun {u s} hu0 hs hψs ↦ by
      obtain ⟨β, hβ_pos, hβ⟩ := hstep2b (tStar - s)
      refine ⟨ψ₀ (S s u) * β, mul_pos hψs hβ_pos, ?_⟩
      rw [show tStar = (tStar - s) + s from (tsub_add_cancel_of_le hs).symm,
        S.map_add_apply, mul_smul]
      exact (smul_le_smul_of_nonneg_left hβ hψs.le).trans
        ((map_smul _ _ _).symm.trans_le ((hposS _).monotone (hdom (hposS s hu0))))
    obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := hpropagate (posPart_nonneg z) (le_max_left t₁ t₂) ht₁
    obtain ⟨γ₂, hγ₂_pos, hγ₂⟩ := hpropagate (negPart_nonneg z) (le_max_right t₁ t₂) ht₂
    let α : ℝ := min γ₁ γ₂
    have hα_pos : 0 < α := lt_min hγ₁_pos hγ₂_pos
    have hnorm_sub_atom : ∀ {u : X}, 0 ≤ u → α • a ≤ S tStar u →
        ‖S tStar u - α • a‖ = ‖u‖ - α * ‖a‖ := fun {u} hu0 hle ↦ by
      have h1 := norm_add_eq_add_of_nonneg (smul_nonneg hα_pos.le ha_nonneg) (sub_nonneg.mpr hle)
      rw [add_sub_cancel, (hstoch tStar).2 hu0, norm_smul, Real.norm_of_nonneg hα_pos.le] at h1
      linarith
    have hnorm_p := hnorm_sub_atom (posPart_nonneg z)
      ((smul_mono_left_of_nonneg (min_le_left _ _) ha_nonneg).trans hγ₁)
    have hnorm_n := hnorm_sub_atom (negPart_nonneg z)
      ((smul_mono_left_of_nonneg (min_le_right _ _) ha_nonneg).trans hγ₂)
    have hStStar_lt : ‖S tStar z‖ < ‖z‖ := by
      have hrew : S tStar z = (S tStar z⁺ - α • a) - (S tStar z⁻ - α • a) := by
        conv_lhs => rw [← posPart_sub_negPart z, map_sub]
        abel
      calc ‖S tStar z‖
          ≤ ‖S tStar z⁺ - α • a‖ + ‖S tStar z⁻ - α • a‖ := hrew ▸ norm_sub_le _ _
        _ = ‖z‖ - 2 * (α * ‖a‖) := by rw [hnorm_p, hnorm_n, hnorm_split]; ring
        _ < ‖z‖ := by nlinarith [mul_pos hα_pos ha_norm_pos]
    let kStar : ℕ := ⌊(tStar : ℝ) / (δ : ℝ)⌋₊ + 1
    have htStar_le : tStar ≤ kStar • δ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_nsmul, nsmul_eq_mul]
      dsimp [kStar]
      push_cast
      exact ((div_lt_iff₀ hδ_real).mp (Nat.lt_floor_add_one _)).le
    refine ⟨kStar, ?_⟩
    rw [show kStar • δ = (kStar • δ - tStar) + tStar from (tsub_add_cancel_of_le htStar_le).symm,
      S.map_add_apply]
    exact (((S _).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hcontr _))).trans_lt hStStar_lt
  -- Step 4: Remainder powers `(R ^ m) fStar` converge in norm to `0`.
  let R : X →L[ℝ] X := S δ - (1 / 2 : ℝ) • P
  have hR_pos : IsPositiveOperator R := fun x hx ↦ sub_nonneg.mpr (hstep2a le_rfl hx)
  have hRfStar_le : R fStar ≤ fStar :=
    (sub_le_self (S δ fStar) (smul_nonneg (by norm_num) (hP_pos hfStar_qi.1))).trans_eq
      (hfStar_fix δ)
  have hRm_nonneg : ∀ m : ℕ, 0 ≤ (R ^ m) fStar := fun m ↦ hR_pos.pow m hfStar_qi.1
  have hRm_anti : Antitone (fun m : ℕ ↦ (R ^ m) fStar) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [pow_succ, mul_apply_eq_comp]
      exact (hR_pos.pow m).monotone hRfStar_le
  have : HasOrderContinuousNorm X := hasOrderContinuousNorm_of_hasALNorm
  obtain ⟨uLim, huLim⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm
    (x := fun m : ℕ ↦ fStar - (R ^ m) fStar)
    (fun m₁ m₂ hm ↦ sub_le_sub_left (hRm_anti hm) fStar)
    ⟨fStar, by rintro _ ⟨m, rfl⟩; exact sub_le_self fStar (hRm_nonneg m)⟩
  let wStar : X := fStar - uLim
  have hwStar_lim : Tendsto (fun m : ℕ ↦ (R ^ m) fStar) atTop (𝓝 wStar) := by
    simpa [wStar, sub_sub_cancel] using (tendsto_const_nhds (x := fStar)).sub huLim
  have hwStar_nonneg : 0 ≤ wStar := ge_of_tendsto' hwStar_lim hRm_nonneg
  have hRwStar : R wStar = wStar := by
    have h1 : Tendsto (fun m : ℕ ↦ (R ^ (m + 1)) fStar) atTop (𝓝 wStar) :=
      hwStar_lim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ R ((R ^ m) fStar)) atTop (𝓝 (R wStar)) :=
      (R.continuous.tendsto wStar).comp hwStar_lim
    have heq : (fun m : ℕ ↦ (R ^ (m + 1)) fStar) = fun m : ℕ ↦ R ((R ^ m) fStar) := by
      ext m; rw [pow_succ', mul_apply_eq_comp]
    rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).symm
  have hSδ_wStar_decomp : S δ wStar = wStar + (1 / 2 : ℝ) • P wStar := by
    calc S δ wStar = R wStar + (1 / 2 : ℝ) • P wStar := by simp [R]
      _ = wStar + (1 / 2 : ℝ) • P wStar := by rw [hRwStar]
  have hPwStar_zero : P wStar = 0 := by
    have h1 := norm_add_eq_add_of_nonneg hwStar_nonneg
      (smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hP_pos hwStar_nonneg))
    rw [← hSδ_wStar_decomp, (hstoch δ).2 hwStar_nonneg] at h1
    have hsm0 : (1 / 2 : ℝ) • P wStar = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    exact (smul_eq_zero.mp hsm0).resolve_left (by norm_num)
  have hψ₀_wStar : ψ₀ wStar = 0 :=
    (smul_eq_zero.mp (hPwStar_zero : ψ₀ wStar • a = 0)).resolve_right ha_ne
  have hSδ_wStar : S δ wStar = wStar := by rw [hSδ_wStar_decomp, hPwStar_zero, smul_zero, add_zero]
  have hS_nsmul_wStar : ∀ m : ℕ, S (m • δ) wStar = wStar := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul', S.map_add_apply, ih, hSδ_wStar]
  have hwStar_mem_J : wStar ∈ J := fun t ↦ by
    rw [abs_of_nonneg hwStar_nonneg]
    let m : ℕ := ⌊(t : ℝ) / (δ : ℝ)⌋₊
    have hm_real : (m : ℝ) * (δ : ℝ) ≤ (t : ℝ) :=
      (le_div_iff₀ hδ_real).mp (Nat.floor_le (by positivity))
    have ht_le : t ≤ (m + 1) • δ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_nsmul, nsmul_eq_mul]
      push_cast
      exact ((div_lt_iff₀ hδ_real).mp (Nat.lt_floor_add_one _)).le
    let s : ℝ≥0 := (m + 1) • δ - t
    have hs_le : s ≤ δ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub ht_le, NNReal.coe_nsmul, nsmul_eq_mul]
      push_cast; linarith
    have hle_wStar : ((1 / 2 : ℝ) • P) (S t wStar) ≤ wStar := by
      calc ((1 / 2 : ℝ) • P) (S t wStar)
          ≤ S s (S t wStar) := hstep2a hs_le (hposS t hwStar_nonneg)
        _ = S ((m + 1) • δ) wStar := by rw [← S.map_add_apply, tsub_add_cancel_of_le ht_le]
        _ = wStar := hS_nsmul_wStar (m + 1)
    have hψ_le : (1 / 2 : ℝ) * ψ₀ (S t wStar) ≤ 0 := by
      simpa [P, ContinuousLinearMap.smulRight_apply, hψ₀_a, hψ₀_wStar, mul_assoc] using
        hψ₀_mono hle_wStar
    exact le_antisymm (by linarith) (hψ₀_pos (hposS t hwStar_nonneg))
  have hwStar_zero : wStar = 0 := (Submodule.mem_bot ℝ).mp (hJ_bot ▸ hwStar_mem_J)
  have hRm_norm_zero : Tendsto (fun m : ℕ ↦ ‖(R ^ m) fStar‖) atTop (𝓝 0) := by
    simpa [hwStar_zero] using hwStar_lim.norm
  -- Step 5: Compactness of `(S δ) ^ M - R ^ M` and relative compactness of dominated orbits.
  have hKM_compact : ∀ M : ℕ, IsCompactOperator ((S δ) ^ M - R ^ M) := fun M ↦ by
    induction M with
    | zero =>
      have h0 : ((S δ) ^ 0 - R ^ 0 : X →L[ℝ] X) = 0 := by simp
      exact h0 ▸ isCompactOperator_zero
    | succ M ih =>
      have hdecomp : ((S δ) ^ (M + 1) - R ^ (M + 1) : X →L[ℝ] X) =
          S δ ∘L ((S δ) ^ M - R ^ M) + ((1 / 2 : ℝ) • P) ∘L (R ^ M) := by
        ext z; simp [pow_succ', mul_apply_eq_comp, R, sub_eq_add_neg]; abel
      rw [hdecomp]
      exact (ih.clm_comp (S δ)).add ((hP_compact.smul (1 / 2 : ℝ)).comp_clm (R ^ M))
  have htb_of_dom : ∀ {x : X} {C : ℝ}, 0 ≤ C → |x| ≤ C • fStar →
      TotallyBounded (Set.range fun m : ℕ ↦ S (m • δ) x) := fun {x C} hC0 hx_dom ↦ by
    have hRm_bound : ∀ (M j : ℕ), ‖(R ^ M) (S (j • δ) x)‖ ≤ C * ‖(R ^ M) fStar‖ := fun M j ↦ by
      have hSj : |S (j • δ) x| ≤ C • fStar :=
        (abs_map_le_map_abs (hposS _) x).trans
          (((hposS _).monotone hx_dom).trans_eq (by rw [map_smul, hfStar_fix (j • δ)]))
      have hRMj : |(R ^ M) (S (j • δ) x)| ≤ C • (R ^ M) fStar :=
        (abs_map_le_map_abs (hR_pos.pow M) _).trans
          (((hR_pos.pow M).monotone hSj).trans_eq (map_smul _ _ _))
      calc ‖(R ^ M) (S (j • δ) x)‖
          ≤ ‖C • (R ^ M) fStar‖ := HasSolidNorm.solid
            (hRMj.trans_eq (abs_of_nonneg (smul_nonneg hC0 (hRm_nonneg M))).symm)
        _ = C * ‖(R ^ M) fStar‖ := by rw [norm_smul, Real.norm_of_nonneg hC0]
    let B : Set X := Set.range fun j : ℕ ↦ S (j • δ) x
    have hB_bdd : Bornology.IsBounded B := isBounded_iff_forall_norm_le.mpr ⟨‖x‖, by
      rintro _ ⟨j, rfl⟩
      exact ((S (j • δ)).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hcontr _))⟩
    refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    have hC_lim : Tendsto (fun M : ℕ ↦ C * ‖(R ^ M) fStar‖) atTop (𝓝 0) := by
      simpa using hRm_norm_zero.const_mul C
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hC_lim (Iio_mem_nhds (half_pos hε)))
    have hCM : C * ‖(R ^ M) fStar‖ < ε / 2 := hM M le_rfl
    let KM : X →L[ℝ] X := (S δ) ^ M - R ^ M
    obtain ⟨Cset, hCset_comp, hCset_sub⟩ := (hKM_compact M).image_subset_compact_of_bounded hB_bdd
    obtain ⟨F₀, hF₀_fin, hF₀_cov⟩ := Metric.totallyBounded_iff.mp
      (hCset_comp.totallyBounded.subset hCset_sub) (ε / 2) (half_pos hε)
    let Finit : Set X := (fun m : ℕ ↦ S (m • δ) x) '' (Finset.range M : Set ℕ)
    refine ⟨Finit ∪ F₀, ((Finset.finite_toSet _).image _).union hF₀_fin, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : m < M
    · refine Set.mem_iUnion₂.mpr ⟨S (m • δ) x, Or.inl ⟨m, Finset.mem_coe.mpr
        (Finset.mem_range.mpr hm), rfl⟩, by simp [hε]⟩
    · push Not at hm
      let j : ℕ := m - M
      obtain ⟨y, hyF₀, hy_dist⟩ := Set.mem_iUnion₂.mp (hF₀_cov ⟨S (j • δ) x, ⟨j, rfl⟩, rfl⟩)
      refine Set.mem_iUnion₂.mpr ⟨y, Or.inr hyF₀, ?_⟩
      have hsplit : S (m • δ) x = KM (S (j • δ) x) + (R ^ M) (S (j • δ) x) := by
        rw [show m = M + j from (Nat.add_sub_of_le hm).symm, add_nsmul, S.map_add_apply,
          S.map_nsmul]
        simp [KM]
      rw [Metric.mem_ball, dist_eq_norm, hsplit,
        show KM (S (j • δ) x) + (R ^ M) (S (j • δ) x) - y =
          (KM (S (j • δ) x) - y) + (R ^ M) (S (j • δ) x) by abel]
      rw [Metric.mem_ball, dist_eq_norm] at hy_dist
      change ‖KM (S (j • δ) x) - y‖ < ε / 2 at hy_dist
      linarith [norm_add_le (KM (S (j • δ) x) - y) ((R ^ M) (S (j • δ) x)), hRm_bound M j]
  -- Step 6: Decay on balanced order-bounded vectors, then density extension to all of `X`.
  have hdecay_dom : ∀ {x : X} {C : ℝ}, 0 ≤ C → |x| ≤ C • fStar →
      NormedSpace.alNormFunctional x = 0 →
      Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) atTop (𝓝 0) := fun {x C} hC0 hx_dom hx_al ↦ by
    have hcomp : IsCompact (closure (Set.range fun m : ℕ ↦ S (m • δ) x)) :=
      isCompact_iff_totallyBounded_isComplete.mpr
        ⟨(htb_of_dom hC0 hx_dom).closure, isClosed_closure.isComplete⟩
    obtain ⟨z, _, φ, hφ, hz_lim⟩ :=
      hcomp.tendsto_subseq fun m ↦ subset_closure (Set.mem_range_self m)
    have hnorm_anti : Antitone (fun m : ℕ ↦ ‖S (m • δ) x‖) := fun m₁ m₂ hm ↦ by
      dsimp only
      rw [show m₂ • δ = (m₂ - m₁) • δ + m₁ • δ by rw [← add_nsmul, Nat.sub_add_cancel hm],
        S.map_add_apply]
      exact ((S _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hcontr _))
    let L : ℝ := ⨅ m : ℕ, ‖S (m • δ) x‖
    have hL_lim : Tendsto (fun m : ℕ ↦ ‖S (m • δ) x‖) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hnorm_anti ⟨0, by rintro _ ⟨m, rfl⟩; exact norm_nonneg _⟩
    have hz_norm : ‖z‖ = L :=
      tendsto_nhds_unique hz_lim.norm (hL_lim.comp hφ.tendsto_atTop)
    have hz_al : NormedSpace.alNormFunctional z = 0 := by
      have h1 : Tendsto (fun n : ℕ ↦ NormedSpace.alNormFunctional (S (φ n • δ) x)) atTop
          (𝓝 (NormedSpace.alNormFunctional z)) :=
        (NormedSpace.alNormFunctional.continuous.tendsto z).comp hz_lim
      have h2 : (fun n : ℕ ↦ NormedSpace.alNormFunctional (S (φ n • δ) x)) = fun _ ↦ (0 : ℝ) := by
        ext n; rw [hal_inv, hx_al]
      exact tendsto_nhds_unique h1 (h2 ▸ tendsto_const_nhds)
    have hφ_shift : ∀ (n k : ℕ), φ n + k ≤ φ (n + k) := fun n k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (by omega : φ n + (k + 1) ≤ (φ n + k) + 1).trans
          ((Nat.add_le_add_right ih 1).trans (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self (n + k)))))
    have hz_iso : ∀ k : ℕ, ‖S (k • δ) z‖ = ‖z‖ := fun k ↦ by
      have hlo : ∀ n : ℕ, ‖S (φ (n + k) • δ) x‖ ≤ ‖S (k • δ) (S (φ n • δ) x)‖ := fun n ↦ by
        have h := hnorm_anti (hφ_shift n k)
        dsimp only at h
        rwa [add_comm (φ n) k, add_nsmul, S.map_add_apply] at h
      have hhi : ∀ n : ℕ, ‖S (k • δ) (S (φ n • δ) x)‖ ≤ ‖S (φ n • δ) x‖ := fun n ↦ by
        rw [← S.map_add_apply, ← add_nsmul]
        exact hnorm_anti (Nat.le_add_left (φ n) k)
      have hlim_mid : Tendsto (fun n : ℕ ↦ ‖S (k • δ) (S (φ n • δ) x)‖) atTop
          (𝓝 ‖S (k • δ) z‖) := (((S (k • δ)).continuous.tendsto z).comp hz_lim).norm
      have hlim_rhs : Tendsto (fun n : ℕ ↦ ‖S (φ n • δ) x‖) atTop (𝓝 ‖z‖) :=
        hz_norm ▸ hL_lim.comp hφ.tendsto_atTop
      exact le_antisymm (le_of_tendsto_of_tendsto' hlim_mid hlim_rhs hhi)
        (le_of_tendsto_of_tendsto' (hlim_rhs.comp (tendsto_add_atTop_nat k)) hlim_mid hlo)
    have hz_zero : z = 0 := by
      by_contra hzne
      obtain ⟨kStar, hkStar⟩ := hstep3 hzne hz_al
      exact hkStar.ne (hz_iso kStar)
    have hL0 : L = 0 := by rw [← hz_norm, hz_zero, norm_zero]
    have hdisc_zero : Tendsto (fun m : ℕ ↦ ‖S (m • δ) x‖) atTop (𝓝 0) := hL0 ▸ hL_lim
    have hfloor_tendsto : Tendsto (fun t : ℝ ↦ ⌊t / (δ : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const hδ_real tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hdisc_zero.comp hfloor_tendsto)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    let m : ℕ := ⌊t / (δ : ℝ)⌋₊
    have hm_le : (m : ℝ) * (δ : ℝ) ≤ t :=
      (le_div_iff₀ hδ_real).mp (Nat.floor_le (div_nonneg ht0 hδ_real.le))
    conv_lhs => rw [show t = (t - (m : ℝ) * (δ : ℝ)) + (m : ℝ) * (δ : ℝ) from
      (sub_add_cancel _ _).symm]
    rw [S.realOperator_add_apply _ _ (sub_nonneg.mpr hm_le) (by positivity),
      realOperator_nat_mul_eq_nsmul]
    refine ((S.realOperator _).le_opNorm _).trans ?_
    rw [S.realOperator_def]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcontr _)
  -- Conclude for arbitrary `y : X` by approximating `w := y - alNormFunctional y • fStar`.
  have hal_fStar : NormedSpace.alNormFunctional fStar = 1 := by
    rw [NormedSpace.alNormFunctional_apply_of_nonneg hfStar_qi.1, hfStar_norm]
  intro y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let c : ℝ := NormedSpace.alNormFunctional y
  let w : X := y - c • fStar
  have hw_al : NormedSpace.alNormFunctional w = 0 := by
    dsimp [w, c]; rw [map_sub, map_smul, hal_fStar, smul_eq_mul, mul_one, sub_self]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨u, hu_dist, hu_mem⟩ :=
    Metric.dense_iff.mp hfStar_qi.2 w (ε / 4) (by positivity)
  rw [Metric.mem_ball] at hu_dist
  rw [Set.mem_iUnion] at hu_mem
  obtain ⟨n, hu_lo, hu_hi⟩ := hu_mem
  have hu_abs : |u| ≤ (n : ℝ) • fStar := by
    rw [neg_smul] at hu_lo
    exact sup_le hu_hi (neg_le.mp hu_lo)
  let x : X := u - NormedSpace.alNormFunctional u • fStar
  have hx_al : NormedSpace.alNormFunctional x = 0 := by
    dsimp [x]; rw [map_sub, map_smul, hal_fStar, smul_eq_mul, mul_one, sub_self]
  let C : ℝ := (n : ℝ) + |NormedSpace.alNormFunctional u|
  have hC0 : 0 ≤ C := add_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
  have hx_dom : |x| ≤ C • fStar := by
    calc |x| = |u + -(NormedSpace.alNormFunctional u • fStar)| := by dsimp [x]; rw [sub_eq_add_neg]
      _ ≤ |u| + |NormedSpace.alNormFunctional u • fStar| := by
          simpa [abs_neg] using abs_add_le u (-(NormedSpace.alNormFunctional u • fStar))
      _ ≤ (n : ℝ) • fStar + |NormedSpace.alNormFunctional u| • |fStar| :=
          add_le_add hu_abs (abs_smul_le _ _)
      _ = C • fStar := by rw [abs_of_nonneg hfStar_qi.1, ← add_smul]
  have hwu_norm : ‖w - u‖ < ε / 4 := by rwa [dist_comm, dist_eq_norm] at hu_dist
  have hal_u_lt : |NormedSpace.alNormFunctional u| < ε / 4 := by
    have heq : NormedSpace.alNormFunctional u = NormedSpace.alNormFunctional (u - w) := by
      rw [map_sub, hw_al, sub_zero]
    exact heq ▸ (NormedSpace.abs_alNormFunctional_apply_le_norm (u - w)).trans_lt
      (norm_sub_rev w u ▸ hwu_norm)
  have hwx_lt : ‖w - x‖ < ε / 2 := by
    have hwx_eq : w - x = (w - u) + NormedSpace.alNormFunctional u • fStar := by simp [x]; abel
    rw [hwx_eq]
    calc ‖(w - u) + NormedSpace.alNormFunctional u • fStar‖
        ≤ ‖w - u‖ + ‖NormedSpace.alNormFunctional u • fStar‖ := norm_add_le _ _
      _ = ‖w - u‖ + |NormedSpace.alNormFunctional u| := by
          rw [norm_smul, Real.norm_eq_abs, hfStar_norm, mul_one]
      _ < ε / 2 := by linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp (hdecay_dom hC0 hx_dom hx_al)) (ε / 2) (half_pos hε)] with t _ htx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at htx ⊢
  have hsub_eq : S.realOperator t y - c • fStar = S.realOperator t w := by
    dsimp [w]; rw [map_sub, map_smul, S.realOperator_def, hfStar_fix t.toNNReal]
  rw [hsub_eq, show w = (w - x) + x by abel, map_add]
  have h1 : ‖S.realOperator t (w - x)‖ ≤ ‖w - x‖ := by
    rw [S.realOperator_def]
    exact ((S t.toNNReal).le_opNorm (w - x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hcontr _))
  linarith [norm_add_le (S.realOperator t (w - x)) (S.realOperator t x)]

end StrongConvergenceAL

/-! ### Section 5: Yosida–Kakutani Quasi-Compact Strong-to-Norm Upgrade -/

section QuasiCompactUpgrade

/-- **Yosida–Kakutani quasi-compact strong-to-norm upgrade**: let `S` be a contractive
`C₀`-semigroup on a normed space `X`, and let `P : X →L[ℝ] X` be a compact operator satisfying
`P ∘L S t = P` and `S t ∘L P = P` for all `t ≥ 0` such that `S.realOperator t x → P x` as
`t → ∞` for every `x : X`. If `S` is eventually quasi-compact (`‖S t₁ - K‖ < 1` for some `t₁ > 0`
and compact operator `K`), then `‖S.realOperator t - P‖ → 0` as `t → ∞`. -/
theorem tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} (hcontr : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    {P : X →L[ℝ] X} (hP_compact : IsCompactOperator P)
    (hPS : ∀ t : ℝ≥0, P ∘L S t = P ∧ S t ∘L P = P)
    (hstrong : ∀ x : X, Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 (P x)))
    (hqc : ∃ t₁ : ℝ≥0, 0 < t₁ ∧ ∃ K : X →L[ℝ] X, IsCompactOperator K ∧ ‖S t₁ - K‖ < 1) :
    Tendsto (fun t : ℝ ↦ ‖S.realOperator t - P‖) atTop (𝓝 0) := by
  have hPP : P ∘L P = P := by
    ext x
    have hconst : (fun _ : ℝ ↦ P x) =ᶠ[atTop] fun t : ℝ ↦ S.realOperator t (P x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [S.realOperator_def]
      exact (DFunLike.congr_fun (hPS t.toNNReal).2 x).symm
    exact tendsto_nhds_unique (hstrong (P x)) (tendsto_const_nhds.congr' hconst)
  have hP_norm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ by
    rw [one_mul]
    exact le_of_tendsto' (hstrong x).norm fun t ↦ by
      rw [S.realOperator_def]
      exact ((S t.toNNReal).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hcontr _))
  obtain ⟨t₁, ht₁_pos, K, hK_compact, hR₀_lt⟩ := hqc
  have ht₁_real : 0 < (t₁ : ℝ) := ht₁_pos
  let Q : X →L[ℝ] X := S t₁ - P
  have hQ_pow : ∀ {n : ℕ}, 1 ≤ n → Q ^ n = S (n • t₁) - P := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Q]
      · rw [pow_succ', ContinuousLinearMap.mul_def, ih (Nat.pos_of_ne_zero hn0)]
        ext x
        simp only [Q, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
          sub_apply, ContinuousLinearMap.comp_apply]
        have h1 : S t₁ (S (n • t₁) x) = S ((n + 1) • t₁) x := by
          rw [succ_nsmul', S.map_add_apply]
        have h2 : S t₁ (P x) = P x := DFunLike.congr_fun (hPS t₁).2 x
        have h3 : P (S (n • t₁) x) = P x := DFunLike.congr_fun (hPS (n • t₁)).1 x
        have h4 : P (P x) = P x := DFunLike.congr_fun hPP x
        rw [h1, h2, h3, h4]
        abel
  have hQ_pow_norm : ∀ k : ℕ, ‖Q ^ k‖ ≤ 2 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero]; exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
    · rw [hQ_pow (Nat.pos_of_ne_zero hk0)]
      exact (norm_sub_le _ _).trans (by linarith [hcontr (k • t₁)])
  let R₀ : X →L[ℝ] X := S t₁ - K
  let K₀ : X →L[ℝ] X := K - P
  have hK₀_compact : IsCompactOperator K₀ := hK_compact.sub hP_compact
  have hQ_split_pow : ∀ j : ℕ, ∃ Kj : X →L[ℝ] X,
      IsCompactOperator Kj ∧ Q ^ j = R₀ ^ j + Kj := fun j ↦ by
    induction j with
    | zero => exact ⟨0, isCompactOperator_zero, by simp⟩
    | succ j ih =>
      obtain ⟨Kj, hKj_comp, hQj⟩ := ih
      have hRK : Q = R₀ + K₀ := by ext x; simp [Q, R₀, K₀]
      refine ⟨R₀ ∘L Kj + K₀ ∘L (R₀ ^ j + Kj),
        (hKj_comp.clm_comp R₀).add (hK₀_compact.comp_clm (R₀ ^ j + Kj)), ?_⟩
      rw [pow_succ', hQj, hRK, pow_succ']
      ext x; simp [mul_apply_eq_comp]; abel
  have hR₀_pow_zero : Tendsto (fun j : ℕ ↦ ‖R₀‖ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg R₀) hR₀_lt
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hR₀_pow_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let m : ℕ := max M₀ 1
  have hm_ge1 : 1 ≤ m := le_max_right M₀ 1
  have hRm_lt : ‖R₀ ^ m‖ < 1 / 8 :=
    (norm_pow_le' R₀ hm_ge1).trans_lt (hM₀ m (le_max_left M₀ 1))
  obtain ⟨Km, hKm_compact, hQm_split⟩ := hQ_split_pow m
  let U : X →L[ℝ] X := Q ^ m
  have hU_pow_norm : ∀ k : ℕ, ‖U ^ k‖ ≤ 2 := fun k ↦ by
    rw [show U ^ k = Q ^ (m * k) from (pow_mul Q m k).symm]
    exact hQ_pow_norm (m * k)
  have hU_strong : ∀ y : X, Tendsto (fun k : ℕ ↦ ‖(U ^ k) y‖) atTop (𝓝 0) := fun y ↦ by
    have htime : Tendsto (fun k : ℕ ↦ ((m * k : ℕ) : ℝ) * (t₁ : ℝ)) atTop atTop := by
      have hm_mul : Tendsto (fun k : ℕ ↦ (m * k : ℕ)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hm_ge1) tendsto_id
      exact Tendsto.atTop_mul_const ht₁_real (tendsto_natCast_atTop_atTop.comp hm_mul)
    have hlim : Tendsto (fun k : ℕ ↦ ‖S.realOperator (((m * k : ℕ) : ℝ) * (t₁ : ℝ)) y - P y‖)
        atTop (𝓝 0) := by
      simpa [sub_self] using (((hstrong y).sub_const (P y)).comp htime).norm
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
    have hUk : U ^ k = S ((m * k) • t₁) - P := by
      rw [show U ^ k = Q ^ (m * k) from (pow_mul Q m k).symm, hQ_pow (Nat.mul_pos hm_ge1 hk1)]
    rw [realOperator_nat_mul_eq_nsmul, hUk, sub_apply]
  obtain ⟨Cset, hCset_comp, hCset_sub⟩ := hKm_compact.image_closedBall_subset_compact 1
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp
    (hCset_comp.totallyBounded.subset hCset_sub) (1 / 16) (by norm_num)
  have hF_ev : ∀ᶠ k : ℕ in atTop, ∀ y ∈ F, ‖(U ^ k) y‖ < 1 / 8 :=
    (hF_fin.eventually_all).mpr fun y _ ↦
      (hU_strong y) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hF_ev
  let k₀ : ℕ := max K₁ 1
  have hk₀_F : ∀ y ∈ F, ‖(U ^ k₀) y‖ < 1 / 8 := hK₁ k₀ (le_max_left K₁ 1)
  have hU_step_le : ‖U ^ (k₀ + 1)‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, norm_eq_zero.mp hx0, map_zero, norm_zero, mul_zero]
    · have hx_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
      let x₁ : X := ‖x‖⁻¹ • x
      have hx₁_mem : x₁ ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hx0]
      obtain ⟨y, hyF, hy_dist⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨x₁, hx₁_mem, rfl⟩)
      rw [Metric.mem_ball, dist_eq_norm] at hy_dist
      have hUx₁ : U x₁ = (R₀ ^ m) x₁ + ((Km x₁ - y) + y) := by
        have h1 : U x₁ = (R₀ ^ m) x₁ + Km x₁ := DFunLike.congr_fun hQm_split x₁
        rw [h1, sub_add_cancel]
      have hdecomp : (U ^ (k₀ + 1)) x₁ =
          (U ^ k₀) ((R₀ ^ m) x₁) + (U ^ k₀) (Km x₁ - y) + (U ^ k₀) y := by
        rw [pow_succ, mul_apply_eq_comp, hUx₁, map_add, map_add, add_assoc]
      have hterm1 : ‖(U ^ k₀) ((R₀ ^ m) x₁)‖ ≤ 1 / 4 := by
        have h1 : ‖(R₀ ^ m) x₁‖ ≤ 1 / 8 := by
          have hnorm_x₁ : ‖x₁‖ ≤ 1 := by simpa using hx₁_mem
          exact ((R₀ ^ m).le_opNorm x₁).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hnorm_x₁).trans hRm_lt.le)
        calc ‖(U ^ k₀) ((R₀ ^ m) x₁)‖
            ≤ ‖U ^ k₀‖ * ‖(R₀ ^ m) x₁‖ := (U ^ k₀).le_opNorm _
          _ ≤ 2 * (1 / 8) := mul_le_mul (hU_pow_norm k₀) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / 4 := by norm_num
      have hterm2 : ‖(U ^ k₀) (Km x₁ - y)‖ ≤ 1 / 8 := by
        calc ‖(U ^ k₀) (Km x₁ - y)‖
            ≤ ‖U ^ k₀‖ * ‖Km x₁ - y‖ := (U ^ k₀).le_opNorm _
          _ ≤ 2 * (1 / 16) := mul_le_mul (hU_pow_norm k₀) hy_dist.le (norm_nonneg _) (by norm_num)
          _ = 1 / 8 := by norm_num
      have hx₁_bound : ‖(U ^ (k₀ + 1)) x₁‖ ≤ 1 / 2 := by
        rw [hdecomp]
        linarith [norm_add_le ((U ^ k₀) ((R₀ ^ m) x₁) + (U ^ k₀) (Km x₁ - y)) ((U ^ k₀) y),
          norm_add_le ((U ^ k₀) ((R₀ ^ m) x₁)) ((U ^ k₀) (Km x₁ - y)), hk₀_F y hyF]
      calc ‖(U ^ (k₀ + 1)) x‖
          = ‖x‖ * ‖(U ^ (k₀ + 1)) x₁‖ := by
            conv_lhs => rw [show x = ‖x‖ • x₁ by dsimp [x₁]; rw [smul_inv_smul₀ hx0]]
            rw [map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
        _ ≤ 1 / 2 * ‖x‖ := by nlinarith
  let N : ℕ := m * (k₀ + 1)
  have hN_pos : 0 < N := Nat.mul_pos hm_ge1 (Nat.succ_pos k₀)
  have hQN_le : ‖Q ^ N‖ ≤ 1 / 2 := by simpa [N, U, pow_mul] using hU_step_le
  have hQn_zero : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n / N) * 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q * 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const 2
      exact hpow.comp (Nat.tendsto_div_const_atTop hN_pos.ne')
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hq_pos : 1 ≤ n / N := (Nat.le_div_iff_mul_le hN_pos).mpr (by simpa using hnN)
    conv_lhs => rw [show n = N * (n / N) + n % N from (Nat.div_add_mod n N).symm, pow_add, pow_mul]
    calc ‖(Q ^ N) ^ (n / N) * Q ^ (n % N)‖
        ≤ ‖(Q ^ N) ^ (n / N)‖ * ‖Q ^ (n % N)‖ := norm_mul_le _ _
      _ ≤ (‖Q ^ N‖ ^ (n / N)) * 2 :=
          mul_le_mul (norm_pow_le' (Q ^ N) hq_pos) (hQ_pow_norm _) (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
      _ ≤ (1 / 2 : ℝ) ^ (n / N) * 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hQN_le _) (by norm_num)
  have hfloor_tendsto : Tendsto (fun t : ℝ ↦ ⌊t / (t₁ : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const ht₁_real tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hQn_zero.comp hfloor_tendsto)
  filter_upwards [eventually_ge_atTop (t₁ : ℝ)] with t ht
  have ht0 : 0 ≤ t := ht₁_real.le.trans ht
  let n : ℕ := ⌊t / (t₁ : ℝ)⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast (one_le_div ht₁_real).mpr ht)
  have hn_le : (n : ℝ) * (t₁ : ℝ) ≤ t :=
    (le_div_iff₀ ht₁_real).mp (Nat.floor_le (div_nonneg ht0 ht₁_real.le))
  let r : ℝ := t - (n : ℝ) * (t₁ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr hn_le
  have hop_eq : S.realOperator t - P = S.realOperator r ∘L (Q ^ n) := by
    ext x
    rw [sub_apply, ContinuousLinearMap.comp_apply, hQ_pow hn1, sub_apply, map_sub]
    conv_lhs => rw [show t = r + (n : ℝ) * (t₁ : ℝ) from (sub_add_cancel _ _).symm]
    rw [S.realOperator_add_apply _ _ hr0 (by positivity), realOperator_nat_mul_eq_nsmul]
    have hrP : S.realOperator r (P x) = P x := by
      rw [S.realOperator_def]
      exact DFunLike.congr_fun (hPS r.toNNReal).2 x
    rw [hrP]
  rw [hop_eq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [S.realOperator_def]
  exact mul_le_of_le_one_left (norm_nonneg _) (hcontr _)

/-- Operator-topology form of `tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact`:
`S.realOperator t → P` in `X →L[ℝ] X` as `t → ∞`. -/
theorem tendsto_realOperator_of_tendsto_strong_of_eventually_quasiCompact {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} (hcontr : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    {P : X →L[ℝ] X} (hP_compact : IsCompactOperator P)
    (hPS : ∀ t : ℝ≥0, P ∘L S t = P ∧ S t ∘L P = P)
    (hstrong : ∀ x : X, Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 (P x)))
    (hqc : ∃ t₁ : ℝ≥0, 0 < t₁ ∧ ∃ K : X →L[ℝ] X, IsCompactOperator K ∧ ‖S t₁ - K‖ < 1) :
    Tendsto (fun t : ℝ ↦ S.realOperator t) atTop (𝓝 P) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact hcontr hP_compact hPS hstrong hqc)

end QuasiCompactUpgrade

end Papers.arxiv_2404_14090

end
