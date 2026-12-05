module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03613.SphericalFourier

import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Algebra.Group.Compact
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Multipliers for Weighted Gelfand Pairs, Erratum 2, and Non-Abelian Witness

This module formalizes Section 3.3 of *Weighted Gelfand pairs, weighted spherical Fourier transform
and multipliers* (`arXiv:2406.03613`): multipliers $T : \mathcal{L}^1_\omega(K \setminus G / K)
\to \mathcal{L}^1_\omega(K \setminus G / K)$, nondegeneracy (`FaithfulSMul`) and automatic
continuity via `DoubleCentralizer.ofCentral`, the Fourier-multiplier characterization theorem,
the commutation relation $Tf \ast_\omega T'g = T'f \ast_\omega Tg$, an explicit
counterexample on $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{R}}$ to the auxiliary proof step selecting a
single globally non-vanishing transform, and a non-abelian non-compact intended-domain witness
on the 1D Euclidean motion group $\mathbb{R} \rtimes \{\pm 1\}$.

## Main declarations

* `Papers.arxiv_2406_03613.IsPairMultiplier`, `Papers.arxiv_2406_03613.PairMultiplier`:
  Definition of multipliers of $\mathcal{L}^1_\omega(K \setminus G / K)$ (Section 3.3) and the
  multiplier ring $M(\mathcal{L}^1_\omega(K \setminus G / K))$.
* `Papers.arxiv_2406_03613.WeightedBiInvariantL1.instFaithfulSMul`,
  `Papers.arxiv_2406_03613.IsPairMultiplier.continuous`: nondegeneracy of
  `WeightedBiInvariantL1 μ K ω` via `leftRegularL1_injective` and automatic continuity of every
  multiplier of a weighted Gelfand pair.
* `Papers.arxiv_2406_03613.isPairMultiplier_iff_existsUnique_symbol`,
  `Papers.arxiv_2406_03613.PairMultiplier.symbol`: Theorem `\label{ab,ac}` characterizing
  multipliers via unique bounded-spherical Fourier symbols $\mathfrak{b} : S^b_\omega(G, K) \to
  \mathbb{C}$.
* `Papers.arxiv_2406_03613.pairMultiplier_mul_comm_apply`,
  `Papers.arxiv_2406_03613.pairMultiplier_mul_comm`: Theorem `Tf ∗_ω T'g = T'f ∗_ω Tg` and
  commutativity of $M(\mathcal{L}^1_\omega(K \setminus G / K))$.
* `Papers.arxiv_2406_03613.exists_counterexample_no_global_nonvanishing_fourier`: proof-step
  counterexample on $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{R}}$ showing no single element has
  nowhere-vanishing transform in general.
* `Papers.arxiv_2406_03613.EuclideanOneGroup`,
  `Papers.arxiv_2406_03613.exists_nonabelian_weightedGelfandPair_witness`: joint intended-domain
  witness satisfying all hypotheses of the paper's main theorems.

## Source correspondence

* `main.tex`: Section 3.3 (Definition of multiplier, Theorem
  `\label{ab,ac}`, and final commutativity theorem $Tf \ast_\omega T'g = T'f \ast_\omega Tg$).

## Formalization Notes

* `main.tex`, line 615 (inside the proof of Theorem `\label{ab,ac}`): the proof assumes the
  existence of a single $g \in \mathcal{L}^1_\omega(K \setminus G / K)$ with
  $\mathcal{F}^\omega(g)(\varphi) \neq 0$ for all $\varphi \in S^b_\omega(G, K)$. While the
  theorem statement itself holds in full generality (proved unconditionally below by choosing a
  test function $g_\varphi$ per $\varphi$), no such global $g$ exists on general locally compact
  weighted Gelfand pairs without second-countability, as demonstrated on
  $((\mathbb{Z}/2\mathbb{Z})^{\mathbb{R}}, \bot, 1)$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace Papers.arxiv_2406_03613

/-! ### 1. Multipliers for Weighted Gelfand Pairs and Automatic Continuity -/

section PairMultiplierDef

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Definition (Section 3.3, Multiplier for `(G, K, ω)`)**: a map
`T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω` is a multiplier if it is
`ℂ`-linear and satisfies `T (f * g) = T f * g` for all `f, g ∈ 𝓛¹_ω(K \ G / K)`. -/
def IsPairMultiplier {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    {ω : Weight G} (T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω) : Prop :=
  IsLinearMap ℂ T ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, T (f * g) = T f * g

lemma isPairMultiplier_def {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    {ω : Weight G} (T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω) :
    IsPairMultiplier T =
      (IsLinearMap ℂ T ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, T (f * g) = T f * g) := rfl

@[simp, grind =]
theorem isPairMultiplier_iff {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    {ω : Weight G} {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω} :
    IsPairMultiplier T ↔
      IsLinearMap ℂ T ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, T (f * g) = T f * g := Iff.rfl

namespace IsPairMultiplier

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} {ω : Weight G}

theorem map_add {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) (f g : WeightedBiInvariantL1 μ K ω) : T (f + g) = T f + T g :=
  hT.1.map_add f g

theorem map_smul {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) (c : ℂ) (f : WeightedBiInvariantL1 μ K ω) :
    T (c • f) = c • T f :=
  hT.1.map_smul c f

theorem map_mul_left {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) (f g : WeightedBiInvariantL1 μ K ω) : T (f * g) = T f * g :=
  hT.2 f g

theorem map_mul_right {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hgp : IsWeightedGelfandPair G K μ ω) (hT : IsPairMultiplier T)
    (f g : WeightedBiInvariantL1 μ K ω) : T (f * g) = f * T g := by
  rw [hgp.mul_comm f g, hT.map_mul_left g f, hgp.mul_comm]

end IsPairMultiplier

/-- Bundled multiplier `T ∈ M(𝓛¹_ω(K \ G / K))` from Section 3.3 of `arXiv:2406.03613`. -/
structure PairMultiplier (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (ω : Weight G) where
  /-- Underlying `ℂ`-linear map on `WeightedBiInvariantL1 μ K ω`. -/
  toLinearMap : WeightedBiInvariantL1 μ K ω →ₗ[ℂ] WeightedBiInvariantL1 μ K ω
  /-- Left convolution-equivariance `T (f * g) = T f * g`. -/
  map_mul_left' : ∀ f g : WeightedBiInvariantL1 μ K ω, toLinearMap (f * g) = toLinearMap f * g

namespace PairMultiplier

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} {ω : Weight G}

instance : FunLike (PairMultiplier μ K ω) (WeightedBiInvariantL1 μ K ω)
    (WeightedBiInvariantL1 μ K ω) where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by
    obtain ⟨L₁, _⟩ := T₁; obtain ⟨L₂, _⟩ := T₂
    congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {T₁ T₂ : PairMultiplier μ K ω} (h : ∀ f, T₁ f = T₂ f) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

theorem map_mul_left (T : PairMultiplier μ K ω) (f g : WeightedBiInvariantL1 μ K ω) :
    T (f * g) = T f * g :=
  T.map_mul_left' f g

theorem isPairMultiplier (T : PairMultiplier μ K ω) : IsPairMultiplier T :=
  ⟨⟨fun f g => map_add T.toLinearMap f g, fun c f => map_smul T.toLinearMap c f⟩,
    T.map_mul_left'⟩

/-- Construct a `PairMultiplier` from a map satisfying `IsPairMultiplier`. -/
def ofIsPairMultiplier {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) : PairMultiplier μ K ω where
  toLinearMap := hT.1.mk' T
  map_mul_left' := hT.2

@[simp]
theorem ofIsPairMultiplier_apply {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) (f : WeightedBiInvariantL1 μ K ω) :
    ofIsPairMultiplier hT f = T f := rfl

instance : Zero (PairMultiplier μ K ω) := ⟨⟨0, fun _ _ => by simp⟩⟩
instance : One (PairMultiplier μ K ω) := ⟨⟨LinearMap.id, fun _ _ => rfl⟩⟩
instance : Add (PairMultiplier μ K ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toLinearMap + T₂.toLinearMap, fun f g => by
    simp [T₁.map_mul_left', T₂.map_mul_left', add_mul]⟩⟩
instance : Neg (PairMultiplier μ K ω) :=
  ⟨fun T => ⟨-T.toLinearMap, fun f g => by simp [T.map_mul_left', neg_mul]⟩⟩
instance : Sub (PairMultiplier μ K ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toLinearMap - T₂.toLinearMap, fun f g => by
    simp [T₁.map_mul_left', T₂.map_mul_left', sub_mul]⟩⟩
instance : SMul ℂ (PairMultiplier μ K ω) :=
  ⟨fun c T => ⟨c • T.toLinearMap, fun f g => by simp [T.map_mul_left', smul_mul_assoc]⟩⟩
instance : Mul (PairMultiplier μ K ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toLinearMap.comp T₂.toLinearMap, fun f g => by
    simp [T₁.map_mul_left', T₂.map_mul_left']⟩⟩

@[simp] theorem zero_apply (f : WeightedBiInvariantL1 μ K ω) :
    (0 : PairMultiplier μ K ω) f = 0 := rfl
@[simp] theorem one_apply (f : WeightedBiInvariantL1 μ K ω) :
    (1 : PairMultiplier μ K ω) f = f := rfl
@[simp] theorem add_apply (T₁ T₂ : PairMultiplier μ K ω) (f : WeightedBiInvariantL1 μ K ω) :
    (T₁ + T₂) f = T₁ f + T₂ f := rfl
@[simp] theorem neg_apply (T : PairMultiplier μ K ω) (f : WeightedBiInvariantL1 μ K ω) :
    (-T) f = -T f := rfl
@[simp] theorem sub_apply (T₁ T₂ : PairMultiplier μ K ω) (f : WeightedBiInvariantL1 μ K ω) :
    (T₁ - T₂) f = T₁ f - T₂ f := rfl
@[simp] theorem smul_apply (c : ℂ) (T : PairMultiplier μ K ω) (f : WeightedBiInvariantL1 μ K ω) :
    (c • T) f = c • T f := rfl
@[simp] theorem mul_apply (T₁ T₂ : PairMultiplier μ K ω) (f : WeightedBiInvariantL1 μ K ω) :
    (T₁ * T₂) f = T₁ (T₂ f) := rfl

instance : AddCommGroup (PairMultiplier μ K ω) where
  add_assoc a b c := ext fun f => add_assoc (a f) (b f) (c f)
  zero_add a := ext fun f => zero_add (a f)
  add_zero a := ext fun f => add_zero (a f)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext fun f => sub_eq_add_neg (a f) (b f)
  neg_add_cancel a := ext fun f => neg_add_cancel (a f)
  add_comm a b := ext fun f => add_comm (a f) (b f)

instance : Ring (PairMultiplier μ K ω) where
  __ : AddCommGroup (PairMultiplier μ K ω) := inferInstance
  left_distrib a b c := ext fun f => map_add a.toLinearMap (b f) (c f)
  right_distrib a b c := ext fun _ => rfl
  zero_mul a := ext fun _ => rfl
  mul_zero a := ext fun _ => map_zero a.toLinearMap
  mul_assoc a b c := ext fun _ => rfl
  one_mul a := ext fun _ => rfl
  mul_one a := ext fun _ => rfl
  npow := npowRec

instance : Module ℂ (PairMultiplier μ K ω) where
  one_smul a := ext fun f => one_smul ℂ (a f)
  mul_smul c₁ c₂ a := ext fun f => mul_smul c₁ c₂ (a f)
  smul_zero c := ext fun _ => smul_zero c
  smul_add c a b := ext fun f => smul_add c (a f) (b f)
  add_smul c₁ c₂ a := ext fun f => add_smul c₁ c₂ (a f)
  zero_smul a := ext fun f => zero_smul ℂ (a f)

/-- Left convolution by a fixed `h ∈ 𝓛¹_ω(K \ G / K)` defines a `PairMultiplier`. -/
def mulLeft (h : WeightedBiInvariantL1 μ K ω) : PairMultiplier μ K ω where
  toLinearMap :=
    { toFun f := h * f
      map_add' f g := mul_add h f g
      map_smul' c f := mul_smul_comm c h f }
  map_mul_left' f g := (mul_assoc h f g).symm

@[simp]
theorem mulLeft_apply (h f : WeightedBiInvariantL1 μ K ω) : mulLeft h f = h * f := rfl

end PairMultiplier

section NondegenerateAndAutomaticContinuity

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} {ω : Weight G}

private lemma eq_zero_of_mul_star_eq_zero {u : BiInvariantL1 μ K} (h : u * star u = 0) : u = 0 := by
  have hrep : leftRegularL1 μ u.toGroupL1 * star (leftRegularL1 μ u.toGroupL1) = 0 := by
    rw [← map_star, ← map_mul]
    change leftRegularL1 μ (u * star u).toGroupL1 = 0
    rw [h, BiInvariantL1.toGroupL1_zero, map_zero]
  have hnorm : ‖leftRegularL1 μ u.toGroupL1‖ * ‖leftRegularL1 μ u.toGroupL1‖ = 0 := by
    rw [← CStarRing.norm_self_mul_star, hrep, norm_zero]
  have hL0 : leftRegularL1 μ u.toGroupL1 = 0 :=
    norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  exact BiInvariantL1.toGroupL1_injective <| leftRegularL1_injective μ (by simpa using hL0)

private lemma eq_zero_of_star_mul_eq_zero {u : BiInvariantL1 μ K} (h : star u * u = 0) : u = 0 := by
  have hrep : star (leftRegularL1 μ u.toGroupL1) * leftRegularL1 μ u.toGroupL1 = 0 := by
    rw [← map_star, ← map_mul]
    change leftRegularL1 μ (star u * u).toGroupL1 = 0
    rw [h, BiInvariantL1.toGroupL1_zero, map_zero]
  have hnorm : ‖leftRegularL1 μ u.toGroupL1‖ * ‖leftRegularL1 μ u.toGroupL1‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, hrep, norm_zero]
  have hL0 : leftRegularL1 μ u.toGroupL1 = 0 :=
    norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  exact BiInvariantL1.toGroupL1_injective <| leftRegularL1_injective μ (by simpa using hL0)

instance WeightedBiInvariantL1.instFaithfulSMul :
    FaithfulSMul (WeightedBiInvariantL1 μ K ω) (WeightedBiInvariantL1 μ K ω) where
  eq_of_smul_eq_smul {a₁ a₂} h := by
    rw [← sub_eq_zero]
    let u : BiInvariantL1 μ K := WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω (a₁ - a₂)
    let v : WeightedBiInvariantL1 μ K ω :=
      WeightedBiInvariantL1.mulWeightBiInvariantAlgHomInv μ K ω (star u)
    have hmul : (a₁ - a₂) * v = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact h v
    have hu : u * star u = 0 := by
      have hm := congrArg (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω) hmul
      rw [map_mul, map_zero] at hm
      have hv : WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω v = star u :=
        (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).apply_symm_apply _
      rwa [hv] at hm
    have hu0 : u = 0 := eq_zero_of_mul_star_eq_zero hu
    exact (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).injective <| by
      rw [map_zero]; exact hu0

instance WeightedBiInvariantL1.instFaithfulSMulMulOpposite :
    FaithfulSMul (WeightedBiInvariantL1 μ K ω)ᵐᵒᵖ (WeightedBiInvariantL1 μ K ω) where
  eq_of_smul_eq_smul {a₁ a₂} h := MulOpposite.unop_injective <| by
    rw [← sub_eq_zero]
    let u : BiInvariantL1 μ K :=
      WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω (a₁.unop - a₂.unop)
    let v : WeightedBiInvariantL1 μ K ω :=
      WeightedBiInvariantL1.mulWeightBiInvariantAlgHomInv μ K ω (star u)
    have hmul : v * (a₁.unop - a₂.unop) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa [op_smul_eq_mul] using h v
    have hu : star u * u = 0 := by
      have hm := congrArg (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω) hmul
      rw [map_mul, map_zero] at hm
      have hv : WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω v = star u :=
        (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).apply_symm_apply _
      rwa [hv] at hm
    have hu0 : u = 0 := eq_zero_of_star_mul_eq_zero hu
    exact (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).injective
      (hu0.trans (map_zero _).symm)

/-- **Automatic continuity**: for a weighted Gelfand pair `(G, K, ω)`, every multiplier `T`
satisfying `IsPairMultiplier T` is automatically continuous (and bounded) via
`DoubleCentralizer.ofCentral`. -/
def IsPairMultiplier.toContinuousLinearMap (hgp : IsWeightedGelfandPair G K μ ω)
    {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω} (hT : IsPairMultiplier T) :
    WeightedBiInvariantL1 μ K ω →L[ℂ] WeightedBiInvariantL1 μ K ω :=
  (DoubleCentralizer.ofCentral ℂ T T fun f g =>
    (hT.map_mul_left f g).symm.trans (hT.map_mul_right hgp f g)).fst

@[simp]
theorem IsPairMultiplier.toContinuousLinearMap_apply (hgp : IsWeightedGelfandPair G K μ ω)
    {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω} (hT : IsPairMultiplier T)
    (f : WeightedBiInvariantL1 μ K ω) :
    hT.toContinuousLinearMap hgp f = T f := by
  rw [IsPairMultiplier.toContinuousLinearMap]
  exact congrFun (DoubleCentralizer.coe_ofCentral_fst _) f

/-- Every multiplier of a weighted Gelfand pair `(G, K, ω)` is automatically continuous. -/
theorem IsPairMultiplier.continuous (hgp : IsWeightedGelfandPair G K μ ω)
    {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω} (hT : IsPairMultiplier T) :
    Continuous T := by
  have heq : T = hT.toContinuousLinearMap hgp :=
    funext fun f => (hT.toContinuousLinearMap_apply hgp f).symm
  rw [heq]
  exact (hT.toContinuousLinearMap hgp).continuous

end NondegenerateAndAutomaticContinuity

end PairMultiplierDef

/-! ### 2. Fourier Symbol Characterization and Multiplier Commutativity -/

section MultiplierTheorems

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Pointwise non-vanishing test element**: for any `φ ∈ S^b_ω(G, K)` on a locally compact
group with `K`-bi-invariant weight `ω`, there exists `g ∈ 𝓛¹_ω(K \ G / K)` such that
`𝓕^ω(g)(φ) ≠ 0`. -/
theorem exists_weightedSphericalFourier_ne_zero {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K)
    (φ : BoundedWeightedSpherical K μ ω) :
    ∃ g : WeightedBiInvariantL1 μ K ω, weightedSphericalFourier g φ ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp φ.ne_zero
  let Φ₁ : G → ℂ := fun x => mulWeight ω (φ : G → ℂ) x⁻¹
  have hΦ₁_cont : Continuous Φ₁ := (continuous_mulWeight φ.continuous).comp continuous_inv
  have hΦ₁_bi : TauCeti.IsBiInvariant K Φ₁ :=
    ((isBiInvariant_mulWeight_iff (E := ℂ) hω).2 φ.isBiInvariant).comp_inv
  let x₁ : G := x₀⁻¹
  have hx₁ : Φ₁ x₁ ≠ 0 := by
    simp only [Φ₁, x₁, inv_inv, mulWeight_apply, Complex.real_smul, mul_ne_zero_iff]
    exact ⟨Complex.ofReal_ne_zero.mpr (ω.ne_zero x₀), hx₀⟩
  let r : G → ℝ := fun x => Complex.re (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x)
  have hr_cont : Continuous r := Complex.continuous_re.comp (continuous_const.mul hΦ₁_cont)
  have hr_pos : 0 < r x₁ := by
    simp only [r, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, ← sq]
    by_contra! h
    apply hx₁
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg (Φ₁ x₁).re, sq_nonneg (Φ₁ x₁).im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg (Φ₁ x₁).re, sq_nonneg (Φ₁ x₁).im]
  obtain ⟨u, hu_nn, hu_supp, hu_int⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    ((isOpen_lt continuous_const hr_cont).mem_nhds hr_pos)
  let uℂ : C_c(G, ℂ) := ⟨⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩,
    u.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  let h : C_c(G, ℂ) := divWeightCc ω (biInvariantAverageCc K uℂ)
  have hh_bi : TauCeti.IsBiInvariant K h :=
    (isBiInvariant_divWeightCc_iff (E := ℂ) hω).2 (isBiInvariant_biInvariantAverageCc K uℂ)
  let g : WeightedBiInvariantL1 μ K ω :=
    ⟨WeightedL1.ccToWeightedL1 μ ω h,
      (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω h).2 hh_bi⟩
  refine ⟨g, fun hzero => ?_⟩
  have h1 : weightedSphericalFourier g φ =
      ∫ x, (biInvariantAverageCc K uℂ x) * Φ₁ x ∂μ := by
    rw [weightedSphericalFourier_ccToWeightedL1 hω hh_bi φ, weightedCharacterFunctional_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hmw : mulWeight ω (h : G → ℂ) x = biInvariantAverageCc K uℂ x := by
      simp [h, mulWeight_apply, divWeightCc_apply, Complex.real_smul, ω.ne_zero]
    dsimp only; rw [hmw]
  rw [h1, integral_biInvariantAverageCc_mul_eq K hΦ₁_cont hΦ₁_bi uℂ] at hzero
  have hint_uΦ : Integrable (fun x => (u x : ℂ) * (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x)) μ :=
    ((Complex.continuous_ofReal.comp u.continuous).mul
      (continuous_const.mul hΦ₁_cont)).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have h0 := congrArg Complex.re (congrArg (starRingEnd ℂ (Φ₁ x₁) * ·) hzero)
  rw [mul_zero, Complex.zero_re, ← integral_const_mul] at h0
  have hmul_eq : (fun x => starRingEnd ℂ (Φ₁ x₁) * ((uℂ x) * Φ₁ x)) =
      fun x => (u x : ℂ) * (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x) := funext fun x => by
    simp only [uℂ, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]; ring
  rw [hmul_eq] at h0
  change Complex.reCLM (∫ x, (u x : ℂ) * (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x) ∂μ) = 0 at h0
  rw [← Complex.reCLM.integral_comp_comm hint_uΦ] at h0
  have hre : (∫ x, Complex.reCLM ((u x : ℂ) * (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x)) ∂μ) =
      ∫ x, u x * r x ∂μ := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    change Complex.re ((u x : ℂ) * (starRingEnd ℂ (Φ₁ x₁) * Φ₁ x)) = u x * r x
    simp [r, Complex.mul_re]
  rw [hre] at h0
  have hnn (x : G) : 0 ≤ u x * r x := by
    by_cases hx : x ∈ tsupport u
    · exact mul_nonneg (hu_nn x) (le_of_lt (hu_supp hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hne_pt : ∃ y : G, u y * r y ≠ 0 := by
    by_contra! hall
    have huz (y : G) : u y = 0 := by
      by_cases hy : y ∈ tsupport u
      · exact (mul_eq_zero.mp (hall y)).resolve_right (ne_of_gt (hu_supp hy))
      · exact image_eq_zero_of_notMem_tsupport hy
    have hz : ∫ x, u x ∂μ = 0 := by simp [huz]
    linarith [hu_int]
  obtain ⟨y, hy⟩ := hne_pt
  have hi_real : Integrable (fun x => u x * r x) μ :=
    (u.continuous.mul hr_cont).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  exact (MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (u.continuous.mul hr_cont)
    hi_real hnn hy).ne' h0

/-- **Theorem**: for a weighted Gelfand pair `(G, K, ω)` and a `ℂ`-linear map
`T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω`, `T` is a multiplier
(`IsPairMultiplier T`) iff there exists a unique symbol function
`b : BoundedWeightedSpherical K μ ω → ℂ` such that
`weightedSphericalFourier (T f) = b * weightedSphericalFourier f` for all
`f ∈ WeightedBiInvariantL1 μ K ω`. -/
theorem isPairMultiplier_iff_existsUnique_symbol {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω)
    {T : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hTlin : IsLinearMap ℂ T) :
    IsPairMultiplier T ↔
      ∃! b : BoundedWeightedSpherical K μ ω → ℂ,
        ∀ f : WeightedBiInvariantL1 μ K ω,
          weightedSphericalFourier (T f) = b * weightedSphericalFourier f := by
  have hω : ω.IsBiInvariant K := hgp.isBiInvariant_weight
  constructor
  · intro hT
    choose g hg using fun φ : BoundedWeightedSpherical K μ ω =>
      exists_weightedSphericalFourier_ne_zero hω φ
    let b : BoundedWeightedSpherical K μ ω → ℂ := fun φ =>
      weightedSphericalFourier (T (g φ)) φ / weightedSphericalFourier (g φ) φ
    refine ⟨b, fun f => ?_, fun r hr => ?_⟩
    · ext φ
      have hcomm : T f * g φ = T (g φ) * f := by
        calc T f * g φ = T (f * g φ) := (hT.map_mul_left f (g φ)).symm
          _ = T (g φ * f) := by rw [hgp.mul_comm f (g φ)]
          _ = T (g φ) * f := hT.map_mul_left (g φ) f
      have hf_eq := congrArg (fun u => weightedSphericalFourier u φ) hcomm
      rw [weightedSphericalFourier_mul hω, weightedSphericalFourier_mul hω,
        Pi.mul_apply, Pi.mul_apply] at hf_eq
      rw [Pi.mul_apply]
      dsimp only [b]
      rw [div_mul_eq_mul_div, eq_div_iff (hg φ)]
      exact hf_eq
    · ext φ
      have hrf := congrArg (fun u => u φ) (hr (g φ))
      have hbf : weightedSphericalFourier (T (g φ)) φ =
          b φ * weightedSphericalFourier (g φ) φ := by
        dsimp only [b]
        rw [div_mul_cancel₀ _ (hg φ)]
      rw [Pi.mul_apply] at hrf
      exact mul_right_cancel₀ (hg φ) (hrf.symm.trans hbf)
  · rintro ⟨b, hb, -⟩
    refine ⟨hTlin, fun f g => ?_⟩
    apply weightedSphericalFourier_injective hgp
    rw [hb (f * g), weightedSphericalFourier_mul hω, weightedSphericalFourier_mul hω, hb f]
    ext φ; simp only [Pi.mul_apply]; ring

/-- The unique Fourier symbol `b : BoundedWeightedSpherical K μ ω → ℂ` associated to a
multiplier `T : PairMultiplier μ K ω` on a weighted Gelfand pair `(G, K, ω)`. -/
def PairMultiplier.symbol {K : Subgroup G} [CompactSpace K] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    (T : PairMultiplier μ K ω) : BoundedWeightedSpherical K μ ω → ℂ :=
  Classical.choose ((isPairMultiplier_iff_existsUnique_symbol hgp
    ⟨fun x y => map_add T.toLinearMap x y, fun c x => map_smul T.toLinearMap c x⟩).mp
      T.isPairMultiplier).exists

/-- Fundamental Fourier-multiplier identity `𝓕^ω(T f) = T.symbol hgp * 𝓕^ω(f)`. -/
theorem PairMultiplier.weightedSphericalFourier_apply {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) (T : PairMultiplier μ K ω)
    (f : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier (T f) = T.symbol hgp * weightedSphericalFourier f :=
  Classical.choose_spec ((isPairMultiplier_iff_existsUnique_symbol hgp
    ⟨fun x y => map_add T.toLinearMap x y, fun c x => map_smul T.toLinearMap c x⟩).mp
      T.isPairMultiplier).exists f

/-- Uniqueness of the Fourier symbol `T.symbol hgp`. -/
theorem PairMultiplier.symbol_unique {K : Subgroup G} [CompactSpace K] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    (T : PairMultiplier μ K ω) {r : BoundedWeightedSpherical K μ ω → ℂ}
    (hr : ∀ f : WeightedBiInvariantL1 μ K ω,
      weightedSphericalFourier (T f) = r * weightedSphericalFourier f) :
    r = T.symbol hgp :=
  ((isPairMultiplier_iff_existsUnique_symbol hgp
    ⟨fun x y => map_add T.toLinearMap x y, fun c x => map_smul T.toLinearMap c x⟩).mp
      T.isPairMultiplier).unique hr (T.weightedSphericalFourier_apply hgp)

/-- **Final Theorem (Section 3.3, `main.tex` lines 622–625)**: for a weighted Gelfand pair
`(G, K, ω)` and `T, T' ∈ M(𝓛¹_ω(K \ G / K))`, `T f * T' g = T' f * T g` for all
`f, g ∈ 𝓛¹_ω(K \ G / K)`. -/
theorem pairMultiplier_mul_comm_apply {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    (T T' : PairMultiplier μ K ω) (f g : WeightedBiInvariantL1 μ K ω) :
    T f * T' g = T' f * T g := by
  calc T f * T' g = T (f * T' g) := (T.map_mul_left f (T' g)).symm
    _ = T (T' g * f) := by rw [hgp.mul_comm f (T' g)]
    _ = T (T' (g * f)) := by rw [T'.map_mul_left g f]
    _ = T (T' (f * g)) := by rw [hgp.mul_comm g f]
    _ = T (T' f * g) := by rw [T'.map_mul_left f g]
    _ = T (g * T' f) := by rw [hgp.mul_comm (T' f) g]
    _ = T g * T' f := T.map_mul_left g (T' f)
    _ = T' f * T g := hgp.mul_comm (T g) (T' f)

/-- Unbundled form of `pairMultiplier_mul_comm_apply` for `IsPairMultiplier` maps. -/
theorem isPairMultiplier_mul_comm_apply {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    {T T' : WeightedBiInvariantL1 μ K ω → WeightedBiInvariantL1 μ K ω}
    (hT : IsPairMultiplier T) (hT' : IsPairMultiplier T')
    (f g : WeightedBiInvariantL1 μ K ω) :
    T f * T' g = T' f * T g :=
  pairMultiplier_mul_comm_apply hgp
    (PairMultiplier.ofIsPairMultiplier hT) (PairMultiplier.ofIsPairMultiplier hT') f g

/-- Multiplication (composition) in `PairMultiplier μ K ω` is commutative for any weighted Gelfand
pair `(G, K, ω)`. -/
theorem pairMultiplier_mul_comm {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    (T T' : PairMultiplier μ K ω) :
    T * T' = T' * T := by
  apply PairMultiplier.ext; intro f
  refine FaithfulSMul.eq_of_smul_eq_smul
    (M := WeightedBiInvariantL1 μ K ω) (α := WeightedBiInvariantL1 μ K ω) fun g => ?_
  rw [smul_eq_mul, smul_eq_mul, PairMultiplier.mul_apply, PairMultiplier.mul_apply]
  have hstep (A B : PairMultiplier μ K ω) (u v : WeightedBiInvariantL1 μ K ω) :
      A (B u) * v = A u * B v := calc
    A (B u) * v = A (B u * v) := (A.map_mul_left (B u) v).symm
    _ = A (B (u * v)) := by rw [← B.map_mul_left]
    _ = A (B (v * u)) := by rw [hgp.mul_comm u v]
    _ = A (B v * u) := by rw [B.map_mul_left]
    _ = A (u * B v) := by rw [hgp.mul_comm (B v) u]
    _ = A u * B v := A.map_mul_left u (B v)
  calc T (T' f) * g = T f * T' g := hstep T T' f g
    _ = T' f * T g := pairMultiplier_mul_comm_apply hgp T T' f g
    _ = T' (T f) * g := (hstep T' T f g).symm

end MultiplierTheorems

/-! ### 3. Erratum 2 Counterexample on `(ℝ → Multiplicative (ZMod 2), ⊥, 1)` -/

section ErratumTwo

private local instance instDiscreteTopologyZModTwo : TopologicalSpace (ZMod 2) := ⊥
private local instance instDiscreteZModTwo : DiscreteTopology (ZMod 2) := ⟨rfl⟩
private local instance instTopologicalGroupZModTwo : IsTopologicalAddGroup (ZMod 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private abbrev UncountableCantorCube := ℝ → Multiplicative (ZMod 2)

private lemma zmodTwo_cases (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  have hz : z.toAdd = 0 ∨ z.toAdd = 1 := by
    have hfin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact hfin z.toAdd
  rcases hz with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))

private noncomputable def basisChar (r : ℝ) : UncountableCantorCube →* ℂ where
  toFun x := if x r = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    change (if x r * y r = 1 then (1 : ℂ) else -1) =
      (if x r = 1 then (1 : ℂ) else -1) * (if y r = 1 then (1 : ℂ) else -1)
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmodTwo_cases (x r) with hx | hx <;> rcases zmodTwo_cases (y r) with hy | hy <;>
      simp [hx, hy, ← ofAdd_add, h2]

private lemma basisChar_continuous (r : ℝ) : Continuous (basisChar r) := by
  have hfn : (basisChar r : UncountableCantorCube → ℂ) =
      (fun z : Multiplicative (ZMod 2) => if z = 1 then (1 : ℂ) else -1) ∘
        fun x : UncountableCantorCube => x r := rfl
  rw [hfn]
  exact continuous_of_discreteTopology.comp (continuous_apply r)

private noncomputable def basisSpherical {m : MeasurableSpace UncountableCantorCube}
    [BorelSpace UncountableCantorCube] (μ : Measure UncountableCantorCube)
    [μ.IsHaarMeasure] (r : ℝ) :
    BoundedWeightedSpherical (⊥ : Subgroup UncountableCantorCube) μ (1 : Weight _) :=
  ⟨basisChar r, by
    have h0 : (basisChar r : UncountableCantorCube → ℂ) ≠ 0 := fun h => by
      have h1 := congrFun h 1
      simp at h1
    have hsp : IsWeightedSpherical ⊥ μ 1 (basisChar r) := by
      refine ⟨h0, basisChar_continuous r, TauCeti.isBiInvariant_bot _, fun f g _ _ => ?_⟩
      simp only [weightedCharacterFunctional_def, mulWeight_one, weightedConvCc_one,
        MeasureTheory.haarConv_apply]
      have hswap : (∫ x, (∫ y, f y * g (y⁻¹ * x) ∂μ) * basisChar r x⁻¹ ∂μ) =
          ∫ x, ∫ y, f y * g (y⁻¹ * x) * basisChar r x⁻¹ ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only; rw [← integral_mul_const]
      rw [hswap]
      have hcF : Continuous (uncurry fun x y : UncountableCantorCube =>
          f y * g (y⁻¹ * x) * basisChar r x⁻¹) := by
        simp only [uncurry_def]
        exact ((f.continuous.comp continuous_snd).mul
          (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
          ((basisChar_continuous r).comp continuous_fst.inv)
      have hsF : HasCompactSupport (uncurry fun x y : UncountableCantorCube =>
          f y * g (y⁻¹ * x) * basisChar r x⁻¹) :=
        HasCompactSupport.of_compactSpace _
      rw [integral_integral_swap_of_hasCompactSupport hcF hsF]
      have hinner (y : UncountableCantorCube) :
          (∫ x, f y * g (y⁻¹ * x) * basisChar r x⁻¹ ∂μ) =
            (f y * basisChar r y⁻¹) * ∫ s, g s * basisChar r s⁻¹ ∂μ := by
        have h1 : (fun x => f y * g (y⁻¹ * x) * basisChar r x⁻¹) =
            fun x => f y * (g (y⁻¹ * x) * basisChar r x⁻¹) := funext fun x => mul_assoc _ _ _
        rw [h1, integral_const_mul, ← integral_mul_left_eq_self
          (fun x => g (y⁻¹ * x) * basisChar r x⁻¹) y]
        have h2 : (fun s => g (y⁻¹ * (y * s)) * basisChar r (y * s)⁻¹) =
            fun s => basisChar r y⁻¹ * (g s * basisChar r s⁻¹) := by
          ext s
          rw [inv_mul_cancel_left, mul_inv_rev, mul_comm s⁻¹ y⁻¹, map_mul]
          ring
        rw [h2, integral_const_mul]
        ring
      simp_rw [hinner, integral_mul_const]
    refine ⟨hsp, 1, fun x => ?_⟩
    simp only [mulWeight_one]
    dsimp [basisChar]
    split_ifs <;> norm_num⟩

/-- **Erratum 2 counterexample (`main.tex` line 615 proof step)**: on the compact Hausdorff abelian
weighted Gelfand pair `(ℝ → Multiplicative (ZMod 2), ⊥, 1)`, no single element
`g ∈ 𝓛¹_1(⊥ \ G / ⊥)` has everywhere-nonzero weighted spherical Fourier transform `𝓕^1(g)`.
Thus the proof step on line 615 of `main.tex` fails in general, even though Theorem
`\label{ab,ac}` itself holds unconditionally. -/
theorem exists_counterexample_no_global_nonvanishing_fourier :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (K : Subgroup G) (_ : CompactSpace K)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (ω : Weight G) (_ : IsWeightedGelfandPair G K μ ω),
      ∀ g : WeightedBiInvariantL1 μ K ω,
        ∃ φ : BoundedWeightedSpherical K μ ω, weightedSphericalFourier g φ = 0 := by
  let _ : MeasurableSpace UncountableCantorCube := borel UncountableCantorCube
  have _ : BorelSpace UncountableCantorCube := ⟨rfl⟩
  let μ : Measure UncountableCantorCube := Measure.haar
  have hgp : IsWeightedGelfandPair UncountableCantorCube ⊥ μ 1 := by
    rw [isWeightedGelfandPair_iff]
    exact ⟨Weight.isBiInvariant_one ⊥, fun f g => WeightedBiInvariantL1.ext <| by
      simpa using WeightedL1.mul_comm_of_commGroup f.1 g.1⟩
  refine ⟨UncountableCantorCube, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⊥, inferInstance, μ, inferInstance, inferInstance,
    1, hgp, fun g => ?_⟩
  by_contra! hne
  let S : ℕ → Set ℝ := fun n =>
    {r : ℝ | 1 / (n + 1 : ℝ) ≤ ‖weightedSphericalFourier g (basisSpherical μ r)‖}
  have hunion : (⋃ n : ℕ, S n) = Set.univ := by
    ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hpos : 0 < ‖weightedSphericalFourier g (basisSpherical μ r)‖ :=
      norm_pos_iff.mpr (hne (basisSpherical μ r))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, hn.le⟩
  have hinf : ∃ n : ℕ, (S n).Infinite := by
    by_contra! hfin
    have hcount : (⋃ n : ℕ, S n).Countable :=
      Set.countable_iUnion fun n => (hfin n).countable
    rw [hunion] at hcount
    exact not_countable_univ_iff.mpr inferInstance hcount
  obtain ⟨n, hn_inf⟩ := hinf
  have hd : DenseRange (WeightedL1.ccToWeightedL1 μ (1 : Weight UncountableCantorCube)) :=
    WeightedL1.denseRange_ccToWeightedL1
  let δ₁ : ℝ := 1 / (3 * (n + 1 : ℝ))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨u, hu_dist⟩ := Metric.denseRange_iff.1 hd g.toWeightedL1 δ₁ hδ₁
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := 1 / (3 * (n + 1 : ℝ) * M)
  have hε : 0 < ε := by positivity
  have hcov : ∀ x : UncountableCantorCube, ∃ F : Finset ℝ,
      ∀ y : UncountableCantorCube, (∀ i ∈ F, y i = x i) → ‖u y - u x‖ < ε / 2 := by
    intro x
    have hopen : IsOpen (u ⁻¹' Metric.ball (u x) (ε / 2)) :=
      Metric.isOpen_ball.preimage u.continuous
    obtain ⟨I, U, hUo, hI_sub⟩ :=
      isOpen_pi_iff.mp hopen x (Metric.mem_ball_self (by positivity))
    refine ⟨I, fun y hy => ?_⟩
    have hyI : y ∈ (I : Set ℝ).pi U := fun i hi => by
      rw [hy i hi]; exact (hUo i hi).2
    simpa [dist_eq_norm] using Metric.mem_ball.mp (hI_sub hyI)
  choose F_pt hF_pt using hcov
  let U_pt : UncountableCantorCube → Set UncountableCantorCube := fun x =>
    {y : UncountableCantorCube | ∀ i ∈ F_pt x, y i = x i}
  have hU_open (x : UncountableCantorCube) : IsOpen (U_pt x) := by
    have hset : U_pt x = (F_pt x : Set ℝ).pi fun i => {x i} := by
      ext y; simp [U_pt]
    rw [hset]
    exact isOpen_set_pi (F_pt x).finite_toSet fun i _ => isOpen_discrete _
  have hU_mem (x : UncountableCantorCube) : x ∈ U_pt x := fun _ _ => rfl
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover U_pt hU_open
    fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  let F : Finset ℝ := T.biUnion F_pt
  obtain ⟨r, hr_mem, hr_notF⟩ := (hn_inf.sdiff F.finite_toSet).nonempty
  have hrF : r ∉ F := hr_notF
  have h_unif (x y : UncountableCantorCube) (hagree : ∀ i ∈ F, x i = y i) :
      ‖u x - u y‖ < ε := by
    have hx_cov := hT_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨x₀, hx₀T, hxU⟩ := hx_cov
    have hyU : y ∈ U_pt x₀ := fun i hi => by
      have hiF : i ∈ F := Finset.mem_biUnion.mpr ⟨x₀, hx₀T, hi⟩
      rw [← hagree i hiF]; exact hxU i hi
    calc ‖u x - u y‖ = ‖(u x - u x₀) - (u y - u x₀)‖ := by ring_nf
      _ ≤ ‖u x - u x₀‖ + ‖u y - u x₀‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hF_pt x₀ x hxU) (hF_pt x₀ y hyU)
      _ = ε := add_halves ε
  let er : UncountableCantorCube := fun i => if i = r then Multiplicative.ofAdd 1 else 1
  have her_agree (x : UncountableCantorCube) (i : ℝ) (hi : i ∈ F) : (er * x) i = x i := by
    have hir : i ≠ r := fun h => hrF (h ▸ hi)
    simp [er, hir]
  have her_flip (x : UncountableCantorCube) : basisChar r (er * x) = - basisChar r x := by
    rw [map_mul]
    have hval : basisChar r er = -1 := by
      change (if er r = 1 then (1 : ℂ) else -1) = -1
      have hne1 : er r ≠ 1 := by
        simp only [er, ↓reduceIte]
        intro h; exact one_ne_zero (congrArg Multiplicative.toAdd h)
      simp [hne1]
    rw [hval]; ring
  have hchar_inv (x : UncountableCantorCube) : basisChar r x⁻¹ = basisChar r x := by
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rcases zmodTwo_cases (x r) with hx | hx <;> simp [basisChar, hx, ← ofAdd_neg, hneg]
  have hint_u_eq : ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ =
      (1 / 2 : ℂ) * ∫ x, ((u x : ℂ) - u (er * x)) * basisChar r x⁻¹ ∂μ := by
    have hshift : ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ =
        - ∫ x, (u (er * x) : ℂ) * basisChar r x⁻¹ ∂μ := by
      rw [← integral_mul_left_eq_self (fun x => (u x : ℂ) * basisChar r x⁻¹) er,
        ← integral_neg]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [hchar_inv (er * x), her_flip x, hchar_inv x]; ring
    have htwo : (2 : ℂ) * ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ =
        ∫ x, ((u x : ℂ) - u (er * x)) * basisChar r x⁻¹ ∂μ := by
      have hi1 : Integrable (fun x : UncountableCantorCube => (u x : ℂ) * basisChar r x⁻¹) μ :=
        (u.continuous.mul ((basisChar_continuous r).comp continuous_inv)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable
          (fun x : UncountableCantorCube => (u (er * x) : ℂ) * basisChar r x⁻¹) μ :=
        ((u.continuous.comp (continuous_const_mul er)).mul
          ((basisChar_continuous r).comp continuous_inv)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc (2 : ℂ) * ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ
          = (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ) +
              (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ) := two_mul _
        _ = (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ) +
              (- ∫ x, (u (er * x) : ℂ) * basisChar r x⁻¹ ∂μ) :=
            congrArg (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ + ·) hshift
        _ = (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ) -
              ∫ x, (u (er * x) : ℂ) * basisChar r x⁻¹ ∂μ := (sub_eq_add_neg _ _).symm
        _ = ∫ x, ((u x : ℂ) * basisChar r x⁻¹ - u (er * x) * basisChar r x⁻¹) ∂μ :=
              (integral_sub hi1 hi2).symm
        _ = ∫ x, ((u x : ℂ) - u (er * x)) * basisChar r x⁻¹ ∂μ := by
              refine integral_congr_ae (.of_forall fun x => ?_); ring
    rw [← htwo]; ring
  have hu_norm_bd : ‖∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ‖ ≤ (ε / 2) * (μ Set.univ).toReal := by
    rw [hint_u_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hi_diff : Integrable
        (fun x : UncountableCantorCube => ((u x : ℂ) - u (er * x)) * basisChar r x⁻¹) μ :=
      (((u.continuous.sub (u.continuous.comp (continuous_const_mul er))).mul
        ((basisChar_continuous r).comp continuous_inv))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt_bd (x : UncountableCantorCube) :
        ‖((u x : ℂ) - u (er * x)) * basisChar r x⁻¹‖ ≤ ε := by
      rw [norm_mul, show ‖basisChar r x⁻¹‖ = 1 by
        dsimp [basisChar]; split_ifs <;> norm_num, mul_one, norm_sub_rev]
      exact (h_unif (er * x) x (her_agree x)).le
    have hmono := (norm_integral_le_integral_norm _).trans
      (integral_mono hi_diff.norm (integrable_const ε) hpt_bd)
    rw [integral_const, smul_eq_mul, Measure.real, mul_comm (μ Set.univ).toReal ε] at hmono
    calc (1 / 2 : ℝ) * ‖∫ x, ((u x : ℂ) - u (er * x)) * basisChar r x⁻¹ ∂μ‖
        ≤ (1 / 2 : ℝ) * (ε * (μ Set.univ).toReal) := by gcongr
      _ = (ε / 2) * (μ Set.univ).toReal := by ring
  have hgu : ‖weightedSphericalFourier g (basisSpherical μ r) -
      ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ‖ < δ₁ := by
    let uW : WeightedBiInvariantL1 μ ⊥ 1 :=
      ⟨WeightedL1.ccToWeightedL1 μ 1 u,
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff (⊥ : Subgroup _)
          (Weight.isBiInvariant_one ⊥) u).2 (TauCeti.isBiInvariant_bot u)⟩
    have huW_ft : weightedSphericalFourier uW (basisSpherical μ r) =
        ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ := by
      rw [weightedSphericalFourier_ccToWeightedL1 (Weight.isBiInvariant_one ⊥)
        (TauCeti.isBiInvariant_bot u) (basisSpherical μ r), weightedCharacterFunctional_def]
      simp only [mulWeight_one]; rfl
    rw [← huW_ft, ← Pi.sub_apply, ← weightedSphericalFourier_sub]
    have hbd := norm_weightedSphericalFourier_apply_le (g - uW) (basisSpherical μ r) (C := 1)
      fun x => by
        change ‖mulWeight (1 : Weight _) (basisChar r) x‖ ≤ 1
        simp only [mulWeight_one]
        dsimp [basisChar]; split_ifs <;> norm_num
    rw [one_mul, WeightedBiInvariantL1.norm_def, WeightedBiInvariantL1.toWeightedL1_sub,
      ← dist_eq_norm] at hbd
    exact hbd.trans_lt hu_dist
  have htotal : ‖weightedSphericalFourier g (basisSpherical μ r)‖ < 1 / (n + 1 : ℝ) := by
    have htri : ‖weightedSphericalFourier g (basisSpherical μ r)‖ ≤
        ‖weightedSphericalFourier g (basisSpherical μ r) -
          ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ‖ +
        ‖∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ‖ := by
      simpa using norm_add_le
        (weightedSphericalFourier g (basisSpherical μ r) - ∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ)
        (∫ x, (u x : ℂ) * basisChar r x⁻¹ ∂μ)
    have hεM : (ε / 2) * (μ Set.univ).toReal < 1 / (3 * (n + 1 : ℝ)) := by
      have hlt : (μ Set.univ).toReal < M := by dsimp [M]; linarith
      have hdiv : (μ Set.univ).toReal / M < 1 := (div_lt_one hM_pos).mpr hlt
      calc (ε / 2) * (μ Set.univ).toReal
          = (1 / 2) * (1 / (3 * (n + 1 : ℝ))) * ((μ Set.univ).toReal / M) := by
            dsimp [ε]; field_simp
        _ ≤ (1 / 2) * (1 / (3 * (n + 1 : ℝ))) * 1 := by gcongr
        _ < 1 / (3 * (n + 1 : ℝ)) := by
            have hp : (0 : ℝ) < 1 / (3 * (n + 1 : ℝ)) := by positivity
            linarith
    have h23 : δ₁ + 1 / (3 * (n + 1 : ℝ)) < 1 / (n + 1 : ℝ) := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      dsimp [δ₁]
      rw [show (1 / (3 * (n + 1 : ℝ)) : ℝ) + 1 / (3 * (n + 1 : ℝ)) = 2 / (3 * (n + 1 : ℝ)) by
        ring, div_lt_div_iff₀ (by positivity) hpos]
      linarith
    linarith
  exact not_lt_of_ge hr_mem htotal

end ErratumTwo

/-! ### 4. Remark on $\theta(x) = x^{-1}$ for Abelian Groups (`main.tex` lines 320–322) -/

section AbelianInvRemark

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Remark (`main.tex`, lines 320–322)**: when `G` is abelian, group inversion `x ↦ x⁻¹` is a
continuous involutive automorphism (`ContinuousMulEquiv.inv G`), and `ω^θ = ω` is symmetricity
`ω.compInv = ω`, yielding `(f̌ ∗_ω ȟ) = (f ∗_ω h)̌`. -/
theorem weightedConvCc_compInv_of_commGroup {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (hω_sym : ω.compInv = ω) (f h : C_c(G, ℂ)) :
    weightedConvCc μ ω (compInvCc f) (compInvCc h) = compInvCc (weightedConvCc μ ω f h) := by
  let θ : G ≃ₜ* G :=
    { toEquiv := MulEquiv.inv G
      map_mul' := fun x y => by simp [mul_comm]
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }
  have hθ : Function.Involutive θ := fun x => inv_inv x
  have hθx (x : G) : θ x = x⁻¹ := rfl
  have hωθ : ω.compAut θ = ω := by
    ext x
    change ω (θ x) = ω x
    rw [hθx]
    simpa [Weight.compInv_apply] using congrFun (congrArg DFunLike.coe hω_sym) x
  have hcomp (u : C_c(G, ℂ)) : compAutCc θ u = compInvCc u := by
    ext x; rfl
  have hth := weightedConvCc_compAut (μ := μ) θ hθ hωθ f h
  rwa [hcomp f, hcomp h, hcomp (weightedConvCc μ ω f h)] at hth

end AbelianInvRemark

/-! ### 5. Intended-Domain Non-Abelian Witness: `(ℝ ⋊ {±1}, {±1}, 1 + x²)` -/

section NonAbelianWitness

/-- The 1D Euclidean motion group `ℝ ⋊ {±1}` (`false = +1`, `true = -1`), a non-abelian,
non-compact, locally compact Hausdorff topological group. -/
@[ext]
structure EuclideanOneGroup where
  /-- Translation coordinate in `ℝ`. -/
  shift : ℝ
  /-- Reflection parity (`false` = identity, `true` = negation). -/
  reflect : Bool
  deriving DecidableEq

namespace EuclideanOneGroup

instance : One EuclideanOneGroup := ⟨⟨0, false⟩⟩

instance : Mul EuclideanOneGroup where
  mul a b := ⟨a.shift + (if a.reflect then -b.shift else b.shift), xor a.reflect b.reflect⟩

instance : Inv EuclideanOneGroup where
  inv a := ⟨if a.reflect then a.shift else -a.shift, a.reflect⟩

@[simp] lemma one_shift : (1 : EuclideanOneGroup).shift = 0 := rfl
@[simp] lemma one_reflect : (1 : EuclideanOneGroup).reflect = false := rfl
@[simp] lemma mul_shift (a b : EuclideanOneGroup) :
    (a * b).shift = a.shift + (if a.reflect then -b.shift else b.shift) := rfl
@[simp] lemma mul_reflect (a b : EuclideanOneGroup) :
    (a * b).reflect = xor a.reflect b.reflect := rfl
@[simp] lemma inv_shift (a : EuclideanOneGroup) :
    (a⁻¹).shift = if a.reflect then a.shift else -a.shift := rfl
@[simp] lemma inv_reflect (a : EuclideanOneGroup) : (a⁻¹).reflect = a.reflect := rfl

instance : Group EuclideanOneGroup where
  mul_assoc a b c := by
    rcases a with ⟨as, ar⟩; rcases b with ⟨bs, br⟩; rcases c with ⟨cs, cr⟩
    ext
    · cases ar <;> cases br <;> cases cr <;> simp <;> ring
    · cases ar <;> cases br <;> cases cr <;> simp
  one_mul a := by
    rcases a with ⟨as, ar⟩
    ext <;> simp
  mul_one a := by
    rcases a with ⟨as, ar⟩
    ext <;> cases ar <;> simp
  inv_mul_cancel a := by
    rcases a with ⟨as, ar⟩
    ext <;> cases ar <;> simp

/-- Underlying equivalence identifying `EuclideanOneGroup` with `ℝ × Bool`. -/
def toProdEquiv : EuclideanOneGroup ≃ ℝ × Bool where
  toFun g := (g.shift, g.reflect)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace EuclideanOneGroup :=
  TopologicalSpace.induced toProdEquiv inferInstance

/-- Homeomorphism `EuclideanOneGroup ≃ₜ ℝ × Bool`. -/
def toProdHomeo : EuclideanOneGroup ≃ₜ ℝ × Bool :=
  Equiv.toHomeomorphOfIsInducing toProdEquiv ⟨rfl⟩

@[simp] lemma toProdHomeo_apply (g : EuclideanOneGroup) :
    toProdHomeo g = (g.shift, g.reflect) := rfl

instance : T2Space EuclideanOneGroup := toProdHomeo.symm.t2Space
instance : LocallyCompactSpace EuclideanOneGroup :=
  toProdHomeo.isClosedEmbedding.locallyCompactSpace
instance : SecondCountableTopology EuclideanOneGroup :=
  toProdHomeo.isEmbedding.secondCountableTopology
instance : MeasurableSpace EuclideanOneGroup := borel EuclideanOneGroup
instance : BorelSpace EuclideanOneGroup := ⟨rfl⟩

/-- Continuity of the translation coordinate `shift : EuclideanOneGroup → ℝ`. -/
@[fun_prop]
lemma continuous_shift : Continuous EuclideanOneGroup.shift :=
  continuous_fst.comp toProdHomeo.continuous

/-- Continuity of the reflection parity `reflect : EuclideanOneGroup → Bool`. -/
@[fun_prop]
lemma continuous_reflect : Continuous EuclideanOneGroup.reflect :=
  continuous_snd.comp toProdHomeo.continuous

/-- Continuity of the coordinate slice `t ↦ ⟨t, b⟩` into `EuclideanOneGroup`. -/
@[fun_prop]
lemma continuous_mk_left (b : Bool) :
    Continuous fun t : ℝ => (⟨t, b⟩ : EuclideanOneGroup) :=
  toProdHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const)

instance : IsTopologicalGroup EuclideanOneGroup where
  continuous_mul := toProdHomeo.isInducing.continuous_iff.mpr <| by
    have hc1 : Continuous fun p : EuclideanOneGroup × EuclideanOneGroup => p.1.shift :=
      continuous_shift.comp continuous_fst
    have hc2 : Continuous fun p : EuclideanOneGroup × EuclideanOneGroup => p.1.reflect :=
      continuous_reflect.comp continuous_fst
    have hc3 : Continuous fun p : EuclideanOneGroup × EuclideanOneGroup => p.2.shift :=
      continuous_shift.comp continuous_snd
    have hc4 : Continuous fun p : EuclideanOneGroup × EuclideanOneGroup => p.2.reflect :=
      continuous_reflect.comp continuous_snd
    have hsign : Continuous fun p : EuclideanOneGroup × EuclideanOneGroup =>
        if p.1.reflect then -p.2.shift else p.2.shift := by
      have hcond : (fun p : EuclideanOneGroup × EuclideanOneGroup =>
          if p.1.reflect then -p.2.shift else p.2.shift) =
          fun p => (if p.1.reflect then (-1 : ℝ) else 1) * p.2.shift := by
        ext p; cases p.1.reflect <;> simp
      rw [hcond]
      exact ((continuous_of_discreteTopology
        (f := fun b : Bool => if b then (-1 : ℝ) else 1)).comp hc2).mul hc3
    exact (hc1.add hsign).prodMk
      ((continuous_of_discreteTopology (α := Bool × Bool) (β := Bool)
        (f := fun q => xor q.1 q.2)).comp (hc2.prodMk hc4))
  continuous_inv := toProdHomeo.isInducing.continuous_iff.mpr <| by
    have hmap : (⇑toProdHomeo ∘ fun g : EuclideanOneGroup => g⁻¹) =
        fun g => ((if g.reflect then (1 : ℝ) else -1) * g.shift, g.reflect) := by
      funext g; rcases g with ⟨gs, gb⟩; cases gb <;> simp [toProdHomeo_apply]
    rw [hmap]
    exact (((continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp continuous_reflect).mul
      continuous_shift).prodMk continuous_reflect

/-- The reflection subgroup `K = {(0, false), (0, true)} ≅ ℤ/2ℤ` of `EuclideanOneGroup`. -/
def reflSubgroup : Subgroup EuclideanOneGroup where
  carrier := {g : EuclideanOneGroup | g.shift = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mul_shift, ha, hb]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [inv_shift, ha]

@[simp] lemma mem_reflSubgroup_iff (g : EuclideanOneGroup) :
    g ∈ reflSubgroup ↔ g.shift = 0 := Iff.rfl

instance : Fintype reflSubgroup where
  elems := {⟨⟨0, false⟩, rfl⟩, ⟨⟨0, true⟩, rfl⟩}
  complete x := by
    obtain ⟨⟨s, b⟩, hs⟩ := x
    change s = 0 at hs; subst hs
    cases b <;> simp

instance : CompactSpace reflSubgroup := inferInstance

/-- Non-constant `K`-bi-invariant continuous weight `ω(x, ε) = 1 + x²` with `ω(1) = 1`. -/
def quadWeight : Weight EuclideanOneGroup where
  toFun g := 1 + g.shift ^ 2
  continuous_toFun := continuous_const.add (continuous_shift.pow 2)
  pos' g := by positivity

@[simp] lemma quadWeight_apply (g : EuclideanOneGroup) : quadWeight g = 1 + g.shift ^ 2 := rfl

/-- Normalization `quadWeight 1 = 1`. -/
lemma quadWeight_one : quadWeight (1 : EuclideanOneGroup) = 1 := by simp

/-- The weight `quadWeight` is `reflSubgroup`-bi-invariant. -/
lemma quadWeight_isBiInvariant : quadWeight.IsBiInvariant reflSubgroup := by
  rw [Weight.isBiInvariant_iff]
  intro ⟨gs, gb⟩ ⟨⟨ks₁, kb₁⟩, hk₁⟩ ⟨⟨ks₂, kb₂⟩, hk₂⟩
  change ks₁ = 0 at hk₁; change ks₂ = 0 at hk₂
  subst hk₁; subst hk₂
  simp only [quadWeight_apply, mul_shift, mul_reflect]
  cases kb₁ <;> cases gb <;> simp [sq]

/-- Double-coset condition `g ∈ K * {g⁻¹} * K` for `θ = id` on `(EuclideanOneGroup, reflSubgroup)`.
-/
lemma quadWeight_inv_doubleCoset (g : EuclideanOneGroup) :
    (ContinuousMulEquiv.refl EuclideanOneGroup) g ∈
      (reflSubgroup : Set EuclideanOneGroup) * {g⁻¹} *
        (reflSubgroup : Set EuclideanOneGroup) := by
  rcases g with ⟨x, b⟩
  cases b
  · refine Set.mem_mul.mpr ⟨⟨x, true⟩, Set.mem_mul.mpr ⟨⟨0, true⟩, rfl, ⟨-x, false⟩, rfl, ?_⟩,
      ⟨0, true⟩, rfl, ?_⟩ <;> ext <;> simp
  · refine Set.mem_mul.mpr ⟨⟨x, true⟩, Set.mem_mul.mpr ⟨⟨0, false⟩, rfl, ⟨x, true⟩, rfl, ?_⟩,
      ⟨0, false⟩, rfl, ?_⟩ <;> ext <;> simp

private lemma haarProb_reflSubgroup_eq_half (k : reflSubgroup) :
    (haarProb reflSubgroup).real {k} = 1 / 2 := by
  let s : reflSubgroup := ⟨⟨0, true⟩, rfl⟩
  have hdisj : Disjoint ({(1 : reflSubgroup)} : Set reflSubgroup) {s} := by
    simp only [Set.disjoint_singleton]
    intro h; have := congrArg (fun u : reflSubgroup => u.1.reflect) h; simp [s] at this
  have hunion : ({(1 : reflSubgroup)} : Set reflSubgroup) ∪ {s} = Set.univ := by
    ext ⟨⟨x, b⟩, hx⟩
    change x = 0 at hx; subst hx
    cases b <;> simp [s, show (1 : reflSubgroup) = ⟨⟨0, false⟩, rfl⟩ from rfl]
  have h1s : haarProb reflSubgroup {s} = haarProb reflSubgroup {(1 : reflSubgroup)} := by
    have hm := MeasureTheory.map_mul_left_eq_self (haarProb reflSubgroup) s
    have happly := congrArg (fun ν : Measure reflSubgroup => ν {s}) hm
    rw [Measure.map_apply (continuous_const_mul s).measurable (measurableSet_singleton s)] at happly
    have hpre : (fun u : reflSubgroup => s * u) ⁻¹' {s} = {1} := by
      ext u; simp
    rw [hpre] at happly; exact happly.symm
  have hsum : haarProb reflSubgroup {1} + haarProb reflSubgroup {s} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton s), hunion, measure_univ]
  have h2 : (2 : ℝ≥0∞) * haarProb reflSubgroup {1} = 1 := by
    rw [two_mul]; conv_rhs => rw [← hsum, h1s]
  have h1_val : (haarProb reflSubgroup).real {1} = 1 / 2 := by
    rw [Measure.real_def]
    have h2r := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h2r
    linarith
  have hk_case : k = 1 ∨ k = s := by
    rcases k with ⟨⟨x, b⟩, hx⟩; change x = 0 at hx; subst hx
    cases b <;> simp [s, show (1 : reflSubgroup) = ⟨⟨0, false⟩, rfl⟩ from rfl]
  rcases hk_case with rfl | rfl
  · exact h1_val
  · rw [Measure.real_def, h1s, ← Measure.real_def]; exact h1_val

/-- Coset-cosine `ω`-spherical functions `φ_λ(x, ε) = cos(λ x) / (1 + x²)`. -/
noncomputable def sphericalCos (lam : ℝ) (g : EuclideanOneGroup) : ℂ :=
  (Real.cos (lam * g.shift) : ℂ) / (quadWeight g : ℂ)

/-- Continuity of `sphericalCos lam`. -/
lemma sphericalCos_continuous (lam : ℝ) : Continuous (sphericalCos lam) := by
  refine (Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_const.mul continuous_shift))).div
    (Complex.continuous_ofReal.comp quadWeight.continuous) fun g => ?_
  exact Complex.ofReal_ne_zero.mpr (quadWeight.ne_zero g)

/-- `reflSubgroup`-bi-invariance of `sphericalCos lam`. -/
lemma sphericalCos_isBiInvariant (lam : ℝ) :
    TauCeti.IsBiInvariant reflSubgroup (sphericalCos lam) := by
  rw [TauCeti.isBiInvariant_iff]
  intro ⟨gs, gb⟩ ⟨⟨ks₁, kb₁⟩, hk₁⟩ ⟨⟨ks₂, kb₂⟩, hk₂⟩
  change ks₁ = 0 at hk₁; change ks₂ = 0 at hk₂
  subst hk₁; subst hk₂
  have hw : quadWeight ((⟨⟨0, kb₁⟩, rfl⟩ : reflSubgroup) * (⟨gs, gb⟩ : EuclideanOneGroup) *
      (⟨⟨0, kb₂⟩, rfl⟩ : reflSubgroup)) = quadWeight ⟨gs, gb⟩ :=
    quadWeight_isBiInvariant.apply ⟨gs, gb⟩ ⟨⟨0, kb₁⟩, rfl⟩ ⟨⟨0, kb₂⟩, rfl⟩
  simp only [sphericalCos, hw, mul_shift, zero_add]
  cases kb₁ <;> cases gb <;> simp [Real.cos_neg]

/-- Product identity `𝓜_ω(sphericalCos lam) g = cos(lam * g.shift)`. -/
lemma mulWeight_sphericalCos (lam : ℝ) (g : EuclideanOneGroup) :
    mulWeight quadWeight (sphericalCos lam) g = (Real.cos (lam * g.shift) : ℂ) := by
  simp only [mulWeight_apply, sphericalCos, Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (quadWeight.ne_zero g))]

end EuclideanOneGroup

/-- **Joint non-degenerate intended-domain witness**:
`(EuclideanOneGroup, reflSubgroup, quadWeight)` is a non-abelian, non-compact locally compact
Hausdorff weighted Gelfand pair with a nontrivial compact subgroup `K ≠ ⊥`, a non-constant
`K`-bi-invariant weight `ω` satisfying `ω 1 = 1`, distinct bounded `ω`-spherical functions
`φ₀ ≠ φ₁` in `S^b_ω(G, K)`, a nonzero element `f₀` in `𝓛¹_ω(K \ G / K)`, and a non-scalar
multiplier `T = mulLeft f₀ ∈ M(𝓛¹_ω(K \ G / K))` whose Fourier symbol `b` separates
`φ₀` and `φ₁`. -/
theorem exists_nonabelian_weightedGelfandPair_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (K : Subgroup G) (_ : CompactSpace K)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (ω : Weight G) (hgp : IsWeightedGelfandPair G K μ ω)
      (φ₀ φ₁ : BoundedWeightedSpherical K μ ω) (f₀ : WeightedBiInvariantL1 μ K ω)
      (T : PairMultiplier μ K ω),
      (∃ a b : G, a * b ≠ b * a) ∧ K ≠ ⊥ ∧ ω 1 = 1 ∧ (∃ x : G, ω x ≠ ω 1) ∧
      φ₀ ≠ φ₁ ∧ f₀ ≠ 0 ∧ T ≠ 0 ∧
      T.symbol hgp φ₀ ≠ T.symbol hgp φ₁ := by
  let μ : Measure EuclideanOneGroup := Measure.haar
  have hgp : IsWeightedGelfandPair EuclideanOneGroup EuclideanOneGroup.reflSubgroup μ
      EuclideanOneGroup.quadWeight :=
    isWeightedGelfandPair_of_involutive_aut EuclideanOneGroup.reflSubgroup μ
      EuclideanOneGroup.quadWeight EuclideanOneGroup.quadWeight_isBiInvariant
      (ContinuousMulEquiv.refl EuclideanOneGroup) (fun _ => rfl) (by ext g; rfl)
      EuclideanOneGroup.quadWeight_inv_doubleCoset
  have hmk_sph (lam : ℝ) : IsBoundedWeightedSpherical EuclideanOneGroup.reflSubgroup μ
      EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos lam) := by
    have h0 : EuclideanOneGroup.sphericalCos lam ≠ 0 := fun h => by
      have h1 := congrFun h 1
      simp [EuclideanOneGroup.sphericalCos] at h1
    have hsp : IsWeightedSpherical EuclideanOneGroup.reflSubgroup μ
        EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos lam) := by
      rw [isWeightedSpherical_iff_integral_mul hgp h0
        (EuclideanOneGroup.sphericalCos_continuous lam)
        (EuclideanOneGroup.sphericalCos_isBiInvariant lam)]
      intro ⟨xs, xb⟩ ⟨ys, yb⟩
      have hcont : Continuous fun k : EuclideanOneGroup.reflSubgroup =>
          mulWeight EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos lam)
            ((⟨xs, xb⟩ : EuclideanOneGroup) * (k : EuclideanOneGroup) * ⟨ys, yb⟩) :=
        (continuous_mulWeight (EuclideanOneGroup.sphericalCos_continuous lam)).comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      have hint : Integrable (fun k : EuclideanOneGroup.reflSubgroup =>
          mulWeight EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos lam)
            ((⟨xs, xb⟩ : EuclideanOneGroup) * (k : EuclideanOneGroup) * ⟨ys, yb⟩))
          (haarProb EuclideanOneGroup.reflSubgroup) :=
        TauCeti.integrable_continuousMap _ ⟨_, hcont⟩
      rw [integral_fintype hint]
      simp only [EuclideanOneGroup.mulWeight_sphericalCos]
      let k0 : EuclideanOneGroup.reflSubgroup := ⟨⟨0, false⟩, rfl⟩
      let k1 : EuclideanOneGroup.reflSubgroup := ⟨⟨0, true⟩, rfl⟩
      have huniv : (Finset.univ : Finset EuclideanOneGroup.reflSubgroup) = {k0, k1} := by
        ext ⟨⟨s, b⟩, hs⟩; change s = 0 at hs; subst hs; cases b <;> simp [k0, k1]
      have hne01 : k0 ≠ k1 := fun h => by
        have := congrArg (fun u : EuclideanOneGroup.reflSubgroup => u.1.reflect) h
        simp [k0, k1] at this
      rw [huniv, Finset.sum_pair hne01, EuclideanOneGroup.haarProb_reflSubgroup_eq_half k0,
        EuclideanOneGroup.haarProb_reflSubgroup_eq_half k1]
      simp only [k0, k1, Complex.real_smul, EuclideanOneGroup.mul_shift,
        EuclideanOneGroup.mul_reflect, Bool.xor_false, Bool.xor_true]
      cases xb
      · norm_cast
        have htrig : (2⁻¹ : ℝ) * Real.cos (lam * (xs + ys)) +
            (2⁻¹ : ℝ) * Real.cos (lam * (xs + -ys)) =
            Real.cos (lam * xs) * Real.cos (lam * ys) := by
          rw [show lam * (xs + ys) = lam * xs + lam * ys by ring,
            show lam * (xs + -ys) = lam * xs - lam * ys by ring,
            Real.cos_add, Real.cos_sub]
          ring
        simp [htrig]
      · norm_cast
        have htrig : (2⁻¹ : ℝ) * Real.cos (lam * (xs + -ys)) +
            (2⁻¹ : ℝ) * Real.cos (lam * (xs + ys)) =
            Real.cos (lam * xs) * Real.cos (lam * ys) := by
          rw [show lam * (xs + ys) = lam * xs + lam * ys by ring,
            show lam * (xs + -ys) = lam * xs - lam * ys by ring,
            Real.cos_add, Real.cos_sub]
          ring
        simp [htrig]
    refine ⟨hsp, 1, fun x => ?_⟩
    rw [EuclideanOneGroup.mulWeight_sphericalCos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  let φ₀ : BoundedWeightedSpherical EuclideanOneGroup.reflSubgroup μ
      EuclideanOneGroup.quadWeight := ⟨EuclideanOneGroup.sphericalCos 0, hmk_sph 0⟩
  let φ₁ : BoundedWeightedSpherical EuclideanOneGroup.reflSubgroup μ
      EuclideanOneGroup.quadWeight := ⟨EuclideanOneGroup.sphericalCos 1, hmk_sph 1⟩
  let U : Set EuclideanOneGroup := {g : EuclideanOneGroup | |g.shift| < 1 / 4}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (continuous_abs.comp EuclideanOneGroup.continuous_shift)
  have h1U : (1 : EuclideanOneGroup) ∈ U := by simp [U]
  obtain ⟨u, hu_nn, hu_supp, hu_int⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ (hU_open.mem_nhds h1U)
  let uℂ : C_c(EuclideanOneGroup, ℂ) :=
    ⟨⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩,
      u.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  let fCc : C_c(EuclideanOneGroup, ℂ) :=
    divWeightCc EuclideanOneGroup.quadWeight
      (biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ)
  have hfCc_bi : TauCeti.IsBiInvariant EuclideanOneGroup.reflSubgroup fCc :=
    (isBiInvariant_divWeightCc_iff (E := ℂ) EuclideanOneGroup.quadWeight_isBiInvariant).2
      (isBiInvariant_biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ)
  let f₀ : WeightedBiInvariantL1 μ EuclideanOneGroup.reflSubgroup EuclideanOneGroup.quadWeight :=
    ⟨WeightedL1.ccToWeightedL1 μ EuclideanOneGroup.quadWeight fCc,
      (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff EuclideanOneGroup.reflSubgroup
        EuclideanOneGroup.quadWeight_isBiInvariant fCc).2 hfCc_bi⟩
  let T : PairMultiplier μ EuclideanOneGroup.reflSubgroup EuclideanOneGroup.quadWeight :=
    PairMultiplier.mulLeft f₀
  have hmw_fCc (x : EuclideanOneGroup) :
      mulWeight EuclideanOneGroup.quadWeight (fCc : EuclideanOneGroup → ℂ) x =
        biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ x := by
    rw [mulWeight_apply]
    change EuclideanOneGroup.quadWeight x • (divWeightCc EuclideanOneGroup.quadWeight
      (biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ) x) = _
    rw [divWeightCc_apply, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (EuclideanOneGroup.quadWeight.ne_zero x), Complex.ofReal_one, one_mul]
  have hcos_cont : Continuous fun x : EuclideanOneGroup => (Real.cos x.shift : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp EuclideanOneGroup.continuous_shift)
  have hcos_bi : TauCeti.IsBiInvariant EuclideanOneGroup.reflSubgroup
      (fun x : EuclideanOneGroup => (Real.cos x.shift : ℂ)) := by
    rw [TauCeti.isBiInvariant_iff]
    intro ⟨gs, gb⟩ ⟨⟨ks₁, kb₁⟩, hk₁⟩ ⟨⟨ks₂, kb₂⟩, hk₂⟩
    change ks₁ = 0 at hk₁; change ks₂ = 0 at hk₂
    subst hk₁; subst hk₂
    simp only [EuclideanOneGroup.mul_shift, zero_add]
    cases kb₁ <;> cases gb <;> simp [Real.cos_neg]
  have hpt_cos (x : EuclideanOneGroup) :
      mulWeight EuclideanOneGroup.quadWeight (fCc : EuclideanOneGroup → ℂ) x *
        mulWeight EuclideanOneGroup.quadWeight (φ₁ : EuclideanOneGroup → ℂ) x⁻¹ =
        biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ x * (Real.cos x.shift : ℂ) := by
    have hm2 : mulWeight EuclideanOneGroup.quadWeight (φ₁ : EuclideanOneGroup → ℂ) x⁻¹ =
        (Real.cos x.shift : ℂ) := by
      change mulWeight EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos 1) x⁻¹ = _
      rw [EuclideanOneGroup.mulWeight_sphericalCos, one_mul, EuclideanOneGroup.inv_shift]
      rcases x with ⟨xs, xb⟩
      cases xb <;> simp [Real.cos_neg]
    rw [hmw_fCc x, hm2]
  have heq_ofReal : ∫ x, uℂ x * (Real.cos x.shift : ℂ) ∂μ =
      ((∫ x, u x * Real.cos x.shift ∂μ : ℝ) : ℂ) := by
    rw [show (fun x : EuclideanOneGroup => uℂ x * (Real.cos x.shift : ℂ)) =
      fun x => ((u x * Real.cos x.shift : ℝ) : ℂ) from funext fun x => by simp [uℂ]]
    exact integral_ofReal
  have hft₀_val : weightedSphericalFourier f₀ φ₀ = 1 := by
    rw [weightedSphericalFourier_ccToWeightedL1
        EuclideanOneGroup.quadWeight_isBiInvariant hfCc_bi φ₀,
      weightedCharacterFunctional_def]
    have hpt (x : EuclideanOneGroup) :
        mulWeight EuclideanOneGroup.quadWeight (fCc : EuclideanOneGroup → ℂ) x *
          mulWeight EuclideanOneGroup.quadWeight (φ₀ : EuclideanOneGroup → ℂ) x⁻¹ =
          biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ x := by
      have hm2 : mulWeight EuclideanOneGroup.quadWeight (φ₀ : EuclideanOneGroup → ℂ) x⁻¹ = 1 := by
        change mulWeight EuclideanOneGroup.quadWeight (EuclideanOneGroup.sphericalCos 0) x⁻¹ = 1
        rw [EuclideanOneGroup.mulWeight_sphericalCos, zero_mul, Real.cos_zero, Complex.ofReal_one]
      rw [hmw_fCc x, hm2, mul_one]
    simp_rw [hpt, integral_biInvariantAverageCc EuclideanOneGroup.reflSubgroup uℂ]
    have huR : ∫ x, uℂ x ∂μ = ((∫ x, u x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [huR, hu_int, Complex.ofReal_one]
  have hft₁_re_lt : Complex.re (weightedSphericalFourier f₀ φ₁) < 1 := by
    rw [weightedSphericalFourier_ccToWeightedL1
        EuclideanOneGroup.quadWeight_isBiInvariant hfCc_bi φ₁,
      weightedCharacterFunctional_def]
    simp_rw [hpt_cos]
    rw [integral_biInvariantAverageCc_mul_eq EuclideanOneGroup.reflSubgroup hcos_cont hcos_bi uℂ,
      heq_ofReal, Complex.ofReal_re]
    have hdiff_nn (x : EuclideanOneGroup) : 0 ≤ u x * (1 - Real.cos x.shift) :=
      mul_nonneg (hu_nn x) (sub_nonneg.mpr (Real.cos_le_one x.shift))
    have hdiff_ne : ∃ y : EuclideanOneGroup, u y * (1 - Real.cos y.shift) ≠ 0 := by
      by_contra! hall
      have h_or : (∃ y : EuclideanOneGroup, u y ≠ 0 ∧ y.shift ≠ 0) ∨
          (∀ y : EuclideanOneGroup, u y ≠ 0 → y.shift = 0) := by
        by_cases h : ∃ y, u y ≠ 0 ∧ y.shift ≠ 0
        · exact Or.inl h
        · push Not at h; exact Or.inr h
      rcases h_or with ⟨y, hyu, hys⟩ | hall0
      · have hyU : y ∈ U := hu_supp (subset_tsupport _ hyu)
        have hcos_lt : Real.cos y.shift < 1 := by
          have habs : |y.shift| < 1 / 4 := hyU
          have hy_pos : 0 < |y.shift| := abs_pos.mpr hys
          have hcos_eq : Real.cos y.shift = Real.cos |y.shift| := by
            cases abs_choice y.shift with
            | inl h => rw [h]
            | inr h => rw [h, Real.cos_neg]
          rw [hcos_eq]
          simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
            ⟨hy_pos.le, by linarith [Real.two_le_pi]⟩ hy_pos
        exact hyu ((mul_eq_zero.mp (hall y)).resolve_right (sub_ne_zero.mpr hcos_lt.ne'))
      · have hu_open : IsOpen {y : EuclideanOneGroup | u y ≠ 0} :=
          isOpen_ne.preimage u.continuous
        have hz_eq : {y : EuclideanOneGroup | u y ≠ 0} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr; intro y hy
          have hball : ∃ δ > 0, Metric.ball y.shift δ ⊆
              (fun t : ℝ => (⟨t, y.reflect⟩ : EuclideanOneGroup)) ⁻¹'
                {z : EuclideanOneGroup | u z ≠ 0} :=
            Metric.isOpen_iff.mp
              (hu_open.preimage (EuclideanOneGroup.continuous_mk_left y.reflect)) y.shift hy
          obtain ⟨δ, hδ, hsub⟩ := hball
          have hne_pt : y.shift + δ / 2 ∈ Metric.ball y.shift δ := by
            simp only [Metric.mem_ball, dist_self_add_left,
              Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
            linarith
          have h0 := hall0 ⟨y.shift + δ / 2, y.reflect⟩ (hsub hne_pt)
          have h0' := hall0 y hy
          change y.shift + δ / 2 = 0 at h0
          change y.shift = 0 at h0'
          linarith
        have huz : ∀ y, u y = 0 := fun y => by
          by_contra hy; exact Set.notMem_empty y (hz_eq ▸ hy)
        have hz : ∫ x, u x ∂μ = 0 := by simp [huz]
        linarith [hu_int]
    obtain ⟨y, hy⟩ := hdiff_ne
    have hi1 : Integrable (fun x => u x * Real.cos x.shift) μ :=
      (u.continuous.mul (Real.continuous_cos.comp
        EuclideanOneGroup.continuous_shift)).integrable_of_hasCompactSupport
        u.hasCompactSupport.mul_right
    have hi_diff : Integrable (fun x => u x * (1 - Real.cos x.shift)) μ :=
      (u.integrable.sub hi1).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have hpos_int : 0 < ∫ x, u x * (1 - Real.cos x.shift) ∂μ :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
        (u.continuous.mul (continuous_const.sub
          (Real.continuous_cos.comp EuclideanOneGroup.continuous_shift)))
        hi_diff hdiff_nn hy
    have hsub_eq : ∫ x, u x * (1 - Real.cos x.shift) ∂μ = 1 - ∫ x, u x * Real.cos x.shift ∂μ := by
      have hrw : (fun x => u x * (1 - Real.cos x.shift)) =
          fun x => u x - u x * Real.cos x.shift := funext fun x => by ring
      rw [hrw, integral_sub u.integrable hi1, hu_int]
    linarith
  have hft₁_re_pos : 0 < Complex.re (weightedSphericalFourier f₀ φ₁) := by
    rw [weightedSphericalFourier_ccToWeightedL1
        EuclideanOneGroup.quadWeight_isBiInvariant hfCc_bi φ₁,
      weightedCharacterFunctional_def]
    simp_rw [hpt_cos]
    rw [integral_biInvariantAverageCc_mul_eq EuclideanOneGroup.reflSubgroup hcos_cont hcos_bi uℂ,
      heq_ofReal, Complex.ofReal_re]
    have hcos_nn (x : EuclideanOneGroup) : 0 ≤ u x * Real.cos x.shift := by
      by_cases hx : x ∈ tsupport u
      · have hxU : |x.shift| < 1 / 4 := hu_supp hx
        have hcos_nonneg : 0 ≤ Real.cos x.shift :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi, abs_le.mp hxU.le],
            by linarith [Real.two_le_pi, abs_le.mp hxU.le]⟩
        exact mul_nonneg (hu_nn x) hcos_nonneg
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hcos_ne : ∃ y : EuclideanOneGroup, u y * Real.cos y.shift ≠ 0 := by
      by_contra! hall
      have huz (y : EuclideanOneGroup) : u y = 0 := by
        by_cases hy : y ∈ tsupport u
        · have hyU : |y.shift| < 1 / 4 := hu_supp hy
          have hcos_pos : 0 < Real.cos y.shift := by
            have hle : |y.shift| < Real.pi / 2 := by linarith [Real.two_le_pi]
            exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hle], by linarith [abs_lt.mp hle]⟩
          exact (mul_eq_zero.mp (hall y)).resolve_right hcos_pos.ne'
        · exact image_eq_zero_of_notMem_tsupport hy
      have hz : ∫ x, u x ∂μ = 0 := by simp [huz]
      linarith [hu_int]
    obtain ⟨y, hy⟩ := hcos_ne
    have hi1 : Integrable (fun x => u x * Real.cos x.shift) μ :=
      (u.continuous.mul (Real.continuous_cos.comp
        EuclideanOneGroup.continuous_shift)).integrable_of_hasCompactSupport
        u.hasCompactSupport.mul_right
    exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (u.continuous.mul (Real.continuous_cos.comp EuclideanOneGroup.continuous_shift))
      hi1 hcos_nn hy
  have hf₀_ne : f₀ ≠ 0 := fun h => by
    have h0 := congrArg (fun u => weightedSphericalFourier u φ₀) h
    rw [weightedSphericalFourier_zero, Pi.zero_apply, hft₀_val] at h0
    exact one_ne_zero h0
  have hT_ne : T ≠ 0 := fun h => by
    have h0 := congrArg (fun S : PairMultiplier μ _ _ =>
      weightedSphericalFourier (S f₀) φ₀) h
    rw [PairMultiplier.zero_apply, weightedSphericalFourier_zero, Pi.zero_apply] at h0
    change weightedSphericalFourier (f₀ * f₀) φ₀ = 0 at h0
    rw [weightedSphericalFourier_mul EuclideanOneGroup.quadWeight_isBiInvariant,
      Pi.mul_apply, hft₀_val, mul_one] at h0
    exact one_ne_zero h0
  have hsym_ne : T.symbol hgp φ₀ ≠ T.symbol hgp φ₁ := by
    have hspec := T.weightedSphericalFourier_apply hgp f₀
    have hs0 := congrArg (fun u => u φ₀) hspec
    have hs1 := congrArg (fun u => u φ₁) hspec
    change weightedSphericalFourier (f₀ * f₀) φ₀ =
        T.symbol hgp φ₀ * weightedSphericalFourier f₀ φ₀ at hs0
    change weightedSphericalFourier (f₀ * f₀) φ₁ =
        T.symbol hgp φ₁ * weightedSphericalFourier f₀ φ₁ at hs1
    rw [weightedSphericalFourier_mul EuclideanOneGroup.quadWeight_isBiInvariant,
      Pi.mul_apply, hft₀_val, mul_one, mul_one] at hs0
    rw [weightedSphericalFourier_mul EuclideanOneGroup.quadWeight_isBiInvariant,
      Pi.mul_apply] at hs1
    have hf1_ne : weightedSphericalFourier f₀ φ₁ ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hft₁_re_pos
      exact lt_irrefl _ hft₁_re_pos
    have hsym1 : T.symbol hgp φ₁ = weightedSphericalFourier f₀ φ₁ :=
      (mul_right_cancel₀ hf1_ne hs1).symm
    intro heq
    rw [← hs0, hsym1] at heq
    have hre := congrArg Complex.re heq
    rw [Complex.one_re] at hre
    linarith [hft₁_re_lt]
  have hnonab : ∃ a b : EuclideanOneGroup, a * b ≠ b * a := by
    refine ⟨⟨1, false⟩, ⟨0, true⟩, fun h => ?_⟩
    have := congrArg EuclideanOneGroup.shift h
    simp at this
    norm_num at this
  have hK_ne : EuclideanOneGroup.reflSubgroup ≠ ⊥ := by
    intro h
    have hmem : (⟨0, true⟩ : EuclideanOneGroup) ∈ (⊥ : Subgroup EuclideanOneGroup) := by
      rw [← h]; rfl
    rw [Subgroup.mem_bot] at hmem
    have := congrArg EuclideanOneGroup.reflect hmem
    simp at this
  have hω_nc : ∃ x : EuclideanOneGroup,
      EuclideanOneGroup.quadWeight x ≠ EuclideanOneGroup.quadWeight 1 := by
    refine ⟨⟨1, false⟩, ?_⟩
    simp [EuclideanOneGroup.quadWeight_apply]
  have hφ_ne : φ₀ ≠ φ₁ := fun h => by
    have h1 := congrArg (fun ψ : BoundedWeightedSpherical _ _ _ => ψ ⟨1, false⟩) h
    change EuclideanOneGroup.sphericalCos 0 ⟨1, false⟩ =
      EuclideanOneGroup.sphericalCos 1 ⟨1, false⟩ at h1
    simp only [EuclideanOneGroup.sphericalCos, zero_mul, one_mul, Real.cos_zero,
      Complex.ofReal_one] at h1
    have hcos1 : Real.cos 1 < 1 := by
      simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ one_pos
    have hne0 : (EuclideanOneGroup.quadWeight ⟨1, false⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (EuclideanOneGroup.quadWeight.ne_zero _)
    have hceq := (div_eq_div_iff hne0 hne0).mp h1
    have hceq' : ((1 : ℝ) : ℂ) = (Real.cos 1 : ℂ) := mul_right_cancel₀ hne0 hceq
    have hcos_eq : (1 : ℝ) = Real.cos 1 := Complex.ofReal_injective hceq'
    linarith [hcos1]
  exact ⟨EuclideanOneGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, EuclideanOneGroup.reflSubgroup, inferInstance,
    μ, inferInstance, inferInstance, EuclideanOneGroup.quadWeight, hgp, φ₀, φ₁, f₀, T,
    hnonab, hK_ne, EuclideanOneGroup.quadWeight_one, hω_nc, hφ_ne, hf₀_ne, hT_ne, hsym_ne⟩

end NonAbelianWitness

end Papers.arxiv_2406_03613
