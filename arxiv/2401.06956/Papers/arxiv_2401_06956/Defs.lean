module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Sum
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Core Definitions for Rational Maps with Three Branching Points

Defines fiber partitions, branching data, total branching, candidate branching data,
realizability and exceptionality on the Riemann sphere `OnePoint ℂ`, partition splitting,
the Prime Degree Conjecture, Möbius automorphisms as `FiniteHolomorphicMap (OnePoint ℂ)`
self-maps, and the algebraic trivial-orbifold-covering property for permutation triples.

## Main declarations

- `Papers.«arxiv-2401.06956».fiberPartition`: multiset of local multiplicities over a target point.
- `Papers.«arxiv-2401.06956».branchingDatum`: multiset of nontrivial fiber partitions over branch
  values.
- `Papers.«arxiv-2401.06956».totalBranching`: total branching $\nu(\mathcal{D})$.
- `Papers.«arxiv-2401.06956».IsNontrivialPartition`,
  `Papers.«arxiv-2401.06956».IsCandidateBranchingDatum`,
  `Papers.«arxiv-2401.06956».IsSphereCandidateDatum`.
- `Papers.«arxiv-2401.06956».IsRealizableOnSphere`,
  `Papers.«arxiv-2401.06956».IsExceptionalOnSphere`.
- `Papers.«arxiv-2401.06956».CanSplitInto`: splitting a partition into $r$ partitions of $k$.
- `Papers.«arxiv-2401.06956».PrimeDegreeConjecture`: the Prime Degree Conjecture (Section 1).
- `Papers.«arxiv-2401.06956».mobiusHom`: Möbius transformations as finite holomorphic maps on
  `OnePoint ℂ`, with degree, local multiplicity, branching-datum invariance, and 3-transitivity.
- `Papers.«arxiv-2401.06956».HasTrivialOrbifoldCoverings`: algebraic triviality criterion for
  orbifold coverings attached to a permutation triple.

## Source correspondence

Corresponds to Section 1 of `arXiv:2401.06956v9` (`main.tex`):
- Equations `\ref{RHF}`, `\ref{DC}`, `\ref{RHF-1}` (lines 211–221):
  `totalBranching`, `IsCandidateBranchingDatum`, `totalBranching_eq_sum_sub_card`.
- Conjecture 1 (lines 227–229): `PrimeDegreeConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Function Matrix Multiset OnePoint Set Topology
open scoped ContDiff Manifold MatrixGroups

/-! ### Fiber Partitions, Branching Data, and Candidate Data -/

section FiberPartitionBasic

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The local partition $\mu(y)$ of local multiplicities of a finite holomorphic map $f$ over
$y \in Y$. -/
noncomputable def fiberPartition (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y)
    (y : Y) : Multiset ℕ :=
  (f.finite_fiber y).toFinset.val.map (TauCeti.RiemannSurface.localMultiplicity f)

/-- Definitional unfolding of `fiberPartition`. -/
lemma fiberPartition_def (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) (y : Y) :
    fiberPartition f y =
      (f.finite_fiber y).toFinset.val.map (TauCeti.RiemannSurface.localMultiplicity f) := rfl

/-- A point `y` lies in `f.branchValues` iff `fiberPartition f y` has a part greater than `1`. -/
theorem mem_branchValues_iff_exists_one_lt_fiberPartition
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) (y : Y) :
    y ∈ f.branchValues ↔ ∃ a ∈ fiberPartition f y, 1 < a := by
  rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
  constructor
  · rintro ⟨x, hfx, hmul⟩
    refine ⟨TauCeti.RiemannSurface.localMultiplicity f x, ?_, hmul⟩
    rw [fiberPartition_def, Multiset.mem_map]
    exact ⟨x, by simpa using hfx, rfl⟩
  · rintro ⟨a, ha, h1⟩
    rw [fiberPartition_def, Multiset.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨x, by simpa using hx, h1⟩

end FiberPartitionBasic

section FiberPartitionManifold

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- Every part of `fiberPartition f y` is positive. -/
theorem pos_of_mem_fiberPartition
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y)
    {y : Y} {a : ℕ} (ha : a ∈ fiberPartition f y) : 0 < a := by
  rw [fiberPartition_def, Multiset.mem_map] at ha
  obtain ⟨x, -, rfl⟩ := ha
  exact TauCeti.RiemannSurface.localMultiplicity_pos f x

end FiberPartitionManifold

section BranchingData

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [PreconnectedSpace Y]

/-- The parts of `fiberPartition f y` sum to `degree f`. -/
theorem sum_fiberPartition
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) (y : Y) :
    (fiberPartition f y).sum = TauCeti.RiemannSurface.degree f := by
  rw [fiberPartition_def, ← Finset.sum_eq_multiset_sum]
  exact (TauCeti.RiemannSurface.degree_eq_fiber_sum f y).symm

/-- If `y` is not a branch value, then `fiberPartition f y` is the trivial partition
`[1, ..., 1]` of `degree f`. -/
theorem fiberPartition_eq_replicate_one_of_notMem_branchValues
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) {y : Y}
    (hy : y ∉ f.branchValues) :
    fiberPartition f y = Multiset.replicate (TauCeti.RiemannSurface.degree f) 1 := by
  have h1 : ∀ x ∈ (f.finite_fiber y).toFinset.val,
      TauCeti.RiemannSurface.localMultiplicity f x = 1 := by
    intro x hx
    exact (TauCeti.RiemannSurface.FiniteHolomorphicMap.notMem_branchValues_iff f y).mp hy x
      (by simpa using hx)
  rw [fiberPartition_def]
  have hmap : (f.finite_fiber y).toFinset.val.map (TauCeti.RiemannSurface.localMultiplicity f) =
      (f.finite_fiber y).toFinset.val.map (fun _ ↦ 1) :=
    Multiset.map_congr rfl h1
  rw [hmap, Multiset.map_const', ← Finset.card_def,
    (TauCeti.RiemannSurface.FiniteHolomorphicMap.card_fiber_eq_degree_iff f y).mpr hy]

end BranchingData

section BranchingDatumDef

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- The branching datum $\mathcal{D} = \{\mu(y) \mid y \in B_f\}$ of a finite holomorphic map
$f : X \to Y$, recorded as a multiset of multisets of positive integers. -/
noncomputable def branchingDatum (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) :
    Multiset (Multiset ℕ) :=
  f.finite_branchValues.toFinset.val.map (fiberPartition f)

/-- Definitional unfolding of `branchingDatum`. -/
lemma branchingDatum_def (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) :
    branchingDatum f = f.finite_branchValues.toFinset.val.map (fiberPartition f) := rfl

/-- The cardinality of `branchingDatum f` equals the number of branch values of `f`. -/
@[simp]
theorem card_branchingDatum (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) :
    (branchingDatum f).card = f.finite_branchValues.toFinset.card := by
  simp [branchingDatum_def]

/-- Every partition in `branchingDatum f` is a nontrivial partition of `degree f`. -/
theorem mem_branchingDatum_props [T2Space X] [T2Space Y] [PreconnectedSpace Y]
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) {μ : Multiset ℕ}
    (hμ : μ ∈ branchingDatum f) :
    μ.sum = TauCeti.RiemannSurface.degree f ∧ (∀ a ∈ μ, 0 < a) ∧ (∃ a ∈ μ, 1 < a) := by
  rw [branchingDatum_def, Multiset.mem_map] at hμ
  obtain ⟨y, hy, rfl⟩ := hμ
  have hy' : y ∈ f.branchValues := by simpa using hy
  exact ⟨sum_fiberPartition f y, fun _ ha ↦ pos_of_mem_fiberPartition f ha,
    (mem_branchValues_iff_exists_one_lt_fiberPartition f y).mp hy'⟩

end BranchingDatumDef

/-- A multiset $\mu$ of natural numbers is a nontrivial partition of $d$ if all parts are
positive, their sum equals $d$, and at least one part exceeds $1$. -/
def IsNontrivialPartition (d : ℕ) (μ : Multiset ℕ) : Prop :=
  μ.sum = d ∧ (∀ a ∈ μ, 0 < a) ∧ (∃ a ∈ μ, 1 < a)

/-- Characterization of `IsNontrivialPartition`. -/
@[simp]
lemma isNontrivialPartition_iff (d : ℕ) (μ : Multiset ℕ) :
    IsNontrivialPartition d μ ↔ μ.sum = d ∧ (∀ a ∈ μ, 0 < a) ∧ (∃ a ∈ μ, 1 < a) := Iff.rfl

/-- Total branching $\nu(\mathcal{D}) = \sum_{\mu \in \mathcal{D}} \sum_{\alpha \in \mu}
(\alpha - 1)$ of a collection $\mathcal{D}$ of partitions. -/
def totalBranching (D : Multiset (Multiset ℕ)) : ℕ :=
  (D.map fun μ ↦ (μ.map fun a ↦ a - 1).sum).sum

/-- Definitional unfolding of `totalBranching`. -/
lemma totalBranching_def (D : Multiset (Multiset ℕ)) :
    totalBranching D = (D.map fun μ ↦ (μ.map fun a ↦ a - 1).sum).sum := rfl

private lemma card_le_sum_of_pos {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht := ih (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

/-- For a single partition $\mu$ of $d$ with positive parts,
$\sum_{\alpha \in \mu} (\alpha - 1) = d - |\mu|$. -/
theorem sum_sub_one_eq_sum_sub_card {μ : Multiset ℕ} (hpos : ∀ a ∈ μ, 0 < a) :
    (μ.map fun a ↦ a - 1).sum = μ.sum - μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    have hle : s.card ≤ s.sum := card_le_sum_of_pos hs
    rw [Multiset.map_cons, Multiset.sum_cons, ih hs, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- When every $\mu \in \mathcal{D}$ is a partition of $d$ with positive parts,
$\nu(\mathcal{D}) = \sum_{\mu \in \mathcal{D}} (d - |\mu|)$. -/
theorem totalBranching_eq_sum_sub_card {d : ℕ} {D : Multiset (Multiset ℕ)}
    (hD : ∀ μ ∈ D, μ.sum = d ∧ ∀ a ∈ μ, 0 < a) :
    totalBranching D = (D.map fun μ ↦ d - μ.card).sum := by
  rw [totalBranching_def]
  congr 1
  refine Multiset.map_congr rfl fun μ hμ ↦ ?_
  rw [sum_sub_one_eq_sum_sub_card (hD μ hμ).2, (hD μ hμ).1]

/-- A pair $(d, \mathcal{D})$ is a candidate branching datum for compact surfaces of Euler
characteristics $\chi_M, \chi_N$ if $d \ge 2$, every $\mu \in \mathcal{D}$ is a nontrivial
partition of $d$, and the Riemann–Hurwitz formula $\nu(\mathcal{D}) = d \chi_N - \chi_M$ holds. -/
def IsCandidateBranchingDatum (χM χN : ℤ) (d : ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  2 ≤ d ∧ (∀ μ ∈ D, IsNontrivialPartition d μ) ∧
    (totalBranching D : ℤ) = (d : ℤ) * χN - χM

/-- Characterization of `IsCandidateBranchingDatum`. -/
@[simp]
lemma isCandidateBranchingDatum_iff (χM χN : ℤ) (d : ℕ) (D : Multiset (Multiset ℕ)) :
    IsCandidateBranchingDatum χM χN d D ↔
      2 ≤ d ∧ (∀ μ ∈ D, IsNontrivialPartition d μ) ∧
        (totalBranching D : ℤ) = (d : ℤ) * χN - χM := Iff.rfl

/-- A candidate branching datum for $M = N = S^2$ ($\chi(S^2) = 2$). -/
def IsSphereCandidateDatum (d : ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  IsCandidateBranchingDatum 2 2 d D

/-- Characterization of `IsSphereCandidateDatum` using $\nu(\mathcal{D}) = 2d - 2$. -/
@[simp]
lemma isSphereCandidateDatum_iff (d : ℕ) (D : Multiset (Multiset ℕ)) :
    IsSphereCandidateDatum d D ↔
      2 ≤ d ∧ (∀ μ ∈ D, IsNontrivialPartition d μ) ∧ totalBranching D = 2 * d - 2 := by
  simp only [IsSphereCandidateDatum, isCandidateBranchingDatum_iff]
  constructor
  · rintro ⟨hd, hpart, hrh⟩
    refine ⟨hd, hpart, ?_⟩
    omega
  · rintro ⟨hd, hpart, hrh⟩
    refine ⟨hd, hpart, ?_⟩
    omega

/-- A branching datum $(d, \mathcal{D})$ is realizable on the Riemann sphere if there exists a
degree-$d$ rational map (finite holomorphic map `OnePoint ℂ → OnePoint ℂ`) with branching datum
$\mathcal{D}$. -/
def IsRealizableOnSphere (d : ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  ∃ f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ),
    TauCeti.RiemannSurface.degree f = d ∧ branchingDatum f = D

/-- Characterization of `IsRealizableOnSphere`. -/
@[simp]
lemma isRealizableOnSphere_iff (d : ℕ) (D : Multiset (Multiset ℕ)) :
    IsRealizableOnSphere d D ↔
      ∃ f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ),
        TauCeti.RiemannSurface.degree f = d ∧ branchingDatum f = D := Iff.rfl

/-- A sphere candidate branching datum $(d, \mathcal{D})$ is exceptional if it is a candidate
branching datum on $S^2$ with no rational map realization. -/
def IsExceptionalOnSphere (d : ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  IsSphereCandidateDatum d D ∧ ¬ IsRealizableOnSphere d D

/-- Characterization of `IsExceptionalOnSphere`. -/
@[simp]
lemma isExceptionalOnSphere_iff (d : ℕ) (D : Multiset (Multiset ℕ)) :
    IsExceptionalOnSphere d D ↔ IsSphereCandidateDatum d D ∧ ¬ IsRealizableOnSphere d D := Iff.rfl

/-- A multiset $\mu$ can be split into $r$ partitions of $k$ if there exists a family
$\nu : \mathrm{Fin}\, r \to \mathrm{Multiset}\, \mathbb{N}$ of partitions of $k$ (with positive
parts) whose multiset sum is $\mu$. -/
def CanSplitInto (r k : ℕ) (μ : Multiset ℕ) : Prop :=
  ∃ ν : Fin r → Multiset ℕ,
    (∀ i, (ν i).sum = k ∧ ∀ a ∈ ν i, 0 < a) ∧ (∑ i : Fin r, ν i) = μ

/-- Characterization of `CanSplitInto`. -/
@[simp]
lemma canSplitInto_iff (r k : ℕ) (μ : Multiset ℕ) :
    CanSplitInto r k μ ↔
      ∃ ν : Fin r → Multiset ℕ,
        (∀ i, (ν i).sum = k ∧ ∀ a ∈ ν i, 0 < a) ∧ (∑ i : Fin r, ν i) = μ := Iff.rfl

/-- **Prime Degree Conjecture** (Edmonds–Kulkarni–Stong 1984): every candidate branching datum
$(d, \mathcal{D})$ between compact connected orientable surfaces $M_0$ and $N$ of prime degree $d$
is realizable by a branched cover $M_0 \to N$ — equivalently, by Stoïlow's theorem, by a finite
holomorphic map $f : M \to N$ from some compact connected Riemann surface $M$ homeomorphic to
$M_0$. -/
def PrimeDegreeConjecture : Prop :=
  ∀ (M₀ N : Type) [TopologicalSpace M₀] [ChartedSpace ℂ M₀] [IsManifold 𝓘(ℂ) 1 M₀]
    [CompactSpace M₀] [ConnectedSpace M₀] [T2Space M₀] [TauCeti.FiniteCWType M₀]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    [CompactSpace N] [ConnectedSpace N] [T2Space N] [TauCeti.FiniteCWType N]
    (d : ℕ) (D : Multiset (Multiset ℕ)),
    Nat.Prime d →
    IsCandidateBranchingDatum (TauCeti.eulerChar M₀) (TauCeti.eulerChar N) d D →
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace ℂ M) (_ : IsManifold 𝓘(ℂ) 1 M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : T2Space M),
      Nonempty (M ≃ₜ M₀) ∧
      ∃ f : TauCeti.RiemannSurface.FiniteHolomorphicMap M N,
        TauCeti.RiemannSurface.degree f = d ∧ branchingDatum f = D

/-- Characterization of `PrimeDegreeConjecture`. -/
lemma primeDegreeConjecture_def :
    PrimeDegreeConjecture ↔
      ∀ (M₀ N : Type) [TopologicalSpace M₀] [ChartedSpace ℂ M₀] [IsManifold 𝓘(ℂ) 1 M₀]
        [CompactSpace M₀] [ConnectedSpace M₀] [T2Space M₀] [TauCeti.FiniteCWType M₀]
        [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
        [CompactSpace N] [ConnectedSpace N] [T2Space N] [TauCeti.FiniteCWType N]
        (d : ℕ) (D : Multiset (Multiset ℕ)),
        Nat.Prime d →
        IsCandidateBranchingDatum (TauCeti.eulerChar M₀) (TauCeti.eulerChar N) d D →
        ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace ℂ M) (_ : IsManifold 𝓘(ℂ) 1 M)
          (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : T2Space M),
          Nonempty (M ≃ₜ M₀) ∧
          ∃ f : TauCeti.RiemannSurface.FiniteHolomorphicMap M N,
            TauCeti.RiemannSurface.degree f = d ∧ branchingDatum f = D := Iff.rfl

/-! ### Möbius Transformations on the Riemann Sphere -/

section Mobius

/-- The Möbius transformation associated to `g : GL (Fin 2) ℂ` as a finite holomorphic map
`OnePoint ℂ → OnePoint ℂ`. -/
noncomputable def mobiusHom (g : GL (Fin 2) ℂ) :
    TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    (f := fun p : OnePoint ℂ ↦ g • p)
    ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).of_le
      (by simp : (1 : ℕ∞ω) ≤ ω) |>.mdifferentiable one_ne_zero)
    ⟨(0 : ℂ), (∞ : OnePoint ℂ), fun h ↦ by
      have h' := congrArg (g⁻¹ • ·) h
      simp only [inv_smul_smul] at h'
      exact OnePoint.coe_ne_infty (0 : ℂ) h'⟩

/-- Evaluation of `mobiusHom g` at a point `p : OnePoint ℂ`. -/
@[simp]
lemma mobiusHom_apply (g : GL (Fin 2) ℂ) (p : OnePoint ℂ) :
    mobiusHom g p = g • p :=
  congrFun (TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _) p

/-- `mobiusHom g` is bijective on `OnePoint ℂ`. -/
theorem bijective_mobiusHom (g : GL (Fin 2) ℂ) : Function.Bijective (mobiusHom g) := by
  have heq : ⇑(mobiusHom g) = fun p : OnePoint ℂ ↦ g • p := funext (mobiusHom_apply g)
  rw [heq]
  exact MulAction.bijective g

/-- Composition of two Möbius transformations corresponds to matrix multiplication. -/
theorem mobiusHom_comp_mobiusHom (g₁ g₂ : GL (Fin 2) ℂ) :
    (mobiusHom g₁).comp (mobiusHom g₂) = mobiusHom (g₁ * g₂) := by
  ext p
  simp [TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_comp, mul_smul]

/-- The local multiplicity of any Möbius transformation is identically `1`. -/
@[simp]
theorem localMultiplicity_mobiusHom (g : GL (Fin 2) ℂ) (p : OnePoint ℂ) :
    TauCeti.RiemannSurface.localMultiplicity (mobiusHom g) p = 1 := by
  rw [TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
    (Filter.Eventually.of_forall (mobiusHom g).holomorphic)]
  exact ⟨Set.univ, Filter.univ_mem, (bijective_mobiusHom g).injective.injOn⟩

/-- Every Möbius transformation has degree `1`. -/
@[simp]
theorem degree_mobiusHom (g : GL (Fin 2) ℂ) :
    TauCeti.RiemannSurface.degree (mobiusHom g) = 1 := by
  rw [TauCeti.RiemannSurface.degree_eq_fiber_sum (mobiusHom g) (g • (0 : ℂ))]
  have hfib : ((mobiusHom g).finite_fiber (g • (0 : ℂ))).toFinset = {((0 : ℂ) : OnePoint ℂ)} := by
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, mobiusHom_apply]
    exact ⟨fun h ↦ (MulAction.bijective g).injective h, fun h ↦ by rw [h]⟩
  rw [hfib, Finset.sum_singleton, localMultiplicity_mobiusHom]

/-- A Möbius transformation has no branch values. -/
@[simp]
theorem branchValues_mobiusHom (g : GL (Fin 2) ℂ) : (mobiusHom g).branchValues = ∅ := by
  ext y
  simp [TauCeti.RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]

/-- Precomposing with a Möbius transformation preserves degree. -/
theorem degree_comp_mobiusHom
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) :
    TauCeti.RiemannSurface.degree (f.comp (mobiusHom g)) = TauCeti.RiemannSurface.degree f := by
  rw [TauCeti.RiemannSurface.degree_comp, degree_mobiusHom, mul_one]

/-- Postcomposing with a Möbius transformation preserves degree. -/
theorem degree_mobiusHom_comp
    (g : GL (Fin 2) ℂ)
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) :
    TauCeti.RiemannSurface.degree ((mobiusHom g).comp f) = TauCeti.RiemannSurface.degree f := by
  rw [TauCeti.RiemannSurface.degree_comp, degree_mobiusHom, one_mul]

/-- Precomposing with a Möbius transformation preserves every fiber partition. -/
theorem fiberPartition_comp_mobiusHom
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) (y : OnePoint ℂ) :
    fiberPartition (f.comp (mobiusHom g)) y = fiberPartition f y := by
  classical
  rw [fiberPartition_def, fiberPartition_def]
  have hmap : ((f.comp (mobiusHom g)).finite_fiber y).toFinset.image (mobiusHom g) =
      (f.finite_fiber y).toFinset := by
    ext x
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply, mobiusHom_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hx; exact ⟨g⁻¹ • x, by simpa [smul_inv_smul] using hx, smul_inv_smul g x⟩
  rw [← hmap, Finset.image_val_of_injOn ((bijective_mobiusHom g).injective.injOn),
    Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  change TauCeti.RiemannSurface.localMultiplicity (f.comp (mobiusHom g)) p =
    TauCeti.RiemannSurface.localMultiplicity f (mobiusHom g p)
  rw [TauCeti.RiemannSurface.localMultiplicity_comp, localMultiplicity_mobiusHom, mul_one]

/-- Postcomposing with a Möbius transformation shifts fiber partitions by `g`. -/
theorem fiberPartition_mobiusHom_comp (g : GL (Fin 2) ℂ)
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (y : OnePoint ℂ) :
    fiberPartition ((mobiusHom g).comp f) (g • y) = fiberPartition f y := by
  rw [fiberPartition_def, fiberPartition_def]
  have hfib : (((mobiusHom g).comp f).finite_fiber (g • y)).toFinset =
      (f.finite_fiber y).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply, mobiusHom_apply]
    exact ⟨fun h ↦ (MulAction.bijective g).injective h, fun h ↦ by rw [h]⟩
  rw [hfib]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  rw [TauCeti.RiemannSurface.localMultiplicity_comp, localMultiplicity_mobiusHom, one_mul]

/-- Precomposing with a Möbius transformation preserves the branch value set. -/
@[simp]
theorem branchValues_comp_mobiusHom
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) :
    (f.comp (mobiusHom g)).branchValues = f.branchValues := by
  rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_comp, branchValues_mobiusHom,
    Set.image_empty, Set.empty_union]

/-- Postcomposing with a Möbius transformation translates the branch value set by `g`. -/
@[simp]
theorem branchValues_mobiusHom_comp (g : GL (Fin 2) ℂ)
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) :
    ((mobiusHom g).comp f).branchValues = (g • ·) '' f.branchValues := by
  rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_comp, branchValues_mobiusHom,
    Set.union_empty]
  ext y
  simp [mobiusHom_apply]

/-- Precomposing with a Möbius transformation preserves the branching datum. -/
@[simp]
theorem branchingDatum_comp_mobiusHom
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) :
    branchingDatum (f.comp (mobiusHom g)) = branchingDatum f := by
  rw [branchingDatum_def, branchingDatum_def]
  have hfin : (f.comp (mobiusHom g)).finite_branchValues.toFinset =
      f.finite_branchValues.toFinset := by
    ext y; simp [branchValues_comp_mobiusHom]
  rw [hfin]
  exact Multiset.map_congr rfl fun y _ ↦ fiberPartition_comp_mobiusHom f g y

/-- Postcomposing with a Möbius transformation preserves the branching datum. -/
@[simp]
theorem branchingDatum_mobiusHom_comp (g : GL (Fin 2) ℂ)
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) :
    branchingDatum ((mobiusHom g).comp f) = branchingDatum f := by
  classical
  rw [branchingDatum_def, branchingDatum_def]
  have himg : f.finite_branchValues.toFinset.image (g • ·) =
      ((mobiusHom g).comp f).finite_branchValues.toFinset := by
    ext y
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, branchValues_mobiusHom_comp,
      Set.mem_image]
  rw [← himg, Finset.image_val_of_injOn ((MulAction.bijective g).injective.injOn),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ ↦ fiberPartition_mobiusHom_comp g f y

/-- Sharp 3-transitivity of Möbius transformations on `OnePoint ℂ`: any ordered triple of
distinct points can be mapped to any other ordered triple of distinct points. -/
theorem exists_mobiusHom_map_three {a₁ a₂ a₃ b₁ b₂ b₃ : OnePoint ℂ}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    ∃ g : GL (Fin 2) ℂ, g • a₁ = b₁ ∧ g • a₂ = b₂ ∧ g • a₃ = b₃ := by
  obtain ⟨g₁, h10, h11, h1i⟩ := OnePoint.exists_smul_zero_one_infty_eq ha₁₂ ha₁₃ ha₂₃
  obtain ⟨g₂, h20, h21, h2i⟩ := OnePoint.exists_smul_zero_one_infty_eq hb₁₂ hb₁₃ hb₂₃
  refine ⟨g₂ * g₁⁻¹, ?_, ?_, ?_⟩
  · rw [mul_smul, ← h10, inv_smul_smul, h20]
  · rw [mul_smul, ← h11, inv_smul_smul, h21]
  · rw [mul_smul, ← h1i, inv_smul_smul, h2i]

/-- Given any finite subset $S \subset \overline{\mathbb{C}}$, there exists a Möbius
transformation sending $\infty$ outside $S$. -/
theorem exists_mobiusHom_infty_notMem {S : Set (OnePoint ℂ)} (hS : S.Finite) :
    ∃ g : GL (Fin 2) ℂ, g • (∞ : OnePoint ℂ) ∉ S := by
  have hne : (Sᶜ : Set (OnePoint ℂ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hfin : (Set.univ : Set (OnePoint ℂ)).Finite := hemp ▸ hS
    exact Set.infinite_univ hfin
  obtain ⟨p, hp⟩ := hne
  have hex : ∃ g : GL (Fin 2) ℂ, g • (∞ : OnePoint ℂ) = p := by
    induction p using OnePoint.rec with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe z =>
      have h1 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by
        intro h; exact zero_ne_one (OnePoint.coe_injective h)
      have h2 : ((z + 1 : ℂ) : OnePoint ℂ) ≠ ((z + 2 : ℂ) : OnePoint ℂ) := by
        intro h
        have h' := OnePoint.coe_injective h
        have : (1 : ℂ) = 2 := by linear_combination h'
        norm_num at this
      have h3 : ((z + 1 : ℂ) : OnePoint ℂ) ≠ (z : OnePoint ℂ) := by
        intro h
        have h' := OnePoint.coe_injective h
        have : (1 : ℂ) = 0 := by linear_combination h'
        exact one_ne_zero this
      have h4 : ((z + 2 : ℂ) : OnePoint ℂ) ≠ (z : OnePoint ℂ) := by
        intro h
        have h' := OnePoint.coe_injective h
        have : (2 : ℂ) = 0 := by linear_combination h'
        norm_num at this
      obtain ⟨g, -, -, hz⟩ := exists_mobiusHom_map_three h1
        (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) h2 h3 h4
      exact ⟨g, hz⟩
  obtain ⟨g, hgp⟩ := hex
  exact ⟨g, hgp.symm ▸ hp⟩

end Mobius

/-! ### Trivial Orbifold Coverings for Permutation Triples -/

/-- A permutation triple $T$ of degree $k$ has trivial orbifold coverings if every transitive
action of $\langle \gamma_0, \gamma_1 \rangle$ (with $\gamma_\infty = (\gamma_1 \gamma_0)^{-1}$)
on a set $F$, equipped with an equivariant projection $\pi : F \to \mathrm{Fin}\, k$ whose
peripheral cycle powers act trivially on every fiber, must have $\pi$ bijective. -/
def HasTrivialOrbifoldCoverings {k : ℕ} (T : TauCeti.PermutationTriple k) : Prop :=
  ∀ (F : Type) (γ₀ γ₁ : Equiv.Perm F) (π : F → Fin k),
    Nonempty F →
    MulAction.IsPretransitive (Subgroup.closure ({γ₀, γ₁} : Set (Equiv.Perm F))) F →
    (∀ y, π (γ₀ y) = T.σ0 (π y)) →
    (∀ y, π (γ₁ y) = T.σ1 (π y)) →
    (∀ y, (γ₀ ^ Function.minimalPeriod T.σ0 (π y)) y = y) →
    (∀ y, (γ₁ ^ Function.minimalPeriod T.σ1 (π y)) y = y) →
    (∀ y, (((γ₁ * γ₀)⁻¹) ^ Function.minimalPeriod T.σinf (π y)) y = y) →
    Function.Bijective π

/-- Characterization of `HasTrivialOrbifoldCoverings`. -/
lemma hasTrivialOrbifoldCoverings_def {k : ℕ} (T : TauCeti.PermutationTriple k) :
    HasTrivialOrbifoldCoverings T ↔
      ∀ (F : Type) (γ₀ γ₁ : Equiv.Perm F) (π : F → Fin k),
        Nonempty F →
        MulAction.IsPretransitive (Subgroup.closure ({γ₀, γ₁} : Set (Equiv.Perm F))) F →
        (∀ y, π (γ₀ y) = T.σ0 (π y)) →
        (∀ y, π (γ₁ y) = T.σ1 (π y)) →
        (∀ y, (γ₀ ^ Function.minimalPeriod T.σ0 (π y)) y = y) →
        (∀ y, (γ₁ ^ Function.minimalPeriod T.σ1 (π y)) y = y) →
        (∀ y, (((γ₁ * γ₀)⁻¹) ^ Function.minimalPeriod T.σinf (π y)) y = y) →
        Function.Bijective π := Iff.rfl

end Papers.arxiv_2401_06956
