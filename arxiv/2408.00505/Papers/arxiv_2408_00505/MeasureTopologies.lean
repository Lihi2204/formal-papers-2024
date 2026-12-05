module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumajit Dey, Sudip Kumar Acharyya,
   Dhananjoy Mandal, "Structure spaces and allied problems on a class of rings of measurable
   functions", arXiv:2408.00505 (v1), https://arxiv.org/abs/2408.00505v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_00505/README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_00505.ChiRings

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Connected.Clopen

/-!
# The $u_\mu$-Topology and $m_\mu$-Topology on $\chi$-Rings of Measurable Functions

This module formalizes Section 5 (and the introductory Section 5 overview on lines 102–106) of
Soumajit Dey, Sudip Kumar Acharyya, and Dhananjoy Mandal, *Structure spaces and allied problems on
a class of rings of measurable functions* (`arXiv:2408.00505v1`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2408_00505.nullMeasurableSets`,
  `Papers.arxiv_2408_00505.essBoundedSubring`,
  `Papers.arxiv_2408_00505.instIsIntermediateMeasurableRingEssBoundedSubring`,
  `Papers.arxiv_2408_00505.mem_essBoundedSubring_iff_memLp`,
  `Papers.arxiv_2408_00505.ContainsRealConsts`,
  `Papers.arxiv_2408_00505.smul_mem_of_containsRealConsts`,
  `Papers.arxiv_2408_00505.simpleSubring_Icc_containsRealConsts_not_intermediate`:
  $\mu$-null measurable sets $\mathcal{A}_0$, the subring $L^\infty(X, \mathcal{A}, \mu)$ of
  $\mu$-essentially bounded measurable functions bridged to `MeasureTheory.MemLp · ⊤ μ`, and
  constant-containing $\chi$-rings (including non-intermediate simple function rings).
- `Papers.arxiv_2408_00505.supOffSet`, `Papers.arxiv_2408_00505.uBasicLiteral`,
  `Papers.arxiv_2408_00505.mBasicLiteral`, `Papers.arxiv_2408_00505.uBasic`,
  `Papers.arxiv_2408_00505.mBasic`, `Papers.arxiv_2408_00505.uTopology`,
  `Papers.arxiv_2408_00505.mTopology`, `Papers.arxiv_2408_00505.uLiteralTopology`,
  `Papers.arxiv_2408_00505.mLiteralTopology`, `Papers.arxiv_2408_00505.WithUTopology`,
  `Papers.arxiv_2408_00505.WithMTopology`: guarded `ℝ≥0∞`-valued off-set suprema, $\mu$-essential
  and literal basic neighborhoods, and the topological spaces $S_u(X, \mathcal{A}, \mu)$ and
  $S_m(X, \mathcal{A}, \mu)$.
- `Papers.arxiv_2408_00505.isTopologicalBasis_uBasic`,
  `Papers.arxiv_2408_00505.instIsTopologicalAddGroupWithUTopology`,
  `Papers.arxiv_2408_00505.isTopologicalBasis_mBasic`,
  `Papers.arxiv_2408_00505.instIsTopologicalRingWithMTopology`,
  `Papers.arxiv_2408_00505.isOpen_mTopology_of_isOpen_uTopology`: open bases, additive
  topological group structure on $S_u(X, \mathcal{A}, \mu)$, topological ring structure on
  $S_m(X, \mathcal{A}, \mu)$, and comparison $m_\mu \le u_\mu$ (together with their literal
  analogues).
- `Papers.arxiv_2408_00505.isClopen_essBounded_withUTopology`,
  `Papers.arxiv_2408_00505.scalarRay`, `Papers.arxiv_2408_00505.continuous_scalarRay_iff`,
  `Papers.arxiv_2408_00505.connectedComponent_zero_withUTopology`,
  `Papers.arxiv_2408_00505.connectedSpace_withUTopology_iff`: clopenness of
  $S \cap L^\infty(X, \mathcal{A}, \mu)$, continuity of scalar rays, the connected component of
  $0$, and characterization of connectedness in the $u_\mu$-topology.
- `Papers.arxiv_2408_00505.essSupDist`,
  `Papers.arxiv_2408_00505.instPseudoMetricSpaceWithUTopology`,
  `Papers.arxiv_2408_00505.instPseudoMetrizableSpaceWithUTopology`,
  `Papers.arxiv_2408_00505.uTopology_eq_pseudoMetric_topology`: bounded $\mu$-essential supremum
  pseudometric generating the $u_\mu$-topology.
- `Papers.arxiv_2408_00505.uTopology_eq_mTopology_tfae`: five-way equivalence between
  $u_\mu = m_\mu$, pseudometrizability of $S_m$, first countability of $S_m$, finiteness of
  pairwise disjoint positive-measure measurable families, and
  $\mathcal{M}(X, \mathcal{A}) = L^\infty(X, \mathcal{A}, \mu)$.
- `Papers.arxiv_2408_00505.uLiteralTopology_eq_zero`,
  `Papers.arxiv_2408_00505.mLiteralTopology_eq_zero`,
  `Papers.arxiv_2408_00505.uLiteralTopology_ne_uTopology_real_volume`,
  `Papers.arxiv_2408_00505.not_connectedSpace_essBounded_uLiteralTopology_real_volume`,
  `Papers.arxiv_2408_00505.top_eq_essBoundedSubring_dirac_zero`,
  `Papers.arxiv_2408_00505.uLiteralTopology_ne_mLiteralTopology_nat_dirac`: literal-basis
  collapse to the $\mu$-independent uniform and $m$-topologies and explicit counterexamples on
  $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda)$ and $(\mathbb{N}, \mathcal{P}(\mathbb{N}),
  \delta_0)$.

## Source correspondence

- Section 1 & Section 5 preliminaries (lines 104–106, 304–306, 318): `nullMeasurableSets`,
  `essBoundedSubring`, `instIsIntermediateMeasurableRingEssBoundedSubring`,
  `mem_essBoundedSubring_iff_memLp`, `ContainsRealConsts`, `smul_mem_of_containsRealConsts`,
  `simpleSubring_Icc_containsRealConsts_not_intermediate`, `supOffSet`, `uBasicLiteral`,
  `mBasicLiteral`, `uBasic`, `mBasic`, `uTopology`, `mTopology`, `WithUTopology`, `WithMTopology`.
- Theorem 5.1 & Theorem 5.2 (`\label{topological group}`, lines 307–314):
  `isTopologicalBasis_uBasic`, `instIsTopologicalAddGroupWithUTopology`,
  `isTopologicalBasis_mBasic`, `instIsTopologicalRingWithMTopology`,
  `isOpen_mTopology_of_isOpen_uTopology`, `isTopologicalBasis_uBasicLiteral`,
  `isTopologicalAddGroup_uLiteralTopology`, `isTopologicalBasis_mBasicLiteral`,
  `isTopologicalRing_mLiteralTopology`.
- Theorem 5.3 (`\label{component of 0 }`, lines 319–325) & Corollary 5.4 (`\label{Contains}`,
  lines 326–331): `isClopen_essBounded_withUTopology`, `scalarRay`, `continuous_scalarRay_iff`,
  `connectedComponent_zero_withUTopology`, `connectedSpace_withUTopology_iff`.
- Theorem 5.5 (`\label{pseudometrizable}`, lines 333–335): `essSupDist`,
  `instPseudoMetricSpaceWithUTopology`, `instPseudoMetrizableSpaceWithUTopology`,
  `uTopology_eq_pseudoMetric_topology`.
- Theorem 5.6 (lines 337–356): `uTopology_eq_mTopology_tfae`.

## Formalization Notes

In `arXiv:2408.00505v1` (lines 105 and 307–311; with a minor misprint $E_0 \in \mathcal{A}$ for
$E_0 \in \mathcal{A}_0$ in Theorem 5.1 on line 307), the sets
$u(f, \epsilon, E_0) = \{g \in S : \sup_{x \in X \setminus E_0} |f(x) - g(x)| < \epsilon\}$ and
$m(f, u, E_0) = \{g \in S : |f(x) - g(x)| < u(x) \text{ for all } x \in X \setminus E_0\}$ are
indexed externally over $E_0 \in \mathcal{A}_0$. Because $\emptyset \in \mathcal{A}_0$, the
everywhere-uniform sets $u(f, \epsilon, \emptyset)$ and $m(f, u, \emptyset)$ already belong to
those literal families, and every $u(f, \epsilon, E_0)$ or $m(f, u, E_0)$ is a union of sets with
$E_0 = \emptyset$; hence `uLiteralTopology S μ` and `mLiteralTopology S μ` coincide with the
$\mu$-independent uniform and $m$-topologies (`uLiteralTopology_eq_zero`,
`mLiteralTopology_eq_zero`). While Theorems 5.1 and 5.2 hold for both the literal and
$\mu$-essential bases, Theorems 5.3, 5.4, 5.5, and 5.6 require the $\mu$-essential basic
neighborhoods $u_\mu(f, \epsilon) = \bigcup_{E_0 \in \mathcal{A}_0} u(f, \epsilon, E_0)$ and
$m_\mu(f, u) = \bigcup_{E_0 \in \mathcal{A}_0} m(f, u, E_0)$ (matching the almost-everywhere
balls, essential-supremum pseudometric, and $E_0$-free $m(0, u_n) \subseteq m(0, u)$ arguments on
lines 323, 334, and 351; note also $E_0 \cup F_0 \in \mathcal{A}_0$ in place of $E_0 \cap F_0$ on
line 352). Under the literal bases, Theorems 5.3–5.5 fail on $(\mathbb{R}, \mathcal{B}(\mathbb{R}),
\lambda)$ (`uLiteralTopology_ne_uTopology_real_volume`,
`not_connectedSpace_essBounded_uLiteralTopology_real_volume`) and Theorem 5.6 fails on
$(\mathbb{N}, \mathcal{P}(\mathbb{N}), \delta_0)$ (`top_eq_essBoundedSubring_dirac_zero`,
`uLiteralTopology_ne_mLiteralTopology_nat_dirac`), whereas both formulations agree whenever
$\mathcal{A}_0 = \{\emptyset\}$ (`uLiteralTopology_eq_uTopology_of_null_eq_singleton_empty`,
`mLiteralTopology_eq_mTopology_of_null_eq_singleton_empty`). Finally, Section 5's standing
constant-function assumption (lines 304–305) is encoded explicitly as `[ContainsRealConsts S]` on
Theorems 5.3, 5.4, and 5.6, and omitted on Theorems 5.1, 5.2, and 5.5 as noted on lines 313–314.
-/

@[expose] public section

namespace Papers.arxiv_2408_00505

/-! ### 1. Null Sets $\mathcal{A}_0$, $L^\infty(X, \mathcal{A}, \mu)$, and Constant Functions -/

section NullSetsAndEssBounded

variable {X : Type*} [MeasurableSpace X]

/-- The family $\mathcal{A}_0 = \{A \in \mathcal{A} \mid \mu(A) = 0\}$ of measurable $\mu$-null
subsets of `X`. -/
def nullMeasurableSets (μ : MeasureTheory.Measure X) : Set (Set X) :=
  {A : Set X | MeasurableSet A ∧ μ A = 0}

/-- Definitional unfolding of `nullMeasurableSets`. -/
theorem nullMeasurableSets_def (μ : MeasureTheory.Measure X) :
    nullMeasurableSets μ = {A : Set X | MeasurableSet A ∧ μ A = 0} := rfl

@[simp, grind =]
theorem mem_nullMeasurableSets_iff {μ : MeasureTheory.Measure X} {A : Set X} :
    A ∈ nullMeasurableSets μ ↔ MeasurableSet A ∧ μ A = 0 := Iff.rfl

theorem empty_mem_nullMeasurableSets (μ : MeasureTheory.Measure X) :
    ∅ ∈ nullMeasurableSets μ :=
  ⟨MeasurableSet.empty, MeasureTheory.measure_empty⟩

theorem union_mem_nullMeasurableSets {μ : MeasureTheory.Measure X} {A B : Set X}
    (hA : A ∈ nullMeasurableSets μ) (hB : B ∈ nullMeasurableSets μ) :
    A ∪ B ∈ nullMeasurableSets μ :=
  ⟨hA.1.union hB.1, MeasureTheory.measure_union_null hA.2 hB.2⟩

theorem inter_mem_nullMeasurableSets_left {μ : MeasureTheory.Measure X} {A B : Set X}
    (hA : A ∈ nullMeasurableSets μ) (hBm : MeasurableSet B) :
    A ∩ B ∈ nullMeasurableSets μ :=
  ⟨hA.1.inter hBm, MeasureTheory.measure_mono_null Set.inter_subset_left hA.2⟩

theorem iUnion_mem_nullMeasurableSets {μ : MeasureTheory.Measure X} {ι : Type*} [Countable ι]
    {E : ι → Set X} (hE : ∀ i, E i ∈ nullMeasurableSets μ) :
    (⋃ i, E i) ∈ nullMeasurableSets μ :=
  ⟨MeasurableSet.iUnion fun i ↦ (hE i).1, MeasureTheory.measure_iUnion_null fun i ↦ (hE i).2⟩

/-- The subring $L^\infty(X, \mathcal{A}, \mu)$ of $\mu$-essentially bounded real-valued measurable
functions on `(X, \mathcal{A})`. -/
def essBoundedSubring (μ : MeasureTheory.Measure X) : Subring (MeasurableFun X) where
  carrier := {f : MeasurableFun X |
    ∃ C : ℝ, 0 < C ∧ ∃ E ∈ nullMeasurableSets μ, ∀ x ∈ Eᶜ, |f x| ≤ C}
  mul_mem' {f g} := by
    rintro ⟨C₁, hC₁, E₁, hE₁, hf⟩ ⟨C₂, hC₂, E₂, hE₂, hg⟩
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, fun x hx ↦ ?_⟩
    rw [MeasurableFun.mul_apply, abs_mul]
    exact mul_le_mul (hf x (fun h ↦ hx (Or.inl h))) (hg x (fun h ↦ hx (Or.inr h)))
      (abs_nonneg _) hC₁.le
  one_mem' := ⟨1, zero_lt_one, ∅, empty_mem_nullMeasurableSets μ, fun x _ ↦ by
    rw [MeasurableFun.one_apply, abs_one]⟩
  add_mem' {f g} := by
    rintro ⟨C₁, hC₁, E₁, hE₁, hf⟩ ⟨C₂, hC₂, E₂, hE₂, hg⟩
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, fun x hx ↦ ?_⟩
    rw [MeasurableFun.add_apply]
    exact (abs_add_le (f x) (g x)).trans
      (add_le_add (hf x (fun h ↦ hx (Or.inl h))) (hg x (fun h ↦ hx (Or.inr h))))
  zero_mem' := ⟨1, zero_lt_one, ∅, empty_mem_nullMeasurableSets μ, fun x _ ↦ by
    rw [MeasurableFun.zero_apply, abs_zero]; exact zero_le_one⟩
  neg_mem' {f} := by
    rintro ⟨C, hC, E, hE, hf⟩
    refine ⟨C, hC, E, hE, fun x hx ↦ ?_⟩
    rw [MeasurableFun.neg_apply, abs_neg]; exact hf x hx

/-- Definitional characterization of `essBoundedSubring` via its underlying set carrier. -/
theorem essBoundedSubring_def (μ : MeasureTheory.Measure X) :
    (essBoundedSubring μ : Set (MeasurableFun X)) =
      {f : MeasurableFun X |
        ∃ C : ℝ, 0 < C ∧ ∃ E ∈ nullMeasurableSets μ, ∀ x ∈ Eᶜ, |f x| ≤ C} := rfl

@[simp, grind =]
theorem mem_essBoundedSubring_iff {μ : MeasureTheory.Measure X} {f : MeasurableFun X} :
    f ∈ essBoundedSubring μ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ E ∈ nullMeasurableSets μ, ∀ x ∈ Eᶜ, |f x| ≤ C := Iff.rfl

/-- Every bounded measurable function is $\mu$-essentially bounded. -/
theorem boundedSubring_le_essBoundedSubring (μ : MeasureTheory.Measure X) :
    boundedSubring X ≤ essBoundedSubring μ := by
  intro f hf
  obtain ⟨C, hC⟩ := mem_boundedSubring_iff.mp hf
  exact mem_essBoundedSubring_iff.mpr
    ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ∅, empty_mem_nullMeasurableSets μ,
      fun x _ ↦ (hC x).trans (le_max_left C 1)⟩

/-- `essBoundedSubring μ` is an intermediate ring of measurable functions on `X`. -/
instance instIsIntermediateMeasurableRingEssBoundedSubring (μ : MeasureTheory.Measure X) :
    IsIntermediateMeasurableRing (essBoundedSubring μ) :=
  isIntermediateMeasurableRing_iff.mpr (boundedSubring_le_essBoundedSubring μ)

/-- Membership in `essBoundedSubring μ` is equivalent to `MeasureTheory.MemLp f ⊤ μ`. -/
theorem mem_essBoundedSubring_iff_memLp {μ : MeasureTheory.Measure X} {f : MeasurableFun X} :
    f ∈ essBoundedSubring μ ↔ MeasureTheory.MemLp f ⊤ μ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, _, E, hE, hbound⟩
    refine MeasureTheory.memLp_top_of_bound f.measurable.aestronglyMeasurable C ?_
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hE.2
    by_contra hxE
    exact hx (show ‖f x‖ ≤ C from by rw [Real.norm_eq_abs]; exact hbound x hxE)
  · intro hf
    have hlt : MeasureTheory.eLpNormEssSup f μ < ⊤ := by
      simpa [MeasureTheory.eLpNorm_exponent_top f.measurable.aestronglyMeasurable] using
        hf.eLpNorm_lt_top
    obtain ⟨C, hC⟩ := MeasureTheory.eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    let E : Set X := {x : X | (C : ℝ) < |f x|}
    have hEm : MeasurableSet E :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp f.measurable)
    have hE0 : μ E = 0 := by
      have hae : ∀ᵐ x ∂μ, |f x| ≤ (C : ℝ) := by
        filter_upwards [hC] with x hx
        exact_mod_cast hx
      simpa [E, not_le] using MeasureTheory.ae_iff.mp hae
    refine mem_essBoundedSubring_iff.mpr
      ⟨(C : ℝ) + 1, by positivity, E, ⟨hEm, hE0⟩, fun x hx ↦ ?_⟩
    have hle : |f x| ≤ (C : ℝ) := not_lt.mp hx
    linarith

/-- Typeclass asserting that a subring `S` of `MeasurableFun X` contains every real constant
function `MeasurableFun.const X r`. -/
class ContainsRealConsts (S : Subring (MeasurableFun X)) : Prop where
  /-- Every constant real-valued function belongs to `S`. -/
  const_mem : ∀ r : ℝ, MeasurableFun.const X r ∈ S

/-- Definitional unfolding of `ContainsRealConsts`. -/
theorem containsRealConsts_def (S : Subring (MeasurableFun X)) :
    ContainsRealConsts S = (∀ r : ℝ, MeasurableFun.const X r ∈ S) :=
  propext ⟨fun h ↦ h.const_mem, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem containsRealConsts_iff {S : Subring (MeasurableFun X)} :
    ContainsRealConsts S ↔ ∀ r : ℝ, MeasurableFun.const X r ∈ S :=
  ⟨fun h ↦ h.const_mem, fun h ↦ ⟨h⟩⟩

/-- Every intermediate ring of measurable functions contains all real constant functions. -/
instance IsIntermediateMeasurableRing.toContainsRealConsts (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : ContainsRealConsts S :=
  ⟨fun r ↦ (isIntermediateMeasurableRing_iff.mp inferInstance) (const_mem_boundedSubring r)⟩

/-- `simpleSubring X` contains all real constant functions. -/
instance instContainsRealConstsSimpleSubring : ContainsRealConsts (simpleSubring X) :=
  ⟨fun r ↦ mem_simpleSubring_iff.mpr <|
    (Set.finite_singleton r).subset fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, MeasurableFun.const_apply]; exact Set.mem_singleton r⟩

/-- Real scalar multiplication preserves membership in any subring satisfying
`ContainsRealConsts`. -/
theorem smul_mem_of_containsRealConsts {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    (r : ℝ) {f : MeasurableFun X} (hf : f ∈ S) : r • f ∈ S := by
  have heq : r • f = MeasurableFun.const X r * f :=
    DFunLike.ext _ _ fun x ↦ by
      rw [MeasurableFun.smul_apply, MeasurableFun.mul_apply, MeasurableFun.const_apply]
  rw [heq]
  exact S.mul_mem (ContainsRealConsts.const_mem r) hf

/-- Whenever `{E : Set X // MeasurableSet E}` is infinite, `simpleSubring X` is a $\chi$-ring
containing all real constant functions that is not an intermediate ring. -/
theorem simpleSubring_isChiRing_containsRealConsts_not_intermediate
    [Infinite {E : Set X // MeasurableSet E}] :
    IsChiRing (simpleSubring X) ∧ ContainsRealConsts (simpleSubring X) ∧
      ¬ IsIntermediateMeasurableRing (simpleSubring X) :=
  ⟨inferInstance, inferInstance, not_isIntermediateMeasurableRing_simpleSubring⟩

/-- Concrete witness on `[0, 1] ⊆ ℝ` of a $\chi$-ring containing all real constant functions that
is not an intermediate ring of measurable functions. -/
theorem simpleSubring_Icc_containsRealConsts_not_intermediate :
    IsChiRing (simpleSubring (Set.Icc (0 : ℝ) 1)) ∧
      ContainsRealConsts (simpleSubring (Set.Icc (0 : ℝ) 1)) ∧
      ¬ IsIntermediateMeasurableRing (simpleSubring (Set.Icc (0 : ℝ) 1)) :=
  simpleSubring_isChiRing_containsRealConsts_not_intermediate

end NullSetsAndEssBounded

/-! ### 2. Guarded Off-Null Supremum and the $u_\mu$- and $m_\mu$-Topologies -/

section TopologiesAndBases

variable {X : Type*}

/-- Guarded extended-nonnegative supremum $\sup_{x \in X \setminus E} |h(x)| \in [0, \infty]$,
evaluating to `0` when `E = Set.univ` and `⊤` when `|h|` is unbounded on `Eᶜ`. -/
noncomputable def supOffSet (h : X → ℝ) (E : Set X) : ENNReal :=
  ⨆ x ∈ Eᶜ, ENNReal.ofReal |h x|

/-- Definitional unfolding of `supOffSet`. -/
theorem supOffSet_def (h : X → ℝ) (E : Set X) :
    supOffSet h E = ⨆ x ∈ Eᶜ, ENNReal.ofReal |h x| := rfl

@[simp]
theorem supOffSet_zero_fun (E : Set X) : supOffSet (fun _ : X ↦ (0 : ℝ)) E = 0 := by
  simp [supOffSet_def]

theorem supOffSet_comm_sub (f g : X → ℝ) (E : Set X) :
    supOffSet (fun x ↦ f x - g x) E = supOffSet (fun x ↦ g x - f x) E := by
  simp only [supOffSet_def, abs_sub_comm]

theorem supOffSet_anti {h : X → ℝ} {E₁ E₂ : Set X} (hsub : E₁ ⊆ E₂) :
    supOffSet h E₂ ≤ supOffSet h E₁ :=
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (fun hx₁ ↦ hx (hsub hx₁)) le_rfl

theorem supOffSet_le_of_forall_le {h : X → ℝ} {E : Set X} {c : ℝ}
    (hbound : ∀ x ∈ Eᶜ, |h x| ≤ c) : supOffSet h E ≤ ENNReal.ofReal c :=
  iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hbound x hx)

theorem abs_lt_of_supOffSet_lt {h : X → ℝ} {E : Set X} {ε : ℝ}
    (hlt : supOffSet h E < ENNReal.ofReal ε) {x : X} (hx : x ∈ Eᶜ) : |h x| < ε := by
  have hxle : ENNReal.ofReal |h x| ≤ supOffSet h E :=
    le_iSup₂ (f := fun y (_ : y ∈ Eᶜ) ↦ ENNReal.ofReal |h y|) x hx
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg (h x))).mp (hxle.trans_lt hlt)

theorem supOffSet_add_le (h₁ h₂ : X → ℝ) (E₁ E₂ : Set X) :
    supOffSet (fun x ↦ h₁ x + h₂ x) (E₁ ∪ E₂) ≤ supOffSet h₁ E₁ + supOffSet h₂ E₂ := by
  refine iSup₂_le fun x hx ↦ ?_
  have hx₁ : x ∈ E₁ᶜ := fun h ↦ hx (Or.inl h)
  have hx₂ : x ∈ E₂ᶜ := fun h ↦ hx (Or.inr h)
  calc ENNReal.ofReal |h₁ x + h₂ x|
      ≤ ENNReal.ofReal (|h₁ x| + |h₂ x|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |h₁ x| + ENNReal.ofReal |h₂ x| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ supOffSet h₁ E₁ + supOffSet h₂ E₂ :=
        add_le_add (le_iSup₂ (f := fun y (_ : y ∈ E₁ᶜ) ↦ ENNReal.ofReal |h₁ y|) x hx₁)
          (le_iSup₂ (f := fun y (_ : y ∈ E₂ᶜ) ↦ ENNReal.ofReal |h₂ y|) x hx₂)

theorem supOffSet_sub_triangle (f g k : X → ℝ) (E₁ E₂ : Set X) :
    supOffSet (fun x ↦ f x - k x) (E₁ ∪ E₂) ≤
      supOffSet (fun x ↦ f x - g x) E₁ + supOffSet (fun x ↦ g x - k x) E₂ := by
  have heq : (fun x ↦ f x - k x) = (fun x ↦ (f x - g x) + (g x - k x)) := by ext x; ring
  rw [heq]
  exact supOffSet_add_le _ _ E₁ E₂

variable [MeasurableSpace X]

/-- Literal set $u(f, \epsilon, E_0) = \{g \in S \mid \sup_{x \in X \setminus E_0}
|f(x) - g(x)| < \epsilon\}$ with fixed exceptional set `E₀`. -/
def uBasicLiteral (S : Subring (MeasurableFun X)) (f : S) (ε : ℝ) (E₀ : Set X) : Set S :=
  {g : S | supOffSet (fun x ↦ f.1 x - g.1 x) E₀ < ENNReal.ofReal ε}

/-- Definitional unfolding of `uBasicLiteral`. -/
theorem uBasicLiteral_def (S : Subring (MeasurableFun X)) (f : S) (ε : ℝ) (E₀ : Set X) :
    uBasicLiteral S f ε E₀ =
      {g : S | supOffSet (fun x ↦ f.1 x - g.1 x) E₀ < ENNReal.ofReal ε} := rfl

@[simp, grind =]
theorem mem_uBasicLiteral_iff {S : Subring (MeasurableFun X)} {f g : S} {ε : ℝ} {E₀ : Set X} :
    g ∈ uBasicLiteral S f ε E₀ ↔
      supOffSet (fun x ↦ f.1 x - g.1 x) E₀ < ENNReal.ofReal ε := Iff.rfl

theorem self_mem_uBasicLiteral {S : Subring (MeasurableFun X)} (f : S) {ε : ℝ} (hε : 0 < ε)
    (E₀ : Set X) : f ∈ uBasicLiteral S f ε E₀ := by
  simp [sub_self, ENNReal.ofReal_pos.mpr hε]

/-- Literal set $m(f, u, E_0) = \{g \in S \mid \forall x \in X \setminus E_0,\,
|f(x) - g(x)| < u(x)\}$ with fixed exceptional set `E₀`. -/
def mBasicLiteral (S : Subring (MeasurableFun X)) (f : S) (u : MeasurableFun X)
    (E₀ : Set X) : Set S :=
  {g : S | ∀ x ∈ E₀ᶜ, |f.1 x - g.1 x| < u x}

/-- Definitional unfolding of `mBasicLiteral`. -/
theorem mBasicLiteral_def (S : Subring (MeasurableFun X)) (f : S) (u : MeasurableFun X)
    (E₀ : Set X) :
    mBasicLiteral S f u E₀ = {g : S | ∀ x ∈ E₀ᶜ, |f.1 x - g.1 x| < u x} := rfl

@[simp, grind =]
theorem mem_mBasicLiteral_iff {S : Subring (MeasurableFun X)} {f g : S} {u : MeasurableFun X}
    {E₀ : Set X} :
    g ∈ mBasicLiteral S f u E₀ ↔ ∀ x ∈ E₀ᶜ, |f.1 x - g.1 x| < u x := Iff.rfl

theorem self_mem_mBasicLiteral {S : Subring (MeasurableFun X)} (f : S) {u : MeasurableFun X}
    (hu : ∀ x, 0 < u x) (E₀ : Set X) : f ∈ mBasicLiteral S f u E₀ := fun x _ ↦ by
  simp [hu x]

/-- Basic $\mu$-essential uniform neighborhood $u_\mu(f, \epsilon) =
\bigcup_{E_0 \in \mathcal{A}_0} u(f, \epsilon, E_0)$ in `S`. -/
def uBasic (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) (f : S) (ε : ℝ) : Set S :=
  ⋃ E₀ ∈ nullMeasurableSets μ, uBasicLiteral S f ε E₀

/-- Definitional unfolding of `uBasic`. -/
theorem uBasic_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f : S) (ε : ℝ) :
    uBasic S μ f ε = ⋃ E₀ ∈ nullMeasurableSets μ, uBasicLiteral S f ε E₀ := rfl

@[simp, grind =]
theorem mem_uBasic_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {f g : S} {ε : ℝ} :
    g ∈ uBasic S μ f ε ↔ ∃ E₀ ∈ nullMeasurableSets μ, g ∈ uBasicLiteral S f ε E₀ := by
  simp [uBasic_def]

theorem self_mem_uBasic {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    (f : S) {ε : ℝ} (hε : 0 < ε) : f ∈ uBasic S μ f ε :=
  mem_uBasic_iff.mpr ⟨∅, empty_mem_nullMeasurableSets μ, self_mem_uBasicLiteral f hε ∅⟩

theorem mem_uBasic_comm {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {f g : S} {ε : ℝ} : g ∈ uBasic S μ f ε ↔ f ∈ uBasic S μ g ε := by
  simp only [mem_uBasic_iff, mem_uBasicLiteral_iff, supOffSet_comm_sub]

/-- Basic $\mu$-essential $m$-neighborhood $m_\mu(f, u) =
\bigcup_{E_0 \in \mathcal{A}_0} m(f, u, E_0)$ in `S`. -/
def mBasic (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f : S) (u : MeasurableFun X) : Set S :=
  ⋃ E₀ ∈ nullMeasurableSets μ, mBasicLiteral S f u E₀

/-- Definitional unfolding of `mBasic`. -/
theorem mBasic_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f : S) (u : MeasurableFun X) :
    mBasic S μ f u = ⋃ E₀ ∈ nullMeasurableSets μ, mBasicLiteral S f u E₀ := rfl

@[simp, grind =]
theorem mem_mBasic_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {f g : S} {u : MeasurableFun X} :
    g ∈ mBasic S μ f u ↔ ∃ E₀ ∈ nullMeasurableSets μ, g ∈ mBasicLiteral S f u E₀ := by
  simp [mBasic_def]

theorem self_mem_mBasic {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    (f : S) {u : MeasurableFun X} (hu : ∀ x, 0 < u x) : f ∈ mBasic S μ f u :=
  mem_mBasic_iff.mpr ⟨∅, empty_mem_nullMeasurableSets μ, self_mem_mBasicLiteral f hu ∅⟩

/-- The $u_\mu$-topology on `S`, generated by `{uBasic S μ f ε | f : S, ε > 0}`. -/
@[instance_reducible]
def uTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) : TopologicalSpace S :=
  TopologicalSpace.generateFrom {U : Set S | ∃ (f : S) (ε : ℝ), 0 < ε ∧ U = uBasic S μ f ε}

/-- Definitional unfolding of `uTopology`. -/
theorem uTopology_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    uTopology S μ = TopologicalSpace.generateFrom
      {U : Set S | ∃ (f : S) (ε : ℝ), 0 < ε ∧ U = uBasic S μ f ε} := rfl

/-- The $m_\mu$-topology on `S`, generated by `{mBasic S μ f u | f : S, ∀ x, 0 < u x}`. -/
@[instance_reducible]
def mTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) : TopologicalSpace S :=
  TopologicalSpace.generateFrom
    {U : Set S | ∃ (f : S) (u : MeasurableFun X), (∀ x, 0 < u x) ∧ U = mBasic S μ f u}

/-- Definitional unfolding of `mTopology`. -/
theorem mTopology_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    mTopology S μ = TopologicalSpace.generateFrom
      {U : Set S | ∃ (f : S) (u : MeasurableFun X), (∀ x, 0 < u x) ∧ U = mBasic S μ f u} := rfl

/-- The literal topology generated by `{uBasicLiteral S f ε E₀ | f : S, ε > 0, E₀ ∈ A₀}`. -/
@[instance_reducible]
def uLiteralTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    TopologicalSpace S :=
  TopologicalSpace.generateFrom
    {U : Set S | ∃ (f : S) (ε : ℝ) (E₀ : Set X),
      0 < ε ∧ E₀ ∈ nullMeasurableSets μ ∧ U = uBasicLiteral S f ε E₀}

/-- Definitional unfolding of `uLiteralTopology`. -/
theorem uLiteralTopology_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    uLiteralTopology S μ = TopologicalSpace.generateFrom
      {U : Set S | ∃ (f : S) (ε : ℝ) (E₀ : Set X),
        0 < ε ∧ E₀ ∈ nullMeasurableSets μ ∧ U = uBasicLiteral S f ε E₀} := rfl

/-- The literal topology generated by `{mBasicLiteral S f u E₀ | f : S, u > 0, E₀ ∈ A₀}`. -/
@[instance_reducible]
def mLiteralTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    TopologicalSpace S :=
  TopologicalSpace.generateFrom
    {U : Set S | ∃ (f : S) (u : MeasurableFun X) (E₀ : Set X),
      (∀ x, 0 < u x) ∧ E₀ ∈ nullMeasurableSets μ ∧ U = mBasicLiteral S f u E₀}

/-- Definitional unfolding of `mLiteralTopology`. -/
theorem mLiteralTopology_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    mLiteralTopology S μ = TopologicalSpace.generateFrom
      {U : Set S | ∃ (f : S) (u : MeasurableFun X) (E₀ : Set X),
        (∀ x, 0 < u x) ∧ E₀ ∈ nullMeasurableSets μ ∧ U = mBasicLiteral S f u E₀} := rfl

/-- When $\mathcal{A}_0 = \{\emptyset\}$, `uLiteralTopology S μ` agrees with `uTopology S μ`. -/
theorem uLiteralTopology_eq_uTopology_of_null_eq_singleton_empty
    (S : Subring (MeasurableFun X)) {μ : MeasureTheory.Measure X}
    (h0 : nullMeasurableSets μ = {∅}) :
    uLiteralTopology S μ = uTopology S μ := by
  rw [uLiteralTopology_def, uTopology_def]
  congr 1; ext U
  simp [h0, uBasic_def]

/-- When $\mathcal{A}_0 = \{\emptyset\}$, `mLiteralTopology S μ` agrees with `mTopology S μ`. -/
theorem mLiteralTopology_eq_mTopology_of_null_eq_singleton_empty
    (S : Subring (MeasurableFun X)) {μ : MeasureTheory.Measure X}
    (h0 : nullMeasurableSets μ = {∅}) :
    mLiteralTopology S μ = mTopology S μ := by
  rw [mLiteralTopology_def, mTopology_def]
  congr 1; ext U
  simp [h0, mBasic_def]

/-- Bundled carrier $S_u(X, \mathcal{A}, \mu)$ equipping a subring `S` of `MeasurableFun X` with
its commutative ring operations and `uTopology S μ`. -/
@[ext]
structure WithUTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) where
  /-- Underlying element of the subring `S`. -/
  toSubring : S

namespace WithUTopology

variable {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}

theorem toSubring_injective : Function.Injective (toSubring (S := S) (μ := μ)) :=
  fun _ _ h ↦ WithUTopology.ext h

instance instZero : Zero (WithUTopology S μ) := ⟨⟨0⟩⟩
instance instOne : One (WithUTopology S μ) := ⟨⟨1⟩⟩
instance instAdd : Add (WithUTopology S μ) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
instance instNeg : Neg (WithUTopology S μ) := ⟨fun a ↦ ⟨-a.1⟩⟩
instance instSub : Sub (WithUTopology S μ) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
instance instMul : Mul (WithUTopology S μ) := ⟨fun a b ↦ ⟨a.1 * b.1⟩⟩
instance instPow : Pow (WithUTopology S μ) ℕ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩
instance instSMulNat : SMul ℕ (WithUTopology S μ) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
instance instSMulInt : SMul ℤ (WithUTopology S μ) := ⟨fun z a ↦ ⟨z • a.1⟩⟩
instance instNatCast : NatCast (WithUTopology S μ) := ⟨fun n ↦ ⟨n⟩⟩
instance instIntCast : IntCast (WithUTopology S μ) := ⟨fun z ↦ ⟨z⟩⟩

@[simp, grind =] theorem toSubring_zero : (0 : WithUTopology S μ).toSubring = 0 := rfl
@[simp, grind =] theorem toSubring_one : (1 : WithUTopology S μ).toSubring = 1 := rfl
@[simp, grind =]
theorem toSubring_add (a b : WithUTopology S μ) : (a + b).toSubring = a.toSubring + b.toSubring :=
  rfl
@[simp, grind =]
theorem toSubring_neg (a : WithUTopology S μ) : (-a).toSubring = -a.toSubring := rfl
@[simp, grind =]
theorem toSubring_sub (a b : WithUTopology S μ) : (a - b).toSubring = a.toSubring - b.toSubring :=
  rfl
@[simp, grind =]
theorem toSubring_mul (a b : WithUTopology S μ) : (a * b).toSubring = a.toSubring * b.toSubring :=
  rfl

instance instCommRing : CommRing (WithUTopology S μ) :=
  toSubring_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instTopologicalSpace : TopologicalSpace (WithUTopology S μ) :=
  (uTopology S μ).induced toSubring

/-- Basic $u_\mu$-ball lifted to `WithUTopology S μ`. -/
def basicBall (f : WithUTopology S μ) (ε : ℝ) : Set (WithUTopology S μ) :=
  toSubring ⁻¹' uBasic S μ f.toSubring ε

/-- Definitional unfolding of `WithUTopology.basicBall`. -/
theorem basicBall_def (f : WithUTopology S μ) (ε : ℝ) :
    basicBall f ε = toSubring ⁻¹' uBasic S μ f.toSubring ε := rfl

@[simp, grind =]
theorem mem_basicBall_iff {f g : WithUTopology S μ} {ε : ℝ} :
    g ∈ basicBall f ε ↔ g.toSubring ∈ uBasic S μ f.toSubring ε := Iff.rfl

theorem isOpen_iff {W : Set (WithUTopology S μ)} :
    IsOpen W ↔ (uTopology S μ).IsOpen (mk ⁻¹' W) := by
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ?_, fun h ↦ ⟨mk ⁻¹' W, h, rfl⟩⟩
  have heq : mk ⁻¹' W = U := by rw [← hpre]; rfl
  rwa [heq]

end WithUTopology

/-- Bundled carrier $S_m(X, \mathcal{A}, \mu)$ equipping a subring `S` of `MeasurableFun X` with
its commutative ring operations and `mTopology S μ`. -/
@[ext]
structure WithMTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) where
  /-- Underlying element of the subring `S`. -/
  toSubring : S

namespace WithMTopology

variable {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}

theorem toSubring_injective : Function.Injective (toSubring (S := S) (μ := μ)) :=
  fun _ _ h ↦ WithMTopology.ext h

instance instZero : Zero (WithMTopology S μ) := ⟨⟨0⟩⟩
instance instOne : One (WithMTopology S μ) := ⟨⟨1⟩⟩
instance instAdd : Add (WithMTopology S μ) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
instance instNeg : Neg (WithMTopology S μ) := ⟨fun a ↦ ⟨-a.1⟩⟩
instance instSub : Sub (WithMTopology S μ) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
instance instMul : Mul (WithMTopology S μ) := ⟨fun a b ↦ ⟨a.1 * b.1⟩⟩
instance instPow : Pow (WithMTopology S μ) ℕ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩
instance instSMulNat : SMul ℕ (WithMTopology S μ) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
instance instSMulInt : SMul ℤ (WithMTopology S μ) := ⟨fun z a ↦ ⟨z • a.1⟩⟩
instance instNatCast : NatCast (WithMTopology S μ) := ⟨fun n ↦ ⟨n⟩⟩
instance instIntCast : IntCast (WithMTopology S μ) := ⟨fun z ↦ ⟨z⟩⟩

@[simp, grind =] theorem toSubring_zero : (0 : WithMTopology S μ).toSubring = 0 := rfl
@[simp, grind =] theorem toSubring_one : (1 : WithMTopology S μ).toSubring = 1 := rfl
@[simp, grind =]
theorem toSubring_add (a b : WithMTopology S μ) : (a + b).toSubring = a.toSubring + b.toSubring :=
  rfl
@[simp, grind =]
theorem toSubring_neg (a : WithMTopology S μ) : (-a).toSubring = -a.toSubring := rfl
@[simp, grind =]
theorem toSubring_sub (a b : WithMTopology S μ) : (a - b).toSubring = a.toSubring - b.toSubring :=
  rfl
@[simp, grind =]
theorem toSubring_mul (a b : WithMTopology S μ) : (a * b).toSubring = a.toSubring * b.toSubring :=
  rfl

instance instCommRing : CommRing (WithMTopology S μ) :=
  toSubring_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instTopologicalSpace : TopologicalSpace (WithMTopology S μ) :=
  (mTopology S μ).induced toSubring

/-- Basic $m_\mu$-neighborhood lifted to `WithMTopology S μ`. -/
def basicNbhd (f : WithMTopology S μ) (u : MeasurableFun X) : Set (WithMTopology S μ) :=
  toSubring ⁻¹' mBasic S μ f.toSubring u

/-- Definitional unfolding of `WithMTopology.basicNbhd`. -/
theorem basicNbhd_def (f : WithMTopology S μ) (u : MeasurableFun X) :
    basicNbhd f u = toSubring ⁻¹' mBasic S μ f.toSubring u := rfl

@[simp, grind =]
theorem mem_basicNbhd_iff {f g : WithMTopology S μ} {u : MeasurableFun X} :
    g ∈ basicNbhd f u ↔ g.toSubring ∈ mBasic S μ f.toSubring u := Iff.rfl

theorem isOpen_iff {W : Set (WithMTopology S μ)} :
    IsOpen W ↔ (mTopology S μ).IsOpen (mk ⁻¹' W) := by
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ?_, fun h ↦ ⟨mk ⁻¹' W, h, rfl⟩⟩
  have heq : mk ⁻¹' W = U := by rw [← hpre]; rfl
  rwa [heq]

end WithMTopology

/-! ### 3. Open Bases, Topological Group, and Topological Ring (Theorems 5.1 & 5.2) -/

private lemma exists_pos_uBasicLiteral_subset {S : Subring (MeasurableFun X)} {f h : S}
    {ε : ℝ} {E₀ : Set X} (hh : h ∈ uBasicLiteral S f ε E₀) :
    ∃ δ > 0, ∀ {k : S} {E₁ : Set X},
      k ∈ uBasicLiteral S h δ E₁ → k ∈ uBasicLiteral S f ε (E₀ ∪ E₁) := by
  rw [mem_uBasicLiteral_iff] at hh
  have hne : supOffSet (fun x ↦ f.1 x - h.1 x) E₀ ≠ ⊤ := ne_top_of_lt hh
  let r : ℝ := (supOffSet (fun x ↦ f.1 x - h.1 x) E₀).toReal
  have hr_eq : ENNReal.ofReal r = supOffSet (fun x ↦ f.1 x - h.1 x) E₀ :=
    ENNReal.ofReal_toReal hne
  have hr_lt : r < ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp (hr_eq.trans_lt hh)
  refine ⟨ε - r, sub_pos.mpr hr_lt, fun {k E₁} hk ↦ ?_⟩
  rw [mem_uBasicLiteral_iff] at hk ⊢
  calc supOffSet (fun x ↦ f.1 x - k.1 x) (E₀ ∪ E₁)
      ≤ supOffSet (fun x ↦ f.1 x - h.1 x) E₀ + supOffSet (fun x ↦ h.1 x - k.1 x) E₁ :=
        supOffSet_sub_triangle _ _ _ E₀ E₁
    _ = ENNReal.ofReal r + supOffSet (fun x ↦ h.1 x - k.1 x) E₁ := by rw [hr_eq]
    _ < ENNReal.ofReal r + ENNReal.ofReal (ε - r) :=
        ENNReal.add_lt_add_left (ENNReal.ofReal_ne_top) hk
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_pos.mpr hr_lt).le, add_sub_cancel]

/-- The family `{uBasic S μ f ε | f : S, ε > 0}` is a topological basis for `uTopology S μ`. -/
theorem isTopologicalBasis_uBasic (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @TopologicalSpace.IsTopologicalBasis S (uTopology S μ)
      {U : Set S | ∃ (f : S) (ε : ℝ), 0 < ε ∧ U = uBasic S μ f ε} := by
  let t := uTopology S μ
  refine { exists_subset_inter := ?_, sUnion_eq := ?_, eq_generateFrom := rfl }
  · rintro _ ⟨f₁, ε₁, _, rfl⟩ _ ⟨f₂, ε₂, _, rfl⟩ h ⟨hh₁, hh₂⟩
    obtain ⟨E₁, hE₁, hh₁'⟩ := mem_uBasic_iff.mp hh₁
    obtain ⟨E₂, hE₂, hh₂'⟩ := mem_uBasic_iff.mp hh₂
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := exists_pos_uBasicLiteral_subset hh₁'
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := exists_pos_uBasicLiteral_subset hh₂'
    refine ⟨uBasic S μ h (min δ₁ δ₂), ⟨h, min δ₁ δ₂, lt_min hδ₁ hδ₂, rfl⟩,
      self_mem_uBasic h (lt_min hδ₁ hδ₂), fun k hk ↦ ?_⟩
    obtain ⟨E₃, hE₃, hk₃⟩ := mem_uBasic_iff.mp hk
    have hk₃₁ : k ∈ uBasicLiteral S h δ₁ E₃ :=
      hk₃.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂))
    have hk₃₂ : k ∈ uBasicLiteral S h δ₂ E₃ :=
      hk₃.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ₁ δ₂))
    exact ⟨mem_uBasic_iff.mpr ⟨E₁ ∪ E₃, union_mem_nullMeasurableSets hE₁ hE₃, hsub₁ hk₃₁⟩,
      mem_uBasic_iff.mpr ⟨E₂ ∪ E₃, union_mem_nullMeasurableSets hE₂ hE₃, hsub₂ hk₃₂⟩⟩
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Set.mem_sUnion.mpr ?_
    exact ⟨uBasic S μ f 1, ⟨f, 1, zero_lt_one, rfl⟩, self_mem_uBasic f zero_lt_one⟩

/-- Open-set characterization for `uTopology S μ` via centered `uBasic` balls. -/
theorem isOpen_uTopology_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {U : Set S} :
    (uTopology S μ).IsOpen U ↔ ∀ f ∈ U, ∃ ε > 0, uBasic S μ f ε ⊆ U := by
  let _ : TopologicalSpace S := uTopology S μ
  have hbasis := isTopologicalBasis_uBasic S μ
  refine ⟨fun hU f hf ↦ ?_, fun h ↦ hbasis.isOpen_iff.mpr fun f hf ↦ ?_⟩
  · obtain ⟨_, ⟨g, δ, _, rfl⟩, hfg, hsub⟩ := hbasis.exists_subset_of_mem_open hf hU
    obtain ⟨E₀, hE₀, hfg'⟩ := mem_uBasic_iff.mp hfg
    obtain ⟨ε, hε, hsub'⟩ := exists_pos_uBasicLiteral_subset hfg'
    refine ⟨ε, hε, fun k hk ↦ hsub ?_⟩
    obtain ⟨E₁, hE₁, hk'⟩ := mem_uBasic_iff.mp hk
    exact mem_uBasic_iff.mpr ⟨E₀ ∪ E₁, union_mem_nullMeasurableSets hE₀ hE₁, hsub' hk'⟩
  · obtain ⟨ε, hε, hsub⟩ := h f hf
    exact ⟨uBasic S μ f ε, ⟨f, ε, hε, rfl⟩, self_mem_uBasic f hε, hsub⟩

/-- Open-set characterization on `WithUTopology S μ`. -/
theorem WithUTopology.isOpen_iff_basicBall {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {W : Set (WithUTopology S μ)} :
    IsOpen W ↔ ∀ f ∈ W, ∃ ε > 0, WithUTopology.basicBall f ε ⊆ W := by
  rw [WithUTopology.isOpen_iff, isOpen_uTopology_iff]
  exact ⟨fun h f hf ↦ let ⟨ε, hε, hsub⟩ := h f.toSubring hf; ⟨ε, hε, fun g hg ↦ hsub hg⟩,
    fun h f hf ↦ let ⟨ε, hε, hsub⟩ := h ⟨f⟩ hf; ⟨ε, hε, fun g hg ↦ hsub (a := ⟨g⟩) hg⟩⟩

theorem WithUTopology.isOpen_basicBall {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (WithUTopology.basicBall f ε) := by
  rw [WithUTopology.isOpen_iff]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨f.toSubring, ε, hε, rfl⟩

/-- `WithUTopology S μ` is an additive topological group for any subring `S` and measure `μ`. -/
instance instIsTopologicalAddGroupWithUTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) : IsTopologicalAddGroup (WithUTopology S μ) where
  continuous_add := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨ε, hε, hsub⟩ := (WithUTopology.isOpen_iff_basicBall.mp hW) (f₀ + g₀) hfg
    refine ⟨WithUTopology.basicBall f₀ (ε / 2), WithUTopology.basicBall g₀ (ε / 2),
      WithUTopology.isOpen_basicBall f₀ (half_pos hε),
      WithUTopology.isOpen_basicBall g₀ (half_pos hε),
      self_mem_uBasic f₀.toSubring (half_pos hε),
      self_mem_uBasic g₀.toSubring (half_pos hε), ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    apply hsub
    obtain ⟨E₁, hE₁, hf₁⟩ := mem_uBasic_iff.mp hf
    obtain ⟨E₂, hE₂, hg₂⟩ := mem_uBasic_iff.mp hg
    refine mem_uBasic_iff.mpr ⟨E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, ?_⟩
    rw [mem_uBasicLiteral_iff] at hf₁ hg₂ ⊢
    have heq : (fun x ↦ (f₀ + g₀).toSubring.1 x - (f + g).toSubring.1 x) =
        (fun x ↦ (f₀.toSubring.1 x - f.toSubring.1 x) +
          (g₀.toSubring.1 x - g.toSubring.1 x)) := by
      ext x; simp [sub_add_sub_comm]
    rw [heq]
    calc supOffSet _ (E₁ ∪ E₂)
        ≤ supOffSet (fun x ↦ f₀.toSubring.1 x - f.toSubring.1 x) E₁ +
            supOffSet (fun x ↦ g₀.toSubring.1 x - g.toSubring.1 x) E₂ :=
          supOffSet_add_le _ _ E₁ E₂
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hf₁ hg₂
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  continuous_neg := by
    rw [continuous_def]
    intro W hW
    rw [WithUTopology.isOpen_iff_basicBall]
    intro f₀ hf₀
    obtain ⟨ε, hε, hsub⟩ := (WithUTopology.isOpen_iff_basicBall.mp hW) (-f₀) hf₀
    refine ⟨ε, hε, fun f hf ↦ hsub ?_⟩
    obtain ⟨E₀, hE₀, hf'⟩ := mem_uBasic_iff.mp hf
    refine mem_uBasic_iff.mpr ⟨E₀, hE₀, ?_⟩
    rw [mem_uBasicLiteral_iff] at hf' ⊢
    have heq : (fun x ↦ (-f₀).toSubring.1 x - (-f).toSubring.1 x) =
        (fun x ↦ f.toSubring.1 x - f₀.toSubring.1 x) := by
      ext x; change -f₀.toSubring.1 x - -f.toSubring.1 x = f.toSubring.1 x - f₀.toSubring.1 x; ring
    rw [heq, supOffSet_comm_sub]
    exact hf'

/-- The literal family `{uBasicLiteral S f ε E₀ | f, ε > 0, E₀ ∈ A₀}` is a topological basis for
`uLiteralTopology S μ`. -/
theorem isTopologicalBasis_uBasicLiteral (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @TopologicalSpace.IsTopologicalBasis S (uLiteralTopology S μ)
      {U : Set S | ∃ (f : S) (ε : ℝ) (E₀ : Set X),
        0 < ε ∧ E₀ ∈ nullMeasurableSets μ ∧ U = uBasicLiteral S f ε E₀} := by
  let _ : TopologicalSpace S := uLiteralTopology S μ
  refine { exists_subset_inter := ?_, sUnion_eq := ?_, eq_generateFrom := rfl }
  · rintro _ ⟨f₁, ε₁, E₁, _, _, rfl⟩ _ ⟨f₂, ε₂, E₂, _, _, rfl⟩ h ⟨hh₁, hh₂⟩
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := exists_pos_uBasicLiteral_subset hh₁
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := exists_pos_uBasicLiteral_subset hh₂
    refine ⟨uBasicLiteral S h (min δ₁ δ₂) ∅,
      ⟨h, min δ₁ δ₂, ∅, lt_min hδ₁ hδ₂, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_uBasicLiteral h (lt_min hδ₁ hδ₂) ∅, fun k hk ↦ ?_⟩
    have hk₁ : k ∈ uBasicLiteral S h δ₁ ∅ :=
      hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂))
    have hk₂ : k ∈ uBasicLiteral S h δ₂ ∅ :=
      hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ₁ δ₂))
    exact ⟨by simpa using hsub₁ hk₁, by simpa using hsub₂ hk₂⟩
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Set.mem_sUnion.mpr ?_
    exact ⟨uBasicLiteral S f 1 ∅, ⟨f, 1, ∅, zero_lt_one, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_uBasicLiteral f zero_lt_one ∅⟩

/-- Open-set characterization for `uLiteralTopology S μ` via everywhere-uniform balls (`E₀ = ∅`). -/
theorem isOpen_uLiteralTopology_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {U : Set S} :
    (uLiteralTopology S μ).IsOpen U ↔ ∀ f ∈ U, ∃ ε > 0, uBasicLiteral S f ε ∅ ⊆ U := by
  let _ : TopologicalSpace S := uLiteralTopology S μ
  have hbasis := isTopologicalBasis_uBasicLiteral S μ
  refine ⟨fun hU f hf ↦ ?_, fun h ↦ hbasis.isOpen_iff.mpr fun f hf ↦ ?_⟩
  · obtain ⟨_, ⟨g, δ, E₀, _, _, rfl⟩, hfg, hsub⟩ := hbasis.exists_subset_of_mem_open hf hU
    obtain ⟨ε, hε, hsub'⟩ := exists_pos_uBasicLiteral_subset hfg
    exact ⟨ε, hε, fun k hk ↦ hsub (by simpa using hsub' hk)⟩
  · obtain ⟨ε, hε, hsub⟩ := h f hf
    exact ⟨uBasicLiteral S f ε ∅,
      ⟨f, ε, ∅, hε, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_uBasicLiteral f hε ∅, hsub⟩

/-- `uLiteralTopology S μ` is independent of the measure `μ` and coincides with the uniform
topology `uLiteralTopology S 0`. -/
theorem uLiteralTopology_eq_zero (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    uLiteralTopology S μ = uLiteralTopology S 0 :=
  TopologicalSpace.ext (f := uLiteralTopology S μ) (g := uLiteralTopology S 0)
    (funext fun _ ↦ propext (isOpen_uLiteralTopology_iff.trans isOpen_uLiteralTopology_iff.symm))

/-- Under `uLiteralTopology S μ`, `S` is also an additive topological group. -/
theorem isTopologicalAddGroup_uLiteralTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @IsTopologicalAddGroup S (uLiteralTopology S μ) _ := by
  let _ : TopologicalSpace S := uLiteralTopology S μ
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨ε, hε, hsub⟩ := (isOpen_uLiteralTopology_iff.mp hW) (f₀ + g₀) hfg
    have hopen : ∀ (f : S) {δ : ℝ}, 0 < δ → IsOpen (uBasicLiteral S f δ ∅) := fun f {δ} hδ ↦
      TopologicalSpace.GenerateOpen.basic _
        ⟨f, δ, ∅, hδ, empty_mem_nullMeasurableSets μ, rfl⟩
    refine ⟨uBasicLiteral S f₀ (ε / 2) ∅, uBasicLiteral S g₀ (ε / 2) ∅,
      hopen f₀ (half_pos hε), hopen g₀ (half_pos hε),
      self_mem_uBasicLiteral f₀ (half_pos hε) ∅,
      self_mem_uBasicLiteral g₀ (half_pos hε) ∅, ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    apply hsub
    rw [mem_uBasicLiteral_iff] at hf hg ⊢
    have heq : (fun x ↦ (f₀ + g₀).1 x - (f + g).1 x) =
        (fun x ↦ (f₀.1 x - f.1 x) + (g₀.1 x - g.1 x)) := by ext x; simp [sub_add_sub_comm]
    rw [heq, ← Set.empty_union (∅ : Set X)]
    calc supOffSet _ (∅ ∪ ∅)
        ≤ supOffSet (fun x ↦ f₀.1 x - f.1 x) ∅ + supOffSet (fun x ↦ g₀.1 x - g.1 x) ∅ :=
          supOffSet_add_le _ _ ∅ ∅
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hf hg
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · rw [continuous_def]
    intro W hW
    change (uLiteralTopology S μ).IsOpen _
    rw [isOpen_uLiteralTopology_iff]
    intro f₀ hf₀
    obtain ⟨ε, hε, hsub⟩ := (isOpen_uLiteralTopology_iff.mp hW) (-f₀) hf₀
    refine ⟨ε, hε, fun f hf ↦ hsub ?_⟩
    rw [mem_uBasicLiteral_iff] at hf ⊢
    have heq : (fun x ↦ (-f₀).1 x - (-f).1 x) = (fun x ↦ f.1 x - f₀.1 x) := by
      ext x; change -f₀.1 x - -f.1 x = f.1 x - f₀.1 x; ring
    rw [heq, supOffSet_comm_sub]
    exact hf

private noncomputable def slackMeasurableFun {S : Subring (MeasurableFun X)} (f h : S)
    (u : MeasurableFun X) (E₀ : Set X) (hE₀ : MeasurableSet E₀) : MeasurableFun X := by
  classical
  exact ⟨E₀.piecewise (fun _ ↦ (1 : ℝ)) (fun x ↦ u x - |f.1 x - h.1 x|),
    Measurable.piecewise hE₀ measurable_const
      (u.measurable.sub (continuous_abs.measurable.comp (f.1.measurable.sub h.1.measurable)))⟩

private lemma slackMeasurableFun_pos {S : Subring (MeasurableFun X)} {f h : S}
    {u : MeasurableFun X} {E₀ : Set X} (hE₀ : MeasurableSet E₀)
    (hh : h ∈ mBasicLiteral S f u E₀) (x : X) :
    0 < slackMeasurableFun f h u E₀ hE₀ x := by
  classical
  change 0 < E₀.piecewise (fun _ ↦ (1 : ℝ)) (fun y ↦ u y - |f.1 y - h.1 y|) x
  by_cases hx : x ∈ E₀
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]; exact zero_lt_one
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]; exact sub_pos.mpr (hh x hx)

private lemma mBasicLiteral_subset_of_slack {S : Subring (MeasurableFun X)} {f h k : S}
    {u : MeasurableFun X} {E₀ E₁ : Set X} (hE₀ : MeasurableSet E₀)
    {v : MeasurableFun X} (hv : v ≤ slackMeasurableFun f h u E₀ hE₀)
    (hk : k ∈ mBasicLiteral S h v E₁) :
    k ∈ mBasicLiteral S f u (E₀ ∪ E₁) := by
  classical
  intro x hx
  have hx₀ : x ∈ E₀ᶜ := fun h0 ↦ hx (Or.inl h0)
  have hx₁ : x ∈ E₁ᶜ := fun h1 ↦ hx (Or.inr h1)
  have hvx : v x ≤ u x - |f.1 x - h.1 x| := by
    have hle := hv x
    change v x ≤ E₀.piecewise (fun _ ↦ (1 : ℝ)) (fun y ↦ u y - |f.1 y - h.1 y|) x at hle
    rwa [Set.piecewise_eq_of_notMem _ _ _ hx₀] at hle
  have hkx : |h.1 x - k.1 x| < v x := hk x hx₁
  have htri : |f.1 x - k.1 x| ≤ |f.1 x - h.1 x| + |h.1 x - k.1 x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f.1 x - h.1 x) (h.1 x - k.1 x)
  linarith

/-- The family `{mBasic S μ f u | f : S, ∀ x, 0 < u x}` is a topological basis for
`mTopology S μ`. -/
theorem isTopologicalBasis_mBasic (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @TopologicalSpace.IsTopologicalBasis S (mTopology S μ)
      {U : Set S | ∃ (f : S) (u : MeasurableFun X), (∀ x, 0 < u x) ∧ U = mBasic S μ f u} := by
  let _ : TopologicalSpace S := mTopology S μ
  refine { exists_subset_inter := ?_, sUnion_eq := ?_, eq_generateFrom := rfl }
  · rintro _ ⟨f₁, u₁, _, rfl⟩ _ ⟨f₂, u₂, _, rfl⟩ h ⟨hh₁, hh₂⟩
    obtain ⟨E₁, hE₁, hh₁'⟩ := mem_mBasic_iff.mp hh₁
    obtain ⟨E₂, hE₂, hh₂'⟩ := mem_mBasic_iff.mp hh₂
    let v := slackMeasurableFun f₁ h u₁ E₁ hE₁.1 ⊓ slackMeasurableFun f₂ h u₂ E₂ hE₂.1
    have hvpos : ∀ x, 0 < v x := fun x ↦
      lt_min (slackMeasurableFun_pos hE₁.1 hh₁' x) (slackMeasurableFun_pos hE₂.1 hh₂' x)
    refine ⟨mBasic S μ h v, ⟨h, v, hvpos, rfl⟩, self_mem_mBasic h hvpos, fun k hk ↦ ?_⟩
    obtain ⟨E₃, hE₃, hk₃⟩ := mem_mBasic_iff.mp hk
    exact ⟨mem_mBasic_iff.mpr ⟨E₁ ∪ E₃, union_mem_nullMeasurableSets hE₁ hE₃,
        mBasicLiteral_subset_of_slack hE₁.1 inf_le_left hk₃⟩,
      mem_mBasic_iff.mpr ⟨E₂ ∪ E₃, union_mem_nullMeasurableSets hE₂ hE₃,
        mBasicLiteral_subset_of_slack hE₂.1 inf_le_right hk₃⟩⟩
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Set.mem_sUnion.mpr ?_
    exact ⟨mBasic S μ f 1, ⟨f, 1, fun _ ↦ zero_lt_one, rfl⟩, self_mem_mBasic f fun _ ↦ zero_lt_one⟩

/-- Open-set characterization for `mTopology S μ` via centered `mBasic` neighborhoods. -/
theorem isOpen_mTopology_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {U : Set S} :
    (mTopology S μ).IsOpen U ↔
      ∀ f ∈ U, ∃ u : MeasurableFun X, (∀ x, 0 < u x) ∧ mBasic S μ f u ⊆ U := by
  let _ : TopologicalSpace S := mTopology S μ
  have hbasis := isTopologicalBasis_mBasic S μ
  refine ⟨fun hU f hf ↦ ?_, fun h ↦ hbasis.isOpen_iff.mpr fun f hf ↦ ?_⟩
  · obtain ⟨_, ⟨g, u, _, rfl⟩, hfg, hsub⟩ := hbasis.exists_subset_of_mem_open hf hU
    obtain ⟨E₀, hE₀, hfg'⟩ := mem_mBasic_iff.mp hfg
    let v := slackMeasurableFun g f u E₀ hE₀.1
    have hvpos : ∀ x, 0 < v x := slackMeasurableFun_pos hE₀.1 hfg'
    refine ⟨v, hvpos, fun k hk ↦ hsub ?_⟩
    obtain ⟨E₁, hE₁, hk'⟩ := mem_mBasic_iff.mp hk
    exact mem_mBasic_iff.mpr ⟨E₀ ∪ E₁, union_mem_nullMeasurableSets hE₀ hE₁,
      mBasicLiteral_subset_of_slack hE₀.1 le_rfl hk'⟩
  · obtain ⟨u, hu, hsub⟩ := h f hf
    exact ⟨mBasic S μ f u, ⟨f, u, hu, rfl⟩, self_mem_mBasic f hu, hsub⟩

/-- Open-set characterization on `WithMTopology S μ`. -/
theorem WithMTopology.isOpen_iff_basicNbhd {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {W : Set (WithMTopology S μ)} :
    IsOpen W ↔
      ∀ f ∈ W, ∃ u : MeasurableFun X, (∀ x, 0 < u x) ∧ WithMTopology.basicNbhd f u ⊆ W := by
  rw [WithMTopology.isOpen_iff, isOpen_mTopology_iff]
  exact ⟨fun h f hf ↦ let ⟨u, hu, hsub⟩ := h f.toSubring hf; ⟨u, hu, fun g hg ↦ hsub hg⟩,
    fun h f hf ↦ let ⟨u, hu, hsub⟩ := h ⟨f⟩ hf; ⟨u, hu, fun g hg ↦ hsub (a := ⟨g⟩) hg⟩⟩

theorem WithMTopology.isOpen_basicNbhd {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} (f : WithMTopology S μ) {u : MeasurableFun X}
    (hu : ∀ x, 0 < u x) : IsOpen (WithMTopology.basicNbhd f u) := by
  rw [WithMTopology.isOpen_iff]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨f.toSubring, u, hu, rfl⟩

private noncomputable def mulRadius (f₀ g₀ : MeasurableFun X) (u : MeasurableFun X) :
    MeasurableFun X :=
  ⟨fun x ↦ min 1 (u x / (3 * (1 + |f₀ x| + |g₀ x|))),
    measurable_const.min (u.measurable.div
      (measurable_const.mul ((measurable_const.add
        (continuous_abs.measurable.comp f₀.measurable)).add
        (continuous_abs.measurable.comp g₀.measurable))))⟩

private lemma mulRadius_pos (f₀ g₀ : MeasurableFun X) {u : MeasurableFun X}
    (hu : ∀ x, 0 < u x) (x : X) : 0 < mulRadius f₀ g₀ u x := by
  change 0 < min 1 (u x / (3 * (1 + |f₀ x| + |g₀ x|)))
  refine lt_min zero_lt_one (div_pos (hu x) ?_)
  have h1 : 0 ≤ |f₀ x| := abs_nonneg _
  have h2 : 0 ≤ |g₀ x| := abs_nonneg _
  linarith

private lemma mul_sub_lt_of_lt_mulRadius {f₀ g₀ f g u : MeasurableFun X}
    (hu : ∀ x, 0 < u x) {x : X}
    (hf : |f₀ x - f x| < mulRadius f₀ g₀ u x)
    (hg : |g₀ x - g x| < mulRadius f₀ g₀ u x) :
    |f₀ x * g₀ x - f x * g x| < u x := by
  set w := mulRadius f₀ g₀ u x
  have hw1 : w ≤ 1 := min_le_left _ _
  have hw2 : w ≤ u x / (3 * (1 + |f₀ x| + |g₀ x|)) := min_le_right _ _
  have hw_prod : w * (1 + |f₀ x| + |g₀ x|) ≤ u x / 3 := by
    have hmul := mul_le_mul_of_nonneg_right hw2 (by positivity : 0 ≤ 1 + |f₀ x| + |g₀ x|)
    have heq : u x / (3 * (1 + |f₀ x| + |g₀ x|)) * (1 + |f₀ x| + |g₀ x|) = u x / 3 := by
      have hne : 1 + |f₀ x| + |g₀ x| ≠ 0 := by
        have := abs_nonneg (f₀ x); have := abs_nonneg (g₀ x); linarith
      field_simp [hne]
    linarith
  have hident : f₀ x * g₀ x - f x * g x =
      (f₀ x - f x) * g₀ x + f₀ x * (g₀ x - g x) - (f₀ x - f x) * (g₀ x - g x) := by ring
  have htri : |f₀ x * g₀ x - f x * g x| ≤
      |f₀ x - f x| * |g₀ x| + |f₀ x| * |g₀ x - g x| + |f₀ x - f x| * |g₀ x - g x| := by
    rw [hident]
    calc |(f₀ x - f x) * g₀ x + f₀ x * (g₀ x - g x) - (f₀ x - f x) * (g₀ x - g x)|
        ≤ |(f₀ x - f x) * g₀ x + f₀ x * (g₀ x - g x)| + |(f₀ x - f x) * (g₀ x - g x)| :=
          abs_sub _ _
      _ ≤ |f₀ x - f x| * |g₀ x| + |f₀ x| * |g₀ x - g x| + |f₀ x - f x| * |g₀ x - g x| := by
          simp only [← abs_mul]
          exact add_le_add (abs_add_le _ _) le_rfl
  have ht1 : |f₀ x - f x| * |g₀ x| ≤ w * |g₀ x| :=
    mul_le_mul_of_nonneg_right hf.le (abs_nonneg _)
  have ht2 : |f₀ x| * |g₀ x - g x| ≤ w * |f₀ x| := by
    rw [mul_comm w]; exact mul_le_mul_of_nonneg_left hg.le (abs_nonneg _)
  have ht3 : |f₀ x - f x| * |g₀ x - g x| < w := by
    calc |f₀ x - f x| * |g₀ x - g x|
        ≤ |f₀ x - f x| * 1 := mul_le_mul_of_nonneg_left (hg.le.trans hw1) (abs_nonneg _)
      _ = |f₀ x - f x| := mul_one _
      _ < w := hf
  have hux : 0 < u x := hu x
  linarith

/-- `WithMTopology S μ` is a topological ring for any subring `S` and measure `μ`. -/
instance instIsTopologicalRingWithMTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) : IsTopologicalRing (WithMTopology S μ) where
  continuous_add := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨u, hu, hsub⟩ := (WithMTopology.isOpen_iff_basicNbhd.mp hW) (f₀ + g₀) hfg
    let v : MeasurableFun X := (1 / 2 : ℝ) • u
    have hv : ∀ x, 0 < v x := fun x ↦ by
      rw [MeasurableFun.smul_apply]; exact mul_pos (by norm_num) (hu x)
    refine ⟨WithMTopology.basicNbhd f₀ v, WithMTopology.basicNbhd g₀ v,
      WithMTopology.isOpen_basicNbhd f₀ hv, WithMTopology.isOpen_basicNbhd g₀ hv,
      self_mem_mBasic f₀.toSubring hv, self_mem_mBasic g₀.toSubring hv, ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    apply hsub
    obtain ⟨E₁, hE₁, hf₁⟩ := mem_mBasic_iff.mp hf
    obtain ⟨E₂, hE₂, hg₂⟩ := mem_mBasic_iff.mp hg
    refine mem_mBasic_iff.mpr ⟨E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, fun x hx ↦ ?_⟩
    have hx₁ := hf₁ x (fun h ↦ hx (Or.inl h))
    have hx₂ := hg₂ x (fun h ↦ hx (Or.inr h))
    rw [MeasurableFun.smul_apply] at hx₁ hx₂
    have htri : |(f₀ + g₀).toSubring.1 x - (f + g).toSubring.1 x| ≤
        |f₀.toSubring.1 x - f.toSubring.1 x| + |g₀.toSubring.1 x - g.toSubring.1 x| := by
      simpa [sub_add_sub_comm] using
        abs_add_le (f₀.toSubring.1 x - f.toSubring.1 x) (g₀.toSubring.1 x - g.toSubring.1 x)
    linarith
  continuous_mul := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨u, hu, hsub⟩ := (WithMTopology.isOpen_iff_basicNbhd.mp hW) (f₀ * g₀) hfg
    let w := mulRadius f₀.toSubring.1 g₀.toSubring.1 u
    have hw : ∀ x, 0 < w x := mulRadius_pos _ _ hu
    refine ⟨WithMTopology.basicNbhd f₀ w, WithMTopology.basicNbhd g₀ w,
      WithMTopology.isOpen_basicNbhd f₀ hw, WithMTopology.isOpen_basicNbhd g₀ hw,
      self_mem_mBasic f₀.toSubring hw, self_mem_mBasic g₀.toSubring hw, ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    apply hsub
    obtain ⟨E₁, hE₁, hf₁⟩ := mem_mBasic_iff.mp hf
    obtain ⟨E₂, hE₂, hg₂⟩ := mem_mBasic_iff.mp hg
    refine mem_mBasic_iff.mpr ⟨E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, fun x hx ↦ ?_⟩
    exact mul_sub_lt_of_lt_mulRadius hu
      (hf₁ x (fun h ↦ hx (Or.inl h))) (hg₂ x (fun h ↦ hx (Or.inr h)))
  continuous_neg := by
    rw [continuous_def]
    intro W hW
    rw [WithMTopology.isOpen_iff_basicNbhd]
    intro f₀ hf₀
    obtain ⟨u, hu, hsub⟩ := (WithMTopology.isOpen_iff_basicNbhd.mp hW) (-f₀) hf₀
    refine ⟨u, hu, fun f hf ↦ hsub ?_⟩
    obtain ⟨E₀, hE₀, hf'⟩ := mem_mBasic_iff.mp hf
    refine mem_mBasic_iff.mpr ⟨E₀, hE₀, fun x hx ↦ ?_⟩
    have hx' := hf' x hx
    have heq : |(-f₀).toSubring.1 x - (-f).toSubring.1 x| = |f₀.toSubring.1 x - f.toSubring.1 x| :=
      by change |-f₀.toSubring.1 x - -f.toSubring.1 x| = _; rw [neg_sub_neg, abs_sub_comm]
    rwa [heq]

/-- Every set open in `uTopology S μ` is open in `mTopology S μ` ($m_\mu$ is finer than $u_\mu$). -/
theorem isOpen_mTopology_of_isOpen_uTopology {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {U : Set S} (hU : (uTopology S μ).IsOpen U) :
    (mTopology S μ).IsOpen U := by
  rw [isOpen_mTopology_iff]
  intro f hf
  obtain ⟨ε, hε, hsub⟩ := (isOpen_uTopology_iff.mp hU) f hf
  refine ⟨MeasurableFun.const X (ε / 2), fun x ↦ by
    rw [MeasurableFun.const_apply]; exact half_pos hε, fun g hg ↦ hsub ?_⟩
  obtain ⟨E₀, hE₀, hg'⟩ := mem_mBasic_iff.mp hg
  refine mem_uBasic_iff.mpr ⟨E₀, hE₀, ?_⟩
  rw [mem_uBasicLiteral_iff]
  refine (supOffSet_le_of_forall_le fun x hx ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
  have hlt := hg' x hx
  rw [MeasurableFun.const_apply] at hlt
  exact hlt.le

/-- In Mathlib's topological-space lattice order, `mTopology S μ ≤ uTopology S μ`. -/
theorem mTopology_le_uTopology (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    mTopology S μ ≤ uTopology S μ :=
  fun _ hU ↦ isOpen_mTopology_of_isOpen_uTopology hU

/-- The literal family `{mBasicLiteral S f u E₀ | f, u > 0, E₀ ∈ A₀}` is a topological basis for
`mLiteralTopology S μ`. -/
theorem isTopologicalBasis_mBasicLiteral (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @TopologicalSpace.IsTopologicalBasis S (mLiteralTopology S μ)
      {U : Set S | ∃ (f : S) (u : MeasurableFun X) (E₀ : Set X),
        (∀ x, 0 < u x) ∧ E₀ ∈ nullMeasurableSets μ ∧ U = mBasicLiteral S f u E₀} := by
  let _ : TopologicalSpace S := mLiteralTopology S μ
  refine { exists_subset_inter := ?_, sUnion_eq := ?_, eq_generateFrom := rfl }
  · rintro _ ⟨f₁, u₁, E₁, _, hE₁, rfl⟩ _ ⟨f₂, u₂, E₂, _, hE₂, rfl⟩ h ⟨hh₁, hh₂⟩
    let v := slackMeasurableFun f₁ h u₁ E₁ hE₁.1 ⊓ slackMeasurableFun f₂ h u₂ E₂ hE₂.1
    have hvpos : ∀ x, 0 < v x := fun x ↦
      lt_min (slackMeasurableFun_pos hE₁.1 hh₁ x) (slackMeasurableFun_pos hE₂.1 hh₂ x)
    refine ⟨mBasicLiteral S h v ∅,
      ⟨h, v, ∅, hvpos, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_mBasicLiteral h hvpos ∅, fun k hk ↦ ?_⟩
    exact ⟨by simpa using mBasicLiteral_subset_of_slack hE₁.1 inf_le_left hk,
      by simpa using mBasicLiteral_subset_of_slack hE₂.1 inf_le_right hk⟩
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Set.mem_sUnion.mpr ?_
    exact ⟨mBasicLiteral S f 1 ∅,
      ⟨f, 1, ∅, fun _ ↦ zero_lt_one, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_mBasicLiteral f (fun _ ↦ zero_lt_one) ∅⟩

/-- Open-set characterization for `mLiteralTopology S μ` via everywhere-$m$ balls (`E₀ = ∅`). -/
theorem isOpen_mLiteralTopology_iff {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    {U : Set S} :
    (mLiteralTopology S μ).IsOpen U ↔
      ∀ f ∈ U, ∃ u : MeasurableFun X, (∀ x, 0 < u x) ∧ mBasicLiteral S f u ∅ ⊆ U := by
  let _ : TopologicalSpace S := mLiteralTopology S μ
  have hbasis := isTopologicalBasis_mBasicLiteral S μ
  refine ⟨fun hU f hf ↦ ?_, fun h ↦ hbasis.isOpen_iff.mpr fun f hf ↦ ?_⟩
  · obtain ⟨_, ⟨g, u, E₀, _, hE₀, rfl⟩, hfg, hsub⟩ := hbasis.exists_subset_of_mem_open hf hU
    let v := slackMeasurableFun g f u E₀ hE₀.1
    have hvpos : ∀ x, 0 < v x := slackMeasurableFun_pos hE₀.1 hfg
    exact ⟨v, hvpos, fun k hk ↦ hsub (by simpa using mBasicLiteral_subset_of_slack hE₀.1 le_rfl hk)⟩
  · obtain ⟨u, hu, hsub⟩ := h f hf
    exact ⟨mBasicLiteral S f u ∅,
      ⟨f, u, ∅, hu, empty_mem_nullMeasurableSets μ, rfl⟩,
      self_mem_mBasicLiteral f hu ∅, hsub⟩

/-- `mLiteralTopology S μ` is independent of the measure `μ` and coincides with the classical
$m$-topology `mLiteralTopology S 0`. -/
theorem mLiteralTopology_eq_zero (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    mLiteralTopology S μ = mLiteralTopology S 0 :=
  TopologicalSpace.ext (f := mLiteralTopology S μ) (g := mLiteralTopology S 0)
    (funext fun _ ↦ propext (isOpen_mLiteralTopology_iff.trans isOpen_mLiteralTopology_iff.symm))

/-- Under `mLiteralTopology S μ`, `S` is also a topological ring. -/
theorem isTopologicalRing_mLiteralTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    @IsTopologicalRing S (mLiteralTopology S μ) _ := by
  let _ : TopologicalSpace S := mLiteralTopology S μ
  have hopen : ∀ (f : S) {u : MeasurableFun X}, (∀ x, 0 < u x) →
      IsOpen (mBasicLiteral S f u ∅) := fun f {u} hu ↦
    TopologicalSpace.GenerateOpen.basic _
      ⟨f, u, ∅, hu, empty_mem_nullMeasurableSets μ, rfl⟩
  refine { continuous_add := ?_, continuous_mul := ?_, continuous_neg := ?_ }
  · rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨u, hu, hsub⟩ := (isOpen_mLiteralTopology_iff.mp hW) (f₀ + g₀) hfg
    let v : MeasurableFun X := (1 / 2 : ℝ) • u
    have hv : ∀ x, 0 < v x := fun x ↦ by
      rw [MeasurableFun.smul_apply]; exact mul_pos (by norm_num) (hu x)
    refine ⟨mBasicLiteral S f₀ v ∅, mBasicLiteral S g₀ v ∅, hopen f₀ hv, hopen g₀ hv,
      self_mem_mBasicLiteral f₀ hv ∅, self_mem_mBasicLiteral g₀ hv ∅, ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    apply hsub
    intro x hx
    have hx₁ := hf x hx
    have hx₂ := hg x hx
    rw [MeasurableFun.smul_apply] at hx₁ hx₂
    have htri : |(f₀ + g₀).1 x - (f + g).1 x| ≤ |f₀.1 x - f.1 x| + |g₀.1 x - g.1 x| := by
      simpa [sub_add_sub_comm] using abs_add_le (f₀.1 x - f.1 x) (g₀.1 x - g.1 x)
    linarith
  · rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro f₀ g₀ hfg
    obtain ⟨u, hu, hsub⟩ := (isOpen_mLiteralTopology_iff.mp hW) (f₀ * g₀) hfg
    let w := mulRadius f₀.1 g₀.1 u
    have hw : ∀ x, 0 < w x := mulRadius_pos _ _ hu
    refine ⟨mBasicLiteral S f₀ w ∅, mBasicLiteral S g₀ w ∅, hopen f₀ hw, hopen g₀ hw,
      self_mem_mBasicLiteral f₀ hw ∅, self_mem_mBasicLiteral g₀ hw ∅, ?_⟩
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    exact hsub fun x hx ↦ mul_sub_lt_of_lt_mulRadius hu (hf x hx) (hg x hx)
  · rw [continuous_def]
    intro W hW
    change (mLiteralTopology S μ).IsOpen _
    rw [isOpen_mLiteralTopology_iff]
    intro f₀ hf₀
    obtain ⟨u, hu, hsub⟩ := (isOpen_mLiteralTopology_iff.mp hW) (-f₀) hf₀
    refine ⟨u, hu, fun f hf ↦ hsub fun x hx ↦ ?_⟩
    have hx' := hf x hx
    have heq : |(-f₀).1 x - (-f).1 x| = |f₀.1 x - f.1 x| := by
      change |-f₀.1 x - -f.1 x| = _; rw [neg_sub_neg, abs_sub_comm]
    rwa [heq]

end TopologiesAndBases

end Papers.arxiv_2408_00505

