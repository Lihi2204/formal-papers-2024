module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2411_17553.Interval1DBridge

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Auxiliary Kernel Partition, Main Identifiability Criterion, and Fredholm Spectral Reformulation

This module formalizes the auxiliary elliptic kernel partition (Steps 1--4), the main
identifiability criterion for homogeneous constant-coefficient parabolic equations, the Fredholm
alternative kernel dichotomy, and the principal-operator eigenvalue characterization of the
auxiliary kernel set under standard Lean axioms (see `FredholmRealization` for a concrete 1D
Dirichlet differential operator instantiation):

1. **Auxiliary kernel partition and symmetric relation**: `auxKernelSet` ($\mathcal{A}$),
   `identifiableAuxSet` ($\mathcal{R}$), symmetric diffusivity-ordered relation `AuxRelated`, and
   the Step 3--4 subdivisions `auxNonIdentifiableSet` ($\mathcal{A}_{\mathrm{NI}}$),
   `auxIdentifiableSet` ($\mathcal{A}_{\mathrm{I}}$), `auxNonIdentifiableNonnegSet`
   ($\mathcal{A}_{\mathrm{NI}}^+$), and `auxNonIdentifiableSignChangingSet`
   ($\mathcal{A}_{\mathrm{NI}}^-$).
2. **Main homogeneous parabolic identifiability theorem**: fundamental slice kernel lemma
   `memEllipticKer_slice_of_common_sol`, right-continuity persistence of nontriviality
   `exists_slice_ne_zero_of_isLinearParabolicSol`, unconditional identifiability on $\mathcal{R}$
   (`thm_main_theorem_1a_sub`, `thm_main_theorem_1a`, `thm_main_theorem_1a_flow`), and
   single-experiment identifiability from kernel-avoiding slices or nonzero-parameter initial
   conditions (`thm_main_theorem_1b_slice`, `thm_main_theorem_1b_initial`,
   `thm_main_theorem_1b_identifiable_of_not_memEllipticKer`, plus the concrete non-vacuity witness
   `thm_main_theorem_1b_nonvacuity_witness`).
3. **Fredholm alternative dichotomy and spectral reformulation**: Fredholm kernel dichotomy
   `prop_fredholm_alternative_ker` and endomorphism zero-eigenvalue specialization
   `prop_fredholm_alternative_end` on `ContinuousLinearMap.IsFredholm`, classical principal
   eigenvalue characterization `cor_auxKernelSet_iff_eigenvalue`, and Fredholm subset inclusions
   `fredholmTrivialSet_subset_identifiableAuxSet` and `fredholmNontrivialSet_subset_auxKernelSet`.

## Main declarations

* `Papers.«arxiv-2411.17553».auxKernelSet`, `Papers.«arxiv-2411.17553».identifiableAuxSet`,
  `Papers.«arxiv-2411.17553».AuxRelated`, `Papers.«arxiv-2411.17553».auxNonIdentifiableSet`,
  `Papers.«arxiv-2411.17553».auxIdentifiableSet`,
  `Papers.«arxiv-2411.17553».auxNonIdentifiableNonnegSet`,
  `Papers.«arxiv-2411.17553».auxNonIdentifiableSignChangingSet`.
* `Papers.«arxiv-2411.17553».memEllipticKer_slice_of_common_sol`,
  `Papers.«arxiv-2411.17553».exists_slice_ne_zero_of_isLinearParabolicSol`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1a_sub`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1a`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1a_flow`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1a_flow_unconditional`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1b_slice`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1b_initial`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1b_identifiable_of_not_memEllipticKer`,
  `Papers.«arxiv-2411.17553».thm_main_theorem_1b_nonvacuity_witness`.
* `Papers.«arxiv-2411.17553».prop_fredholm_alternative_ker`,
  `Papers.«arxiv-2411.17553».prop_fredholm_alternative_end`,
  `Papers.«arxiv-2411.17553».IsPrincipalEllipticEigenpair`,
  `Papers.«arxiv-2411.17553».IsPrincipalEllipticEigenvalue`,
  `Papers.«arxiv-2411.17553».cor_auxKernelSet_iff_eigenvalue`,
  `Papers.«arxiv-2411.17553».fredholmTrivialSet`,
  `Papers.«arxiv-2411.17553».fredholmNontrivialSet`,
  `Papers.«arxiv-2411.17553».fredholmTrivialSet_subset_identifiableAuxSet`,
  `Papers.«arxiv-2411.17553».fredholmNontrivialSet_subset_auxKernelSet`.

## Source correspondence

Formalizes `arXiv:2411.17553` (version in `main.tex`), Sections 3.1--3.2:
* Eqs. (3.2)--(3.3), Figure 2 — `auxKernelSet`,
  `identifiableAuxSet`, `AuxRelated`, `auxNonIdentifiableSet`, `auxIdentifiableSet`,
  `auxNonIdentifiableNonnegSet`, `auxNonIdentifiableSignChangingSet`.
* Theorem 3.7 — `memEllipticKer_slice_of_common_sol`,
  `exists_slice_ne_zero_of_isLinearParabolicSol`, `thm_main_theorem_1a_sub`,
  `thm_main_theorem_1a`, `thm_main_theorem_1a_flow`, `thm_main_theorem_1b_slice`,
  `thm_main_theorem_1b_initial`, `thm_main_theorem_1b_identifiable_of_not_memEllipticKer`.
* Proposition 3.9, Corollary 3.11 —
  `prop_fredholm_alternative_ker`, `prop_fredholm_alternative_end`,
  `IsPrincipalEllipticEigenpair`, `IsPrincipalEllipticEigenvalue`,
  `cor_auxKernelSet_iff_eigenvalue`, `fredholmTrivialSet`, `fredholmNontrivialSet`,
  `fredholmTrivialSet_subset_identifiableAuxSet`, `fredholmNontrivialSet_subset_auxKernelSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Gradient Topology

/-! ### Auxiliary Kernel Set, Parameter Partition, and Main Parabolic Identifiability Theorem -/

/-- Auxiliary kernel parameter set
$\mathcal{A} = \{A \in [0, \infty) \times \mathbb{R}^n \times \mathbb{R} : \ker(L[A]) \neq \{0\}\}$
of nonnegative-diffusivity auxiliary parameters admitting a nontrivial `bc`-admissible classical
kernel function on $\Omega$. -/
def auxKernelSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A ∈ nonnegDiffDomain n | ∃ ψ, MemEllipticKer Ω bc A ψ ∧ ∃ x ∈ Ω, ψ x ≠ 0}

/-- Unapplied definitional equality for `auxKernelSet`. -/
theorem auxKernelSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxKernelSet Ω bc =
      {A ∈ nonnegDiffDomain n | ∃ ψ, MemEllipticKer Ω bc A ψ ∧ ∃ x ∈ Ω, ψ x ≠ 0} := by rfl

@[simp, grind =]
theorem mem_auxKernelSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ auxKernelSet Ω bc ↔
      0 ≤ A.1 ∧ ∃ ψ, MemEllipticKer Ω bc A ψ ∧ ∃ x ∈ Ω, ψ x ≠ 0 := by
  simp [auxKernelSet_def]

/-- Complementary auxiliary set $\mathcal{R} = ([0, \infty) \times \mathbb{R}^n \times \mathbb{R})
\setminus \mathcal{A}$ of nonnegative-diffusivity auxiliary parameters whose boundary-constrained
elliptic kernel on $\Omega$ is trivial. -/
def identifiableAuxSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  nonnegDiffDomain n \ auxKernelSet Ω bc

/-- Unapplied definitional equality for `identifiableAuxSet`. -/
theorem identifiableAuxSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    identifiableAuxSet Ω bc = nonnegDiffDomain n \ auxKernelSet Ω bc := by rfl

@[simp, grind =]
theorem mem_identifiableAuxSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ identifiableAuxSet Ω bc ↔ 0 ≤ A.1 ∧ A ∉ auxKernelSet Ω bc := by
  simp [identifiableAuxSet_def]

/-- Partition identity $\mathcal{A} \cup \mathcal{R} = [0, \infty) \times \mathbb{R}^n \times
\mathbb{R}$. -/
theorem auxKernelSet_union_identifiableAuxSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxKernelSet Ω bc ∪ identifiableAuxSet Ω bc = nonnegDiffDomain n :=
  Set.union_sdiff_cancel fun _ hA ↦ hA.1

/-- Disjointness of $\mathcal{A}$ and $\mathcal{R}$. -/
theorem disjoint_auxKernelSet_identifiableAuxSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Disjoint (auxKernelSet Ω bc) (identifiableAuxSet Ω bc) :=
  disjoint_sdiff_self_right

/-- Symmetric auxiliary kernel relation between parameter points `A₁` and `A₂`: ordering the
diffusivities so the difference has nonnegative diffusion component, that difference belongs to
`auxKernelSet Ω bc`. -/
def AuxRelated {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop)
    (A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  (A₂.1 ≤ A₁.1 ∧ A₁ - A₂ ∈ auxKernelSet Ω bc) ∨
    (A₁.1 ≤ A₂.1 ∧ A₂ - A₁ ∈ auxKernelSet Ω bc)

/-- Unapplied definitional equality for `AuxRelated`. -/
theorem auxRelated_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop)
    (A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    AuxRelated Ω bc A₁ A₂ =
      ((A₂.1 ≤ A₁.1 ∧ A₁ - A₂ ∈ auxKernelSet Ω bc) ∨
        (A₁.1 ≤ A₂.1 ∧ A₂ - A₁ ∈ auxKernelSet Ω bc)) := by rfl

@[simp, grind =]
theorem auxRelated_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop)
    (A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    AuxRelated Ω bc A₁ A₂ ↔
      (A₂.1 ≤ A₁.1 ∧ A₁ - A₂ ∈ auxKernelSet Ω bc) ∨
        (A₁.1 ≤ A₂.1 ∧ A₂ - A₁ ∈ auxKernelSet Ω bc) := by exact Iff.rfl

/-- Symmetry of `AuxRelated`. -/
theorem AuxRelated.symm {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : AuxRelated Ω bc A₁ A₂) : AuxRelated Ω bc A₂ A₁ :=
  Or.symm h

/-- Under the diffusivity ordering $d_2 \le d_1$, `AuxRelated Ω bc A₁ A₂` holds if and only if
$A_1 - A_2 \in \mathcal{A}$ (including on the boundary hyperplane $d_1 = d_2$). -/
theorem auxRelated_iff_sub_mem_of_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hle : A₂.1 ≤ A₁.1) :
    AuxRelated Ω bc A₁ A₂ ↔ A₁ - A₂ ∈ auxKernelSet Ω bc := by
  constructor
  · rintro (⟨_, hmem⟩ | ⟨_, hmem⟩)
    · exact hmem
    · rw [mem_auxKernelSet_iff] at hmem ⊢
      obtain ⟨_, ψ, hker, hne⟩ := hmem
      have hd0 : 0 ≤ (A₁ - A₂).1 := sub_nonneg.mpr hle
      have hneg : A₂ - A₁ = -(A₁ - A₂) := (neg_sub A₁ A₂).symm
      rw [hneg, memEllipticKer_neg_iff] at hker
      exact ⟨hd0, ψ, hker, hne⟩
  · exact fun hmem ↦ Or.inl ⟨hle, hmem⟩

/-- Under $d_2 \le d_1$, `¬ AuxRelated Ω bc A₁ A₂` is equivalent to
$A_1 - A_2 \in \mathcal{R}$. -/
theorem not_auxRelated_iff_sub_mem_identifiableAuxSet_of_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hle : A₂.1 ≤ A₁.1) :
    ¬ AuxRelated Ω bc A₁ A₂ ↔ A₁ - A₂ ∈ identifiableAuxSet Ω bc := by
  rw [auxRelated_iff_sub_mem_of_le hle, mem_identifiableAuxSet_iff]
  exact ⟨fun hnot ↦ ⟨sub_nonneg.mpr hle, hnot⟩, fun h ↦ h.2⟩

/-- Subset $\mathcal{A}_{\mathrm{NI}} \subseteq \mathcal{A}$ of auxiliary parameter differences
realized by distinct positive-diffusivity parameter points `A₁ ≠ A₂` ($0 < A_1.1, 0 < A_2.1$)
sharing a nontrivial classical parabolic solution on $\Omega \times (0, T)$. -/
def auxNonIdentifiableSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A ∈ auxKernelSet Ω bc |
    ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧ (∃ x ∈ Ω, u₀ x ≠ 0) ∧
      IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u}

/-- Unapplied definitional equality for `auxNonIdentifiableSet`. -/
theorem auxNonIdentifiableSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxNonIdentifiableSet Ω T bc =
      {A ∈ auxKernelSet Ω bc |
        ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧
          (∃ x ∈ Ω, u₀ x ≠ 0) ∧
          IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u} := by rfl

@[simp, grind =]
theorem mem_auxNonIdentifiableSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ auxNonIdentifiableSet Ω T bc ↔
      A ∈ auxKernelSet Ω bc ∧
        ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧
          (∃ x ∈ Ω, u₀ x ≠ 0) ∧
          IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u := by
  exact Iff.rfl

/-- Subset $\mathcal{A}_{\mathrm{I}} = \mathcal{A} \setminus \mathcal{A}_{\mathrm{NI}}$ of
auxiliary kernel parameters that never arise from shared nontrivial parabolic solutions. -/
def auxIdentifiableSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  auxKernelSet Ω bc \ auxNonIdentifiableSet Ω T bc

/-- Unapplied definitional equality for `auxIdentifiableSet`. -/
theorem auxIdentifiableSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxIdentifiableSet Ω T bc = auxKernelSet Ω bc \ auxNonIdentifiableSet Ω T bc := by rfl

@[simp, grind =]
theorem mem_auxIdentifiableSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ auxIdentifiableSet Ω T bc ↔
      A ∈ auxKernelSet Ω bc ∧ A ∉ auxNonIdentifiableSet Ω T bc := by
  exact Iff.rfl

/-- Partition $\mathcal{A}_{\mathrm{NI}} \cup \mathcal{A}_{\mathrm{I}} = \mathcal{A}$ and
disjointness of $\mathcal{A}_{\mathrm{NI}}$ and $\mathcal{A}_{\mathrm{I}}$. -/
theorem auxNonIdentifiableSet_partition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxNonIdentifiableSet Ω T bc ∪ auxIdentifiableSet Ω T bc = auxKernelSet Ω bc ∧
      Disjoint (auxNonIdentifiableSet Ω T bc) (auxIdentifiableSet Ω T bc) :=
  ⟨Set.union_sdiff_cancel fun _ hA ↦ hA.1, disjoint_sdiff_self_right⟩

/-- Nonnegative-solution subdivision
$\mathcal{A}_{\mathrm{NI}}^+ \subseteq \mathcal{A}_{\mathrm{NI}}$ consisting of non-identifiable
auxiliary parameters witnessed by a nonnegative parabolic solution $u \ge 0$ on
$\Omega \times [0, T)$ between positive-diffusivity parameters $A_1, A_2$. -/
def auxNonIdentifiableNonnegSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A ∈ auxNonIdentifiableSet Ω T bc |
    ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧ (∃ x ∈ Ω, u₀ x ≠ 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
      IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u}

/-- Unapplied definitional equality for `auxNonIdentifiableNonnegSet`. -/
theorem auxNonIdentifiableNonnegSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxNonIdentifiableNonnegSet Ω T bc =
      {A ∈ auxNonIdentifiableSet Ω T bc |
        ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧
          (∃ x ∈ Ω, u₀ x ≠ 0) ∧ (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
          IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u} := by rfl

@[simp, grind =]
theorem mem_auxNonIdentifiableNonnegSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ auxNonIdentifiableNonnegSet Ω T bc ↔
      A ∈ auxNonIdentifiableSet Ω T bc ∧
        ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧
          (∃ x ∈ Ω, u₀ x ≠ 0) ∧ (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
          IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u := by
  exact Iff.rfl

/-- Sign-changing subdivision $\mathcal{A}_{\mathrm{NI}}^- = \mathcal{A}_{\mathrm{NI}} \setminus
\mathcal{A}_{\mathrm{NI}}^+$ of non-identifiable auxiliary parameters requiring sign-changing
solutions. -/
def auxNonIdentifiableSignChangingSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  auxNonIdentifiableSet Ω T bc \ auxNonIdentifiableNonnegSet Ω T bc

/-- Unapplied definitional equality for `auxNonIdentifiableSignChangingSet`. -/
theorem auxNonIdentifiableSignChangingSet_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxNonIdentifiableSignChangingSet Ω T bc =
      auxNonIdentifiableSet Ω T bc \ auxNonIdentifiableNonnegSet Ω T bc := by rfl

@[grind =]
theorem mem_auxNonIdentifiableSignChangingSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ auxNonIdentifiableSignChangingSet Ω T bc ↔
      A ∈ auxNonIdentifiableSet Ω T bc ∧ A ∉ auxNonIdentifiableNonnegSet Ω T bc := by
  exact Iff.rfl

/-- Partition $\mathcal{A}_{\mathrm{NI}}^+ \cup \mathcal{A}_{\mathrm{NI}}^- =
\mathcal{A}_{\mathrm{NI}}$ and disjointness of $\mathcal{A}_{\mathrm{NI}}^+$ and
$\mathcal{A}_{\mathrm{NI}}^-$. -/
theorem auxNonIdentifiableNonnegSet_partition {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) :
    auxNonIdentifiableNonnegSet Ω T bc ∪ auxNonIdentifiableSignChangingSet Ω T bc =
        auxNonIdentifiableSet Ω T bc ∧
      Disjoint (auxNonIdentifiableNonnegSet Ω T bc)
        (auxNonIdentifiableSignChangingSet Ω T bc) :=
  ⟨Set.union_sdiff_cancel fun _ hA ↦ hA.1, disjoint_sdiff_self_right⟩

/-- Fundamental PDE subtraction step: if a classical trajectory `u` solves `IsLinearParabolicSol`
for both `A₁` and `A₂`, then every spatial slice $x \mapsto u(x, t)$ ($t \in (0, T)$) lies in
`MemEllipticKer Ω bc (A₁ - A₂)`. -/
theorem memEllipticKer_slice_of_common_sol {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    MemEllipticKer Ω bc (A₁ - A₂) (fun x ↦ u x t) := by
  rw [isLinearParabolicSol_iff] at h₁ h₂
  rw [memEllipticKer_iff]
  refine ⟨(h₁.2.1 t ht).1, (h₁.2.1 t ht).2, h₁.2.2.2.1 t ht, fun x hx ↦ ?_⟩
  have heq : ellipticOp A₁ (fun y ↦ u y t) x = ellipticOp A₂ (fun y ↦ u y t) x :=
    (h₁.2.2.1 x hx t ht).unique (h₂.2.2.1 x hx t ht)
  rw [ellipticOp_param_sub, heq, sub_self]

/-- Right-continuity persistence of spatial nontriviality: if $T > 0$, $u_0(x_0) \neq 0$ at some
$x_0 \in \Omega$, and `u` satisfies `IsLinearParabolicSol`, then $u(x_0, t_0) \neq 0$ for some
$t_0 \in (0, T)$. -/
theorem exists_slice_ne_zero_of_isLinearParabolicSol {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ∃ x ∈ Ω, u₀ x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : IsLinearParabolicSol Ω T bc A u₀ u) :
    ∃ t₀ ∈ Set.Ioo 0 T, ∃ x₀ ∈ Ω, u x₀ t₀ ≠ 0 := by
  rw [isLinearParabolicSol_iff] at hu
  obtain ⟨x₀, hx₀, hne⟩ := hu₀
  obtain ⟨hu0, hcont⟩ := hu.2.2.2.2 x₀ (subset_closure hx₀)
  have hne0 : u x₀ 0 ≠ 0 := by rwa [hu0]
  have hmem : {t : ℝ | u x₀ t ≠ 0} ∈ nhdsWithin 0 (Set.Ici 0) :=
    hcont.eventually (isOpen_ne.mem_nhds hne0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let t₀ : ℝ := min (ε / 2) (T / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) (half_pos hT)
  have ht₀_lt_T : t₀ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ici 0 := by
    refine ⟨?_, ht₀_pos.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨t₀, ⟨ht₀_pos, ht₀_lt_T⟩, x₀, hx₀, hball ht₀_ball⟩

/-- Ordered-difference unconditional identifiability on $\mathcal{R}$: when $T > 0$,
$u_0 \not\equiv 0$ on $\Omega$, and $A_1 - A_2 \in \mathcal{R}$, no trajectory `u` can solve
`IsLinearParabolicSol` for both `A₁` and `A₂`. -/
theorem thm_main_theorem_1a_sub {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hT : 0 < T) {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hR : A₁ - A₂ ∈ identifiableAuxSet Ω bc)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ∃ x ∈ Ω, u₀ x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u) :
    False := by
  obtain ⟨t₀, ht₀, x₀, hx₀, hne⟩ := exists_slice_ne_zero_of_isLinearParabolicSol hT hu₀ h₁
  have hker := memEllipticKer_slice_of_common_sol h₁ h₂ ht₀
  exact hR.2 ⟨hR.1, fun x ↦ u x t₀, hker, x₀, hx₀, hne⟩

/-- Unconditional identifiability for non-`AuxRelated` parameter pairs: if $T > 0$,
$u_0 \not\equiv 0$ on $\Omega$, and `¬ AuxRelated Ω bc A₁ A₂`, no classical parabolic solution
`u` can simultaneously satisfy the IBVP for both `A₁` and `A₂`. -/
theorem thm_main_theorem_1a {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hR : ¬ AuxRelated Ω bc A₁ A₂) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : ∃ x ∈ Ω, u₀ x ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u) :
    False := by
  rcases le_total A₂.1 A₁.1 with hle | hle
  · exact thm_main_theorem_1a_sub hT
      ((not_auxRelated_iff_sub_mem_identifiableAuxSet_of_le hle).mp hR) hu₀ h₁ h₂
  · have hR' : ¬ AuxRelated Ω bc A₂ A₁ := mt AuxRelated.symm hR
    exact thm_main_theorem_1a_sub hT
      ((not_auxRelated_iff_sub_mem_identifiableAuxSet_of_le hle).mp hR') hu₀ h₂ h₁

/-- Flow-level corollary of unconditional identifiability on $\mathcal{R}$ over a compatible
initial-condition class `compatIC`: on an open spatial domain $\Omega$ (needed for
`ellipticOp_congr_of_isOpen`) with $T > 0$, any flow solving `IsLinearParabolicSol` on `compatIC`
is pair-identifiable for `compatIC` across all non-`AuxRelated` parameter pairs in $\Gamma$. -/
theorem thm_main_theorem_1a_flow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : ℝ} (hT : 0 < T) {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {Γ : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)}
    {flow : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →
      (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (compatIC : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (hflow : ∀ A ∈ Γ, ∀ u₀ ∈ compatIC, (∃ x ∈ Ω, u₀ x ≠ 0) →
      IsLinearParabolicSol Ω T bc A u₀ (flow A u₀)) :
    IsPairIdentifiableForICSetOn Ω T flow compatIC
      {p ∈ Γ ×ˢ Γ | ¬ AuxRelated Ω bc p.1 p.2} := by
  rw [isPairIdentifiableForICSetOn_iff]
  rintro ⟨A₁, A₂⟩ ⟨⟨hA₁, hA₂⟩, hR⟩ _ u₀ hu₀_mem hu₀
  by_contra! heq
  have hsol₁ := hflow A₁ hA₁ u₀ hu₀_mem hu₀
  have hsol₂ := hflow A₂ hA₂ u₀ hu₀_mem hu₀
  have hsol₁_as_₂ : IsLinearParabolicSol Ω T bc A₂ u₀ (flow A₁ u₀) := by
    rw [isLinearParabolicSol_iff] at hsol₁ hsol₂ ⊢
    refine ⟨hsol₁.1, hsol₁.2.1, fun x hx t ht ↦ ?_, hsol₁.2.2.2.1, hsol₁.2.2.2.2⟩
    have hspatial : ellipticOp A₂ (fun y ↦ flow A₁ u₀ y t) x =
        ellipticOp A₂ (fun y ↦ flow A₂ u₀ y t) x :=
      ellipticOp_congr_of_isOpen hΩ A₂ (fun y hy ↦ heq y hy t ht) hx
    have htime : flow A₁ u₀ x =ᶠ[nhds t] flow A₂ u₀ x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact heq x hx s hs
    rw [hspatial]
    exact (hsol₂.2.2.1 x hx t ht).congr_of_eventuallyEq htime
  exact thm_main_theorem_1a hT hR hu₀ hsol₁ hsol₁_as_₂

/-- Pair-wise unconditional flow identifiability across all nontrivial initial data `u₀` for which
`flow` solves `IsLinearParabolicSol` at both parameter points of the non-`AuxRelated` pair. -/
theorem thm_main_theorem_1a_flow_unconditional {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 < T)
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {Γ : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)}
    {flow : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →
      (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    ∀ p ∈ ({p ∈ Γ ×ˢ Γ | ¬ AuxRelated Ω bc p.1 p.2}), p.1 ≠ p.2 →
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        IsLinearParabolicSol Ω T bc p.1 u₀ (flow p.1 u₀) →
        IsLinearParabolicSol Ω T bc p.2 u₀ (flow p.2 u₀) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t := by
  rintro ⟨A₁, A₂⟩ ⟨_, hR⟩ _ u₀ hu₀ hsol₁ hsol₂
  by_contra! heq
  have hsol₁_as_₂ : IsLinearParabolicSol Ω T bc A₂ u₀ (flow A₁ u₀) := by
    rw [isLinearParabolicSol_iff] at hsol₁ hsol₂ ⊢
    refine ⟨hsol₁.1, hsol₁.2.1, fun x hx t ht ↦ ?_, hsol₁.2.2.2.1, hsol₁.2.2.2.2⟩
    have hspatial : ellipticOp A₂ (fun y ↦ flow A₁ u₀ y t) x =
        ellipticOp A₂ (fun y ↦ flow A₂ u₀ y t) x :=
      ellipticOp_congr_of_isOpen hΩ A₂ (fun y hy ↦ heq y hy t ht) hx
    have htime : flow A₁ u₀ x =ᶠ[nhds t] flow A₂ u₀ x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact heq x hx s hs
    rw [hspatial]
    exact (hsol₂.2.2.1 x hx t ht).congr_of_eventuallyEq htime
  exact thm_main_theorem_1a hT hR hu₀ hsol₁ hsol₁_as_₂

/-- Slice kernel condition in $\mathcal{A}$: if `u` solves `IsLinearParabolicSol` for both `A₁`
and `A₂`, then every slice $x \mapsto u(x, t)$ ($t \in (0, T)$) belongs to
`MemEllipticKer Ω bc (A₁ - A₂)`, so escaping the kernel at any single $t_0 \in (0, T)$ rules out
a shared classical solution. -/
theorem thm_main_theorem_1b_slice {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u) :
    (∀ t ∈ Set.Ioo 0 T, MemEllipticKer Ω bc (A₁ - A₂) (fun x ↦ u x t)) ∧
      ((∃ t₀ ∈ Set.Ioo 0 T, ¬ MemEllipticKer Ω bc (A₁ - A₂) (fun x ↦ u x t₀)) → False) := by
  have hall : ∀ t ∈ Set.Ioo 0 T, MemEllipticKer Ω bc (A₁ - A₂) (fun x ↦ u x t) :=
    fun t ht ↦ memEllipticKer_slice_of_common_sol h₁ h₂ ht
  exact ⟨hall, fun ⟨t₀, ht₀, hnot⟩ ↦ hnot (hall t₀ ht₀)⟩

private def polyBump1D (a₀ b₀ s : ℝ) : ℝ :=
  ((s - a₀) * (b₀ - s)) ^ 2

private def polyBump1D' (a₀ b₀ s : ℝ) : ℝ :=
  2 * ((s - a₀) * (b₀ - s)) * (b₀ + a₀ - 2 * s)

private lemma polyBump1D_contDiff (a₀ b₀ : ℝ) : ContDiff ℝ ⊤ (polyBump1D a₀ b₀) :=
  ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).pow 2

private lemma polyBump1D_hasDerivAt (a₀ b₀ s : ℝ) :
    HasDerivAt (polyBump1D a₀ b₀) (polyBump1D' a₀ b₀ s) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r - a₀) * (b₀ - r)) (b₀ + a₀ - 2 * s) s := by
    have h := ((hasDerivAt_id' s).sub_const a₀).fun_mul
      ((hasDerivAt_const s b₀).fun_sub (hasDerivAt_id' s))
    exact h.congr_deriv (by ring)
  change HasDerivAt (fun r : ℝ ↦ ((r - a₀) * (b₀ - r)) ^ 2) (polyBump1D' a₀ b₀ s) s
  exact (h1.fun_pow 2).congr_deriv (by dsimp [polyBump1D']; ring)

private def boxBump {n : ℕ} (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin n, polyBump1D (a j) (b j) (x j)

private lemma boxBump_contDiff {n : ℕ} (a b : Fin n → ℝ) : ContDiff ℝ ⊤ (boxBump a b) := by
  refine contDiff_prod fun j _ ↦ ?_
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin n),
      x j = innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) x := fun x ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner]
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ polyBump1D (a j) (b j) (x j)) =
      fun x ↦ polyBump1D (a j) (b j) (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) x) from
      funext fun x ↦ congrArg (polyBump1D (a j) (b j)) (hcoord x)]
  exact (polyBump1D_contDiff (a j) (b j)).fun_comp (ContinuousLinearMap.contDiff _)

private lemma boxBump_nonneg {n : ℕ} (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ boxBump a b x :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

private lemma boxBump_pos {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j, x j ∈ Set.Ioo (a j) (b j)) : 0 < boxBump a b x :=
  Finset.prod_pos fun j _ ↦ sq_pos_of_pos (mul_pos (sub_pos.mpr (hx j).1) (sub_pos.mpr (hx j).2))

private def coordBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}

private lemma isCompact_coordBox {n : ℕ} (a b : Fin n → ℝ) : IsCompact (coordBox a b) := by
  have heq : coordBox a b =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩, by rintro ⟨y, hy, rfl⟩ j; exact hy j trivial⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private def coordLine {m : ℕ} (i : Fin (m + 1)) (w : Fin m → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.insertNth i s w)

private lemma continuous_coordLine {m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ coordLine i p.2 p.1) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  by_cases hk : k = i
  · subst hk; simpa only [Fin.insertNth_apply_same] using continuous_fst
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa only [Function.comp_def, Fin.insertNth_apply_succAbove] using
      (continuous_apply j).comp continuous_snd

private lemma coordLine_mem_coordBox {m : ℕ} {a b : Fin (m + 1) → ℝ} (i : Fin (m + 1))
    {s : ℝ} (hs : s ∈ Set.Icc (a i) (b i))
    {w : Fin m → ℝ} (hw : w ∈ Set.pi Set.univ fun j : Fin m ↦ Set.Icc (a (i.succAbove j))
      (b (i.succAbove j))) :
    coordLine i w s ∈ coordBox a b := fun k ↦ by
  by_cases hk : k = i
  · subst hk; simpa only [coordLine, Fin.insertNth_apply_same] using hs
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa only [coordLine, Fin.insertNth_apply_succAbove] using hw j trivial

private lemma coordLine_eq_add_smul {m : ℕ} (i : Fin (m + 1)) (w : Fin m → ℝ) (s : ℝ) :
    coordLine i w s = coordLine i w 0 + s • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i := by
  ext k
  simp only [coordLine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply]
  by_cases hk : k = i
  · subst hk; simp [EuclideanSpace.single]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [EuclideanSpace.single]

private lemma hasDerivAt_coordLine {m : ℕ} (i : Fin (m + 1)) (w : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (coordLine i w) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) s := by
  rw [show coordLine i w = fun r ↦
    coordLine i w 0 + r • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i from
    funext (coordLine_eq_add_smul i w)]
  simpa only [one_smul] using
    (((hasDerivAt_id' s).smul_const (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)).const_add
      (coordLine i w 0))

private lemma boxBump_coordLine {m : ℕ} (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (w : Fin m → ℝ) (s : ℝ) :
    boxBump a b (coordLine i w s) =
      polyBump1D (a i) (b i) s *
        ∏ j : Fin m, polyBump1D (a (i.succAbove j)) (b (i.succAbove j)) (w j) := by
  unfold boxBump
  rw [Fin.prod_univ_succAbove (fun k ↦ polyBump1D (a k) (b k) (coordLine i w s k)) i]
  simp [coordLine, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma fderiv_boxBump_coordLine_eq {m : ℕ} (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (w : Fin m → ℝ) (s : ℝ) :
    fderiv ℝ (boxBump a b) (coordLine i w s) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
      polyBump1D' (a i) (b i) s *
        ∏ j : Fin m, polyBump1D (a (i.succAbove j)) (b (i.succAbove j)) (w j) := by
  have hd1 : HasDerivAt (fun r ↦ boxBump a b (coordLine i w r))
      (fderiv ℝ (boxBump a b) (coordLine i w s)
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) s :=
    (((boxBump_contDiff a b).differentiable WithTop.top_ne_zero
      (coordLine i w s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coordLine i w s))
  have hd2 : HasDerivAt (fun r ↦ boxBump a b (coordLine i w r))
      (polyBump1D' (a i) (b i) s *
        ∏ j : Fin m, polyBump1D (a (i.succAbove j)) (b (i.succAbove j)) (w j)) s := by
    rw [show (fun r ↦ boxBump a b (coordLine i w r)) = fun r ↦ polyBump1D (a i) (b i) r *
        ∏ j : Fin m, polyBump1D (a (i.succAbove j)) (b (i.succAbove j)) (w j) from
      funext (boxBump_coordLine a b i w)]
    exact (polyBump1D_hasDerivAt (a i) (b i) s).mul_const _
  exact hd1.unique hd2

private lemma setIntegral_coordBox_eq_iterated {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hle : ∀ j, a j ≤ b j) (i : Fin (m + 1))
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF : ContinuousOn F (coordBox a b)) :
    ∫ x in coordBox a b, F x =
      ∫ w in Set.pi Set.univ (fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))),
        ∫ s in (a i)..(b i), F (coordLine i w s) := by
  let boxPi : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
  let boxSub : Set (Fin m → ℝ) :=
    Set.pi Set.univ fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))
  let eLp : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let ePi : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hbox_eq : coordBox a b = eLp ⁻¹' boxPi := by
    ext x
    simp only [coordBox, boxPi, eLp, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, MeasurableEquiv.coe_toLp_symm, Set.mem_ofPred_eq]
  have hmp_lp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (m + 1))
  have hstep1 : ∫ x in coordBox a b, F x = ∫ y in boxPi, F (WithLp.toLp 2 y) := by
    rw [hbox_eq]
    exact hmp_lp.setIntegral_preimage_emb eLp.measurableEmbedding
      (fun y ↦ F (WithLp.toLp 2 y)) boxPi
  have hboxPi_eq : boxPi = ePi ⁻¹' (Set.Icc (a i) (b i) ×ˢ boxSub) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, boxPi, boxSub, Set.mem_pi, Set.mem_univ,
      forall_true_left, ePi]
    rw [i.forall_iff_succAbove]; rfl
  have hmp_pi := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hstep2 : ∫ y in boxPi, F (WithLp.toLp 2 y) =
      ∫ p in Set.Icc (a i) (b i) ×ˢ boxSub, F (coordLine i p.2 p.1) := by
    let g : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ F (coordLine i p.2 p.1)
    have hcomp : (fun y ↦ F (WithLp.toLp 2 y)) = (fun y ↦ g (ePi y)) := funext fun y ↦ by
      change F (WithLp.toLp 2 y) = F (WithLp.toLp 2 (Fin.insertNth i (ePi y).1 (ePi y).2))
      have hsymm : Fin.insertNth i (ePi y).1 (ePi y).2 = y := by
        simpa only [ePi, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk] using ePi.symm_apply_apply y
      rw [hsymm]
    rw [hboxPi_eq, hcomp]
    exact hmp_pi.setIntegral_preimage_emb ePi.measurableEmbedding g (Set.Icc (a i) (b i) ×ˢ boxSub)
  have hcont_q : ContinuousOn (fun q : (Fin m → ℝ) × ℝ ↦ F (coordLine i q.1 q.2))
      (boxSub ×ˢ Set.Icc (a i) (b i)) :=
    hF.comp ((continuous_coordLine i).comp continuous_swap).continuousOn
      (fun q (hq : q ∈ boxSub ×ˢ Set.Icc (a i) (b i)) ↦
        coordLine_mem_coordBox i (Set.mem_prod.mp hq).2 (Set.mem_prod.mp hq).1)
  have hint_swap : MeasureTheory.IntegrableOn
      (fun q : (Fin m → ℝ) × ℝ ↦ F (coordLine i q.1 q.2))
      (boxSub ×ˢ Set.Icc (a i) (b i))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hcont_q.integrableOn_compact
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
  rw [hstep1, hstep2, MeasureTheory.Measure.volume_eq_prod]
  rw [← MeasureTheory.setIntegral_prod_swap (Set.Icc (a i) (b i)) boxSub
    (fun p : ℝ × (Fin m → ℝ) ↦ F (coordLine i p.2 p.1))]
  dsimp only [Prod.swap]
  rw [MeasureTheory.setIntegral_prod
    (fun q : (Fin m → ℝ) × ℝ ↦ F (coordLine i q.1 q.2)) hint_swap]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun w _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hle i)]

private lemma continuousOn_fderiv_apply_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (v : EuclideanSpace ℝ (Fin n)) : ContinuousOn (fun x ↦ fderiv ℝ ψ x v) Ω :=
  (hψ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const

private lemma continuousOn_fderiv_fderiv_apply_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z v) x w) Ω := fun x hx ↦ by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x :=
    (hψ.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ ψ z v) x := h1.clm_apply contDiffAt_const
  have h3 : ContinuousAt (fderiv ℝ (fun z ↦ fderiv ℝ ψ z v)) x :=
    (h2.fderiv_right (m := 0) le_rfl).continuousAt
  exact (h3.clm_apply continuousAt_const).continuousWithinAt

private lemma inner_gradient_eq_sum_basisFun {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪v, ∇ g x⟫_ℝ = ∑ i : Fin n, v i * fderiv ℝ g x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [inner_gradient_right, starRingEnd_apply, star_trivial]
  conv_lhs => rw [← e.sum_repr' v]
  simp only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_inner]

private lemma coordBox_ibp_pair {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {a b : Fin (m + 1) → ℝ} (hle : ∀ j, a j ≤ b j)
    (hbox : coordBox a b ⊆ Ω) {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) (i : Fin (m + 1)) :
    let Φ := boxBump a b
    let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ i
    (∫ x in coordBox a b, Φ x * fderiv ℝ ψ x e = - ∫ x in coordBox a b, fderiv ℝ Φ x e * ψ x) ∧
      (∫ x in coordBox a b, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z e) x e =
        ∫ x in coordBox a b, fderiv ℝ (fun z ↦ fderiv ℝ Φ z e) x e * ψ x) := by
  intro Φ e
  have hΦ_cd : ContDiff ℝ ⊤ Φ := boxBump_contDiff a b
  have hΦ1_cd : ContDiff ℝ ⊤ (fun z ↦ fderiv ℝ Φ z e) :=
    (hΦ_cd.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const
  have hΦ2_cont : Continuous (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ Φ z e) x e) :=
    (hΦ1_cd.fderiv_right (m := 0) le_top).continuous.clm_apply continuous_const
  have hΦ_line : ∀ w (s : ℝ), HasDerivAt (fun r ↦ Φ (coordLine i w r))
      (fderiv ℝ Φ (coordLine i w s) e) s := fun w s ↦
    ((hΦ_cd.differentiable WithTop.top_ne_zero (coordLine i w s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coordLine i w s))
  have hΦ'_line : ∀ w (s : ℝ), HasDerivAt (fun r ↦ fderiv ℝ Φ (coordLine i w r) e)
      (fderiv ℝ (fun z ↦ fderiv ℝ Φ z e) (coordLine i w s) e) s := fun w s ↦
    ((hΦ1_cd.differentiable WithTop.top_ne_zero (coordLine i w s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coordLine i w s))
  have hψ_line : ∀ w, w ∈ Set.pi Set.univ
      (fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))) →
      ∀ s ∈ Set.uIcc (a i) (b i),
        HasDerivAt (fun r ↦ ψ (coordLine i w r)) (fderiv ℝ ψ (coordLine i w s) e) s :=
    fun w hw s hs ↦ ((hψ.contDiffAt (hΩ.mem_nhds (hbox (coordLine_mem_coordBox i
      (by rwa [Set.uIcc_of_le (hle i)] at hs) hw)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coordLine i w s)
  have hψ'_line : ∀ w, w ∈ Set.pi Set.univ
      (fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))) →
      ∀ s ∈ Set.uIcc (a i) (b i),
        HasDerivAt (fun r ↦ fderiv ℝ ψ (coordLine i w r) e)
          (fderiv ℝ (fun z ↦ fderiv ℝ ψ z e) (coordLine i w s) e) s := fun w hw s hs ↦
    ((((hψ.contDiffAt (hΩ.mem_nhds (hbox (coordLine_mem_coordBox i
      (by rwa [Set.uIcc_of_le (hle i)] at hs) hw)))).fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const e)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coordLine i w s)
  have hΦ'_int : ∀ w, IntervalIntegrable (fun s ↦ fderiv ℝ Φ (coordLine i w s) e)
      MeasureTheory.volume (a i) (b i) := fun w ↦
    (hΦ1_cd.continuous.comp
      ((continuous_coordLine i).comp (continuous_id.prodMk continuous_const))).intervalIntegrable
      _ _
  have hΦ''_int : ∀ w, IntervalIntegrable
      (fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ Φ z e) (coordLine i w s) e)
      MeasureTheory.volume (a i) (b i) := fun w ↦
    (hΦ2_cont.comp
      ((continuous_coordLine i).comp (continuous_id.prodMk continuous_const))).intervalIntegrable
      _ _
  have hψ'_int : ∀ w, w ∈ Set.pi Set.univ
      (fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))) →
      IntervalIntegrable (fun s ↦ fderiv ℝ ψ (coordLine i w s) e)
        MeasureTheory.volume (a i) (b i) := fun w hw ↦
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (hle i)]
      exact (continuousOn_fderiv_apply_of_contDiffOn hΩ hψ e).comp
        ((continuous_coordLine i).comp (continuous_id.prodMk continuous_const)).continuousOn
        fun s hs ↦ hbox (coordLine_mem_coordBox i hs hw))
  have hψ''_int : ∀ w, w ∈ Set.pi Set.univ
      (fun j : Fin m ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))) →
      IntervalIntegrable (fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z e) (coordLine i w s) e)
        MeasureTheory.volume (a i) (b i) := fun w hw ↦
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (hle i)]
      exact (continuousOn_fderiv_fderiv_apply_of_contDiffOn hΩ hψ e e).comp
        ((continuous_coordLine i).comp (continuous_id.prodMk continuous_const)).continuousOn
        fun s hs ↦ hbox (coordLine_mem_coordBox i hs hw))
  constructor
  · rw [setIntegral_coordBox_eq_iterated (F := fun x ↦ Φ x * fderiv ℝ ψ x e) hle i
        (hΦ_cd.continuous.continuousOn.mul
          ((continuousOn_fderiv_apply_of_contDiffOn hΩ hψ e).mono hbox)),
      setIntegral_coordBox_eq_iterated (F := fun x ↦ fderiv ℝ Φ x e * ψ x) hle i
        (hΦ1_cd.continuous.continuousOn.mul (hψ.continuousOn.mono hbox)),
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun w hw ↦ ?_
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hΦ_line w s) (hψ_line w hw) (hΦ'_int w) (hψ'_int w hw)
    have hΦa : Φ (coordLine i w (a i)) = 0 := by simp [Φ, boxBump_coordLine, polyBump1D]
    have hΦb : Φ (coordLine i w (b i)) = 0 := by simp [Φ, boxBump_coordLine, polyBump1D]
    rw [hΦa, hΦb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    exact hibp
  · rw [setIntegral_coordBox_eq_iterated
        (F := fun x ↦ Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z e) x e) hle i
        (hΦ_cd.continuous.continuousOn.mul
          ((continuousOn_fderiv_fderiv_apply_of_contDiffOn hΩ hψ e e).mono hbox)),
      setIntegral_coordBox_eq_iterated
        (F := fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ Φ z e) x e * ψ x) hle i
        (hΦ2_cont.continuousOn.mul (hψ.continuousOn.mono hbox))]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun w hw ↦ ?_
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hΦ_line w s) (hψ'_line w hw) (hΦ'_int w) (hψ''_int w hw)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hΦ'_line w s) (hψ_line w hw) (hΦ''_int w) (hψ'_int w hw)
    have hΦa : Φ (coordLine i w (a i)) = 0 := by simp [Φ, boxBump_coordLine, polyBump1D]
    have hΦb : Φ (coordLine i w (b i)) = 0 := by simp [Φ, boxBump_coordLine, polyBump1D]
    have hΦ'a : fderiv ℝ Φ (coordLine i w (a i)) e = 0 := by
      dsimp only [Φ, e]; rw [fderiv_boxBump_coordLine_eq, polyBump1D']; ring
    have hΦ'b : fderiv ℝ Φ (coordLine i w (b i)) e = 0 := by
      dsimp only [Φ, e]; rw [fderiv_boxBump_coordLine_eq, polyBump1D']; ring
    rw [hΦa, hΦb, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
    rw [hΦ'a, hΦ'b, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    linarith

private lemma coordBox_ellipticOp_ibp {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {a b : Fin (m + 1) → ℝ} (hle : ∀ j, a j ≤ b j) (hbox : coordBox a b ⊆ Ω)
    (A : ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) :
    let Φ := boxBump a b
    ∫ x in coordBox a b, Φ x * ellipticOp A ψ x =
      ∫ x in coordBox a b, (A.1 * Δ Φ x - ⟪A.2.1, ∇ Φ x⟫_ℝ + A.2.2 * Φ x) * ψ x := by
  intro Φ
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hΦ_cd : ContDiff ℝ ⊤ Φ := boxBump_contDiff a b
  have hΦ1_cd : ∀ i, ContDiff ℝ ⊤ (fun z ↦ fderiv ℝ Φ z (e i)) := fun i ↦
    (hΦ_cd.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const
  have hbox_cmp : IsCompact (coordBox a b) := isCompact_coordBox a b
  have h_lap_ψ : ∀ x ∈ coordBox a b,
      Δ ψ x = ∑ i : Fin (m + 1), fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i) := fun x hx ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e
      (((hψ.contDiffAt (hΩ.mem_nhds (hbox hx))).fderiv_right (by norm_num)).differentiableAt
        one_ne_zero)
  have h_lap_Φ : ∀ x,
      Δ Φ x = ∑ i : Fin (m + 1), fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e
      ((hΦ_cd.fderiv_right (m := 1) le_top).differentiable one_ne_zero x)
  have hint_L2 : ∀ i, MeasureTheory.IntegrableOn
      (fun x ↦ Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i)) (coordBox a b) := fun i ↦
    (hΦ_cd.continuous.continuousOn.mul
      ((continuousOn_fderiv_fderiv_apply_of_contDiffOn hΩ hψ (e i) (e i)).mono
        hbox)).integrableOn_compact hbox_cmp
  have hint_L1 : ∀ i, MeasureTheory.IntegrableOn
      (fun x ↦ A.2.1 i * (Φ x * fderiv ℝ ψ x (e i))) (coordBox a b) := fun i ↦
    (continuousOn_const.mul (hΦ_cd.continuous.continuousOn.mul
      ((continuousOn_fderiv_apply_of_contDiffOn hΩ hψ (e i)).mono hbox))).integrableOn_compact
      hbox_cmp
  have hint_L0 : MeasureTheory.IntegrableOn (fun x ↦ A.2.2 * (Φ x * ψ x)) (coordBox a b) :=
    (continuousOn_const.mul (hΦ_cd.continuous.continuousOn.mul
      (hψ.continuousOn.mono hbox))).integrableOn_compact hbox_cmp
  have hint_R2 : ∀ i, MeasureTheory.IntegrableOn
      (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x) (coordBox a b) := fun i ↦
    ((((hΦ1_cd i).fderiv_right (m := 0) le_top).continuous.clm_apply
      continuous_const).continuousOn.mul (hψ.continuousOn.mono hbox)).integrableOn_compact
      hbox_cmp
  have hint_R1 : ∀ i, MeasureTheory.IntegrableOn
      (fun x ↦ A.2.1 i * (fderiv ℝ Φ x (e i) * ψ x)) (coordBox a b) := fun i ↦
    (continuousOn_const.mul ((hΦ1_cd i).continuous.continuousOn.mul
      (hψ.continuousOn.mono hbox))).integrableOn_compact hbox_cmp
  have hL_split : ∫ x in coordBox a b, Φ x * ellipticOp A ψ x =
      A.1 * (∑ i, ∫ x in coordBox a b, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i)) +
      (∑ i, A.2.1 i * ∫ x in coordBox a b, Φ x * fderiv ℝ ψ x (e i)) +
      ∫ x in coordBox a b, A.2.2 * (Φ x * ψ x) := by
    have hcongr : ∫ x in coordBox a b, Φ x * ellipticOp A ψ x =
        ∫ x in coordBox a b,
          (A.1 * ∑ i, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i)) +
          (∑ i, A.2.1 i * (Φ x * fderiv ℝ ψ x (e i))) + A.2.2 * (Φ x * ψ x) := by
      refine MeasureTheory.setIntegral_congr_fun hbox_cmp.measurableSet fun x hx ↦ ?_
      rw [ellipticOp_apply, h_lap_ψ x hx, inner_gradient_eq_sum_basisFun]
      have heq1 : Φ x * (A.1 * ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i)) =
          A.1 * ∑ i, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i) := by
        rw [mul_left_comm, Finset.mul_sum]
      have heq2 : Φ x * ∑ i, A.2.1 i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
          ∑ i, A.2.1 i * (Φ x * fderiv ℝ ψ x (e i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change Φ x * (A.2.1 i * fderiv ℝ ψ x (e i)) = A.2.1 i * (Φ x * fderiv ℝ ψ x (e i))
        ring
      rw [mul_add, mul_add, heq1, heq2, mul_left_comm (Φ x) A.2.2]
    have hint12 : MeasureTheory.IntegrableOn
        (fun x ↦ A.1 * ∑ i, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i)) (coordBox a b) :=
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_L2 i).const_mul _
    have hint1 : MeasureTheory.IntegrableOn
        (fun x ↦ ∑ i, A.2.1 i * (Φ x * fderiv ℝ ψ x (e i))) (coordBox a b) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_L1 i
    rw [hcongr]
    rw [MeasureTheory.integral_add (by exact hint12.fun_add hint1) hint_L0,
      MeasureTheory.integral_add hint12 hint1,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_L2 i),
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_L1 i)]
    simp_rw [MeasureTheory.integral_const_mul]
  have hR_split : ∫ x in coordBox a b, (A.1 * Δ Φ x - ⟪A.2.1, ∇ Φ x⟫_ℝ + A.2.2 * Φ x) * ψ x =
      A.1 * (∑ i, ∫ x in coordBox a b, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x) -
      (∑ i, A.2.1 i * ∫ x in coordBox a b, fderiv ℝ Φ x (e i) * ψ x) +
      ∫ x in coordBox a b, A.2.2 * (Φ x * ψ x) := by
    have hcongr : ∫ x in coordBox a b, (A.1 * Δ Φ x - ⟪A.2.1, ∇ Φ x⟫_ℝ + A.2.2 * Φ x) * ψ x =
        ∫ x in coordBox a b,
          (A.1 * ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x) -
          (∑ i, A.2.1 i * (fderiv ℝ Φ x (e i) * ψ x)) + A.2.2 * (Φ x * ψ x) := by
      refine MeasureTheory.setIntegral_congr_fun hbox_cmp.measurableSet fun x _ ↦ ?_
      rw [h_lap_Φ x, inner_gradient_eq_sum_basisFun]
      have heq1 : (A.1 * ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i)) * ψ x =
          A.1 * ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      have heq2 : (∑ i, A.2.1 i * fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) * ψ x =
          ∑ i, A.2.1 i * (fderiv ℝ Φ x (e i) * ψ x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change A.2.1 i * fderiv ℝ Φ x (e i) * ψ x = A.2.1 i * (fderiv ℝ Φ x (e i) * ψ x)
        ring
      rw [add_mul, sub_mul, heq1, heq2, mul_assoc A.2.2]
    have hint12 : MeasureTheory.IntegrableOn
        (fun x ↦ A.1 * ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x) (coordBox a b) :=
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_R2 i).const_mul _
    have hint1 : MeasureTheory.IntegrableOn
        (fun x ↦ ∑ i, A.2.1 i * (fderiv ℝ Φ x (e i) * ψ x)) (coordBox a b) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_R1 i
    rw [hcongr]
    rw [MeasureTheory.integral_add (by exact hint12.fun_sub hint1) hint_L0,
      MeasureTheory.integral_sub hint12 hint1,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_R2 i),
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_R1 i)]
    simp_rw [MeasureTheory.integral_const_mul]
  rw [hL_split, hR_split]
  have hp : ∀ i,
      (∫ x in coordBox a b, Φ x * fderiv ℝ ψ x (e i) =
        - ∫ x in coordBox a b, fderiv ℝ Φ x (e i) * ψ x) ∧
      (∫ x in coordBox a b, Φ x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e i)) x (e i) =
        ∫ x in coordBox a b, fderiv ℝ (fun z ↦ fderiv ℝ Φ z (e i)) x (e i) * ψ x) :=
    fun i ↦ coordBox_ibp_pair hΩ hle hbox hψ i
  simp only [fun i ↦ (hp i).1, fun i ↦ (hp i).2, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Initial-condition kernel condition as $t \to 0^+$: if $\Omega$ is open, $T > 0$, $u_0$ is
continuous on $\overline{\Omega}$ and $C^2(\Omega)$ satisfying `bc u₀`, and `u` solves
`IsLinearParabolicSol` for both `A₁` and `A₂`, then $u_0 \in \ker(L[A_1 - A_2])$. -/
theorem thm_main_theorem_1b_initial {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : ℝ} (hT : 0 < T) {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_reg : ContinuousOn u₀ (closure Ω) ∧ ContDiffOn ℝ 2 u₀ Ω) (hu₀_bc : bc u₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u) :
    MemEllipticKer Ω bc (A₁ - A₂) u₀ := by
  rw [memEllipticKer_iff]
  refine ⟨hu₀_reg.1, hu₀_reg.2, hu₀_bc, fun x₀ hx₀ ↦ ?_⟩
  let A := A₁ - A₂
  have hIoo : Set.Ioo (0 : ℝ) T ∈ nhdsWithin 0 (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hT)
  have hslice_zero : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ Ω,
      ellipticOp A (fun z ↦ u z t) y = 0 := fun t ht y hy ↦
    ((memEllipticKer_iff _ _ _ _).mp (memEllipticKer_slice_of_common_sol h₁ h₂ ht)).2.2.2 y hy
  cases n with
  | zero =>
    have hlap0 : ∀ ψ : EuclideanSpace ℝ (Fin 0) → ℝ, ∀ y, Δ ψ y = 0 := fun ψ y ↦ by
      have hn := TauCeti.norm_laplacian_le ψ y
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul] at hn
      exact norm_le_zero_iff.mp hn
    have hellip : ∀ ψ : EuclideanSpace ℝ (Fin 0) → ℝ, ∀ y,
        ellipticOp A ψ y = A.2.2 * ψ y := fun ψ y ↦ by
      rw [ellipticOp_apply, hlap0, Subsingleton.eq_zero A.2.1, inner_zero_left, mul_zero,
        zero_add, zero_add]
    have htend_u : Tendsto (fun t ↦ A.2.2 * u x₀ t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (A.2.2 * u₀ x₀)) := by
      obtain ⟨hu0, hcont⟩ := ((isLinearParabolicSol_iff ..).mp h₁).2.2.2.2 x₀ (subset_closure hx₀)
      simpa only [hu0] using
        tendsto_const_nhds.mul (hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
    have htend0 : Tendsto (fun t ↦ A.2.2 * u x₀ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hIoo] with t ht
        exact (hellip (fun z ↦ u z t) x₀ ▸ hslice_zero t ht x₀ hx₀).symm)
    rw [hellip]
    exact tendsto_nhds_unique htend_u htend0
  | succ m =>
    by_contra hne
    let sgn : ℝ := if 0 < ellipticOp A u₀ x₀ then 1 else -1
    have hsgn_pos : 0 < sgn * ellipticOp A u₀ x₀ := by
      dsimp only [sgn]
      split_ifs with hp
      · simpa only [one_mul] using hp
      · have hneg : ellipticOp A u₀ x₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
        linarith
    have hcont_op : ContinuousOn (ellipticOp A u₀) Ω := by
      have heq : ellipticOp A u₀ = fun x ↦
          A.1 * Δ u₀ x + fderiv ℝ u₀ x A.2.1 + A.2.2 * u₀ x := by
        ext x
        rw [ellipticOp_apply, inner_gradient_right, starRingEnd_apply, star_trivial]
      rw [heq]
      exact ((continuousOn_const.mul (hu₀_reg.2.continuousOn_laplacian hΩ)).add
        (continuousOn_fderiv_apply_of_contDiffOn hΩ hu₀_reg.2 A.2.1)).add
        (continuousOn_const.mul (hu₀_reg.1.mono subset_closure))
    have hcont_at : ContinuousAt (fun x ↦ sgn * ellipticOp A u₀ x) x₀ :=
      (continuousOn_const.mul hcont_op).continuousAt (hΩ.mem_nhds hx₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hΩ.mem_nhds hx₀) (hcont_at.eventually (isOpen_Ioi.mem_nhds hsgn_pos)))
    let r : ℝ := δ / (2 * (m + 1 : ℝ))
    let a : Fin (m + 1) → ℝ := fun j ↦ x₀ j - r
    let b : Fin (m + 1) → ℝ := fun j ↦ x₀ j + r
    have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
    have hle : ∀ j, a j ≤ b j := fun j ↦ by dsimp [a, b]; linarith
    have hbox_ball : ∀ x ∈ coordBox a b, x ∈ Metric.ball x₀ δ := fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖x - x₀‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord_le : ∀ j : Fin (m + 1), ‖(x - x₀) j‖ ^ 2 ≤ r ^ 2 := fun j ↦ by
          have hj := hx j; rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hj.1, hj.2]
        have hsum_le : ∑ j : Fin (m + 1), ‖(x - x₀) j‖ ^ 2 ≤ (m + 1 : ℝ) * r ^ 2 :=
          (Finset.sum_le_sum fun j _ ↦ hcoord_le j).trans_eq (by
            simp [Finset.sum_const, nsmul_eq_mul])
        have hmr : (m + 1 : ℝ) * r ^ 2 < δ ^ 2 := by
          have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_cast; omega
          have heq : (m + 1 : ℝ) * (δ / (2 * (m + 1 : ℝ))) ^ 2 =
              δ ^ 2 / (4 * (m + 1 : ℝ)) := by
            field_simp [show (m + 1 : ℝ) ≠ 0 by positivity]; ring
          dsimp [r]; rw [heq]; exact div_lt_self (sq_pos_of_pos hδ_pos) (by linarith)
        exact hsum_le.trans_lt hmr
      exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp hsq
    have hbox_Ω : coordBox a b ⊆ Ω := fun x hx ↦ (hδ (hbox_ball x hx)).1
    have hbox_pos : ∀ x ∈ coordBox a b, 0 < sgn * ellipticOp A u₀ x :=
      fun x hx ↦ (hδ (hbox_ball x hx)).2
    let Φ := boxBump a b
    let Ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ A.1 * Δ Φ x - ⟪A.2.1, ∇ Φ x⟫_ℝ + A.2.2 * Φ x
    have hΦ_cd : ContDiff ℝ ⊤ Φ := boxBump_contDiff a b
    have hΨ_cont : Continuous Ψ := by
      have heq : Ψ = fun x ↦ A.1 * Δ Φ x - fderiv ℝ Φ x A.2.1 + A.2.2 * Φ x := by
        ext x; dsimp only [Ψ]
        rw [inner_gradient_right, starRingEnd_apply, star_trivial]
      rw [heq]
      exact ((continuous_const.mul (hΦ_cd.of_le le_top).continuous_laplacian).sub
        ((hΦ_cd.fderiv_right (m := 0) le_top).continuous.clm_apply continuous_const)).add
        (continuous_const.mul hΦ_cd.continuous)
    have hbox_cmp : IsCompact (coordBox a b) := isCompact_coordBox a b
    obtain ⟨MΨ, hMΨ⟩ := hbox_cmp.exists_bound_of_continuousOn hΨ_cont.continuousOn
    have hu_cont : ContinuousOn (Function.uncurry u) (coordBox a b ×ˢ Set.Icc 0 (T / 2)) :=
      ((isLinearParabolicSol_iff ..).mp h₁).1.mono
        (Set.prod_mono (hbox_Ω.trans subset_closure) fun _ ht ↦ ⟨ht.1, ht.2.trans_lt
          (half_lt_self hT)⟩)
    obtain ⟨Mu, hMu⟩ := (hbox_cmp.prod isCompact_Icc).exists_bound_of_continuousOn hu_cont
    have hl_half : Set.Ioo (0 : ℝ) (T / 2) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (half_pos hT))
    have hF_meas : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        MeasureTheory.AEStronglyMeasurable (fun x ↦ Ψ x * u x t)
          (MeasureTheory.volume.restrict (coordBox a b)) := by
      filter_upwards [hl_half] with t ht
      exact (hΨ_cont.continuousOn.mul ((((isLinearParabolicSol_iff ..).mp h₁).2.1 t
        ⟨ht.1, ht.2.trans (half_lt_self hT)⟩).1.mono
        (hbox_Ω.trans subset_closure))).aestronglyMeasurable hbox_cmp.measurableSet
    have h_bound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (coordBox a b)), ‖Ψ x * u x t‖ ≤ MΨ * Mu := by
      filter_upwards [hl_half] with t ht
      refine MeasureTheory.ae_restrict_of_forall_mem hbox_cmp.measurableSet fun x hx ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (hMΨ x hx) (hMu (x, t) ⟨hx, ht.1.le, ht.2.le⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hMΨ x hx))
    have h_lim : ∀ᵐ x ∂(MeasureTheory.volume.restrict (coordBox a b)),
        Tendsto (fun t ↦ Ψ x * u x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ x * u₀ x)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem hbox_cmp.measurableSet fun x hx ↦ ?_
      obtain ⟨hu0, hcont⟩ :=
        ((isLinearParabolicSol_iff ..).mp h₁).2.2.2.2 x (subset_closure (hbox_Ω hx))
      simpa only [hu0] using
        tendsto_const_nhds.mul (hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
    have htend_int : Tendsto (fun t ↦ ∫ x in coordBox a b, Ψ x * u x t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in coordBox a b, Ψ x * u₀ x)) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MΨ * Mu)
        hF_meas h_bound (MeasureTheory.integrableOn_const hbox_cmp.measure_lt_top.ne) h_lim
    have htend_zero : Tendsto (fun t ↦ ∫ x in coordBox a b, Ψ x * u x t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hIoo] with t ht
      have hibp := (coordBox_ellipticOp_ibp hΩ hle hbox_Ω A
        ((((isLinearParabolicSol_iff ..).mp h₁).2.1 t ht).2)).symm
      have hz : ∫ x in coordBox a b, Φ x * ellipticOp A (fun z ↦ u z t) x = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun hbox_cmp.measurableSet fun x hx ↦ by
          rw [hslice_zero t ht x (hbox_Ω hx), mul_zero]]
        simp
      exact (hibp.trans hz).symm
    have h_sgn_zero : ∫ x in coordBox a b, sgn * (Φ x * ellipticOp A u₀ x) = 0 := by
      rw [MeasureTheory.integral_const_mul,
        (coordBox_ellipticOp_ibp hΩ hle hbox_Ω A hu₀_reg.2).trans
          (tendsto_nhds_unique htend_int htend_zero), mul_zero]
    let boxOpen : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      WithLp.ofLp ⁻¹' (Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j))
    have hopen : IsOpen boxOpen :=
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
    have hne_open : boxOpen.Nonempty :=
      ⟨x₀, fun j _ ↦ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩⟩
    have hsub_supp : boxOpen ⊆
        Function.support (fun x ↦ sgn * (Φ x * ellipticOp A u₀ x)) ∩ coordBox a b := fun x hx ↦
      ⟨Function.mem_support.mpr (by
        have h1 : 0 < Φ x := boxBump_pos fun j ↦ hx j trivial
        have h2 := hbox_pos x (fun j ↦ Set.Ioo_subset_Icc_self (hx j trivial))
        rw [mul_left_comm]; exact (mul_pos h1 h2).ne'),
      fun j ↦ Set.Ioo_subset_Icc_self (hx j trivial)⟩
    have hnn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (coordBox a b)]
        (fun x ↦ sgn * (Φ x * ellipticOp A u₀ x)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem hbox_cmp.measurableSet fun x hx ↦ ?_
      change (0 : ℝ) ≤ sgn * (Φ x * ellipticOp A u₀ x)
      rw [mul_left_comm]
      exact mul_nonneg (boxBump_nonneg a b x) (hbox_pos x hx).le
    have hint_sgn : MeasureTheory.IntegrableOn
        (fun x ↦ sgn * (Φ x * ellipticOp A u₀ x)) (coordBox a b) :=
      (continuousOn_const.mul (hΦ_cd.continuous.continuousOn.mul
        (hcont_op.mono hbox_Ω))).integrableOn_compact hbox_cmp
    have hpos_int : 0 < ∫ x in coordBox a b, sgn * (Φ x * ellipticOp A u₀ x) :=
      (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_sgn).mpr
        ((hopen.measure_pos MeasureTheory.volume hne_open).trans_le
          (MeasureTheory.measure_mono hsub_supp))
    linarith

/-- Combined global identifiability from an initial condition `u₀` avoiding every nonzero
auxiliary elliptic kernel: if $\Omega$ is open, $T > 0$, $A_1 \neq A_2$, $u_0 \not\equiv 0$ on
$\Omega$, $u_0 \in C(\overline{\Omega}) \cap C^2(\Omega)$ satisfies `bc u₀`, and
$u_0 \notin \ker(L[A])$ for every $A \in \mathcal{A} \setminus \{0\}$, then `A₁` and `A₂`
cannot share a classical solution `u`. -/
theorem thm_main_theorem_1b_identifiable_of_not_memEllipticKer {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 < T)
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_ne : ∃ x ∈ Ω, u₀ x ≠ 0)
    (hu₀_reg : ContinuousOn u₀ (closure Ω) ∧ ContDiffOn ℝ 2 u₀ Ω) (hu₀_bc : bc u₀)
    (hnot_ker : ∀ A ∈ auxKernelSet Ω bc, A ≠ 0 → ¬ MemEllipticKer Ω bc A u₀)
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hne : A₁ ≠ A₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u) (h₂ : IsLinearParabolicSol Ω T bc A₂ u₀ u) :
    False := by
  by_cases hrel : AuxRelated Ω bc A₁ A₂
  · rcases le_total A₂.1 A₁.1 with hle | hle
    · exact hnot_ker (A₁ - A₂) ((auxRelated_iff_sub_mem_of_le hle).mp hrel)
        (sub_ne_zero.mpr hne) (thm_main_theorem_1b_initial hΩ hT hu₀_reg hu₀_bc h₁ h₂)
    · have hmem : A₂ - A₁ ∈ auxKernelSet Ω bc :=
        (auxRelated_iff_sub_mem_of_le hle).mp hrel.symm
      exact hnot_ker (A₂ - A₁) hmem (sub_ne_zero.mpr hne.symm)
        (thm_main_theorem_1b_initial hΩ hT hu₀_reg hu₀_bc h₂ h₁)
  · exact thm_main_theorem_1a hT hrel hu₀_ne h₁ h₂

private lemma hasDerivAt_rexp_mul_ho (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
  (((hasDerivAt_id' t).const_mul r).congr_deriv (mul_one r)).exp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_sin_mul_ho (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * x)) x :=
  (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).sin.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_cos_mul_ho (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * x))) x := by
  convert (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).cos using 1; ring

/-- Concrete non-vacuity witness for `thm_main_theorem_1b_identifiable_of_not_memEllipticKer` on
the open interval $(0, \pi)$: $u_0(x) = \sin(x_0) + \sin(2 x_0)$ is regular, satisfies homogeneous
Dirichlet BCs, avoids every nonzero auxiliary kernel parameter, and generates an explicit heat
trajectory for $A_1 = (1, 0, 0)$. -/
theorem thm_main_theorem_1b_nonvacuity_witness :
    let Ω := openInterval1D Real.pi
    let bc := dirichletBC (boundary1D Real.pi)
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      lift1D (fun s ↦ Real.sin s + Real.sin (2 * s))
    let A₁ := param1D 1 0 0
    let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun x t ↦ Real.exp (-t) * Real.sin (x 0) + Real.exp (-4 * t) * Real.sin (2 * x 0)
    IsOpen Ω ∧
      (∃ x ∈ Ω, u₀ x ≠ 0) ∧
      (ContinuousOn u₀ (closure Ω) ∧ ContDiffOn ℝ 2 u₀ Ω) ∧
      bc u₀ ∧
      (∀ A ∈ auxKernelSet Ω bc, A ≠ 0 → ¬ MemEllipticKer Ω bc A u₀) ∧
      IsLinearParabolicSol Ω 1 bc A₁ u₀ u := by
  intro Ω bc u₀ A₁ u
  let φ₁ : ℝ → ℝ := Real.sin
  let φ₂ : ℝ → ℝ := fun s ↦ Real.sin (2 * s)
  let φ : ℝ → ℝ := fun s ↦ φ₁ s + φ₂ s
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := Real.contDiff_sin
  have hφ₂_cd : ContDiff ℝ 2 φ₂ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hφ_cd : ContDiff ℝ 2 φ := hφ₁_cd.add hφ₂_cd
  have hφ₁_d1 : ∀ s : ℝ, deriv φ₁ s = Real.cos s :=
    fun s ↦ (Real.hasDerivAt_sin s).deriv
  have hφ₂_d1 : ∀ s : ℝ, deriv φ₂ s = 2 * Real.cos (2 * s) :=
    fun s ↦ (hasDerivAt_sin_mul_ho 2 s).deriv
  have hφ₁_d2 : ∀ s : ℝ, iteratedDeriv 2 φ₁ s = -Real.sin s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hφ₁_d1, Real.deriv_cos]
  have hφ₂_d2 : ∀ s : ℝ, iteratedDeriv 2 φ₂ s = -4 * Real.sin (2 * s) := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hφ₂_d1]
    convert ((hasDerivAt_cos_mul_ho 2 s).const_mul 2).deriv using 1
    ring
  have hφ_d1 : ∀ s : ℝ, deriv φ s = Real.cos s + 2 * Real.cos (2 * s) := fun s ↦ by
    exact ((Real.hasDerivAt_sin s).fun_add (hasDerivAt_sin_mul_ho 2 s)).deriv
  have hφ_d2 : ∀ s : ℝ, iteratedDeriv 2 φ s = -Real.sin s - 4 * Real.sin (2 * s) := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hφ_d1]
    have hc1 := (Real.hasDerivAt_cos s).fun_add ((hasDerivAt_cos_mul_ho 2 s).const_mul 2)
    rw [hc1.deriv]; ring
  have hne_u₀ : ∃ x ∈ Ω, u₀ x ≠ 0 := by
    refine ⟨euclideanFin1EquivReal.symm (Real.pi / 2),
      by simp [Ω, half_pos Real.pi_pos, half_lt_self Real.pi_pos], ?_⟩
    simp [u₀, show 2 * (Real.pi / 2) = Real.pi by ring]
  have hreg_u₀ : ContinuousOn u₀ (closure Ω) ∧ ContDiffOn ℝ 2 u₀ Ω :=
    ⟨(contDiff_lift1D_iff.mpr hφ_cd).continuous.continuousOn, contDiffOn_lift1D hφ_cd Ω⟩
  have hbc_u₀ : bc u₀ := (dirichletBC_lift1D_iff Real.pi φ).mpr ⟨by simp [φ, φ₁, φ₂], by
    simp [φ, φ₁, φ₂, Real.sin_two_mul]⟩
  have hnot_ker : ∀ A ∈ auxKernelSet Ω bc, A ≠ 0 → ¬ MemEllipticKer Ω bc A u₀ := by
    intro A _ hAne hker
    obtain ⟨_, _, _, hode⟩ := (memEllipticKer_iff _ _ _ _).mp hker
    let d : ℝ := A.1; let b : ℝ := A.2.1 0; let c : ℝ := A.2.2
    have hcont : Continuous (SturmLiouville.advDiffOp1D d b c φ) := by
      rw [SturmLiouville.advDiffOp1D_def]
      exact ((continuous_const.mul (by
        rw [show iteratedDeriv 2 φ = fun s ↦ -Real.sin s - 4 * Real.sin (2 * s) from funext hφ_d2]
        exact Real.continuous_sin.neg.sub
          (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).add
        (continuous_const.mul (by
          rw [show deriv φ = fun s ↦ Real.cos s + 2 * Real.cos (2 * s) from funext hφ_d1]
          exact Real.continuous_cos.add
            (continuous_const.mul (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)))))).add
        (continuous_const.mul hφ_cd.continuous)
    have hode_Ioo : Set.EqOn (SturmLiouville.advDiffOp1D d b c φ) (fun _ ↦ 0)
        (Set.Ioo 0 Real.pi) := fun s hs ↦ by
      have h' := hode (euclideanFin1EquivReal.symm s) (by simpa [Ω] using hs)
      change ellipticOp A (lift1D φ) (euclideanFin1EquivReal.symm s) = 0 at h'
      rwa [lift1D_def, ellipticOp_oneDim_eq_advDiffOp1D A φ _, euclideanFin1EquivReal_symm_apply]
        at h'
    have hode_Icc : Set.EqOn (SturmLiouville.advDiffOp1D d b c φ) (fun _ ↦ 0)
        (Set.Icc 0 Real.pi) :=
      hode_Ioo.of_subset_closure hcont.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo Real.pi_pos.ne).ge
    have h0 : SturmLiouville.advDiffOp1D d b c φ 0 = 0 := hode_Icc ⟨le_rfl, Real.pi_pos.le⟩
    have hpi2 : SturmLiouville.advDiffOp1D d b c φ (Real.pi / 2) = 0 :=
      hode_Icc ⟨(half_pos Real.pi_pos).le, half_le_self Real.pi_pos.le⟩
    have hpi4 : SturmLiouville.advDiffOp1D d b c φ (Real.pi / 4) = 0 :=
      hode_Icc ⟨div_nonneg Real.pi_pos.le (by norm_num), div_le_self Real.pi_pos.le (by norm_num)⟩
    rw [SturmLiouville.advDiffOp1D_apply, hφ_d1, hφ_d2] at h0 hpi2 hpi4
    dsimp only [φ, φ₁, φ₂] at h0 hpi2 hpi4
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, sub_zero, mul_one,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, mul_neg_one] at h0 hpi2 hpi4
    have hb0 : b = 0 := by linarith
    have hcd : c = d := by linarith
    rw [hb0, hcd] at hpi4
    have hd0 : d = 0 := by linarith
    have hc0 : c = 0 := by linarith
    exact hAne (Prod.ext hd0 (Prod.ext (by ext i; fin_cases i; exact hb0) hc0))
  have hsol : IsLinearParabolicSol Ω 1 bc A₁ u₀ u := by
    rw [isLinearParabolicSol_iff]
    have hcont_u : Continuous (Function.uncurry u) := by
      have hfn : Function.uncurry u = fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          Real.exp (-q.2) * Real.sin (euclideanFin1EquivReal q.1) +
            Real.exp ((-4 : ℝ) * q.2) * Real.sin ((2 : ℝ) * euclideanFin1EquivReal q.1) := by
        funext ⟨x, t⟩
        simp [u, neg_mul]
      rw [hfn]
      exact ((Real.continuous_exp.comp continuous_snd.neg).mul
        (Real.continuous_sin.comp (euclideanFin1EquivReal.continuous.comp continuous_fst))).add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          (Real.continuous_sin.comp
            (continuous_const.mul (euclideanFin1EquivReal.continuous.comp continuous_fst))))
    have hslice_cd : ∀ t : ℝ,
        ContDiff ℝ 2 (lift1D (fun s ↦ Real.exp (-t) * φ₁ s + Real.exp (-4 * t) * φ₂ s)) :=
      fun t ↦ contDiff_lift1D_iff.mpr
        ((contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd))
    have hslice_eq : ∀ t : ℝ, (fun x : EuclideanSpace ℝ (Fin 1) ↦ u x t) =
        lift1D (fun s ↦ Real.exp (-t) * φ₁ s + Real.exp (-4 * t) * φ₂ s) :=
      fun t ↦ by ext x; simp [u, φ₁, φ₂]
    refine ⟨hcont_u.continuousOn, fun t _ ↦ ?_, fun x _ t _ ↦ ?_, fun t _ ↦ ?_,
      fun x _ ↦ ⟨by simp [u, u₀], ?_⟩⟩
    · rw [hslice_eq t]
      exact ⟨(hslice_cd t).continuous.continuousOn, (hslice_cd t).contDiffOn⟩
    · have h1 := (hasDerivAt_rexp_mul_ho (-1) t).mul_const (Real.sin (x 0))
      have h2 := (hasDerivAt_rexp_mul_ho (-4) t).mul_const (Real.sin (2 * x 0))
      have hdt : HasDerivAt (u x)
          (-1 * Real.exp (-1 * t) * Real.sin (x 0) +
            -4 * Real.exp (-4 * t) * Real.sin (2 * x 0)) t :=
        (h1.fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          simp [u])
      have hsp : ellipticOp A₁ (fun y ↦ u y t) x =
          -1 * Real.exp (-1 * t) * Real.sin (x 0) +
            -4 * Real.exp (-4 * t) * Real.sin (2 * x 0) := by
        have hcd1 : ContDiffAt ℝ 2 (Real.exp (-t) • φ₁) (x 0) :=
          (contDiff_const.mul hφ₁_cd).contDiffAt
        have hcd2 : ContDiffAt ℝ 2 (Real.exp (-4 * t) • φ₂) (x 0) :=
          (contDiff_const.mul hφ₂_cd).contDiffAt
        rw [hslice_eq t, show (fun s ↦ Real.exp (-t) * φ₁ s + Real.exp (-4 * t) * φ₂ s) =
          Real.exp (-t) • φ₁ + Real.exp (-4 * t) • φ₂ from rfl,
          ellipticOp_param1D_lift1D,
          SturmLiouville.advDiffOp1D_fun_add _ _ _ hcd1 hcd2,
          SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hφ₁_cd.contDiffAt,
          SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hφ₂_cd.contDiffAt,
          SturmLiouville.advDiffOp1D_apply, SturmLiouville.advDiffOp1D_apply,
          hφ₁_d2, hφ₂_d2]
        dsimp only [φ₁, φ₂]
        rw [show (-1 : ℝ) * t = -t by ring]
        ring
      rw [hsp]
      exact hdt
    · dsimp only [bc]
      rw [hslice_eq t, dirichletBC_lift1D_iff]
      simp [φ₁, φ₂, Real.sin_two_mul]
    · exact ((Real.continuous_exp.comp continuous_id.neg).mul continuous_const |>.add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).continuousAt.continuousWithinAt
  exact ⟨isOpen_openInterval1D Real.pi, hne_u₀, hreg_u₀, hbc_u₀, hnot_ker, hsol⟩

/-! ### Fredholm Alternative Dichotomy and Principal-Operator Eigenvalue Characterization -/

/-- Fredholm kernel dichotomy for a parameter-dependent family $L : P \to (D \to_L H)$: at every
parameter $A$ where $L(A)$ is Fredholm, either $L(A)\varphi = 0$ has only the trivial solution
$\varphi = 0$, or $L(A)$ admits a nonzero kernel element and $\ker(L(A))$ is finite-dimensional. -/
theorem prop_fredholm_alternative_ker {P D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : P → (D →L[ℝ] H)) {A : P} (hA : A ∈ {A : P | (L A).IsFredholm}) :
    (∀ φ : D, L A φ = 0 → φ = 0) ∨
      ((∃ φ : D, φ ≠ 0 ∧ L A φ = 0) ∧
        FiniteDimensional ℝ (LinearMap.ker (L A).toLinearMap)) := by
  by_cases htriv : ∀ φ : D, L A φ = 0 → φ = 0
  · exact Or.inl htriv
  · push Not at htriv
    obtain ⟨φ, hLφ, hφ_ne⟩ := htriv
    exact Or.inr ⟨⟨φ, hφ_ne, hLφ⟩, hA.finite_ker⟩

/-- Endomorphism specialization of the Fredholm kernel dichotomy on a normed space $H$: when
$L(A) : H \to_L H$ is Fredholm and has a nontrivial kernel, $0$ is an eigenvalue of $L(A)$ and the
dimension of the $0$-eigenspace equals $\dim \ker(L(A)) < \infty$. -/
theorem prop_fredholm_alternative_end {P H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : P → (H →L[ℝ] H)) {A : P} (hA : A ∈ {A : P | (L A).IsFredholm}) :
    (∀ φ : H, L A φ = 0 → φ = 0) ∨
      ((∃ φ : H, φ ≠ 0 ∧ L A φ = 0) ∧
        FiniteDimensional ℝ (LinearMap.ker (L A).toLinearMap) ∧
        Module.End.HasEigenvalue (L A).toLinearMap 0 ∧
        Module.finrank ℝ (Module.End.eigenspace (L A).toLinearMap 0) =
          Module.finrank ℝ (LinearMap.ker (L A).toLinearMap)) := by
  rcases prop_fredholm_alternative_ker L hA with htriv | ⟨⟨φ, hφ_ne, hLφ⟩, hfin⟩
  · exact Or.inl htriv
  · refine Or.inr ⟨⟨φ, hφ_ne, hLφ⟩, hfin, ?_, by rw [Module.End.eigenspace_zero]⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := φ) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.eigenspace_zero, LinearMap.mem_ker]
    exact ⟨hLφ, hφ_ne⟩

/-- Classical eigenpair predicate for the negated principal elliptic operator $-L_1[d, b]$ on
$\Omega$ subject to boundary condition `bc`: $\varphi \in C(\overline{\Omega}) \cap C^2(\Omega)$
satisfies `bc φ`, is nontrivial on $\Omega$, and satisfies
$-L_1[d, b]\varphi(x) = \lambda \varphi(x)$ on $\Omega$. -/
def IsPrincipalEllipticEigenpair {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn φ (closure Ω) ∧ ContDiffOn ℝ 2 φ Ω ∧ bc φ ∧ (∃ x ∈ Ω, φ x ≠ 0) ∧
    ∀ x ∈ Ω, -principalEllipticOp d b φ x = lam * φ x

/-- Unapplied definitional equality for `IsPrincipalEllipticEigenpair`. -/
theorem isPrincipalEllipticEigenpair_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPrincipalEllipticEigenpair Ω bc d b lam φ =
      (ContinuousOn φ (closure Ω) ∧ ContDiffOn ℝ 2 φ Ω ∧ bc φ ∧ (∃ x ∈ Ω, φ x ≠ 0) ∧
        ∀ x ∈ Ω, -principalEllipticOp d b φ x = lam * φ x) := by rfl

@[simp, grind =]
theorem isPrincipalEllipticEigenpair_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPrincipalEllipticEigenpair Ω bc d b lam φ ↔
      ContinuousOn φ (closure Ω) ∧ ContDiffOn ℝ 2 φ Ω ∧ bc φ ∧ (∃ x ∈ Ω, φ x ≠ 0) ∧
        ∀ x ∈ Ω, -principalEllipticOp d b φ x = lam * φ x := by exact Iff.rfl

/-- Classical eigenvalue predicate for $-L_1[d, b]$ on $\Omega$ under boundary condition `bc`. -/
def IsPrincipalEllipticEigenvalue {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : Prop :=
  ∃ φ, IsPrincipalEllipticEigenpair Ω bc d b lam φ

/-- Unapplied definitional equality for `IsPrincipalEllipticEigenvalue`. -/
theorem isPrincipalEllipticEigenvalue_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) :
    IsPrincipalEllipticEigenvalue Ω bc d b lam =
      (∃ φ, IsPrincipalEllipticEigenpair Ω bc d b lam φ) := by rfl

@[simp, grind =]
theorem isPrincipalEllipticEigenvalue_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) :
    IsPrincipalEllipticEigenvalue Ω bc d b lam ↔
      ∃ φ, IsPrincipalEllipticEigenpair Ω bc d b lam φ := by exact Iff.rfl

/-- Spectral characterization of the auxiliary kernel set $\mathcal{A}$: for any parameter point
$A = (d, b, c)$ with $d \ge 0$, $A \in \mathcal{A}$ holds if and only if the growth parameter $c$
is an eigenvalue of $-L_1[d, b]$ under `bc`. -/
theorem cor_auxKernelSet_iff_eigenvalue {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop)
    {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hA : A ∈ nonnegDiffDomain n) :
    A ∈ auxKernelSet Ω bc ↔ IsPrincipalEllipticEigenvalue Ω bc A.1 A.2.1 A.2.2 := by
  simp only [mem_auxKernelSet_iff, mem_nonnegDiffDomain_iff.mp hA, true_and,
    isPrincipalEllipticEigenvalue_iff, isPrincipalEllipticEigenpair_iff, memEllipticKer_iff]
  refine exists_congr fun φ ↦ ?_
  constructor
  · rintro ⟨⟨hcont, hreg, hbc, hker⟩, hne⟩
    refine ⟨hcont, hreg, hbc, hne, fun x hx ↦ ?_⟩
    have hx0 := hker x hx
    simp only [ellipticOp_apply, principalEllipticOp_apply] at hx0 ⊢
    linarith
  · rintro ⟨hcont, hreg, hbc, hne, heig⟩
    refine ⟨⟨hcont, hreg, hbc, fun x hx ↦ ?_⟩, hne⟩
    have hx0 := heig x hx
    simp only [ellipticOp_apply, principalEllipticOp_apply] at hx0 ⊢
    linarith

/-- Subset $\widetilde{\mathcal{R}}$ of Fredholm parameters in `nonnegDiffDomain n` for which
$L(A)$ is injective. -/
def fredholmTrivialSet {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A ∈ nonnegDiffDomain n | (L A).IsFredholm ∧ ∀ v : D, L A v = 0 → v = 0}

/-- Unapplied definitional equality for `fredholmTrivialSet`. -/
theorem fredholmTrivialSet_def {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)) :
    fredholmTrivialSet L =
      {A ∈ nonnegDiffDomain n | (L A).IsFredholm ∧ ∀ v : D, L A v = 0 → v = 0} := by rfl

@[simp, grind =]
theorem mem_fredholmTrivialSet_iff {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)}
    {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ fredholmTrivialSet L ↔
      A ∈ nonnegDiffDomain n ∧ (L A).IsFredholm ∧ ∀ v : D, L A v = 0 → v = 0 := by
  exact Iff.rfl

/-- Subset $\widetilde{\mathcal{A}}$ of Fredholm parameters in `nonnegDiffDomain n` for which
$L(A)$ admits a nonzero kernel vector. -/
def fredholmNontrivialSet {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A ∈ nonnegDiffDomain n | (L A).IsFredholm ∧ ∃ v : D, v ≠ 0 ∧ L A v = 0}

/-- Unapplied definitional equality for `fredholmNontrivialSet`. -/
theorem fredholmNontrivialSet_def {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)) :
    fredholmNontrivialSet L =
      {A ∈ nonnegDiffDomain n | (L A).IsFredholm ∧ ∃ v : D, v ≠ 0 ∧ L A v = 0} := by rfl

@[simp, grind =]
theorem mem_fredholmNontrivialSet_iff {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H)}
    {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ fredholmNontrivialSet L ↔
      A ∈ nonnegDiffDomain n ∧ (L A).IsFredholm ∧ ∃ v : D, v ≠ 0 ∧ L A v = 0 := by
  exact Iff.rfl

/-- Inclusion $\widetilde{\mathcal{R}} \subseteq \mathcal{R}$ whenever every classical element of
`MemEllipticKer Ω bc A` lifts to the domain $D$ of the Fredholm realization $L(A)$. -/
theorem fredholmTrivialSet_subset_identifiableAuxSet {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H))
    (emb : D → EuclideanSpace ℝ (Fin n) → ℝ) (hemb_zero : ∀ x ∈ Ω, emb 0 x = 0)
    (hlift : ∀ A, (L A).IsFredholm → ∀ ψ, MemEllipticKer Ω bc A ψ →
      ∃ v : D, L A v = 0 ∧ ∀ x ∈ Ω, emb v x = ψ x) :
    fredholmTrivialSet L ⊆ identifiableAuxSet Ω bc := by
  rintro A ⟨hA_dom, hA_fred, hA_triv⟩
  refine ⟨hA_dom, ?_⟩
  rintro ⟨_, ψ, hker, x₀, hx₀, hne⟩
  obtain ⟨v, hLv, hvψ⟩ := hlift A hA_fred ψ hker
  have hv0 : v = 0 := hA_triv v hLv
  rw [← hvψ x₀ hx₀, hv0] at hne
  exact hne (hemb_zero x₀ hx₀)

/-- Inclusion $\widetilde{\mathcal{A}} \subseteq \mathcal{A}$ whenever nonzero kernel vectors in
$D$ embed as nontrivial classical elements of `MemEllipticKer Ω bc A` on $\Omega$. -/
theorem fredholmNontrivialSet_subset_auxKernelSet {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H))
    (emb : D → EuclideanSpace ℝ (Fin n) → ℝ)
    (hemb_ker : ∀ A v, L A v = 0 → MemEllipticKer Ω bc A (emb v))
    (hemb_nontriv : ∀ v : D, v ≠ 0 → ∃ x ∈ Ω, emb v x ≠ 0) :
    fredholmNontrivialSet L ⊆ auxKernelSet Ω bc := by
  rintro A ⟨hA_dom, _, v, hv_ne, hLv⟩
  exact ⟨hA_dom, emb v, hemb_ker A v hLv, hemb_nontriv v hv_ne⟩

end Papers.arxiv_2411_17553
