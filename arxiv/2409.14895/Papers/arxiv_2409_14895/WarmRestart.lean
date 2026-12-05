module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14895.CuttingSpheres
public import Papers.arxiv_2409_14895.OuterApproximation

import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Warm Restart Outer Approximation Algorithm

Formalizes the cutting spheres outer approximation algorithm with warm restarts, its invariants,
monotonicity, well-definedness, and finite termination under constant and harmonic restart
thresholds. The Section 6.2 Lewis–Pang global error bound lives in `WarmRestartErrorBound.lean`.

## Main declarations

* `activeIterSet`, `restartSet`, `cumulativeStepSet`, `restartOuterSet`,
  `warmRestartConstraintCount`, `IsCanonicalConstraintCost`, `IsWarmRestartStep`,
  `IsWarmRestartRun`, `exists_warmRestartRun`, `example_restart_indices`:
  Algorithm 2 carriers, execution traces, well-definedness, and restart-index example.
* `IsWarmRestartRun.cumulative_inclusions`, `IsWarmRestartRun.feasibleSet_subset_outerSet`,
  `IsWarmRestartRun.quadObj_mono`, `IsWarmRestartRun.quadObj_le_optVal`,
  `IsWarmRestartRun.quadObj_jump_on_restartSet`,
  `IsWarmRestartRun.violatedSet_eq_empty_iff_mem_solutionSet`,
  `IsWarmRestartRun.constraintCount_le_mBar`, `IsWarmRestartRun.finite_termination`,
  `IsWarmRestartRun.finite_termination_harmonic`:
  Proposition  (i)–(v) and the harmonic threshold remark.
* `counterexample_prop_warmbis_constraintCount_le_mBar`, `exists_warmRestartRun_nonvacuous`:
  explicit counterexample to unguarded Proposition (v)(a) when
  `mBar < |ι| + 1`, and an unconditional non-degenerate joint-hypothesis witness with a restart
  step and finite termination.

## Source correspondence

Formalizes Section 6.1 of `CopyWeakConv.tex` (`arXiv:2409.14895v1`):
Algorithm  (, , example
L1305–1309), Proposition  (L1313–1420), and the harmonic threshold remark
(L1422–1429).

## Formalization notes

* In Proposition (v)(a) (`CopyWeakConv.tex:1251,1330-1333`), the stated
  threshold condition `0 < mBar` does not prevent a restart step from producing
  `|I(x_k)| + 1 > mBar` constraints in `O_k` when `mBar < |ι| + 1`; see
  `counterexample_prop_warmbis_constraintCount_le_mBar` and `Papers/arxiv_2409_14895/README.md`.
  Adding the sharp guard `((Fintype.card ι + 1 : ℕ) : ℝ) ≤ mBar` yields the valid bound
  `IsWarmRestartRun.constraintCount_le_mBar`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Algorithm 2: Warm Restart Definitions and Execution Traces -/

section WarmRestartDefs

variable {E : Type*}

/-- Active iteration set `L = {k ∈ ℕ | ∀ j < k, s j = false}` of Algorithm 2. -/
def activeIterSet (s : ℕ → Bool) : Set ℕ := {k : ℕ | ∀ j < k, s j = false}

theorem activeIterSet_def (s : ℕ → Bool) :
    activeIterSet s = {k : ℕ | ∀ j < k, s j = false} := by rfl

@[simp] theorem mem_activeIterSet_iff {s : ℕ → Bool} {k : ℕ} :
    k ∈ activeIterSet s ↔ ∀ j < k, s j = false := Iff.rfl

theorem zero_mem_activeIterSet (s : ℕ → Bool) : 0 ∈ activeIterSet s :=
  fun j hj ↦ False.elim (Nat.not_lt_zero j hj)

theorem activeIterSet_downward {s : ℕ → Bool} {j k : ℕ} (hk : k ∈ activeIterSet s) (hjk : j ≤ k) :
    j ∈ activeIterSet s := fun i hi ↦ hk i (lt_of_lt_of_le hi hjk)

theorem succ_mem_activeIterSet_iff {s : ℕ → Bool} {k : ℕ} :
    k + 1 ∈ activeIterSet s ↔ k ∈ activeIterSet s ∧ s k = false := by
  refine ⟨fun hk ↦ ⟨activeIterSet_downward hk (Nat.le_succ k), hk k (Nat.lt_succ_self k)⟩,
    fun ⟨hk, hsk⟩ j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact hk j hlt
  · exact hsk

/-- Restart iteration set `K = {k ∈ L \ {0} | r k ≠ r (k - 1)}` (equation ). -/
def restartSet (s : ℕ → Bool) (r : ℕ → ℕ) : Set ℕ :=
  {k ∈ activeIterSet s | k ≠ 0 ∧ r k ≠ r (k - 1)}

theorem restartSet_def (s : ℕ → Bool) (r : ℕ → ℕ) :
    restartSet s r = {k ∈ activeIterSet s | k ≠ 0 ∧ r k ≠ r (k - 1)} := by rfl

@[simp] theorem mem_restartSet_iff {s : ℕ → Bool} {r : ℕ → ℕ} {k : ℕ} :
    k ∈ restartSet s r ↔ k ∈ activeIterSet s ∧ k ≠ 0 ∧ r k ≠ r (k - 1) := Iff.rfl

/-- Cumulative outer approximation update
`O_k = O_{k-1} ∩ {y | ∀ i ∈ I(x_k), L_i(φ_k^i, x_k)(y) ≤ 0}`. -/
def cumulativeStepSet {ι : Type*} (f : ι → E → EReal) (x₀ : E) (φ₀ : ι → E → ℝ) (O₀ : Set E) :
    Set E := O₀ ∩ {y : E | ∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0}

theorem cumulativeStepSet_def {ι : Type*} (f : ι → E → EReal) (x₀ : E) (φ₀ : ι → E → ℝ)
    (O₀ : Set E) : cumulativeStepSet f x₀ φ₀ O₀ =
      O₀ ∩ {y : E | ∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0} := by rfl

@[simp] theorem mem_cumulativeStepSet_iff {ι : Type*} {f : ι → E → EReal} {x₀ : E} {φ₀ : ι → E → ℝ}
    {O₀ : Set E} {y : E} : y ∈ cumulativeStepSet f x₀ φ₀ O₀ ↔
      y ∈ O₀ ∧ ∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0 := Iff.rfl

/-- Restart outer approximation set
`O_k = {y | (∀ i ∈ I(x_k), L_i(φ_k^i, x_k)(y) ≤ 0) ∧ J(x_k) ≤ J(y)}`
(equation ). -/
def restartOuterSet [NormedAddCommGroup E] {ι : Type*} (f : ι → E → EReal) (z x₀ : E)
    (φ₀ : ι → E → ℝ) : Set E :=
  {y : E | (∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0) ∧ quadObj z x₀ ≤ quadObj z y}

theorem restartOuterSet_def [NormedAddCommGroup E] {ι : Type*} (f : ι → E → EReal) (z x₀ : E)
    (φ₀ : ι → E → ℝ) : restartOuterSet f z x₀ φ₀ =
      {y : E | (∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0) ∧
        quadObj z x₀ ≤ quadObj z y} := by rfl

@[simp] theorem mem_restartOuterSet_iff [NormedAddCommGroup E] {ι : Type*} {f : ι → E → EReal}
    {z x₀ : E} {φ₀ : ι → E → ℝ} {y : E} : y ∈ restartOuterSet f z x₀ φ₀ ↔
      (∀ i ∈ violatedSet f x₀, quadTangent (φ₀ i) (f i) x₀ y ≤ 0) ∧
        quadObj z x₀ ≤ quadObj z y := Iff.rfl

theorem isClosed_cumulativeStepSet [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {x₀ : E} {φ₀ : ι → E → ℝ} {O₀ : Set E}
    (hO₀ : IsClosed O₀) (hφ : ∀ i ∈ violatedSet f x₀, φ₀ i ∈ PhiLsc (ρ i)) :
    IsClosed (cumulativeStepSet f x₀ φ₀ O₀) := by
  rw [cumulativeStepSet_def, show {y : E | ∀ i ∈ violatedSet f x₀,
      quadTangent (φ₀ i) (f i) x₀ y ≤ 0} =
    ⋂ (i : ι) (_ : i ∈ violatedSet f x₀), {y : E | quadTangent (φ₀ i) (f i) x₀ y ≤ 0} by
      ext y; simp]
  exact hO₀.inter (isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
    isClosed_le (continuous_quadTangent_of_mem_phiLsc (hφ i hi) (f i) x₀) continuous_const)

theorem isClosed_restartOuterSet [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {z x₀ : E} {φ₀ : ι → E → ℝ}
    (hφ : ∀ i ∈ violatedSet f x₀, φ₀ i ∈ PhiLsc (ρ i)) : IsClosed (restartOuterSet f z x₀ φ₀) := by
  rw [show restartOuterSet f z x₀ φ₀ =
    (⋂ (i : ι) (_ : i ∈ violatedSet f x₀), {y : E | quadTangent (φ₀ i) (f i) x₀ y ≤ 0}) ∩
      {y : E | quadObj z x₀ ≤ quadObj z y} by ext y; simp [restartOuterSet_def]]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
    isClosed_le (continuous_quadTangent_of_mem_phiLsc (hφ i hi) (f i) x₀) continuous_const).inter
    (isClosed_le continuous_const (continuous_quadObj z))

/-- Number of quadratic constraints defining the outer approximation set `O k` (`O_{k-1}`):
`0` at `k = 0`, `|I(x_k)| + 1` after a restart step (`r (k + 1) = k + 1`), and cumulative
addition of `|I(x_k)|` otherwise. -/
def warmRestartConstraintCount {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let numViol := (violatedSet f (x k)).ncard
      if r (k + 1) = k + 1 then numViol + 1 else warmRestartConstraintCount f x r k + numViol

theorem warmRestartConstraintCount_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (r : ℕ → ℕ) (k : ℕ) : warmRestartConstraintCount f x r k = match k with
      | 0 => 0
      | m + 1 =>
          let numViol := (violatedSet f (x m)).ncard
          if r (m + 1) = m + 1 then numViol + 1
          else warmRestartConstraintCount f x r m + numViol := by cases k <;> rfl

@[simp] theorem warmRestartConstraintCount_zero {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (r : ℕ → ℕ) : warmRestartConstraintCount f x r 0 = 0 := by rw [warmRestartConstraintCount_def]

@[simp] theorem warmRestartConstraintCount_succ {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (r : ℕ → ℕ) (k : ℕ) : warmRestartConstraintCount f x r (k + 1) =
      if r (k + 1) = k + 1 then (violatedSet f (x k)).ncard + 1
      else warmRestartConstraintCount f x r k + (violatedSet f (x k)).ncard := by
  rw [warmRestartConstraintCount_def]

/-- Canonical cumulative cost predicate: at every active step `k` with violated constraints,
`m k` equals the number of constraints that `O_k` (`O (k + 1)`) would involve cumulatively. -/
def IsCanonicalConstraintCost {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ)
    (s : ℕ → Bool) (m : ℕ → ℝ) : Prop :=
  ∀ k ∈ activeIterSet s, (violatedSet f (x k)).Nonempty →
    m k = ((warmRestartConstraintCount f x r k + (violatedSet f (x k)).ncard : ℕ) : ℝ)

@[simp]
theorem isCanonicalConstraintCost_iff {ι : Type*} {f : ι → E → EReal} {x : ℕ → E} {r : ℕ → ℕ}
    {s : ℕ → Bool} {m : ℕ → ℝ} :
    IsCanonicalConstraintCost f x r s m ↔
      ∀ k ∈ activeIterSet s, (violatedSet f (x k)).Nonempty →
        m k = ((warmRestartConstraintCount f x r k + (violatedSet f (x k)).ncard : ℕ) : ℝ) :=
  Iff.rfl

/-- Single-step transition predicate of Algorithm 2 at active iteration `k`. -/
def IsWarmRestartStep [NormedAddCommGroup E] {ι : Type*}
    (f : ι → E → EReal) (z : E) (mBar : ℝ) (δ : ℕ → ℝ) (x : ℕ → E) (φ : ℕ → ι → E → ℝ)
    (O : ℕ → Set E) (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) : Prop :=
  (violatedSet f (x k) = ∅ → s k = true) ∧
  ((violatedSet f (x k)).Nonempty → m k < mBar →
    s k = false ∧ r (k + 1) = r k ∧ O (k + 1) = cumulativeStepSet f (x k) (φ k) (O k) ∧
    x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) ∧
    ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∧
  ((violatedSet f (x k)).Nonempty → mBar ≤ m k → quadObj z (x (r k)) + δ k < quadObj z (x k) →
    s k = false ∧ r (k + 1) = k + 1 ∧ O (k + 1) = restartOuterSet f z (x k) (φ k) ∧
    x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1))) ∧
  ((violatedSet f (x k)).Nonempty → mBar ≤ m k → quadObj z (x k) ≤ quadObj z (x (r k)) + δ k →
    s k = true)

@[simp]
theorem isWarmRestartStep_iff [NormedAddCommGroup E] {ι : Type*}
    {f : ι → E → EReal} {z : E} {mBar : ℝ} {δ : ℕ → ℝ} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {s : ℕ → Bool} {k : ℕ} :
    IsWarmRestartStep f z mBar δ x φ O r m s k ↔
      (violatedSet f (x k) = ∅ → s k = true) ∧
      ((violatedSet f (x k)).Nonempty → m k < mBar →
        s k = false ∧ r (k + 1) = r k ∧ O (k + 1) = cumulativeStepSet f (x k) (φ k) (O k) ∧
        x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) ∧
        ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∧
      ((violatedSet f (x k)).Nonempty → mBar ≤ m k → quadObj z (x (r k)) + δ k < quadObj z (x k) →
        s k = false ∧ r (k + 1) = k + 1 ∧ O (k + 1) = restartOuterSet f z (x k) (φ k) ∧
        x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1))) ∧
      ((violatedSet f (x k)).Nonempty → mBar ≤ m k → quadObj z (x k) ≤ quadObj z (x (r k)) + δ k →
        s k = true) := Iff.rfl

/-- Execution trace of Algorithm 2 (Cutting spheres with warm restarts, )
with cost threshold `mBar` and restart progress threshold schedule `δ : ℕ → ℝ`. The outer
approximation sequence `O : ℕ → Set E` is 1-shifted (`O 0 = Set.univ` represents `O_{-1} = ℝ^n`
and `O (k + 1)` represents `O_k`), and `s k = true` indicates stopping (`s_k = 1`). -/
def IsWarmRestartRun [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (ρ : ι → ℝ) (f : ι → E → EReal) (z : E) (mBar : ℝ) (δ : ℕ → ℝ) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (O : ℕ → Set E) (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool) : Prop :=
  x 0 = z ∧ r 0 = 0 ∧ O 0 = Set.univ ∧
  (∀ k ∈ activeIterSet s, 0 ≤ m k) ∧
  (∀ k ∈ activeIterSet s, ∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
  (∀ k ∈ activeIterSet s, IsWarmRestartStep f z mBar δ x φ O r m s k)

@[simp]
theorem isWarmRestartRun_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    {ρ : ι → ℝ} {f : ι → E → EReal} {z : E} {mBar : ℝ} {δ : ℕ → ℝ} {x : ℕ → E}
    {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {s : ℕ → Bool} :
    IsWarmRestartRun ρ f z mBar δ x φ O r m s ↔
      x 0 = z ∧ r 0 = 0 ∧ O 0 = Set.univ ∧
      (∀ k ∈ activeIterSet s, 0 ≤ m k) ∧
      (∀ k ∈ activeIterSet s, ∀ i ∈ violatedSet f (x k),
        φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
      (∀ k ∈ activeIterSet s, IsWarmRestartStep f z mBar δ x φ O r m s k) := Iff.rfl

end WarmRestartDefs

/-! ### Structural Invariants and Proposition 6.1 -/

section WarmRestartProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {z : E} {mBar : ℝ} {δ : ℕ → ℝ}
variable {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {s : ℕ → Bool}

/-- Case split on an active continuation step `k + 1 ∈ activeIterSet s`: step `k` is either a
cumulative step or a restart step. -/
theorem IsWarmRestartRun.step_cases (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {k : ℕ} (hk1 : k + 1 ∈ activeIterSet s) :
    ((violatedSet f (x k)).Nonempty ∧ m k < mBar ∧ r (k + 1) = r k ∧
      O (k + 1) = cumulativeStepSet f (x k) (φ k) (O k) ∧
      x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) ∧
      ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∨
    ((violatedSet f (x k)).Nonempty ∧ mBar ≤ m k ∧
      quadObj z (x (r k)) + δ k < quadObj z (x k) ∧ r (k + 1) = k + 1 ∧
      O (k + 1) = restartOuterSet f z (x k) (φ k) ∧
      x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1))) := by
  obtain ⟨hk, hsk⟩ := succ_mem_activeIterSet_iff.mp hk1
  have hstep := hrun.2.2.2.2.2 k hk
  have hne : (violatedSet f (x k)).Nonempty := by
    by_contra hempty
    have hs1 : s k = true := hstep.1 (Set.not_nonempty_iff_eq_empty.mp hempty)
    rw [hsk] at hs1; exact Bool.false_ne_true hs1
  by_cases hm : m k < mBar
  · obtain ⟨_, hr, hO, hxmem, hmin, hinc⟩ := hstep.2.1 hne hm
    exact Or.inl ⟨hne, hm, hr, hO, hxmem, hmin, hinc⟩
  · have hm' : mBar ≤ m k := not_lt.mp hm
    have hgt : quadObj z (x (r k)) + δ k < quadObj z (x k) := by
      by_contra hle
      have hs1 : s k = true := hstep.2.2.2 hne hm' (not_lt.mp hle)
      rw [hsk] at hs1; exact Bool.false_ne_true hs1
    obtain ⟨_, hr, hO, hxmem, hmin⟩ := hstep.2.2.1 hne hm' hgt
    exact Or.inr ⟨hne, hm', hgt, hr, hO, hxmem, hmin⟩

/-- Every active iterate `x k` belongs to `O k` and globally minimizes `quadObj z` over `O k`. -/
theorem IsWarmRestartRun.isMinOn_outerSet (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {k : ℕ} (hk : k ∈ activeIterSet s) :
    x k ∈ O k ∧ IsMinOn (quadObj z) (O k) (x k) := by
  cases k with
  | zero =>
    rw [hrun.1, hrun.2.2.1]
    refine ⟨Set.mem_univ z, fun y _ ↦ ?_⟩
    change quadObj z z ≤ quadObj z y; rw [quadObj_self]; exact quadObj_nonneg z y
  | succ j =>
    rcases hrun.step_cases hk with ⟨_, _, _, _, hxmem, hmin, _⟩ | ⟨_, _, _, _, _, hxmem, hmin⟩
    · exact ⟨hxmem, hmin⟩
    · exact ⟨hxmem, hmin⟩

/-- For every active iteration `k`, the last restart index satisfies `r k ≤ k`. -/
theorem IsWarmRestartRun.restartIdx_le (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {k : ℕ} (hk : k ∈ activeIterSet s) : r k ≤ k := by
  induction k with
  | zero => rw [hrun.2.1]
  | succ j ih =>
    have hj : j ∈ activeIterSet s := activeIterSet_downward hk (Nat.le_succ j)
    rcases hrun.step_cases hk with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
    · rw [hr]; exact Nat.le_succ_of_le (ih hj)
    · rw [hr]

/-- For every active iteration `k`, the last restart index `r k` is also active. -/
theorem IsWarmRestartRun.restartIdx_mem_activeIterSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k : ℕ} (hk : k ∈ activeIterSet s) :
    r k ∈ activeIterSet s := activeIterSet_downward hk (hrun.restartIdx_le hk)

/-- The restart-index sequence `r` is nondecreasing on active iterations. -/
theorem IsWarmRestartRun.restartIdx_mono (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {j k : ℕ} (hk : k ∈ activeIterSet s) (hjk : j ≤ k) : r j ≤ r k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hjn ih =>
    have hn : n ∈ activeIterSet s := activeIterSet_downward hk (Nat.le_succ n)
    have hstep : r n ≤ r (n + 1) := by
      rcases hrun.step_cases hk with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
      · rw [hr]
      · rw [hr]; exact Nat.le_succ_of_le (hrun.restartIdx_le hn)
    exact le_trans (ih hn) hstep

/-- An active successor iteration `k + 1` belongs to `restartSet s r` iff `r (k + 1) = k + 1`. -/
theorem IsWarmRestartRun.mem_restartSet_succ_iff (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {k : ℕ} (hk1 : k + 1 ∈ activeIterSet s) :
    k + 1 ∈ restartSet s r ↔ r (k + 1) = k + 1 := by
  have hk : k ∈ activeIterSet s := activeIterSet_downward hk1 (Nat.le_succ k)
  rw [mem_restartSet_iff, Nat.add_sub_cancel]
  refine ⟨fun ⟨_, _, hne⟩ ↦ ?_, fun hr ↦ ⟨hk1, Nat.succ_ne_zero k, ?_⟩⟩
  · rcases hrun.step_cases hk1 with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
    · exact False.elim (hne hr)
    · exact hr
  · rw [hr]; exact ne_of_gt (Nat.lt_succ_of_le (hrun.restartIdx_le hk))

/-- Every restart iteration `k ∈ restartSet s r` satisfies `r k = k`. -/
theorem IsWarmRestartRun.restartIdx_eq_self_of_mem_restartSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k : ℕ} (hk : k ∈ restartSet s r) :
    r k = k := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.2.1 with ⟨j, rfl⟩
  exact (hrun.mem_restartSet_succ_iff hk.1).mp hk

/-- Between a restart iteration `k ∈ restartSet s r` and its immediate successor, no second restart
can occur whenever `0 ≤ δ k` (since `J(x_k) = J(x_{r_k})`), and if the algorithm continues at step
`k`, that step is necessarily cumulative (`CopyWeakConv.tex:1236-1237`). -/
theorem IsWarmRestartRun.cumulative_after_restart
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k : ℕ}
    (hk : k ∈ restartSet s r) (hδ : 0 ≤ δ k) :
    k + 1 ∉ restartSet s r ∧
      (k + 1 ∈ activeIterSet s →
        m k < mBar ∧ r (k + 1) = r k ∧ O (k + 1) = cumulativeStepSet f (x k) (φ k) (O k)) := by
  have hnot_gt : ¬ quadObj z (x (r k)) + δ k < quadObj z (x k) := by
    rw [hrun.restartIdx_eq_self_of_mem_restartSet hk]; linarith
  refine ⟨fun hk1 ↦ ?_, fun hk1 ↦ ?_⟩
  · rcases hrun.step_cases hk1.1 with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, hgt, _, _, _, _⟩
    · have hne := hk1.2.2; rw [Nat.add_sub_cancel] at hne; exact hne hr
    · exact hnot_gt hgt
  · rcases hrun.step_cases hk1 with ⟨_, hm, hr, hO, _, _, _⟩ | ⟨_, _, hgt, _, _, _, _⟩
    · exact ⟨hm, hr, hO⟩
    · exact False.elim (hnot_gt hgt)

/-- Verification of the restart-index example (`CopyWeakConv.tex:1305-1309`): if
`L = {0, ..., 8}` and `K = {3, 6}`, then `r 0 = r 1 = r 2 = 0`, `r 3 = r 4 = r 5 = 3`, and
`r 6 = r 7 = r 8 = 6`. -/
theorem example_restart_indices (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hL : activeIterSet s = Set.Iic 8) (hK : restartSet s r = {3, 6}) :
    r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 ∧ r 3 = 3 ∧ r 4 = 3 ∧ r 5 = 3 ∧
      r 6 = 6 ∧ r 7 = 6 ∧ r 8 = 6 := by
  have hmemL : ∀ k ≤ 8, k ∈ activeIterSet s := fun k hk ↦ by rw [hL]; exact hk
  have hstep_eq : ∀ k, k + 1 ≤ 8 → k + 1 ∉ restartSet s r → r (k + 1) = r k := fun k hk hnot ↦ by
    rcases hrun.step_cases (hmemL (k + 1) hk) with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
    · exact hr
    · exact False.elim (hnot ((hrun.mem_restartSet_succ_iff (hmemL (k + 1) hk)).mpr hr))
  have hr0 : r 0 = 0 := hrun.2.1
  have hr1 : r 1 = 0 := by rw [hstep_eq 0 (by omega) (by rw [hK]; simp), hr0]
  have hr2 : r 2 = 0 := by rw [hstep_eq 1 (by omega) (by rw [hK]; simp), hr1]
  have hr3 : r 3 = 3 := hrun.restartIdx_eq_self_of_mem_restartSet (by rw [hK]; simp)
  have hr4 : r 4 = 3 := by rw [hstep_eq 3 (by omega) (by rw [hK]; simp), hr3]
  have hr5 : r 5 = 3 := by rw [hstep_eq 4 (by omega) (by rw [hK]; simp), hr4]
  have hr6 : r 6 = 6 := hrun.restartIdx_eq_self_of_mem_restartSet (by rw [hK]; simp)
  have hr7 : r 7 = 6 := by rw [hstep_eq 6 (by omega) (by rw [hK]; simp), hr6]
  have hr8 : r 8 = 6 := by rw [hstep_eq 7 (by omega) (by rw [hK]; simp), hr7]
  exact ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩

/-- Proposition (i): between the last restart index
`r k` and an active iteration `k`, the outer approximation sets are nested:
`O j₂ ⊆ O j₁` whenever `r k ≤ j₁ ≤ j₂ ≤ k`. -/
theorem IsWarmRestartRun.cumulative_inclusions (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {k j₁ j₂ : ℕ} (hk : k ∈ activeIterSet s) (hr : r k ≤ j₁) (h12 : j₁ ≤ j₂) (h2k : j₂ ≤ k) :
    O j₂ ⊆ O j₁ := by
  have hstep : ∀ n, r k ≤ n → n < k → O (n + 1) ⊆ O n := fun n hrn hnk ↦ by
    have hn1_mem : n + 1 ∈ activeIterSet s := activeIterSet_downward hk (Nat.succ_le_of_lt hnk)
    rcases hrun.step_cases hn1_mem with ⟨_, _, _, hO, _, _, _⟩ | ⟨_, _, _, hrn1, _, _, _⟩
    · rw [hO]; exact Set.inter_subset_left
    · have hmono : r (n + 1) ≤ r k := hrun.restartIdx_mono hk (Nat.succ_le_of_lt hnk)
      rw [hrn1] at hmono; omega
  induction j₂, h12 using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n h1n ih =>
    have hnk : n < k := Nat.lt_of_succ_le h2k
    exact (hstep n (le_trans hr h1n) hnk).trans (ih (le_of_lt hnk))

/-- Proposition (ii): for every active iteration
`k ∈ activeIterSet s`, the feasible set `feasibleSet f` is contained in `O k`. -/
theorem IsWarmRestartRun.feasibleSet_subset_outerSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k : ℕ} (hk : k ∈ activeIterSet s) :
    feasibleSet f ⊆ O k := by
  induction k with
  | zero => rw [hrun.2.2.1]; exact Set.subset_univ _
  | succ j ih =>
    have hj : j ∈ activeIterSet s := activeIterSet_downward hk (Nat.le_succ j)
    have hsub_j : feasibleSet f ⊆ O j := ih hj
    have htan : ∀ y ∈ feasibleSet f, ∀ i ∈ violatedSet f (x j),
        quadTangent (φ j i) (f i) (x j) y ≤ 0 := fun y hy i hi ↦ by
      have hle := quadTangent_le_of_mem_abstractSubdiff (hrun.2.2.2.2.1 j hj i hi) y
      exact EReal.coe_le_coe_iff.mp (by simpa using le_trans hle ((mem_feasibleSet_iff.mp hy) i))
    rcases hrun.step_cases hk with ⟨_, _, _, hO, _, _, _⟩ | ⟨_, _, _, _, hO, _, _⟩
    · intro y hy; rw [hO, mem_cumulativeStepSet_iff]; exact ⟨hsub_j hy, htan y hy⟩
    · intro y hy; rw [hO, mem_restartOuterSet_iff]
      exact ⟨htan y hy, (hrun.isMinOn_outerSet hj).2 (hsub_j hy)⟩

/-- Proposition (iii), monotonicity: the objective values `quadObj z (x k)`
are nondecreasing along active iterations. -/
theorem IsWarmRestartRun.quadObj_mono (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {j k : ℕ} (hk : k ∈ activeIterSet s) (hjk : j ≤ k) : quadObj z (x j) ≤ quadObj z (x k) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hjn ih =>
    have hn : n ∈ activeIterSet s := activeIterSet_downward hk (Nat.le_succ n)
    have hstep : quadObj z (x n) ≤ quadObj z (x (n + 1)) := by
      rcases hrun.step_cases hk with ⟨_, _, _, hO, hxmem, _, _⟩ | ⟨_, _, _, _, hO, hxmem, _⟩
      · rw [hO, mem_cumulativeStepSet_iff] at hxmem; exact (hrun.isMinOn_outerSet hn).2 hxmem.1
      · rw [hO, mem_restartOuterSet_iff] at hxmem; exact hxmem.2
    exact le_trans (ih hn) hstep

/-- Proposition (iii), upper bound: when the feasible set is nonempty, every
active iterate satisfies `quadObj z (x k) ≤ optVal f z`. -/
theorem IsWarmRestartRun.quadObj_le_optVal (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hne : (feasibleSet f).Nonempty) {k : ℕ} (hk : k ∈ activeIterSet s) :
    quadObj z (x k) ≤ optVal f z := by
  rw [optVal_def]
  refine le_csInf (hne.image (quadObj z)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hrun.isMinOn_outerSet hk).2 (hrun.feasibleSet_subset_outerSet hk hy)

/-- Proposition (iii), restart jump: for any two restart iterations
`k₁ < k₂` in `restartSet s r`, `quadObj z (x k₁) + δ (k₂ - 1) < quadObj z (x k₂)`. -/
theorem IsWarmRestartRun.quadObj_jump_on_restartSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ restartSet s r) (hk₂ : k₂ ∈ restartSet s r) (hlt : k₁ < k₂) :
    quadObj z (x k₁) + δ (k₂ - 1) < quadObj z (x k₂) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk₂.2.1 with ⟨m, rfl⟩
  rw [Nat.succ_sub_one]
  have hm : m ∈ activeIterSet s := activeIterSet_downward hk₂.1 (Nat.le_succ m)
  have hrm_ge : k₁ ≤ r m := by
    rw [← hrun.restartIdx_eq_self_of_mem_restartSet hk₁]
    exact hrun.restartIdx_mono hm (Nat.lt_succ_iff.mp hlt)
  have hobj_rm := hrun.quadObj_mono (hrun.restartIdx_mem_activeIterSet hm) hrm_ge
  have hobj_succ := hrun.quadObj_mono hk₂.1 (Nat.le_succ m)
  rcases hrun.step_cases hk₂.1 with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, hgt, _, _, _, _⟩
  · have hne := hk₂.2.2; rw [Nat.succ_sub_one] at hne; exact False.elim (hne hr)
  · linarith

/-- Proposition (iii), strict monotonicity on `restartSet s r`: whenever
`δ` is nonnegative on active steps, `k ↦ quadObj z (x k)` is strictly increasing on `K`. -/
theorem IsWarmRestartRun.quadObj_strictMono_on_restartSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hδ : ∀ k ∈ activeIterSet s, 0 ≤ δ k) :
    StrictMonoOn (fun k : ℕ ↦ quadObj z (x k)) (restartSet s r) := fun k₁ hk₁ k₂ hk₂ hlt ↦ by
  have hjump := hrun.quadObj_jump_on_restartSet hk₁ hk₂ hlt
  linarith [hδ (k₂ - 1) (activeIterSet_downward hk₂.1 (Nat.sub_le k₂ 1))]

/-- Proposition (iv): for every active iteration
`k ∈ activeIterSet s`, `violatedSet f (x k) = ∅ ↔ x k ∈ solutionSet f z`. -/
theorem IsWarmRestartRun.violatedSet_eq_empty_iff_mem_solutionSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s) {k : ℕ} (hk : k ∈ activeIterSet s) :
    violatedSet f (x k) = ∅ ↔ x k ∈ solutionSet f z := by
  rw [violatedSet_eq_empty_iff_mem_feasibleSet, mem_solutionSet_iff]
  exact ⟨fun hfeas ↦ ⟨hfeas, fun y hy ↦
    (hrun.isMinOn_outerSet hk).2 (hrun.feasibleSet_subset_outerSet hk hy)⟩, fun hsol ↦ hsol.1⟩

/-- Proposition (v)(a): under canonical constraint counting and
`(|ι| + 1 : ℝ) ≤ mBar`, the number of constraints in `O k` (`O_{k-1}`) never exceeds `mBar`. -/
theorem IsWarmRestartRun.constraintCount_le_mBar [Fintype ι]
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hcost : IsCanonicalConstraintCost f x r s m)
    (hmBar : ((Fintype.card ι + 1 : ℕ) : ℝ) ≤ mBar)
    {k : ℕ} (hk : k ∈ activeIterSet s) :
    (warmRestartConstraintCount f x r k : ℝ) ≤ mBar := by
  cases k with
  | zero =>
    rw [warmRestartConstraintCount_zero, Nat.cast_zero]
    exact le_trans (Nat.cast_nonneg _) hmBar
  | succ j =>
    have hj : j ∈ activeIterSet s := activeIterSet_downward hk (Nat.le_succ j)
    rw [warmRestartConstraintCount_succ]
    rcases hrun.step_cases hk with ⟨hne, hlt, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
    · have hne_r : r (j + 1) ≠ j + 1 := by
        rw [hr]; exact ne_of_lt (Nat.lt_succ_of_le (hrun.restartIdx_le hj))
      rw [ite_eq_right hne_r, ← hcost j hj hne]
      exact le_of_lt hlt
    · rw [ite_eq_left hr]
      have hcard : (violatedSet f (x j)).ncard ≤ Fintype.card ι := by
        have h1 := Set.ncard_le_ncard (Set.subset_univ (violatedSet f (x j))) (Set.toFinite _)
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h1
      have hle : (((violatedSet f (x j)).ncard + 1 : ℕ) : ℝ) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hcard 1
      exact le_trans hle hmBar

private lemma activeIterSet_eq_univ_of_infinite {S : Set ℕ} (hS : S ⊆ activeIterSet s)
    (hinf : S.Infinite) : activeIterSet s = Set.univ := by
  ext k
  simp only [Set.mem_univ, iff_true]
  by_contra hnot
  rw [mem_activeIterSet_iff] at hnot
  push Not at hnot
  obtain ⟨j, _, hsj⟩ := hnot
  have hsub : S ⊆ Set.Iic j := fun n hn ↦ by
    by_contra hgt; exact hsj (hS hn j (Nat.lt_of_not_ge hgt))
  exact hinf ((Set.finite_Iic j).subset hsub)

/-- If a warm restart run performs only finitely many restarts, it must terminate in finitely many
iterations (`∃ kStar ∈ activeIterSet s, s kStar = true`). -/
theorem IsWarmRestartRun.exists_stop_of_finite_restartSet
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hfin : (restartSet s r).Finite) :
    ∃ kStar ∈ activeIterSet s, s kStar = true := by
  classical
  by_contra hno
  push Not at hno
  have hall_false : ∀ k ∈ activeIterSet s, s k = false := fun k hk ↦ by
    cases hsk : s k with
    | false => rfl
    | true => exact False.elim (hno k hk hsk)
  have hall_active : ∀ k : ℕ, k ∈ activeIterSet s := fun k ↦ by
    induction k with
    | zero => exact zero_mem_activeIterSet s
    | succ j ih => exact succ_mem_activeIterSet_iff.mpr ⟨ih, hall_false j ih⟩
  obtain ⟨kBar, hkBar⟩ : ∃ kBar : ℕ, ∀ k ∈ restartSet s r, k ≤ kBar := by
    by_cases hne : (restartSet s r).Nonempty
    · exact ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne),
        fun k hk ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk)⟩
    · exact ⟨0, fun k hk ↦ False.elim (hne ⟨k, hk⟩)⟩
  have hcum : ∀ t : ℕ, m (kBar + t) < mBar ∧ m (kBar + t) + 1 ≤ m (kBar + t + 1) := fun t ↦ by
    have hnotK : kBar + t + 1 ∉ restartSet s r := fun hmem ↦ by
      have := hkBar (kBar + t + 1) hmem; omega
    rcases hrun.step_cases (hall_active (kBar + t + 1)) with
        ⟨_, hlt, _, _, _, _, hinc⟩ | ⟨_, _, _, hr, _, _, _⟩
    · have hne_next : (violatedSet f (x (kBar + t + 1))).Nonempty := by
        by_contra hempty
        have hs1 := (hrun.2.2.2.2.2 (kBar + t + 1) (hall_active _)).1
          (Set.not_nonempty_iff_eq_empty.mp hempty)
        rw [hall_false _ (hall_active _)] at hs1; exact Bool.false_ne_true hs1
      exact ⟨hlt, hinc hne_next⟩
    · exact False.elim (hnotK ((hrun.mem_restartSet_succ_iff (hall_active _)).mpr hr))
  have hgrow : ∀ t : ℕ, m kBar + (t : ℝ) ≤ m (kBar + t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ u ih =>
      have h1 := (hcum u).2; rw [← add_assoc]; push_cast; linarith
  let N : ℕ := Nat.ceil mBar
  linarith [hrun.2.2.2.1 kBar (hall_active kBar), hgrow N, (hcum N).1, Nat.le_ceil mBar]

private lemma termination_outcome_of_finite
    (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    (hne : (feasibleSet f).Nonempty) (hfin : (restartSet s r).Finite) :
    (restartSet s r).Finite ∧
      ∃ kStar ∈ activeIterSet s, s kStar = true ∧
        quadObj z (x kStar) ≤ optVal f z ∧
        (x kStar ∈ solutionSet f z ∨
          (x kStar ∉ feasibleSet f ∧ quadObj z (x kStar) ≤ optVal f z)) := by
  obtain ⟨kStar, hkStar, hsStar⟩ := hrun.exists_stop_of_finite_restartSet hfin
  have hopt : quadObj z (x kStar) ≤ optVal f z := hrun.quadObj_le_optVal hne hkStar
  refine ⟨hfin, kStar, hkStar, hsStar, hopt, ?_⟩
  by_cases hfeas : x kStar ∈ feasibleSet f
  · exact Or.inl ((hrun.violatedSet_eq_empty_iff_mem_solutionSet hkStar).mp
      (violatedSet_eq_empty_iff_mem_feasibleSet.mpr hfeas))
  · exact Or.inr ⟨hfeas, hopt⟩

/-- Proposition (v)(b)–(c): for a constant positive
threshold `δ₀ > 0` and nonempty feasible set, Algorithm 2 performs only finitely many restarts and
stops at some `kStar ∈ activeIterSet s` (`s kStar = true`), where either
`x kStar ∈ solutionSet f z` or `x kStar` is infeasible with lower bound
`quadObj z (x kStar) ≤ optVal f z`. -/
theorem IsWarmRestartRun.finite_termination
    {δ₀ : ℝ} (hrun : IsWarmRestartRun ρ f z mBar (fun _ ↦ δ₀) x φ O r m s)
    (hne : (feasibleSet f).Nonempty) (hδ₀ : 0 < δ₀) :
    (restartSet s r).Finite ∧
      ∃ kStar ∈ activeIterSet s, s kStar = true ∧
        quadObj z (x kStar) ≤ optVal f z ∧
        (x kStar ∈ solutionSet f z ∨
          (x kStar ∉ feasibleSet f ∧ quadObj z (x kStar) ≤ optVal f z)) := by
  classical
  refine termination_outcome_of_finite hrun hne ?_
  by_contra hinf
  have hinf' : (restartSet s r).Infinite := hinf
  let kSeq : ℕ → ℕ := Nat.nth (· ∈ restartSet s r)
  have hkSeq_mem : ∀ j : ℕ, kSeq j ∈ restartSet s r := fun j ↦ Nat.nth_mem_of_infinite hinf' j
  have hkSeq_strict : StrictMono kSeq := Nat.nth_strictMono hinf'
  have hstep_sum : ∀ j : ℕ, quadObj z (x (kSeq 0)) + (j : ℝ) * δ₀ ≤ quadObj z (x (kSeq j)) := by
    intro j
    induction j with
    | zero => simp
    | succ u ih =>
      have hjump := hrun.quadObj_jump_on_restartSet (hkSeq_mem u) (hkSeq_mem (u + 1))
        (hkSeq_strict (Nat.lt_add_one u))
      push_cast; linarith
  let N : ℕ := Nat.floor (optVal f z / δ₀) + 1
  have hle : quadObj z (x (kSeq 0)) + (N : ℝ) * δ₀ ≤ optVal f z :=
    le_trans (hstep_sum N) (hrun.quadObj_le_optVal hne (hkSeq_mem N).1)
  have hgt : optVal f z < (N : ℝ) * δ₀ :=
    (div_lt_iff₀ hδ₀).mp (by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _)
  linarith [quadObj_nonneg z (x (kSeq 0))]

/-! ### Remark on Harmonic Restart Thresholds (`CopyWeakConv.tex:1422-1429`) -/

private lemma harmonic_dyadic_lower_bound (n : ℕ) :
    1 + (n : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ n), (1 : ℝ) / ((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k : ℝ) + (j : ℝ) + 1) := by
      have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 ^ k)) ↦ by
        have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
        have hle : (2 ^ k : ℝ) + (j : ℝ) + 1 ≤ 2 * (2 ^ k : ℝ) := by
          have : 2 ^ k + j + 1 ≤ 2 * 2 ^ k := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by positivity) hle
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
      have hcalc : ((2 ^ k : ℕ) : ℝ) * (1 / (2 * (2 ^ k : ℝ))) = 1 / 2 := by
        push_cast; field_simp [h2k]
      linarith
    push_cast at htail ⊢; linarith

private lemma gap_le_ceil_add_one (hrun : IsWarmRestartRun ρ f z mBar δ x φ O r m s)
    {a b : ℕ} (hb : b ∈ activeIterSet s) (hab : a < b)
    (hno : ∀ t : ℕ, a < t → t < b → t ∉ restartSet s r) :
    b - a ≤ Nat.ceil mBar + 1 := by
  by_cases h1 : b ≤ a + 1
  · omega
  · have hcum : ∀ u : ℕ, a + u + 1 < b →
        m (a + u) < mBar ∧ m (a + u) + 1 ≤ m (a + u + 1) := fun u hu ↦ by
      have hmem : a + u + 1 ∈ activeIterSet s := activeIterSet_downward hb (le_of_lt hu)
      have hnotK : a + u + 1 ∉ restartSet s r := hno (a + u + 1) (by omega) hu
      rcases hrun.step_cases hmem with ⟨_, hlt, _, _, _, _, hinc⟩ | ⟨_, _, _, hr, _, _, _⟩
      · have hmem2 : a + u + 2 ∈ activeIterSet s := activeIterSet_downward hb (by omega)
        have hne_next : (violatedSet f (x (a + u + 1))).Nonempty := by
          rcases hrun.step_cases hmem2 with ⟨hne', _, _, _, _, _, _⟩ | ⟨hne', _, _, _, _, _, _⟩ <;>
            exact hne'
        exact ⟨hlt, hinc hne_next⟩
      · exact False.elim (hnotK ((hrun.mem_restartSet_succ_iff hmem).mpr hr))
    have hgrow : ∀ u : ℕ, a + u + 1 < b → m a + (u : ℝ) ≤ m (a + u) := fun u ↦ by
      induction u with
      | zero => intro _; simp
      | succ v ih =>
        intro hv
        have hprev := ih (by omega); have hstep := (hcum v (by omega)).2
        rw [← add_assoc]; push_cast; linarith
    let d : ℕ := b - a - 2
    have hd : a + d + 1 < b := by omega
    have hlt : (d : ℝ) < (Nat.ceil mBar : ℝ) := by
      linarith [hrun.2.2.2.1 a (activeIterSet_downward hb (le_of_lt hab)),
        hgrow d hd, (hcum d hd).1, Nat.le_ceil mBar]
    have hd_lt : d < Nat.ceil mBar := by exact_mod_cast hlt
    omega

/-- Remark (`CopyWeakConv.tex:1422-1429`): the finite-termination conclusion of
Proposition (v) continues to hold when the constant restart threshold `δ` is
replaced by the harmonic schedule `δ_k = δ̄ / (r_k + ε)` with `δ̄ > 0` and `ε > 0`. -/
theorem IsWarmRestartRun.finite_termination_harmonic
    {δBar ε : ℝ}
    (hrun : IsWarmRestartRun ρ f z mBar (fun k ↦ δBar / ((r k : ℝ) + ε)) x φ O r m s)
    (hne : (feasibleSet f).Nonempty) (hδBar : 0 < δBar) (hε : 0 < ε) :
    (restartSet s r).Finite ∧
      ∃ kStar ∈ activeIterSet s, s kStar = true ∧
        quadObj z (x kStar) ≤ optVal f z ∧
        (x kStar ∈ solutionSet f z ∨
          (x kStar ∉ feasibleSet f ∧ quadObj z (x kStar) ≤ optVal f z)) := by
  classical
  refine termination_outcome_of_finite hrun hne ?_
  by_contra hinf
  have hinf' : (restartSet s r).Infinite := hinf
  have hall : activeIterSet s = Set.univ :=
    activeIterSet_eq_univ_of_infinite (fun _ hk ↦ (mem_restartSet_iff.mp hk).1) hinf'
  let kSeq : ℕ → ℕ := Nat.nth (· ∈ restartSet s r)
  have hkSeq_mem : ∀ j : ℕ, kSeq j ∈ restartSet s r := fun j ↦ Nat.nth_mem_of_infinite hinf' j
  have hkSeq_strict : StrictMono kSeq := Nat.nth_strictMono hinf'
  have hno_between : ∀ j t : ℕ, kSeq j < t → t < kSeq (j + 1) → t ∉ restartSet s r :=
    fun j t hlt1 hlt2 ht ↦ by
      have hcnt_eq : kSeq (Nat.count (· ∈ restartSet s r) t) = t := Nat.nth_count ht
      have h1 := hkSeq_strict.lt_iff_lt.mp (hcnt_eq.symm ▸ hlt1)
      have h2 := hkSeq_strict.lt_iff_lt.mp (hcnt_eq.symm ▸ hlt2)
      omega
  have hno_before : ∀ t : ℕ, t < kSeq 0 → t ∉ restartSet s r := fun t hlt ht ↦ by
    have hcnt_eq : kSeq (Nat.count (· ∈ restartSet s r) t) = t := Nat.nth_count ht
    have hle := hkSeq_strict.monotone (Nat.zero_le (Nat.count (· ∈ restartSet s r) t))
    omega
  let M : ℕ := Nat.ceil mBar + 1
  have hkSeq_bound : ∀ j : ℕ, kSeq j ≤ M * (j + 1) := fun j ↦ by
    induction j with
    | zero =>
      have hgap := gap_le_ceil_add_one hrun (hkSeq_mem 0).1
        (Nat.pos_of_ne_zero (hkSeq_mem 0).2.1) (fun t _ hlt ↦ hno_before t hlt)
      have : M * (0 + 1) = Nat.ceil mBar + 1 := by simp [M]
      omega
    | succ u ih =>
      have hgap := gap_le_ceil_add_one hrun (hkSeq_mem (u + 1)).1
        (hkSeq_strict (Nat.lt_add_one u)) (hno_between u)
      have : M * (u + 1 + 1) = M * (u + 1) + M := by ring
      omega
  have hr_const : ∀ j : ℕ, r (kSeq (j + 1) - 1) = kSeq j := fun j ↦ by
    have hlt_j : kSeq j < kSeq (j + 1) := hkSeq_strict (Nat.lt_add_one j)
    suffices ∀ n : ℕ, kSeq j ≤ n → n < kSeq (j + 1) → r n = kSeq j by
      exact this (kSeq (j + 1) - 1) (by omega) (by omega)
    intro n hjn hnj1
    induction n, hjn using Nat.le_induction with
    | base => exact hrun.restartIdx_eq_self_of_mem_restartSet (hkSeq_mem j)
    | succ u hju ih =>
      have hu1_mem : u + 1 ∈ activeIterSet s := by rw [hall]; trivial
      have hnotK : u + 1 ∉ restartSet s r := hno_between j (u + 1) (by omega) hnj1
      rcases hrun.step_cases hu1_mem with ⟨_, _, hr, _, _, _, _⟩ | ⟨_, _, _, hr, _, _, _⟩
      · rw [hr, ih (by omega)]
      · exact False.elim (hnotK ((hrun.mem_restartSet_succ_iff hu1_mem).mpr hr))
  let c : ℝ := δBar / ((M : ℝ) + ε)
  have hc_pos : 0 < c := div_pos hδBar (by positivity)
  have hsum_le : ∀ N : ℕ,
      quadObj z (x (kSeq 0)) + c * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤
        quadObj z (x (kSeq N)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hjump := hrun.quadObj_jump_on_restartSet (hkSeq_mem u) (hkSeq_mem (u + 1))
        (hkSeq_strict (Nat.lt_add_one u))
      rw [hr_const u] at hjump
      have hdenom_le : (kSeq u : ℝ) + ε ≤ ((M : ℝ) + ε) * ((u : ℝ) + 1) := by
        have hk_le : (kSeq u : ℝ) ≤ (M : ℝ) * ((u : ℝ) + 1) := by exact_mod_cast hkSeq_bound u
        have hu_ge : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) u]
        nlinarith
      have hstep_le : c * (1 / ((u : ℝ) + 1)) ≤ δBar / ((kSeq u : ℝ) + ε) := by
        have heq : c * (1 / ((u : ℝ) + 1)) = δBar / (((M : ℝ) + ε) * ((u : ℝ) + 1)) := by
          dsimp only [c]; rw [mul_one_div, div_div]
        rw [heq]
        exact div_le_div_of_nonneg_left hδBar.le (by positivity) hdenom_le
      linarith
  let n₀ : ℕ := Nat.ceil (2 * (optVal f z / c)) + 1
  have hmul : c * (1 + (n₀ : ℝ) / 2) ≤ optVal f z := by
    have h1 := hsum_le (2 ^ n₀)
    have h2 := hrun.quadObj_le_optVal hne (hkSeq_mem (2 ^ n₀)).1
    have h3 := mul_le_mul_of_nonneg_left (harmonic_dyadic_lower_bound n₀) hc_pos.le
    linarith [quadObj_nonneg z (x (kSeq 0))]
  have hn0_gt : 2 * (optVal f z / c) < (n₀ : ℝ) := by
    have hceil := Nat.le_ceil (2 * (optVal f z / c)); dsimp only [n₀]; push_cast; linarith
  have hcontra := (div_lt_iff₀ hc_pos).mp (show optVal f z / c < 1 + (n₀ : ℝ) / 2 by linarith)
  linarith

end WarmRestartProperties

/-! ### Existence and Well-Definedness of Warm Restart Runs -/

section WarmRestartExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private structure WarmRestartState (E : Type*) where
  x : E
  O : Set E
  r : ℕ
  xr : E
  c : ℕ
  act : Bool

/-- Well-definedness (non-vacuity) of Algorithm 2: under properness, weak convexity, and
`HasCompactSublevelCont`, for any finite index set `ι`, bound `mBar`, and threshold schedule
`δFn : ℕ → ℕ → ℝ` (covering both constant `δ` and harmonic `δ̄ / (r_k + ε)`), there exists a warm
restart execution trace with canonical constraint cost whose active iterates remain inside
`quadObjSublevel z α`. -/
theorem exists_warmRestartRun {ι : Type*} [Finite ι] {ρ : ι → ℝ} {f : ι → E → EReal}
    {z : E} {α mBar : ℝ} (δFn : ℕ → ℕ → ℝ)
    (hprop : ∀ i : ι, IsProperEReal (f i)) (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hcomp : HasCompactSublevelCont f z α) :
    ∃ (x : ℕ → E) (φ : ℕ → ι → E → ℝ) (O : ℕ → Set E) (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool),
      IsWarmRestartRun ρ f z mBar (fun k ↦ δFn k (r k)) x φ O r m s ∧
      IsCanonicalConstraintCost f x r s m ∧
      ∀ k ∈ activeIterSet s, x k ∈ quadObjSublevel z α := by
  classical
  obtain ⟨hfeas_ne, hopt_lt, _⟩ := hasCompactSublevelCont_iff.mp hcomp
  have hsub_ne : ∀ y ∈ quadObjSublevel z α, ∀ i : ι,
      (TauCeti.subdifferential (innerₗ E) (quadTilt (ρ i / 2) (f i)) y).Nonempty := fun y hy i ↦ by
    have hconv := (hwc i).convex_epigraph_quadTilt (hprop i).ne_bot le_rfl
    have hbot : ∀ w : E, quadTilt (ρ i / 2) (f i) w ≠ ⊥ := (hprop i).quadTilt.ne_bot
    have hint : y ∈ interior {w : E | quadTilt (ρ i / 2) (f i) w ≠ ⊤} := by
      rw [show {w : E | quadTilt (ρ i / 2) (f i) w ≠ ⊤} = effDom (f i) by
        rw [← effDom_def, effDom_quadTilt]]
      exact hcomp.sublevel_subset_interior_effDom i hy
    exact TauCeti.nonempty_subdifferential_of_mem_interior hconv hbot hint
  let chooseSubgrad : E → ι → E := fun y i ↦
    if h : (TauCeti.subdifferential (innerₗ E) (quadTilt (ρ i / 2) (f i)) y).Nonempty then h.some
    else 0
  let choosePhi : E → ι → E → ℝ := fun y i ↦ quadMinorantFun (ρ i / 2) (chooseSubgrad y i) 0
  let numViol : E → ℕ := fun y ↦ (violatedSet f y).ncard
  let nextState : ℕ → WarmRestartState E → WarmRestartState E := fun k st ↦
    if !st.act then { st with act := false }
    else if (violatedSet f st.x).Nonempty then
      if ((st.c + numViol st.x : ℕ) : ℝ) < mBar then
        let Onext := cumulativeStepSet f st.x (choosePhi st.x) st.O
        if hmin : ∃ w ∈ Onext, IsMinOn (quadObj z) Onext w then
          ⟨hmin.choose, Onext, st.r, st.xr, st.c + numViol st.x, true⟩
        else ⟨st.x, Onext, st.r, st.xr, st.c + numViol st.x, true⟩
      else if quadObj z st.xr + δFn k st.r < quadObj z st.x then
        let Onext := restartOuterSet f z st.x (choosePhi st.x)
        if hmin : ∃ w ∈ Onext, IsMinOn (quadObj z) Onext w then
          ⟨hmin.choose, Onext, k + 1, hmin.choose, numViol st.x + 1, true⟩
        else ⟨st.x, Onext, k + 1, st.x, numViol st.x + 1, true⟩
      else { st with act := false }
    else { st with act := false }
  let state : ℕ → WarmRestartState E :=
    fun k ↦ Nat.rec ⟨z, Set.univ, 0, z, 0, true⟩ (fun n st ↦ nextState n st) k
  let x : ℕ → E := fun k ↦ (state k).x
  let O : ℕ → Set E := fun k ↦ (state k).O
  let r : ℕ → ℕ := fun k ↦ (state k).r
  let xr : ℕ → E := fun k ↦ (state k).xr
  let c : ℕ → ℕ := fun k ↦ (state k).c
  let act : ℕ → Bool := fun k ↦ (state k).act
  let φ : ℕ → ι → E → ℝ := fun k ↦ choosePhi (x k)
  let m : ℕ → ℝ := fun k ↦
    if (violatedSet f (x k)).Nonempty then ((c k + numViol (x k) : ℕ) : ℝ) else 0
  let s : ℕ → Bool := fun k ↦ !(act (k + 1))
  have hsub_of_mem : ∀ y ∈ quadObjSublevel z α,
      ∀ i : ι, choosePhi y i ∈ abstractSubdiff (ρ i) (f i) y := fun y hy i ↦ by
    rw [quadMinorantFun_mem_abstractSubdiff_iff le_rfl]
    dsimp only [chooseSubgrad]; split_ifs with h
    · exact h.some_mem
    · exact False.elim (h (hsub_ne y hy i))
  have hphi_lsc : ∀ y : E, ∀ i : ι, choosePhi y i ∈ PhiLsc (ρ i) := fun y i ↦
    mem_phiLsc_iff.mpr ⟨ρ i / 2, chooseSubgrad y i, 0, le_rfl, rfl⟩
  have hsub_from_min : ∀ {S : Set E} {w : E}, feasibleSet f ⊆ S → IsMinOn (quadObj z) S w →
      w ∈ quadObjSublevel z α := by
    intro S w hS hmin
    have hopt : quadObj z w ≤ optVal f z := by
      rw [optVal_def]
      refine le_csInf (hfeas_ne.image (quadObj z)) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hmin (hS hy)
    exact mem_quadObjSublevel_iff.mpr (le_of_lt (lt_of_le_of_lt hopt hopt_lt))
  have hact_false_stay : ∀ k : ℕ, act k = false → act (k + 1) = false := fun k hk ↦ by
    change (nextState k (state k)).act = false
    dsimp only [nextState]
    have hnot : (!(state k).act) = true := by simp only [act] at hk; simp [hk]
    rw [ite_eq_left hnot]
  have hact_iff : ∀ k : ℕ, act k = true ↔ k ∈ activeIterSet s := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ ↦ zero_mem_activeIterSet s, fun _ ↦ rfl⟩
    | succ j ih =>
      rw [succ_mem_activeIterSet_iff]
      refine ⟨fun hj1 ↦ ?_, fun ⟨_, hsj⟩ ↦ ?_⟩
      · have hactj : act j = true := by
          cases h : act j with
          | true => rfl
          | false => have := hact_false_stay j h; rw [hj1] at this; exact nomatch this
        exact ⟨ih.mp hactj, by simp [s, hj1]⟩
      · dsimp only [s] at hsj
        cases h : act (j + 1) with
        | true => rfl
        | false => simp [h] at hsj
  have hnext_step : ∀ k : ℕ, act k = true → IsClosed (O k) → feasibleSet f ⊆ O k →
      x k ∈ O k → IsMinOn (quadObj z) (O k) (x k) → x k ∈ quadObjSublevel z α →
      r k ≤ k → xr k = x (r k) → c k = warmRestartConstraintCount f x r k →
      IsWarmRestartStep f z mBar (fun n ↦ δFn n (r n)) x φ O r m s k ∧
      (act (k + 1) = true → IsClosed (O (k + 1)) ∧ feasibleSet f ⊆ O (k + 1) ∧
        x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) ∧
        x (k + 1) ∈ quadObjSublevel z α ∧ r (k + 1) ≤ k + 1 ∧
        xr (k + 1) = x (r (k + 1)) ∧ c (k + 1) = warmRestartConstraintCount f x r (k + 1)) := by
    intro k hactk hO_cl hA_sub _ hx_min hx_sub hr_le hxr hc_eq
    have hnot_act : ¬ (!act k) = true := by simp [hactk]
    have htan : ∀ y ∈ feasibleSet f, ∀ i ∈ violatedSet f (x k),
        quadTangent (φ k i) (f i) (x k) y ≤ 0 := fun y hy i _ ↦ by
      have hle := quadTangent_le_of_mem_abstractSubdiff (hsub_of_mem (x k) hx_sub i) y
      exact EReal.coe_le_coe_iff.mp (by simpa using le_trans hle ((mem_feasibleSet_iff.mp hy) i))
    by_cases hne : (violatedSet f (x k)).Nonempty
    · have hmk : m k = ((c k + numViol (x k) : ℕ) : ℝ) := ite_eq_left hne
      by_cases hlt : ((c k + numViol (x k) : ℕ) : ℝ) < mBar
      · let Onext := cumulativeStepSet f (x k) (φ k) (O k)
        have hOnext_cl :=
          isClosed_cumulativeStepSet (f := f) (x₀ := x k) hO_cl (fun i _ ↦ hphi_lsc (x k) i)
        have hOnext_sub : feasibleSet f ⊆ Onext := fun y hy ↦
          mem_cumulativeStepSet_iff.mpr ⟨hA_sub hy, htan y hy⟩
        have hmin_ex := exists_isMinOn_quadObj_of_isClosed z hOnext_cl (hfeas_ne.mono hOnext_sub)
        have hst_eq : state (k + 1) =
            ⟨hmin_ex.choose, Onext, r k, xr k, c k + numViol (x k), true⟩ := by
          change nextState k (state k) = _; dsimp only [nextState]
          rw [ite_eq_right hnot_act, ite_eq_left hne, ite_eq_left hlt, dite_eq_left hmin_ex]
        have hx1 : x (k + 1) = hmin_ex.choose := congrArg WarmRestartState.x hst_eq
        have hO1 : O (k + 1) = Onext := congrArg WarmRestartState.O hst_eq
        have hr1 : r (k + 1) = r k := by simpa [r] using congrArg WarmRestartState.r hst_eq
        have hxr1 : xr (k + 1) = xr k := by simpa [xr] using congrArg WarmRestartState.xr hst_eq
        have hc1 : c (k + 1) = c k + numViol (x k) := congrArg WarmRestartState.c hst_eq
        have hact1 : act (k + 1) = true := congrArg WarmRestartState.act hst_eq
        have hx1_spec : x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) := by
          rw [hx1, hO1]; exact hmin_ex.choose_spec
        refine ⟨⟨fun hempty ↦ False.elim (hne.ne_empty hempty), fun _ _ ↦
          ⟨by simp [s, hact1], hr1, hO1, hx1_spec.1, hx1_spec.2, fun hne1 ↦ by
            have hpos1 : 1 ≤ numViol (x (k + 1)) :=
              (Set.ncard_pos (Set.toFinite (violatedSet f (x (k + 1))))).mpr hne1
            rw [hmk, show m (k + 1) = ((c (k + 1) + numViol (x (k + 1)) : ℕ) : ℝ) from
              ite_eq_left hne1, hc1]
            exact_mod_cast (show c k + numViol (x k) + 1 ≤
              c k + numViol (x k) + numViol (x (k + 1)) by omega)⟩,
          fun _ hge _ ↦ False.elim (not_lt.mpr hge (hmk.symm ▸ hlt)),
          fun _ hge _ ↦ False.elim (not_lt.mpr hge (hmk.symm ▸ hlt))⟩, fun _ ↦
          ⟨hO1 ▸ hOnext_cl, hO1 ▸ hOnext_sub, hx1_spec.1, hx1_spec.2,
            hsub_from_min (hO1 ▸ hOnext_sub) hx1_spec.2, hr1 ▸ Nat.le_succ_of_le hr_le,
            by rw [hxr1, hr1, hxr], by
              rw [hc1, warmRestartConstraintCount_succ,
                ite_eq_right (show r (k + 1) ≠ k + 1 by rw [hr1]; omega), hc_eq]⟩⟩
      · by_cases hgt : quadObj z (xr k) + δFn k (r k) < quadObj z (x k)
        · let Onext := restartOuterSet f z (x k) (φ k)
          have hOnext_cl :=
            isClosed_restartOuterSet (f := f) (z := z) (x₀ := x k) (fun i _ ↦ hphi_lsc (x k) i)
          have hOnext_sub : feasibleSet f ⊆ Onext := fun y hy ↦
            mem_restartOuterSet_iff.mpr ⟨htan y hy, hx_min (hA_sub hy)⟩
          have hmin_ex := exists_isMinOn_quadObj_of_isClosed z hOnext_cl (hfeas_ne.mono hOnext_sub)
          have hst_eq : state (k + 1) =
              ⟨hmin_ex.choose, Onext, k + 1, hmin_ex.choose, numViol (x k) + 1, true⟩ := by
            change nextState k (state k) = _; dsimp only [nextState]
            rw [ite_eq_right hnot_act, ite_eq_left hne, ite_eq_right hlt, ite_eq_left hgt,
              dite_eq_left hmin_ex]
          have hx1 : x (k + 1) = hmin_ex.choose := congrArg WarmRestartState.x hst_eq
          have hO1 : O (k + 1) = Onext := congrArg WarmRestartState.O hst_eq
          have hr1 : r (k + 1) = k + 1 := congrArg WarmRestartState.r hst_eq
          have hxr1 : xr (k + 1) = hmin_ex.choose := congrArg WarmRestartState.xr hst_eq
          have hc1 : c (k + 1) = numViol (x k) + 1 := congrArg WarmRestartState.c hst_eq
          have hact1 : act (k + 1) = true := congrArg WarmRestartState.act hst_eq
          have hx1_spec : x (k + 1) ∈ O (k + 1) ∧ IsMinOn (quadObj z) (O (k + 1)) (x (k + 1)) := by
            rw [hx1, hO1]; exact hmin_ex.choose_spec
          refine ⟨⟨fun hempty ↦ False.elim (hne.ne_empty hempty),
            fun _ hlt' ↦ False.elim (hlt (hmk ▸ hlt')),
            fun _ _ _ ↦ ⟨by simp [s, hact1], hr1, hO1, hx1_spec.1, hx1_spec.2⟩,
            fun _ _ hle ↦ False.elim (not_lt.mpr hle (hxr ▸ hgt))⟩, fun _ ↦
            ⟨hO1 ▸ hOnext_cl, hO1 ▸ hOnext_sub, hx1_spec.1, hx1_spec.2,
              hsub_from_min (hO1 ▸ hOnext_sub) hx1_spec.2, by rw [hr1], by rw [hxr1, hr1, hx1],
              by rw [hc1, warmRestartConstraintCount_succ, ite_eq_left hr1]⟩⟩
        · have hact1 : act (k + 1) = false := by
            change (nextState k (state k)).act = false; dsimp only [nextState]
            rw [ite_eq_right hnot_act, ite_eq_left hne, ite_eq_right hlt, ite_eq_right hgt]
          exact ⟨⟨fun hempty ↦ False.elim (hne.ne_empty hempty),
            fun _ hlt' ↦ False.elim (hlt (hmk ▸ hlt')),
            fun _ _ hgt' ↦ False.elim (hgt (hxr.symm ▸ hgt')), fun _ _ _ ↦ by simp [s, hact1]⟩,
            fun htrue ↦ by rw [hact1] at htrue; exact nomatch htrue⟩
    · have hact1 : act (k + 1) = false := by
        change (nextState k (state k)).act = false; dsimp only [nextState]
        rw [ite_eq_right hnot_act, ite_eq_right hne]
      exact ⟨⟨fun _ ↦ by simp [s, hact1], fun hne' _ ↦ False.elim (hne hne'),
        fun hne' _ _ ↦ False.elim (hne hne'), fun hne' _ _ ↦ False.elim (hne hne')⟩,
        fun htrue ↦ by rw [hact1] at htrue; exact nomatch htrue⟩
  have hinv : ∀ k : ℕ, act k = true → IsClosed (O k) ∧ feasibleSet f ⊆ O k ∧ x k ∈ O k ∧
      IsMinOn (quadObj z) (O k) (x k) ∧ x k ∈ quadObjSublevel z α ∧ r k ≤ k ∧
      xr k = x (r k) ∧ c k = warmRestartConstraintCount f x r k := fun k ↦ by
    induction k with
    | zero =>
      exact fun _ ↦ ⟨isClosed_univ, Set.subset_univ _, Set.mem_univ z, fun y _ ↦ by
        change quadObj z z ≤ quadObj z y; rw [quadObj_self]; exact quadObj_nonneg z y,
        hcomp.center_mem_quadObjSublevel, le_rfl, rfl, rfl⟩
    | succ j ih =>
      intro hact1
      have hactj : act j = true := by
        cases h : act j with
        | true => rfl
        | false => have := hact_false_stay j h; rw [hact1] at this; exact nomatch this
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hactj
      exact (hnext_step j hactj h1 h2 h3 h4 h5 h6 h7 h8).2 hact1
  refine ⟨x, φ, O, r, m, s, ⟨rfl, rfl, rfl, fun k _ ↦ by
    dsimp only [m]; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl,
    fun k hk i _ ↦ hsub_of_mem (x k) (hinv k ((hact_iff k).mpr hk)).2.2.2.2.1 i,
    fun k hk ↦ by
      have hactk := (hact_iff k).mpr hk
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv k hactk
      exact (hnext_step k hactk h1 h2 h3 h4 h5 h6 h7 h8).1⟩,
    fun k hk hne ↦ by
      have hc_eq := (hinv k ((hact_iff k).mpr hk)).2.2.2.2.2.2.2
      simp only [m, ite_eq_left hne, hc_eq, numViol],
    fun k hk ↦ (hinv k ((hact_iff k).mpr hk)).2.2.2.2.1⟩

end WarmRestartExistence

/-! ### Counterexample for Unguarded Proposition 6.1(v)(a) and Non-Vacuity Witness -/

section WarmRestartWitnesses

private lemma warmRestart_example_core (mBar : ℝ) (hm1 : 1 < mBar) (hm3 : mBar ≤ 3) :
    ∃ (ρ : Fin 2 → ℝ) (f : Fin 2 → ℝ → EReal) (z α δ : ℝ)
      (x : ℕ → ℝ) (φ : ℕ → Fin 2 → ℝ → ℝ) (O : ℕ → Set ℝ)
      (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool),
      0 < δ ∧ violatedSet f z ≠ ∅ ∧
      (∀ i : Fin 2, 0 ≤ ρ i) ∧ (∀ i : Fin 2, IsProperEReal (f i)) ∧
      (∀ i : Fin 2, LowerSemicontinuous (f i)) ∧ (∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i)) ∧
      HasCompactSublevelCont f z α ∧
      IsWarmRestartRun ρ f z mBar (fun _ ↦ δ) x φ O r m s ∧
      IsCanonicalConstraintCost f x r s m ∧
      (2 : ℕ) ∈ activeIterSet s ∧ (2 : ℕ) ∈ restartSet s r ∧
      warmRestartConstraintCount f x r 2 = 3 ∧
      violatedSet f (x 2) = ∅ ∧ s 2 = true := by
  let ρ : Fin 2 → ℝ := ![1 / 8, 2]
  let f : Fin 2 → ℝ → EReal :=
    ![fun y ↦ ((5 - y : ℝ) : EReal), fun y ↦ ((5 * y - y ^ 2 : ℝ) : EReal)]
  let x : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 4
    | _ => 5
  let r : ℕ → ℕ := fun k ↦ match k with
    | 0 => 0
    | 1 => 0
    | _ => 2
  let s : ℕ → Bool := fun k ↦ match k with
    | 0 => false
    | 1 => false
    | _ => true
  let m : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | 1 => 3
    | _ => 0
  let φ : ℕ → Fin 2 → ℝ → ℝ := fun k ↦ match k with
    | 0 => ![quadMinorantFun (1 / 16) (-1) 0, quadMinorantFun 1 5 0]
    | _ => ![quadMinorantFun (1 / 16) (-1 / 2) 0, quadMinorantFun 1 5 0]
  let O : ℕ → Set ℝ := fun k ↦ match k with
    | 0 => Set.univ
    | 1 => cumulativeStepSet f 0 (φ 0) Set.univ
    | 2 => restartOuterSet f 0 4 (φ 1)
    | _ => Set.univ
  have hρ : ∀ i : Fin 2, 0 ≤ ρ i := Fin.forall_fin_two.mpr ⟨by norm_num [ρ], by norm_num [ρ]⟩
  have hprop : ∀ i : Fin 2, IsProperEReal (f i) := Fin.forall_fin_two.mpr
    ⟨isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
     isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩⟩
  have hlsc : ∀ i : Fin 2, LowerSemicontinuous (f i) := Fin.forall_fin_two.mpr
    ⟨(continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)).lowerSemicontinuous,
     (continuous_coe_real_ereal.comp
       ((continuous_const.mul continuous_id).sub (continuous_id.pow 2))).lowerSemicontinuous⟩
  have htilt0 : ∀ y : ℝ, quadTilt (ρ 0 / 2) (f 0) y =
    (((1 / 16 : ℝ) * y ^ 2 - y + 5 : ℝ) : EReal) :=
    fun y ↦ by
      rw [quadTilt_apply]
      simp only [ρ, f, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      rw [← EReal.coe_add]; congr 1; ring
  have htilt1 : ∀ y : ℝ, quadTilt (ρ 1 / 2) (f 1) y = ((5 * y : ℝ) : EReal) := fun y ↦ by
    rw [quadTilt_apply]
    simp only [ρ, f, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [← EReal.coe_add]; congr 1; ring
  have hwc : ∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i) := by
    rw [Fin.forall_fin_two]
    refine ⟨isWeaklyConvexEReal_iff.mpr ?_, isWeaklyConvexEReal_iff.mpr ?_⟩
    · rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
      change quadTilt (ρ 0 / 2) (f 0) y₁ ≤ (t₁ : EReal) at h₁
      change quadTilt (ρ 0 / 2) (f 0) y₂ ≤ (t₂ : EReal) at h₂
      change quadTilt (ρ 0 / 2) (f 0) (a * y₁ + b * y₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
      rw [htilt0, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      have hdiff : a * y₁ ^ 2 + b * y₂ ^ 2 - (a * y₁ + b * y₂) ^ 2 = a * b * (y₁ - y₂) ^ 2 := by
        calc a * y₁ ^ 2 + b * y₂ ^ 2 - (a * y₁ + b * y₂) ^ 2
            = (a + b) * (a * y₁ ^ 2 + b * y₂ ^ 2) - (a * y₁ + b * y₂) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (y₁ - y₂) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y₁ - y₂))]
    · rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
      change quadTilt (ρ 1 / 2) (f 1) y₁ ≤ (t₁ : EReal) at h₁
      change quadTilt (ρ 1 / 2) (f 1) y₂ ≤ (t₂ : EReal) at h₂
      change quadTilt (ρ 1 / 2) (f 1) (a * y₁ + b * y₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
      rw [htilt1, EReal.coe_le_coe_iff] at h₁ h₂ ⊢; nlinarith
  have hfeas5 : (5 : ℝ) ∈ feasibleSet f := by
    rw [mem_feasibleSet_iff, Fin.forall_fin_two]
    exact ⟨by simp only [f, Matrix.cons_val_zero]; exact EReal.coe_le_coe_iff.mpr (by norm_num),
      by simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
         exact EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  have hcomp : HasCompactSublevelCont f (0 : ℝ) 15 := by
    rw [hasCompactSublevelCont_iff]
    refine ⟨⟨5, hfeas5⟩, ?_, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    · rw [optVal_def]
      have hle : sInf (quadObj (0 : ℝ) '' feasibleSet f) ≤ quadObj (0 : ℝ) 5 :=
        csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact quadObj_nonneg 0 y⟩ ⟨5, hfeas5, rfl⟩
      have h5 : quadObj (0 : ℝ) 5 = 25 / 2 := by rw [quadObj_apply]; norm_num
      linarith
    · refine Fin.forall_fin_two.mpr ⟨⟨fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩,
        ⟨fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩⟩
      · have heq : (fun y : ℝ ↦ (f 0 y).toReal) = fun y ↦ 5 - y := by
          ext y; simp only [f, Matrix.cons_val_zero, EReal.toReal_coe]
        rw [heq]; exact (continuous_const.sub continuous_id).continuousOn
      · have heq : (fun y : ℝ ↦ (f 1 y).toReal) = fun y ↦ 5 * y - y ^ 2 := by
          ext y; simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, EReal.toReal_coe]
        rw [heq]
        exact ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).continuousOn
  have hact : ∀ k : ℕ, k ∈ activeIterSet s ↔ k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by
    rw [mem_activeIterSet_iff]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · by_contra hnot
      have h2 : 2 < k := by omega
      have hs2 := hk 2 h2
      simp only [s] at hs2; exact Bool.false_ne_true hs2.symm
    · rintro (rfl | rfl | rfl) j hj
      · omega
      · have : j = 0 := by omega
        subst this; rfl
      · interval_cases j <;> rfl
  have hviol0 : violatedSet f (0 : ℝ) = {0} := by
    ext i
    have hall : ∀ j : Fin 2, j ∈ violatedSet f (0 : ℝ) ↔ j = 0 := Fin.forall_fin_two.mpr
      ⟨by simp only [mem_violatedSet_iff, f, Matrix.cons_val_zero]
          exact iff_true_intro (EReal.coe_lt_coe_iff.mpr (by norm_num)),
       by simp only [mem_violatedSet_iff, f, Matrix.cons_val_one, Matrix.cons_val_zero,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, iff_false, not_lt]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    exact hall i
  have hviol4 : violatedSet f (4 : ℝ) = Set.univ := by
    ext i
    have hall : ∀ j : Fin 2, j ∈ violatedSet f (4 : ℝ) ↔ True := Fin.forall_fin_two.mpr
      ⟨by simp only [mem_violatedSet_iff, f, Matrix.cons_val_zero]
          exact iff_true_intro (EReal.coe_lt_coe_iff.mpr (by norm_num)),
       by simp only [mem_violatedSet_iff, f, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact iff_true_intro (EReal.coe_lt_coe_iff.mpr (by norm_num))⟩
    simpa using hall i
  have hviol5 : violatedSet f (5 : ℝ) = ∅ :=
    violatedSet_eq_empty_iff_mem_feasibleSet.mpr hfeas5
  have hncard0 : (violatedSet f (0 : ℝ)).ncard = 1 := by
    rw [hviol0, Set.ncard_singleton]
  have hncard4 : (violatedSet f (4 : ℝ)).ncard = 2 := by
    rw [hviol4, Set.ncard_univ, Nat.card_fin]
  have hinner : ∀ a b : ℝ, ⟪a, b⟫ = b * a := fun a b ↦ by simp [RCLike.inner_apply]
  have hsub : ∀ k ∈ activeIterSet s, ∀ i ∈ violatedSet f (x k),
      φ k i ∈ abstractSubdiff (ρ i) (f i) (x k) := by
    intro k hk i hi
    rcases (hact k).mp hk with rfl | rfl | rfl
    · change i ∈ violatedSet f (0 : ℝ) at hi
      rw [hviol0, Set.mem_singleton_iff] at hi; subst hi
      change quadMinorantFun (1 / 16) (-1) 0 ∈ abstractSubdiff (ρ 0) (f 0) 0
      rw [quadMinorantFun_mem_abstractSubdiff_iff (by norm_num [ρ]),
        TauCeti.mem_subdifferential_iff]
      have hqt : quadTilt (1 / 16) (f 0) = quadTilt (ρ 0 / 2) (f 0) := by
        congr 1; norm_num [ρ]
      rw [hqt]
      refine ⟨by rw [htilt0]; exact EReal.coe_ne_bot _, by rw [htilt0]; exact EReal.coe_ne_top _,
        fun y ↦ ?_⟩
      rw [htilt0, htilt0, innerₗ_apply_apply, hinner, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith
    · fin_cases i
      · change quadMinorantFun (1 / 16) (-1 / 2) 0 ∈ abstractSubdiff (ρ 0) (f 0) 4
        rw [quadMinorantFun_mem_abstractSubdiff_iff (by norm_num [ρ]),
          TauCeti.mem_subdifferential_iff]
        have hqt : quadTilt (1 / 16) (f 0) = quadTilt (ρ 0 / 2) (f 0) := by
          congr 1; norm_num [ρ]
        rw [hqt]
        refine ⟨by rw [htilt0]; exact EReal.coe_ne_bot _, by rw [htilt0]; exact EReal.coe_ne_top _,
          fun y ↦ ?_⟩
        rw [htilt0, htilt0, innerₗ_apply_apply, hinner, ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg (y - 4)]
      · change quadMinorantFun 1 5 0 ∈ abstractSubdiff (ρ 1) (f 1) 4
        rw [quadMinorantFun_mem_abstractSubdiff_iff (by norm_num [ρ]),
          TauCeti.mem_subdifferential_iff]
        have hqt : quadTilt 1 (f 1) = quadTilt (ρ 1 / 2) (f 1) := by
          congr 1; norm_num [ρ]
        rw [hqt]
        refine ⟨by rw [htilt1]; exact EReal.coe_ne_bot _, by rw [htilt1]; exact EReal.coe_ne_top _,
          fun y ↦ ?_⟩
        rw [htilt1, htilt1, innerₗ_apply_apply, hinner, ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith
    · change i ∈ violatedSet f (5 : ℝ) at hi
      rw [hviol5] at hi; exact False.elim hi
  have htan0 : ∀ y : ℝ, quadTangent (φ 0 0) (f 0) 0 y = -(1 / 16 : ℝ) * y ^ 2 - y + 5 := fun y ↦ by
    simp only [quadTangent_apply, φ, f, Matrix.cons_val_zero, quadMinorantFun_apply,
      Real.norm_eq_abs, sq_abs, hinner, EReal.toReal_coe]
    ring
  have htan10 : ∀ y : ℝ,
      quadTangent (φ 1 0) (f 0) 4 y = -(1 / 16 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * y + 4 := fun y ↦ by
    simp only [quadTangent_apply, φ, f, Matrix.cons_val_zero, quadMinorantFun_apply,
      Real.norm_eq_abs, sq_abs, hinner, EReal.toReal_coe]
    ring
  have htan11 : ∀ y : ℝ, quadTangent (φ 1 1) (f 1) 4 y = 5 * y - y ^ 2 := fun y ↦ by
    simp only [quadTangent_apply, φ, f, Matrix.cons_val_one, Matrix.cons_val_zero,
      quadMinorantFun_apply, Real.norm_eq_abs, sq_abs, hinner, EReal.toReal_coe]
    ring
  have hstep : ∀ k ∈ activeIterSet s,
      IsWarmRestartStep f (0 : ℝ) mBar (fun _ ↦ (1 : ℝ)) x φ O r m s k := by
    intro k hk
    rcases (hact k).mp hk with rfl | rfl | rfl
    · refine ⟨fun hempty ↦ False.elim (Set.singleton_ne_empty (0 : Fin 2) (hviol0 ▸ hempty)),
        fun _ _ ↦ ⟨rfl, rfl, rfl, ?_, ?_, fun _ ↦ by norm_num [m]⟩,
        fun _ hge _ ↦ False.elim (not_lt.mpr hge hm1),
        fun _ hge _ ↦ False.elim (not_lt.mpr hge hm1)⟩
      · rw [show O 1 = cumulativeStepSet f 0 (φ 0) Set.univ from rfl, mem_cumulativeStepSet_iff]
        refine ⟨Set.mem_univ _, fun i hi ↦ ?_⟩
        rw [hviol0, Set.mem_singleton_iff] at hi; subst hi
        rw [htan0]; norm_num [x]
      · intro y hy
        rw [show O 1 = cumulativeStepSet f 0 (φ 0) Set.univ from rfl,
          mem_cumulativeStepSet_iff] at hy
        have hle : quadTangent (φ 0 0) (f 0) 0 y ≤ 0 := hy.2 0 (by rw [hviol0]; rfl)
        rw [htan0] at hle
        change quadObj (0 : ℝ) 4 ≤ quadObj (0 : ℝ) y
        rw [quadObj_apply, quadObj_apply, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        rcases le_or_gt 4 y with h4 | h4
        · nlinarith
        · have hprod : 0 ≤ (y - 4) * (y + 20) := by nlinarith
          have h20 : y + 20 ≤ 0 := by nlinarith
          nlinarith
    · refine ⟨fun hempty ↦ False.elim (Set.univ_nonempty.ne_empty (hviol4 ▸ hempty)),
        fun _ hlt ↦ False.elim (not_le.mpr hlt hm3),
        fun _ _ _ ↦ ⟨rfl, rfl, rfl, ?_, ?_⟩,
        fun _ _ hle ↦ by
          change quadObj (0 : ℝ) 4 ≤ quadObj (0 : ℝ) 0 + 1 at hle
          rw [quadObj_apply, quadObj_apply] at hle; norm_num at hle⟩
      · rw [show O 2 = restartOuterSet f 0 4 (φ 1) from rfl, mem_restartOuterSet_iff]
        refine ⟨fun i _ ↦ ?_, by rw [quadObj_apply, quadObj_apply]; norm_num [x]⟩
        fin_cases i
        · change quadTangent (φ 1 0) (f 0) 4 5 ≤ 0; rw [htan10]; norm_num
        · change quadTangent (φ 1 1) (f 1) 4 5 ≤ 0; rw [htan11]; norm_num
      · intro y hy
        rw [show O 2 = restartOuterSet f 0 4 (φ 1) from rfl, mem_restartOuterSet_iff] at hy
        have h0 : quadTangent (φ 1 0) (f 0) 4 y ≤ 0 := hy.1 0 (by rw [hviol4]; trivial)
        have h1 : quadTangent (φ 1 1) (f 1) 4 y ≤ 0 := hy.1 1 (by rw [hviol4]; trivial)
        rw [htan10] at h0; rw [htan11] at h1
        change quadObj (0 : ℝ) 5 ≤ quadObj (0 : ℝ) y
        rw [quadObj_apply, quadObj_apply, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        rcases le_or_gt 5 y with h5 | h5
        · nlinarith
        · have hy0 : y ≤ 0 := by nlinarith
          nlinarith
    · refine ⟨fun _ ↦ rfl,
        fun hne _ ↦ False.elim (hne.ne_empty hviol5),
        fun hne _ _ ↦ False.elim (hne.ne_empty hviol5),
        fun hne _ _ ↦ False.elim (hne.ne_empty hviol5)⟩
  have hcnt1 : warmRestartConstraintCount f x r 1 = 1 := by
    rw [warmRestartConstraintCount_succ]
    simp [r, x, hncard0]
  have hcnt2 : warmRestartConstraintCount f x r 2 = 3 := by
    rw [warmRestartConstraintCount_succ]
    simp [r, x, hncard4]
  have hcost : IsCanonicalConstraintCost f x r s m := by
    intro k hk hne
    rcases (hact k).mp hk with rfl | rfl | rfl
    · simp [m, x, hncard0]
    · rw [hcnt1]; simp [m, x, hncard4]
    · exact False.elim (hne.ne_empty hviol5)
  have hrun : IsWarmRestartRun ρ f (0 : ℝ) mBar (fun _ ↦ (1 : ℝ)) x φ O r m s :=
    ⟨rfl, rfl, rfl, fun k hk ↦ by
      rcases (hact k).mp hk with rfl | rfl | rfl <;> norm_num [m], hsub, hstep⟩
  have h2_act : (2 : ℕ) ∈ activeIterSet s := (hact 2).mpr (Or.inr (Or.inr rfl))
  have h2_rest : (2 : ℕ) ∈ restartSet s r := ⟨h2_act, by decide, by decide⟩
  exact ⟨ρ, f, 0, 15, 1, x, φ, O, r, m, s, by norm_num,
    by rw [hviol0]; exact Set.singleton_ne_empty 0,
    hρ, hprop, hlsc, hwc, hcomp, hrun, hcost, h2_act, h2_rest, hcnt2, hviol5, rfl⟩

/-- Explicit counterexample to unguarded Proposition (v)(a)
(`CopyWeakConv.tex:1251,1330-1333`): with `E = ℝ`, `ι = Fin 2`, `z = 0`, `δ = 1`, integer
threshold `mBar = 2` (`0 < mBar < |ι| + 1`), `ρ = ![1/8, 2]`, `f₀(y) = 5 - y`, and
`f₁(y) = 5y - y²`, all standing hypotheses, Algorithm 2 invariants, and canonical constraint
counting hold, yet the restart iteration `k = 2 ∈ restartSet s r` has
`warmRestartConstraintCount f x r 2 = 3 > 2 = mBar`. -/
theorem counterexample_prop_warmbis_constraintCount_le_mBar :
    ∃ (ρ : Fin 2 → ℝ) (f : Fin 2 → ℝ → EReal) (z α mBar δ : ℝ)
      (x : ℕ → ℝ) (φ : ℕ → Fin 2 → ℝ → ℝ) (O : ℕ → Set ℝ)
      (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ),
      0 < δ ∧ 0 < mBar ∧ (∃ n : ℕ, (n : ℝ) = mBar) ∧ violatedSet f z ≠ ∅ ∧
      (∀ i : Fin 2, 0 ≤ ρ i) ∧ (∀ i : Fin 2, IsProperEReal (f i)) ∧
      (∀ i : Fin 2, LowerSemicontinuous (f i)) ∧ (∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i)) ∧
      HasCompactSublevelCont f z α ∧
      IsWarmRestartRun ρ f z mBar (fun _ ↦ δ) x φ O r m s ∧
      IsCanonicalConstraintCost f x r s m ∧
      k ∈ activeIterSet s ∧ k ∈ restartSet s r ∧
      mBar < (warmRestartConstraintCount f x r k : ℝ) := by
  obtain ⟨ρ, f, z, α, δ, x, φ, O, r, m, s, hδ, hviolz, hρ, hprop, hlsc, hwc, hcomp, hrun,
    hcost, h2_act, h2_rest, hcnt2, _, _⟩ :=
    warmRestart_example_core 2 (by norm_num) (by norm_num)
  exact ⟨ρ, f, z, α, 2, δ, x, φ, O, r, m, s, 2, hδ, by norm_num, ⟨2, by norm_num⟩, hviolz,
    hρ, hprop, hlsc, hwc, hcomp, hrun, hcost, h2_act, h2_rest, by rw [hcnt2]; norm_num⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Algorithm 2 and Proposition
: on `E = ℝ` with `ι = Fin 2`, `z = 0`, `δ = 1`, and `mBar = 3`
(`(|ι| + 1 : ℝ) ≤ mBar`), all standing assumptions, `HasCompactSublevelCont`, `IsWarmRestartRun`,
and `IsCanonicalConstraintCost` hold simultaneously on an infeasible starting point
(`violatedSet f z ≠ ∅`), the run executes an actual restart step (`2 ∈ restartSet s r`), and it
terminates finitely at a feasible optimal iterate (`violatedSet f (x 2) = ∅`). -/
theorem exists_warmRestartRun_nonvacuous :
    ∃ (ρ : Fin 2 → ℝ) (f : Fin 2 → ℝ → EReal) (z α mBar δ : ℝ)
      (x : ℕ → ℝ) (φ : ℕ → Fin 2 → ℝ → ℝ) (O : ℕ → Set ℝ)
      (r : ℕ → ℕ) (m : ℕ → ℝ) (s : ℕ → Bool),
      violatedSet f z ≠ ∅ ∧ 0 < δ ∧ ((Fintype.card (Fin 2) + 1 : ℕ) : ℝ) ≤ mBar ∧
      (∀ i : Fin 2, 0 ≤ ρ i) ∧ (∀ i : Fin 2, IsProperEReal (f i)) ∧
      (∀ i : Fin 2, LowerSemicontinuous (f i)) ∧ (∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i)) ∧
      HasCompactSublevelCont f z α ∧
      IsWarmRestartRun ρ f z mBar (fun _ ↦ δ) x φ O r m s ∧
      IsCanonicalConstraintCost f x r s m ∧
      (∃ k : ℕ, k ∈ restartSet s r) ∧
      (∃ k : ℕ, k ∈ activeIterSet s ∧ violatedSet f (x k) = ∅ ∧ s k = true) := by
  obtain ⟨ρ, f, z, α, δ, x, φ, O, r, m, s, hδ, hviolz, hρ, hprop, hlsc, hwc, hcomp, hrun,
    hcost, h2_act, h2_rest, _, hviol2, hs2⟩ :=
    warmRestart_example_core 3 (by norm_num) (by norm_num)
  exact ⟨ρ, f, z, α, 3, δ, x, φ, O, r, m, s, hviolz, hδ, by norm_num,
    hρ, hprop, hlsc, hwc, hcomp, hrun, hcost, ⟨2, h2_rest⟩, ⟨2, h2_act, hviol2, hs2⟩⟩

end WarmRestartWitnesses

end Papers.arxiv_2409_14895
