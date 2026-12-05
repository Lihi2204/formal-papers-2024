module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import Papers.arxiv_2403_09922.ParetoCriticality
public import Papers.arxiv_2403_09922.ProximalSubproblem
public import Papers.arxiv_2403_09922.Pseudoconvexity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2403_09922.DistanceSubdifferential
import Papers.arxiv_2403_09922.FritzJohnOptimality
import Papers.arxiv_2403_09922.SubdifferentialCalculus

/-!
# Refined Vectorial Proximal Point Algorithm and Stepwise KKT Conditions

Formalization of the refined vectorial proximal point algorithm (PPA), its sequence existence
theorems, the stepwise Mordukhovich KKT optimality system (Proposition 3, `\label{meanprop}`,
`\label{condotim}`), the fixed-point and zero-multiplier stopping criteria (Corollaries 1 & 2,
`\label{coro:002}`), and finite-termination remarks (Remark 3) for G. C. Bento, J. X. Cruz Neto,
J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for
Nonconvex Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 3 (`main.tex` lines 357–469).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Algorithm sequence predicates**: `IsUnstoppedProximalSeq`, `IsProximalAlgorithmSeq`,
  `IsProximalAlgorithmSeq.isUnstoppedProximalSeq_of_forall_not_critical`,
  `IsProximalAlgorithmSeq.eventually_const_of_isMordukhovichParetoCritical`,
  `IsProximalAlgorithmSeq.forall_succ_ne_of_forall_not_critical`.
- **Algorithm sequence existence (Proposition 2, `main.tex` line 377)**:
  `exists_isProximalAlgorithmSeq_of_finiteDimensional`,
  `exists_isProximalAlgorithmSeq_of_quasiconvex`,
  `IsMordukhovichPseudoconvexVec.exists_isProximalAlgorithmSeq`.
- **Stepwise Mordukhovich KKT conditions (Proposition 3, `\label{meanprop}`, `\label{condotim}`)**:
  `exists_proximal_kkt_multipliers`, `IsUnstoppedProximalSeq.exists_kkt_multipliers`,
  `IsProximalAlgorithmSeq.exists_kkt_multipliers`,
  `exists_proximal_kkt_single_subgrad_of_convex`.
- **Stopping corollaries (Corollaries 1 & 2, `\label{coro:002}`, Remark 3)**:
  `isMordukhovichParetoCritical_of_proximal_eq`,
  `IsUnstoppedProximalSeq.isMordukhovichParetoCritical_of_succ_eq`,
  `isMordukhovichParetoCritical_of_proximal_alpha_eq_zero`,
  `IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_eventually_const`.

## Source correspondence

- `main.tex` lines 364–374 (Algorithm — refined vectorial PPA):
  `IsProximalAlgorithmSeq`, `IsUnstoppedProximalSeq`,
  `IsProximalAlgorithmSeq.isUnstoppedProximalSeq_of_forall_not_critical`.
- `main.tex` lines 377–390 (Proposition 2):
  `exists_isProximalAlgorithmSeq_of_finiteDimensional`,
  `exists_isProximalAlgorithmSeq_of_quasiconvex`,
  `IsMordukhovichPseudoconvexVec.exists_isProximalAlgorithmSeq`.
- `main.tex` lines 394–428 (`\label{meanprop}`, `\label{condotim}`, Proposition 3):
  `exists_proximal_kkt_multipliers`, `IsUnstoppedProximalSeq.exists_kkt_multipliers`,
  `IsProximalAlgorithmSeq.exists_kkt_multipliers`,
  `exists_proximal_kkt_single_subgrad_of_convex`.
- `main.tex` lines 432–468 (`\label{coro:002}`, Corollaries 1 & 2, Remark 3):
  `isMordukhovichParetoCritical_of_proximal_eq`,
  `IsUnstoppedProximalSeq.isMordukhovichParetoCritical_of_succ_eq`,
  `isMordukhovichParetoCritical_of_proximal_alpha_eq_zero`,
  `IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_eventually_const`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Refined vectorial proximal point algorithm predicates -/

section AlgorithmDefs

/-- An unstopped vectorial proximal sequence `x : ℕ → H` satisfies `x 0 ∈ Ω` and
`IsWeaklyEfficient (improveSet Ω F (x k)) (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))`
for every `k : ℕ`. -/
def IsUnstoppedProximalSeq {H ι : Type*} [SeminormedAddCommGroup H]
    (Ω : Set H) (F : H → ι → ℝ) (lam : ℕ → ℝ) (eps : ℕ → ι → ℝ) (x : ℕ → H) : Prop :=
  x 0 ∈ Ω ∧ ∀ k : ℕ,
    IsWeaklyEfficient (improveSet Ω F (x k)) (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))

theorem isUnstoppedProximalSeq_def {H ι : Type*} [SeminormedAddCommGroup H]
    (Ω : Set H) (F : H → ι → ℝ) (lam : ℕ → ℝ) (eps : ℕ → ι → ℝ) (x : ℕ → H) :
    IsUnstoppedProximalSeq Ω F lam eps x = (x 0 ∈ Ω ∧ ∀ k : ℕ,
      IsWeaklyEfficient (improveSet Ω F (x k))
        (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))) := rfl

@[simp, grind =]
theorem isUnstoppedProximalSeq_iff {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H} :
    IsUnstoppedProximalSeq Ω F lam eps x ↔ x 0 ∈ Ω ∧ ∀ k : ℕ,
      IsWeaklyEfficient (improveSet Ω F (x k))
        (proximalObj F (x k) (lam k) (eps k)) (x (k + 1)) := Iff.rfl

/-- Initial feasibility for `IsUnstoppedProximalSeq`. -/
theorem IsUnstoppedProximalSeq.mem_zero {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) : x 0 ∈ Ω := hx.1

/-- Stepwise weak Pareto efficiency for `IsUnstoppedProximalSeq`. -/
theorem IsUnstoppedProximalSeq.step {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) (k : ℕ) :
    IsWeaklyEfficient (improveSet Ω F (x k)) (proximalObj F (x k) (lam k) (eps k)) (x (k + 1)) :=
  hx.2 k

/-- Stepwise improvement-set membership `x (k + 1) ∈ improveSet Ω F (x k)`. -/
theorem IsUnstoppedProximalSeq.mem_improveSet_succ {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) (k : ℕ) :
    x (k + 1) ∈ improveSet Ω F (x k) :=
  (hx.step k).mem

/-- Feasibility `x k ∈ Ω` for all `k : ℕ`. -/
theorem IsUnstoppedProximalSeq.mem {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) : ∀ k : ℕ, x k ∈ Ω
  | 0 => hx.1
  | k + 1 => (hx.mem_improveSet_succ k).1

/-- Coordinatewise monotonicity `Antitone (fun k ↦ F (x k))` along `IsUnstoppedProximalSeq`. -/
theorem IsUnstoppedProximalSeq.antitone_obj {H ι : Type*} [SeminormedAddCommGroup H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) : Antitone (fun k ↦ F (x k)) :=
  antitone_nat_of_succ_le fun k ↦ (hx.mem_improveSet_succ k).2

/-- **Refined vectorial proximal point algorithm** (`main.tex` lines 364–374): starting from
`x 0 ∈ Ω`, at each step `k`, if `x k` is Mordukhovich Pareto critical for `F` on `Ω` then
`x (k + 1) = x k` (stopping rule), and otherwise `x (k + 1)` is weakly Pareto efficient for
`proximalObj F (x k) (lam k) (eps k)` on `improveSet Ω F (x k)` (iterative step). -/
def IsProximalAlgorithmSeq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω : Set H) (F : H → ι → ℝ) (lam : ℕ → ℝ) (eps : ℕ → ι → ℝ) (x : ℕ → H) : Prop :=
  x 0 ∈ Ω ∧ ∀ k : ℕ,
    (IsMordukhovichParetoCritical Ω F (x k) ∧ x (k + 1) = x k) ∨
    (¬ IsMordukhovichParetoCritical Ω F (x k) ∧
      IsWeaklyEfficient (improveSet Ω F (x k))
        (proximalObj F (x k) (lam k) (eps k)) (x (k + 1)))

theorem isProximalAlgorithmSeq_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω : Set H) (F : H → ι → ℝ) (lam : ℕ → ℝ) (eps : ℕ → ι → ℝ) (x : ℕ → H) :
    IsProximalAlgorithmSeq Ω F lam eps x = (x 0 ∈ Ω ∧ ∀ k : ℕ,
      (IsMordukhovichParetoCritical Ω F (x k) ∧ x (k + 1) = x k) ∨
      (¬ IsMordukhovichParetoCritical Ω F (x k) ∧
        IsWeaklyEfficient (improveSet Ω F (x k))
          (proximalObj F (x k) (lam k) (eps k)) (x (k + 1)))) := rfl

@[simp, grind =]
theorem isProximalAlgorithmSeq_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H} :
    IsProximalAlgorithmSeq Ω F lam eps x ↔ x 0 ∈ Ω ∧ ∀ k : ℕ,
      (IsMordukhovichParetoCritical Ω F (x k) ∧ x (k + 1) = x k) ∨
      (¬ IsMordukhovichParetoCritical Ω F (x k) ∧
        IsWeaklyEfficient (improveSet Ω F (x k))
          (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))) := Iff.rfl

/-- Initial feasibility for `IsProximalAlgorithmSeq`. -/
theorem IsProximalAlgorithmSeq.mem_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x) : x 0 ∈ Ω := hx.1

/-- Stepwise transition of `IsProximalAlgorithmSeq`. -/
theorem IsProximalAlgorithmSeq.step {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x) (k : ℕ) :
    (IsMordukhovichParetoCritical Ω F (x k) ∧ x (k + 1) = x k) ∨
    (¬ IsMordukhovichParetoCritical Ω F (x k) ∧
      IsWeaklyEfficient (improveSet Ω F (x k))
        (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))) := hx.2 k

/-- Feasibility `x k ∈ Ω` for all `k : ℕ`. -/
theorem IsProximalAlgorithmSeq.mem {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x) : ∀ k : ℕ, x k ∈ Ω
  | 0 => hx.1
  | k + 1 => by
    rcases hx.2 k with ⟨_, heq⟩ | ⟨_, hW⟩
    · rw [heq]; exact hx.mem k
    · exact hW.mem.1

/-- Whenever no iterate `x k` is Mordukhovich Pareto critical, `IsProximalAlgorithmSeq` never
triggers the stopping rule and hence satisfies `IsUnstoppedProximalSeq`. -/
theorem IsProximalAlgorithmSeq.isUnstoppedProximalSeq_of_forall_not_critical {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ}
    {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    (hnot : ∀ k, ¬ IsMordukhovichParetoCritical Ω F (x k)) :
    IsUnstoppedProximalSeq Ω F lam eps x := by
  refine ⟨hx.1, fun k ↦ ?_⟩
  rcases hx.2 k with ⟨hcrit, _⟩ | ⟨_, hW⟩
  · exact (hnot k hcrit).elim
  · exact hW

/-- Stepwise improvement-set membership `x (k + 1) ∈ improveSet Ω F (x k)`. -/
theorem IsProximalAlgorithmSeq.mem_improveSet_succ {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x) (k : ℕ) :
    x (k + 1) ∈ improveSet Ω F (x k) := by
  rcases hx.2 k with ⟨_, heq⟩ | ⟨_, hW⟩
  · rw [heq]; exact self_mem_improveSet F (hx.mem k)
  · exact hW.mem

/-- Objective monotonicity `Antitone (fun k ↦ F (x k))` along `IsProximalAlgorithmSeq`. -/
theorem IsProximalAlgorithmSeq.antitone_obj {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x) : Antitone (fun k ↦ F (x k)) :=
  antitone_nat_of_succ_le fun k ↦ (hx.mem_improveSet_succ k).2

/-- Once the algorithm reaches a Mordukhovich Pareto critical iterate `x k₀`, the stopping rule
fixes `x (k₀ + p) = x k₀` for all `p : ℕ` (`main.tex` line 368). -/
theorem IsProximalAlgorithmSeq.eventually_const_of_isMordukhovichParetoCritical {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ}
    {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    {k₀ : ℕ} (hcrit : IsMordukhovichParetoCritical Ω F (x k₀)) :
    ∀ p : ℕ, x (k₀ + p) = x k₀
  | 0 => rfl
  | p + 1 => by
    have ih := hx.eventually_const_of_isMordukhovichParetoCritical hcrit p
    have hcrit_p : IsMordukhovichParetoCritical Ω F (x (k₀ + p)) := ih ▸ hcrit
    rcases hx.2 (k₀ + p) with ⟨_, heq⟩ | ⟨hnot, _⟩
    · rw [← Nat.add_assoc, heq, ih]
    · exact (hnot hcrit_p).elim

/-- If `x (k + 1) ≠ x k` in `IsProximalAlgorithmSeq`, then `x k` is not Mordukhovich Pareto
critical. -/
theorem IsProximalAlgorithmSeq.not_isMordukhovichParetoCritical_of_succ_ne {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Set H} {F : H → ι → ℝ}
    {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H} (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    {k : ℕ} (hne : x (k + 1) ≠ x k) : ¬ IsMordukhovichParetoCritical Ω F (x k) := fun hcrit ↦
  hne (by simpa only [Nat.add_zero] using
    hx.eventually_const_of_isMordukhovichParetoCritical hcrit 1)

end AlgorithmDefs

/-! ### 2. Sequence existence for the refined vectorial PPA (Proposition 2) -/

section SequenceExistence

/-- **Finite-dimensional existence of `IsProximalAlgorithmSeq`** (Proposition 2, `main.tex` line
377): on `[FiniteDimensional ℝ H]` with `[Nonempty ι]`, if `Ω` is closed, `x0 ∈ Ω`, each coordinate
`F · i` is lower semicontinuous and bounded below on `improveSet Ω F x0`, `0 < lam k`, and
`0 < eps k i`, then there exists an algorithm trajectory `x : ℕ → H` starting at `x0`. -/
theorem exists_isProximalAlgorithmSeq_of_finiteDimensional {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x0 : H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hΩ : IsClosed Ω) (hx0 : x0 ∈ Ω) (hF_lsc : ∀ i, LowerSemicontinuous (fun x ↦ F x i))
    (hB : ∃ B : ℝ, ∀ x ∈ improveSet Ω F x0, ∀ i, B ≤ F x i)
    (hlam : ∀ k, 0 < lam k) (heps : ∀ k i, 0 < eps k i) :
    ∃ x : ℕ → H, x 0 = x0 ∧ IsProximalAlgorithmSeq Ω F lam eps x := by
  classical
  obtain ⟨B, hB⟩ := hB
  have hstep : ∀ (k : ℕ) (p : {z : H // z ∈ improveSet Ω F x0}),
      {z : H // z ∈ improveSet Ω F x0 ∧
        ((IsMordukhovichParetoCritical Ω F p.1 ∧ z = p.1) ∨
          (¬ IsMordukhovichParetoCritical Ω F p.1 ∧
            IsWeaklyEfficient (improveSet Ω F p.1)
              (proximalObj F p.1 (lam k) (eps k)) z))} := fun k p ↦ by
    by_cases hcrit : IsMordukhovichParetoCritical Ω F p.1
    · exact ⟨p.1, p.2, Or.inl ⟨hcrit, rfl⟩⟩
    · have hex := exists_isWeaklyEfficient_proximalObj_of_finiteDimensional hΩ p.2.1 hF_lsc
        (hlam k) ⟨Classical.arbitrary ι,
          ⟨B, fun z hz ↦ hB z (improveSet_anti_of_mem p.2 hz) _⟩, heps k _⟩
      exact ⟨Classical.choose hex,
        improveSet_anti_of_mem p.2 (Classical.choose_spec hex).mem,
        Or.inr ⟨hcrit, Classical.choose_spec hex⟩⟩
  let seq : ℕ → {z : H // z ∈ improveSet Ω F x0} :=
    Nat.rec ⟨x0, self_mem_improveSet F hx0⟩ fun k prev ↦
      ⟨(hstep k prev).1, (hstep k prev).2.1⟩
  refine ⟨fun k ↦ (seq k).1, rfl, hx0, fun k ↦ ?_⟩
  exact (hstep k (seq k)).2.2

/-- **Hilbert quasiconvex existence of `IsProximalAlgorithmSeq`** (Proposition 2 on complete real
inner product spaces, `main.tex` line 377): if `Ω` is closed and convex, `x0 ∈ Ω`, `[Nonempty ι]`,
each `F · i` is lower semicontinuous, quasiconvex, and nonnegative on `Ω`, `0 < lam k`, and
`0 < eps k i`, then there exists an algorithm trajectory `x : ℕ → H` starting at `x0`. -/
theorem exists_isProximalAlgorithmSeq_of_quasiconvex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x0 : H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hx0 : x0 ∈ Ω)
    (hF_lsc : ∀ i, LowerSemicontinuous (fun x ↦ F x i))
    (hF_qc : ∀ i c, Convex ℝ {x : H | F x i ≤ c})
    (hF_nonneg : ∀ x ∈ Ω, ∀ i, 0 ≤ F x i)
    (hlam : ∀ k, 0 < lam k) (heps : ∀ k i, 0 < eps k i) :
    ∃ x : ℕ → H, x 0 = x0 ∧ IsProximalAlgorithmSeq Ω F lam eps x := by
  classical
  have hstep : ∀ (k : ℕ) (p : {z : H // z ∈ Ω}),
      {z : H // z ∈ Ω ∧
        ((IsMordukhovichParetoCritical Ω F p.1 ∧ z = p.1) ∨
          (¬ IsMordukhovichParetoCritical Ω F p.1 ∧
            IsWeaklyEfficient (improveSet Ω F p.1)
              (proximalObj F p.1 (lam k) (eps k)) z))} := fun k p ↦ by
    by_cases hcrit : IsMordukhovichParetoCritical Ω F p.1
    · exact ⟨p.1, p.2, Or.inl ⟨hcrit, rfl⟩⟩
    · have hex := exists_isWeaklyEfficient_proximalObj_of_quasiconvex hΩ_closed hΩ_conv p.2
        hF_lsc hF_qc hF_nonneg (hlam k) (heps k)
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).mem.1,
        Or.inr ⟨hcrit, Classical.choose_spec hex⟩⟩
  let seq : ℕ → {z : H // z ∈ Ω} :=
    Nat.rec ⟨x0, hx0⟩ fun k prev ↦ ⟨(hstep k prev).1, (hstep k prev).2.1⟩
  refine ⟨fun k ↦ (seq k).1, rfl, hx0, fun k ↦ ?_⟩
  exact (hstep k (seq k)).2.2

/-- **Mordukhovich-pseudoconvex existence of `IsProximalAlgorithmSeq`** on a complete real Hilbert
space. -/
theorem IsMordukhovichPseudoconvexVec.exists_isProximalAlgorithmSeq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x0 : H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hx0 : x0 ∈ Ω)
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (hF_nonneg : ∀ x ∈ Ω, ∀ i, 0 ≤ F x i)
    (hlam : ∀ k, 0 < lam k) (heps : ∀ k i, 0 < eps k i) :
    ∃ x : ℕ → H, x 0 = x0 ∧ IsProximalAlgorithmSeq Ω F lam eps x :=
  exists_isProximalAlgorithmSeq_of_quasiconvex hΩ_closed hΩ_conv hx0
    (fun i ↦ (hLip i).lowerSemicontinuous) (fun i c ↦ (hF i).convex_sublevel (hLip i) c)
    hF_nonneg hlam heps

end SequenceExistence

/-! ### 3. Stepwise Mordukhovich KKT optimality system (Proposition 3) and Corollaries 1–2 -/

section ProximalKKT

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι] [Nonempty ι]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma lipschitzOnWith_quad_penalty_ball (xk xStar : H) (lam eps : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun z : H ↦ (lam / 2) * ‖z - xk‖ ^ 2 * eps) (Metric.closedBall xStar 1) := by
  let C : ℝ := |lam / 2 * eps| * (2 * (‖xStar - xk‖ + 1))
  refine ⟨Real.toNNReal C, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [Real.coe_toNNReal C (by dsimp [C]; positivity), Real.dist_eq, dist_eq_norm]
  have ha_norm : ‖a - xk‖ ≤ ‖xStar - xk‖ + 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at ha
    calc ‖a - xk‖ ≤ ‖a - xStar‖ + ‖xStar - xk‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + ‖xStar - xk‖ := by linarith
      _ = ‖xStar - xk‖ + 1 := add_comm _ _
  have hb_norm : ‖b - xk‖ ≤ ‖xStar - xk‖ + 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hb
    calc ‖b - xk‖ ≤ ‖b - xStar‖ + ‖xStar - xk‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + ‖xStar - xk‖ := by linarith
      _ = ‖xStar - xk‖ + 1 := add_comm _ _
  have hfactor : |(lam / 2) * ‖a - xk‖ ^ 2 * eps - (lam / 2) * ‖b - xk‖ ^ 2 * eps| =
      |lam / 2 * eps| * ((‖a - xk‖ + ‖b - xk‖) * |‖a - xk‖ - ‖b - xk‖|) := by
    have heq : (lam / 2) * ‖a - xk‖ ^ 2 * eps - (lam / 2) * ‖b - xk‖ ^ 2 * eps =
        (lam / 2 * eps) * ((‖a - xk‖ + ‖b - xk‖) * (‖a - xk‖ - ‖b - xk‖)) := by ring
    rw [heq, abs_mul (lam / 2 * eps), abs_mul (‖a - xk‖ + ‖b - xk‖),
      abs_of_nonneg (by positivity : 0 ≤ ‖a - xk‖ + ‖b - xk‖)]
  rw [hfactor]
  have hab : |‖a - xk‖ - ‖b - xk‖| ≤ ‖a - b‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - xk) (b - xk)
  have hprod : (‖a - xk‖ + ‖b - xk‖) * |‖a - xk‖ - ‖b - xk‖| ≤
      (2 * (‖xStar - xk‖ + 1)) * ‖a - b‖ :=
    mul_le_mul (by linarith) hab (abs_nonneg _) (by positivity)
  calc |lam / 2 * eps| * ((‖a - xk‖ + ‖b - xk‖) * |‖a - xk‖ - ‖b - xk‖|)
      ≤ |lam / 2 * eps| * ((2 * (‖xStar - xk‖ + 1)) * ‖a - b‖) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = C * ‖a - b‖ := by dsimp [C]; ring

omit [CompleteSpace H] in
private lemma hasStrictFDerivAt_quad_penalty (xk xStar : H) (lam eps : ℝ) :
    HasStrictFDerivAt (fun z : H ↦ (lam / 2) * ‖z - xk‖ ^ 2 * eps)
      (innerSL ℝ ((lam * eps) • (xStar - xk))) xStar := by
  have hsub : HasStrictFDerivAt (fun z : H ↦ z - xk) (ContinuousLinearMap.id ℝ H) xStar :=
    (hasStrictFDerivAt_id xStar).sub_const xk
  have hsq :=
    (((hasStrictFDerivAt_norm_sq (xStar - xk)).comp xStar hsub).const_mul (lam / 2)).mul_const eps
  convert hsq using 1
  ext h
  simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- **Stepwise Mordukhovich KKT optimality system (Proposition 3, `\label{meanprop}`,
`\label{condotim}`, `main.tex` lines 394–428)**: if `Ω ⊆ H` is closed, each `F · i` is
locally Lipschitz at `xNext`, and `xNext` is weakly Pareto efficient for
`proximalObj F xk lam eps` on `improveSet Ω F xk`, then there exist `τ > 0`, `α β : ι → ℝ`,
`u₁ u₂ : ι → H`, and `ω : H` such that
- `0 ≤ α i`, `0 ≤ β i`, and `∑ i, (α i + β i) = 1`;
- `u₁ i ∈ ∂^M (fun z ↦ F z i) xNext` and `u₂ i ∈ ∂^M (fun z ↦ F z i) xNext`;
- `ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω xNext`;
- `∑ i, (α i • u₁ i + β i • u₂ i) + lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0`. -/
theorem exists_proximal_kkt_multipliers {Ω : Set H} {F : H → ι → ℝ} {xk xNext : H} {lam : ℝ}
    {eps : ι → ℝ} (hΩ_closed : IsClosed Ω)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xNext ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (hW : IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext) :
    ∃ (τ : ℝ) (α β : ι → ℝ) (u₁ u₂ : ι → H) (ω : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext) ∧
      (∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext) ∧
      ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω xNext ∧
      ∑ i, (α i • u₁ i + β i • u₂ i) +
        lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0 := by
  let g : ι → H → ℝ := fun i z ↦ F z i - F xk i
  have hImprove_eq : improveSet Ω F xk = ineqConstraintSet Ω g := by
    ext z; simp only [mem_improveSet_iff, mem_ineqConstraintSet_iff, Pi.le_def, g, sub_nonpos]
  have hxNext_con : xNext ∈ ineqConstraintSet Ω g := hImprove_eq ▸ hW.mem
  have hW_con : IsWeaklyEfficient (ineqConstraintSet Ω g) (proximalObj F xk lam eps) xNext :=
    hImprove_eq ▸ hW
  have hFk_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H),
      U ∈ 𝓝 xNext ∧ LipschitzOnWith K (fun z ↦ proximalObj F xk lam eps z i) U := by
    intro i
    obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hF_lip i
    obtain ⟨K₂, hLip₂⟩ := lipschitzOnWith_quad_penalty_ball xk xNext lam (eps i)
    refine ⟨K₁ + K₂, U₁ ∩ Metric.closedBall xNext 1,
      Filter.inter_mem hU₁ (Metric.closedBall_mem_nhds xNext zero_lt_one), ?_⟩
    exact (hLip₁.mono inter_subset_left).add (hLip₂.mono inter_subset_right)
  have hg_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xNext ∧ LipschitzOnWith K (g i) U := by
    intro i
    obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hF_lip i
    refine ⟨K₁, U₁, hU₁, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLip₁) a ha b hb
    simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using hd
  obtain ⟨τ, α, β, u_tilde, v_tilde, ω, hτ, hα, hβ, hsum, _, hu_tilde, hv_tilde, hw_dist, hcomb⟩ :=
    exists_fritzJohn_multipliers_of_isWeaklyEfficient hΩ_closed hxNext_con hFk_lip hg_lip hW_con
  have hu₁_ex : ∀ i, ∃ u : H, u ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext ∧
      u_tilde i = u + (lam * eps i) • (xNext - xk) := fun i ↦ by
    obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hF_lip i
    have hf_lsc : ∀ᶠ z in 𝓝 xNext, LowerSemicontinuousAt (fun y ↦ F y i) z := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU₁
      filter_upwards [Metric.ball_mem_nhds xNext hr] with z hz
      exact (hLip₁.continuousOn.continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hball)).lowerSemicontinuousAt
    have hmem := hu_tilde i
    have hfun : (fun x ↦ proximalObj F xk lam eps x i) =
        fun z ↦ F z i + (lam / 2) * ‖z - xk‖ ^ 2 * eps i :=
      funext fun z ↦ proximalObj_apply F xk lam eps z i
    rw [hfun, hilbertMordukhovichSubdiffReal_add_eq_of_hasStrictFDerivAt hf_lsc
      (hasStrictFDerivAt_quad_penalty xk xNext lam (eps i)), Set.mem_add] at hmem
    rcases hmem with ⟨u, hu, _, rfl, heq⟩
    exact ⟨u, hu, heq.symm⟩
  choose u₁ hu₁ hu_tilde_eq using hu₁_ex
  have hu₂ : ∀ i, v_tilde i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext := fun i ↦ by
    have h1 := hv_tilde i
    dsimp [g] at h1
    rwa [hilbertMordukhovichSubdiffReal_sub_const] at h1
  have hω_mem : ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω xNext :=
    hilbertMordukhovichSubdiffReal_infDist_subset ⟨xNext, hxNext_con.1⟩
      hΩ_closed hxNext_con.1 hw_dist
  have hsum_one : ∑ i, (α i + β i) = 1 := by
    rwa [Finset.sum_add_distrib]
  have hcomb' : ∑ i, (α i • u₁ i + β i • v_tilde i) +
      lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0 := by
    have hterm : ∀ i, α i • u_tilde i + β i • v_tilde i =
        (α i • u₁ i + β i • v_tilde i) + (lam * (eps i * α i)) • (xNext - xk) := fun i ↦ by
      rw [hu_tilde_eq i, smul_add, smul_smul]
      have hsc : α i * (lam * eps i) = lam * (eps i * α i) := by ring
      rw [hsc]; abel
    have hsum_eq : ∑ i, α i • u_tilde i + ∑ i, β i • v_tilde i =
        ∑ i, (α i • u₁ i + β i • v_tilde i) + lam • ∑ i, (eps i * α i) • (xNext - xk) := by
      calc ∑ i, α i • u_tilde i + ∑ i, β i • v_tilde i
          = ∑ i, (α i • u_tilde i + β i • v_tilde i) := (Finset.sum_add_distrib).symm
        _ = ∑ i, ((α i • u₁ i + β i • v_tilde i) + (lam * (eps i * α i)) • (xNext - xk)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ i, (α i • u₁ i + β i • v_tilde i) +
            ∑ i, (lam * (eps i * α i)) • (xNext - xk) := Finset.sum_add_distrib
        _ = ∑ i, (α i • u₁ i + β i • v_tilde i) +
            lam • ∑ i, (eps i * α i) • (xNext - xk) := by
          rw [Finset.smul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [mul_smul]
    calc ∑ i, (α i • u₁ i + β i • v_tilde i) +
          lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω
        = (∑ i, α i • u_tilde i + ∑ i, β i • v_tilde i) + τ • ω := by rw [← hsum_eq]
      _ = 0 := hcomb
  exact ⟨τ, α, β, u₁, v_tilde, ω, hτ, hα, hβ, hsum_one, hu₁, hu₂, hω_mem, hcomb'⟩

/-- **Single-subgradient KKT form when coordinate Mordukhovich subdifferentials are convex**
(e.g., for convex or strictly differentiable objectives, matching `main.tex` line 397):
collapses `α i • u₁ i + β i • u₂ i` into `(α i + β i) • u i` with `u i ∈ ∂^M f_i(xNext)`. -/
theorem exists_proximal_kkt_single_subgrad_of_convex {Ω : Set H} {F : H → ι → ℝ} {xk xNext : H}
    {lam : ℝ} {eps : ι → ℝ} (hΩ_closed : IsClosed Ω)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xNext ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (hSub_conv : ∀ i, Convex ℝ (hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext))
    (hW : IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext) :
    ∃ (τ : ℝ) (α β : ι → ℝ) (u : ι → H) (ω : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext) ∧
      ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω xNext ∧
      ∑ i, (α i + β i) • u i +
        lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0 := by
  obtain ⟨τ, α, β, u₁, u₂, ω, hτ, hα, hβ, hsum, hu₁, hu₂, hω, hcomb⟩ :=
    exists_proximal_kkt_multipliers hΩ_closed hF_lip hW
  let u : ι → H := fun i ↦
    if h0 : α i + β i = 0 then u₁ i
    else ((α i + β i)⁻¹ * α i) • u₁ i + ((α i + β i)⁻¹ * β i) • u₂ i
  have hu_mem : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext := fun i ↦ by
    dsimp [u]; split_ifs with h0
    · exact hu₁ i
    · have hpos : 0 < α i + β i := lt_of_le_of_ne (add_nonneg (hα i) (hβ i)) (Ne.symm h0)
      refine (hSub_conv i) (hu₁ i) (hu₂ i) (mul_nonneg (inv_nonneg.2 hpos.le) (hα i))
        (mul_nonneg (inv_nonneg.2 hpos.le) (hβ i)) ?_
      have heq : (α i + β i)⁻¹ * α i + (α i + β i)⁻¹ * β i = (α i + β i)⁻¹ * (α i + β i) := by ring
      rw [heq, inv_mul_cancel₀ h0]
  have hterm : ∀ i, (α i + β i) • u i = α i • u₁ i + β i • u₂ i := fun i ↦ by
    dsimp [u]; split_ifs with h0
    · have hα0 : α i = 0 := by linarith [hα i, hβ i]
      have hβ0 : β i = 0 := by linarith [hα i, hβ i]
      simp [hα0, hβ0]
    · rw [smul_add, smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ h0, one_mul,
        ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  refine ⟨τ, α, β, u, ω, hτ, hα, hβ, hsum, hu_mem, hω, ?_⟩
  have hsum_eq : ∑ i, (α i + β i) • u i = ∑ i, (α i • u₁ i + β i • u₂ i) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rwa [hsum_eq]

/-- Sequence-indexed Proposition 3 for `IsUnstoppedProximalSeq` at step `k + 1`. -/
theorem IsUnstoppedProximalSeq.exists_kkt_multipliers {Ω : Set H} {F : H → ι → ℝ}
    {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) (hΩ_closed : IsClosed Ω)
    (k : ℕ)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H),
      U ∈ 𝓝 (x (k + 1)) ∧ LipschitzOnWith K (fun z ↦ F z i) U) :
    ∃ (τ : ℝ) (α β : ι → ℝ) (u₁ u₂ : ι → H) (ω : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (k + 1))) ∧
      (∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (k + 1))) ∧
      ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω (x (k + 1)) ∧
      ∑ i, (α i • u₁ i + β i • u₂ i) +
        lam k • ∑ i, (eps k i * α i) • (x (k + 1) - x k) + τ • ω = 0 :=
  exists_proximal_kkt_multipliers hΩ_closed hF_lip (hx.step k)

/-- Sequence-indexed Proposition 3 for `IsProximalAlgorithmSeq` at unstopped steps. -/
theorem IsProximalAlgorithmSeq.exists_kkt_multipliers {Ω : Set H} {F : H → ι → ℝ}
    {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) (hΩ_closed : IsClosed Ω)
    (hnot : ∀ j, ¬ IsMordukhovichParetoCritical Ω F (x j)) (k : ℕ)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H),
      U ∈ 𝓝 (x (k + 1)) ∧ LipschitzOnWith K (fun z ↦ F z i) U) :
    ∃ (τ : ℝ) (α β : ι → ℝ) (u₁ u₂ : ι → H) (ω : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (k + 1))) ∧
      (∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (k + 1))) ∧
      ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω (x (k + 1)) ∧
      ∑ i, (α i • u₁ i + β i • u₂ i) +
        lam k • ∑ i, (eps k i * α i) • (x (k + 1) - x k) + τ • ω = 0 :=
  (hx.isUnstoppedProximalSeq_of_forall_not_critical hnot).exists_kkt_multipliers hΩ_closed k hF_lip

omit [Fintype ι] in
/-- **Corollary 1 (`\label{coro:002}`, `main.tex` line 432)**: if `xNext = xk` in a proximal
subproblem step on a closed convex set `Ω` with `F` locally Lipschitz at `xk`, then `xk` is
Mordukhovich Pareto critical for `F` on `Ω`. -/
theorem isMordukhovichParetoCritical_of_proximal_eq [Finite ι] {Ω : Set H} {F : H → ι → ℝ}
    {xk xNext : H} {lam : ℝ} {eps : ι → ℝ} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xk ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (hW : IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext)
    (heq : xNext = xk) : IsMordukhovichParetoCritical Ω F xk := by
  classical
  cases nonempty_fintype ι
  subst heq
  obtain ⟨τ, α, β, u₁, u₂, ω, hτ, hα, hβ, hsum, hu₁, hu₂, hω, hcomb⟩ :=
    exists_proximal_kkt_multipliers hΩ_closed hF_lip hW
  simp only [sub_self, smul_zero, Finset.sum_const_zero, add_zero] at hcomb
  have hneg : -(∑ i, (α i • u₁ i + β i • u₂ i)) = τ • ω := by
    calc -(∑ i, (α i • u₁ i + β i • u₂ i))
        = -(∑ i, (α i • u₁ i + β i • u₂ i) + τ • ω) + τ • ω := by abel
      _ = τ • ω := by rw [hcomb, neg_zero, zero_add]
  have hnc : -(∑ i, (α i • u₁ i + β i • u₂ i)) ∈ hilbertMordukhovichNormalCone Ω xNext := by
    rw [hneg]
    exact smul_mem_hilbertMordukhovichNormalCone hτ.le hω.2
  exact isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone hΩ_conv hW.mem.1
    hα hβ hsum hu₁ hu₂ hnc

omit [Fintype ι] in
/-- Sequence form of Corollary 1 (`\label{coro:002}`): if `x (k + 1) = x k` in
`IsUnstoppedProximalSeq`, then `x k` is Mordukhovich Pareto critical. -/
theorem IsUnstoppedProximalSeq.isMordukhovichParetoCritical_of_succ_eq [Finite ι] {Ω : Set H}
    {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsUnstoppedProximalSeq Ω F lam eps x) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {k : ℕ}
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 (x k) ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (heq : x (k + 1) = x k) : IsMordukhovichParetoCritical Ω F (x k) :=
  isMordukhovichParetoCritical_of_proximal_eq hΩ_closed hΩ_conv hF_lip (hx.step k) heq

omit [Fintype ι] in
/-- **Remark 3 (`main.tex` line 466)**: if `x` is a proximal algorithm sequence, `Ω` is closed
and convex, `F` is locally Lipschitz everywhere, and no iterate `x k` is Mordukhovich Pareto
critical, then `x (k + 1) ≠ x k` for every `k : ℕ`. -/
theorem IsProximalAlgorithmSeq.forall_succ_ne_of_forall_not_critical [Finite ι] {Ω : Set H}
    {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (hnot : ∀ k : ℕ, ¬ IsMordukhovichParetoCritical Ω F (x k)) (k : ℕ) :
    x (k + 1) ≠ x k := fun heq ↦
  hnot k
    ((hx.isUnstoppedProximalSeq_of_forall_not_critical hnot).isMordukhovichParetoCritical_of_succ_eq
      hΩ_closed hΩ_conv (fun i ↦ hLip i (x k)) heq)

omit [CompleteSpace H] [Nonempty ι] in
/-- **Corollary 2 (`main.tex` line 447)**: if `α = 0` in the stepwise KKT system at `xNext ∈ Ω`,
then `xNext` is Mordukhovich Pareto critical for `F` on `Ω`. -/
theorem isMordukhovichParetoCritical_of_proximal_alpha_eq_zero {Ω : Set H} {F : H → ι → ℝ}
    {xk xNext : H} {lam τ : ℝ} {eps : ι → ℝ} {α β : ι → ℝ} {u₁ u₂ : ι → H} {ω : H}
    (hΩ_conv : Convex ℝ Ω) (hxNext : xNext ∈ Ω) (hτ : 0 < τ)
    (hβ : ∀ i, 0 ≤ β i) (hsum : ∑ i, (α i + β i) = 1)
    (hu₂ : ∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext)
    (hω : ω ∈ hilbertMordukhovichNormalCone Ω xNext)
    (hcomb : ∑ i, (α i • u₁ i + β i • u₂ i) +
      lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0)
    (hα0 : α = 0) : IsMordukhovichParetoCritical Ω F xNext := by
  subst hα0
  simp only [Pi.zero_apply, zero_smul, zero_add, mul_zero, Finset.sum_const_zero, smul_zero,
    add_zero] at hsum hcomb
  have hneg : -(∑ i, β i • u₂ i) = τ • ω := by
    calc -(∑ i, β i • u₂ i)
        = -(∑ i, β i • u₂ i + τ • ω) + τ • ω := by abel
      _ = τ • ω := by rw [hcomb, neg_zero, zero_add]
  have hnc : -(∑ i, β i • u₂ i) ∈ hilbertMordukhovichNormalCone Ω xNext := by
    rw [hneg]
    exact smul_mem_hilbertMordukhovichNormalCone hτ.le hω
  exact isMordukhovichParetoCritical_of_neg_sum_mem_normalCone_of_sum_eq_one hΩ_conv hxNext
    hβ hsum hu₂ hnc

omit [Fintype ι] in
/-- **Finite termination at a Pareto critical point (Remark 3, `main.tex` line 466)**: if
`IsProximalAlgorithmSeq Ω F lam eps x` becomes constant from index `k₀` (`∀ p, x (k₀ + p) = x k₀`),
then `x k₀` is Mordukhovich Pareto critical for `F` on `Ω`. -/
theorem IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_eventually_const [Finite ι]
    {Ω : Set H} {F : H → ι → ℝ} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {x : ℕ → H}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {k₀ : ℕ}
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 (x k₀) ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (hconst : ∀ p : ℕ, x (k₀ + p) = x k₀) :
    IsMordukhovichParetoCritical Ω F (x k₀) := by
  rcases hx.2 k₀ with ⟨hcrit, _⟩ | ⟨_, hW⟩
  · exact hcrit
  · exact isMordukhovichParetoCritical_of_proximal_eq hΩ_closed hΩ_conv hF_lip hW (hconst 1)

end ProximalKKT

end Papers.arxiv_2403_09922
